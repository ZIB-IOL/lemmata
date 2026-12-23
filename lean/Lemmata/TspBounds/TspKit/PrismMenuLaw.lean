module

public import Lemmata.TspBounds.TspKit.PrismMenu
public import Lemmata.TspBounds.TspKit.PrismChartInterpolate

@[expose] public section

namespace Lemmata.TspBounds

/-! Interpretation of the menu is independent of which interpolation
coordinates are chosen and which knots the search selects. -/
noncomputable section
namespace Prism.Chart.Menu
open TspKit TspKit.Directed Real Finset
open Tensor.Pack (A C)
open Tensor.Pack.Quad (PairLaw)
set_option maxHeartbeats 1300000
abbrev Table := A × C → ℝ
variable {m : Menu} {w : Recipe} {u v l : ℤ}

def bound (m : Menu) : ℝ := -(m.goal:ℝ)/100000000
def extra (m : Menu) : ℝ := (m.allowance:ℝ)/100000000

structure Data (m : Menu) (X Y P : Table) : Prop where
  x : ∀ a : A × C, -(m.x a.1:ℝ) ≤ Q*X a
  y : ∀ a : A × C, -(m.y a.2:ℝ) ≤ Q*Y a
  price : ∀ a : A × C, Q*(P a - m.extra) ≤ m.cost a.1 a.2

structure Paid (m : Menu) (X Y P : Table) (u v l : ℤ) (k : PairLaw) : Prop where
  x : -(u:ℝ) ≤ Q*k.integrate X
  y : -(v:ℝ) ≤ Q*k.integrate Y
  cost : (l:ℝ)+Q*k.integrate P ≤ Q*m.bound

lemma mass_nn (h : m.test w u v l = true) (a : Corner) : 0 ≤ w.mass a := by
  obtain ⟨hl,hu,hv,hs,_⟩ := of_decide_eq_true h
  rcases a with ⟨a,b⟩
  cases a <;> cases b <;> simp only [Recipe.mass,Bool.false_eq_true,ite_true,ite_false] <;> omega

def lottery (h : m.test w u v l = true) : Law Corner where
  p a := (w.mass a:ℝ)/Q
  nn a := div_nonneg (Int.cast_nonneg (mass_nn h _)) Qpos.le
  total := by rw [← sum_div,← Int.cast_sum,Recipe.mass_total,div_self Qpos.ne']

def ticket (h : m.test w u v l = true) : PairLaw := (lottery h).map w.loc

lemma eval_eq (h : m.test w u v l = true) (f : A × C → ℤ) :
    (w.eval f:ℝ) = Q * (ticket h).integrate (fun a => (f a:ℝ)) := by
  rw [ticket,Law.integrate_map,Law.integrate,mul_sum]
  have he (i) : (Q:ℝ) * ((lottery h).p i * (f (w.loc i):ℝ)) =
      (w.mass i:ℝ)*f (w.loc i) := by
    rw [lottery]
    have := Qpos
    dsimp only
    field_simp
  simp only [he,Fintype.sum_prod_type,Fintype.sum_bool,Recipe.eval,Int.cast_add,Int.cast_mul]
  ring

lemma lower_pay (h : m.test w u v l = true) {f : A × C → ℤ} {F : Table} {a : ℤ}
    (ht : w.eval f ≤ a*Q) (he : ∀ i, -(f i:ℝ) ≤ Q*F i) :
    -(a:ℝ) ≤ Q*(ticket h).integrate F := by
  have hh := Int.cast_le (R := ℝ) |>.mpr ht
  rw [eval_eq h,Int.cast_mul,mul_comm (a:ℝ)] at hh
  have hl := le_of_mul_le_mul_left hh Qpos
  have hu := (ticket h).integrate_le (f := fun i => (-1:ℝ)*(f i:ℝ))
    (g := fun i => (Q:ℝ)*F i) (fun i => by rw [neg_one_mul];exact he i)
  rw [Law.integrate_mul,Law.integrate_mul] at hu
  linarith only [hu,hl]

lemma charge_pay (h : m.test w u v l = true) {P : Table}
    (hp : ∀ a : A × C, Q*(P a - m.extra) ≤ m.cost a.1 a.2)
    (ht : (l*Q + w.eval (fun a => m.cost a.1 a.2))*spacing ≤ -(m.goal+m.allowance)*Q*Q) :
    (l:ℝ)+Q*(ticket h).integrate P ≤ Q*m.bound := by
  have hh := (Int.cast_le (R := ℝ)).mpr ht
  push_cast only [Int.cast_mul,Int.cast_add,Int.cast_neg,Int.cast_ofNat] at hh
  rw [eval_eq h] at hh
  have hu := (ticket h).integrate_le (f := fun a => (Q:ℝ)*(P a + -m.extra))
    (g := fun a => (m.cost a.1 a.2:ℝ)) (fun a => by rw [← sub_eq_add_neg];exact hp a)
  rw [Law.integrate_mul,Law.integrate_add,Law.const_integrate] at hu
  norm_num only [Q,spacing,extra,bound,Int.cast_ofNat] at hh hu ⊢
  linarith only [hh,hu]

lemma paid {X Y P} (d : Data m X Y P) (h : m.test w u v l = true) :
    Paid m X Y P u v l (ticket h) := by
  obtain ⟨_,_,_,_,ht,hb,hl⟩ := of_decide_eq_true h
  refine ⟨lower_pay h ht ?_,lower_pay h hb ?_,charge_pay h d.price hl⟩
  · intro a
    simpa only [Int.cast_natCast] using d.x a
  intro a
  simpa only [Int.cast_natCast] using d.y a

end Prism.Chart.Menu
