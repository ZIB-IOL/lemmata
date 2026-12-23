module

public import Lemmata.TspBounds.TspKit.PrismChartTest
public import Lemmata.TspBounds.TspKit.LawTransport

@[expose] public section

namespace Lemmata.TspBounds

/-! Exact interpretation of a corner certificate as a joint law. -/
noncomputable section
namespace Prism.Chart
open TspKit TspKit.Directed Real Finset
open Tensor.Pack (A C)
open Tensor.Pack.Quad (PairLaw priceTable)
set_option maxHeartbeats 1300000

def target : ℝ := -4534800/100000000
def logX (v : A × C) := log (2*X v.1)
def logY (v : A × C) := log (Y v.2)

structure Paid (T B L : ℤ) (k : PairLaw) : Prop where
  x : -(T:ℝ) ≤ Q * k.integrate logX
  y : -(B:ℝ) ≤ Q * k.integrate logY
  cost : (L:ℝ) + Q*k.integrate priceTable ≤ Q*target

namespace Recipe
variable {w : Recipe} {T B L : ℤ}

lemma mass_nn (h : w.test T B L = true) (a : Corner) : 0 ≤ w.mass a := by
  obtain ⟨hl,hu,hv,hs,_⟩ := of_decide_eq_true h
  rcases a with ⟨a,b⟩
  cases a <;> cases b <;> simp only [mass,Bool.false_eq_true,ite_true,ite_false] <;> omega
lemma mass_total (w : Recipe) : ∑ a, w.mass a = Q := by
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,mass,Bool.false_eq_true,ite_true,ite_false]
  omega

def lottery (h : w.test T B L = true) : Law Corner where
  p a := (w.mass a:ℝ)/Q
  nn a := div_nonneg (Int.cast_nonneg (mass_nn h _)) Qpos.le
  total := by rw [← sum_div,← Int.cast_sum,mass_total,div_self Qpos.ne']

def ticket (h : w.test T B L = true) : PairLaw := (lottery h).map w.loc

lemma eval_eq (h : w.test T B L = true) (f : A × C → ℤ) :
    (w.eval f:ℝ) = Q * (ticket h).integrate (fun v => (f v:ℝ)) := by
  rw [ticket,Law.integrate_map,Law.integrate,mul_sum]
  have he (i) : (Q:ℝ) * ((lottery h).p i * (f (w.loc i):ℝ)) =
      (w.mass i:ℝ)*f (w.loc i) := by
    rw [lottery]
    have := Qpos
    dsimp only
    field_simp
  simp only [he,Fintype.sum_prod_type,Fintype.sum_bool,eval,Int.cast_add,Int.cast_mul]
  ring

lemma lower_pay (h : w.test T B L = true) {f : A × C → ℤ} {F : A × C → ℝ} {a : ℤ}
    (ht : w.eval f ≤ a*Q) (he : ∀ v, -(f v:ℝ) ≤ Q*F v) :
    -(a:ℝ) ≤ Q*(ticket h).integrate F := by
  have hh := Int.cast_le (R := ℝ) |>.mpr ht
  rw [eval_eq h,Int.cast_mul,mul_comm (a:ℝ)] at hh
  have hl := le_of_mul_le_mul_left hh Qpos
  have hu := (ticket h).integrate_le (f := fun v => (-1:ℝ)*(f v:ℝ))
    (g := fun v => (Q:ℝ)*F v) (fun v => by rw [neg_one_mul];exact he v)
  rw [Law.integrate_mul,Law.integrate_mul] at hu
  linarith only [hu,hl]

lemma charge_pay (h : w.test T B L = true)
    (ht : (L*Q + w.eval (fun v => bill v.1 v.2))*spacing ≤ -(goal+686)*Q*Q) :
    (L:ℝ)+Q*(ticket h).integrate priceTable ≤ Q*target := by
  have hh := (Int.cast_le (R := ℝ)).mpr ht
  push_cast only [Int.cast_mul,Int.cast_add,Int.cast_neg,Int.cast_ofNat] at hh
  rw [eval_eq h] at hh
  have hu := (ticket h).integrate_le (f := fun v =>
      (Q:ℝ)*(priceTable v + -Tensor.Pack.Quad.margin))
    (g := fun v => (bill v.1 v.2:ℝ)) (fun v => by rw [← sub_eq_add_neg];exact bill_le v)
  rw [Law.integrate_mul,Law.integrate_add,Law.const_integrate] at hu
  norm_num only [Q,goal,spacing,Tensor.Pack.Quad.margin,target,Int.cast_ofNat] at hh hu ⊢
  linarith only [hh,hu]

lemma paid (h : w.test T B L = true) : Paid T B L (ticket h) := by
  obtain ⟨_,_,_,_,ht,hb,hl⟩ := of_decide_eq_true h
  refine ⟨lower_pay h ht ?_,lower_pay h hb ?_,charge_pay h hl⟩
  · intro v
    simpa only [Int.cast_natCast,logX] using tx_le v.1
  intro v
  simpa only [Int.cast_natCast,logY] using cx_le v.2

end Recipe
end Prism.Chart
