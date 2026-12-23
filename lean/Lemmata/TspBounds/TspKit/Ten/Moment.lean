module

public import Lemmata.TspBounds.TspKit.LawBilinear

@[expose] public section

namespace Lemmata.TspBounds

/-! Conditional moment certificates for arbitrary two-marginal laws.
The independent sample in a Bernstein polynomial and the coupling in
the price estimate give identical means to additive features. -/
noncomputable section
namespace TspKit.Conditional
open Finset
open scoped BigOperators
set_option maxHeartbeats 1500000
variable {A C U V : Type} [Fintype A] [Fintype C] [Fintype U] [Fintype V]

structure Feature (A C : Type) where
  x : A → ℝ
  y : C → ℝ

def Feature.val (g : Feature A C) (z : A × C) := g.x z.1 + g.y z.2

structure Model (A C U V : Type) where
  f : Feature A C
  pos : U → Feature A C
  neg : V → Feature A C

variable (k : Law (A × C))

lemma swap {X Y : Type} [Fintype X] [Fintype Y] (p : Law X) (q : Law Y) (F : X → Y → ℝ) :
    p.integrate (fun x => q.integrate (F x)) =
    q.integrate (fun y => p.integrate (fun x => F x y)) := by
  simp only [Law.integrate,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

def pair (g : A × C → ℝ) := k.left.integrate fun a => k.right.integrate fun u => g (a,u)
def four (F : A × C → A × C → ℝ) :=
  k.left.integrate fun a => k.left.integrate fun b =>
    k.right.integrate fun u => k.right.integrate fun v => F (a,u) (b,v)

lemma pair_feature (g : Feature A C) : pair k g.val = k.integrate g.val := by
  unfold Feature.val
  simp only [pair,Law.integrate_add,Law.const_integrate,
    Law.left_integrate,Law.right_integrate]

lemma four_pair (F : A × C → A × C → ℝ) :
    four k F = pair k (fun z => pair k (F z)) := by
  unfold four pair
  exact congrArg k.left.integrate (funext fun a => swap k.left k.right
    (fun b u => k.right.integrate (fun v => F (a,u) (b,v))))

lemma four_add (F G : A × C → A × C → ℝ) :
    four k (fun z w => F z w + G z w) = four k F + four k G := by
  simp only [four,Law.integrate_add]
lemma four_mul (c : ℝ) (F : A × C → A × C → ℝ) :
    four k (fun z w => c * F z w) = c * four k F := by
  simp only [four,Law.integrate_mul]
lemma four_sum (F : U → A × C → A × C → ℝ) :
    four k (fun z w => ∑ i, F i z w) = ∑ i, four k (F i) := by
  simp only [four,Law.integrate_sum]
lemma four_feature (g : Feature A C) :
    four k (fun z _ => g.val z) = k.integrate g.val := by
  rw [four_pair]
  simpa only [pair,Law.const_integrate] using pair_feature k g
lemma four_product (g : Feature A C) :
    four k (fun z w => g.val z * g.val w) = k.integrate g.val ^ 2 := by
  have h (z) : pair k (fun w => g.val z * g.val w) = g.val z * k.integrate g.val := by
    rw [← pair_feature k g]
    simp only [pair,Law.integrate_mul]
  rw [four_pair]
  simp only [h,mul_comm (g.val _) (k.integrate g.val)]
  rw [← pair_feature k g,pow_two]
  simp only [pair,Law.integrate_mul]

def Model.coeff (m : Model A C U V) (z w : A × C) :=
  m.f.val z + (∑ i, (m.pos i).val z * (m.pos i).val w) +
    (-1) * (∑ i, (m.neg i).val z * (m.neg i).val w)

def Model.tangent (m : Model A C U V) (t : V → ℝ) (z : A × C) :=
  m.f.val z + (∑ i, (m.pos i).val z ^ 2) +
    ∑ i, (t i ^ 2 + (-2*t i) * (m.neg i).val z)

theorem majorize (m : Model A C U V) (t : V → ℝ) :
    four k m.coeff ≤ k.integrate (m.tangent t) := by
  unfold Model.coeff Model.tangent
  simp only [four_add, four_sum, four_mul, four_product,
    four_feature, Law.integrate_add, Law.integrate_mul, Law.integrate_sum, Law.const_integrate]
  refine add_le_add (add_le_add le_rfl (sum_le_sum fun i _ => k.integrate_sq (m.pos i).val)) ?_
  rw [mul_sum]
  exact sum_le_sum fun i _ => by
    nlinarith only [sq_nonneg (t i - k.integrate (m.neg i).val)]

end TspKit.Conditional
