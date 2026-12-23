module

public import Lemmata.TspBounds.TspKit.PrismCombine

@[expose] public section

namespace Lemmata.TspBounds

/-! Drop the short restrictions after averaging. The remaining
integrals split between packets and exterior lists. -/
noncomputable section
namespace Prism
open TspKit Finset TspCount LocalTest
open scoped BigOperators
open Typical (Row Switch Twists Route Short Shorts Longs Bits Node Arc Seat pass decode lift)
open Weave (Color Name)
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096
variable {l n : ℕ}

def productIn (D : Draw l n) (f : Question (Kind l)) (z : Kinds l n) (v : Words l n) :=
  ∏ i, LocalTest.paid f (leftAt D z i) (rightAt D z i) (splitWord D v i)
def productOut (z : Kinds l n) (v : Words l n) := ∏ i, couples (z i) (v i)
def margin (D : Draw l n) (f : Question (Kind l)) (z : Kinds l n) :=
  ∑ v ∈ columns z, productIn D f z v * productOut z v
lemma productIn_nn (D : Draw l n) (f z v) : 0 ≤ productIn D f z v :=
  prod_nonneg fun _ _ => paid_nn _ _ _ _
lemma productOut_nn (z : Kinds l n) (v) : 0 ≤ productOut z v :=
  prod_nonneg fun _ _ => couples_nn _ _

lemma inside_average (D : Draw l n) (f : Question (Kind l)) (z : Kinds l n) (v : Words l n) :
    (𝔼 t, ∑ s, internal D f z v t s) = productIn D f z v := by
  let g (i : Row l n) (t : Core Bool) (s : Core Bits) :=
    innerLaw (leftAt D z i) s * reduced f (leftAt D z i) (rightAt D z i) t s (splitWord D v i)
  have he (t : Blocks l n Bool) : (∑ s, internal D f z v t s) = ∏ i, ∑ s, g i (t i) s :=
    (Fintype.prod_sum (fun i => g i (t i))).symm
  simp_rw [he,mean_prod (fun i t => ∑ s, g i t s)]
  rfl

lemma outside_average (z : Kinds l n) (v : Words l n) :
    (𝔼 t, ∑ s, external z v t s) = productOut z v := by
  let g (i : Name n) (t : Arc l → Bool) (s : Arc l → Bits) := scaledExterior (z i) t s (v i)
  have he (t : Ends l n Bool) : (∑ s, external z v t s) = ∏ i, ∑ s, g i (t i) s :=
    (Fintype.prod_sum (fun i => g i (t i))).symm
  simp_rw [he,mean_prod (fun i t => ∑ s, g i t s)]
  exact prod_congr rfl fun i _ => average_connector _ _

lemma mixed_average (D : Draw l n) (f : Question (Kind l)) (z : Kinds l n) (v : Words l n) :
    (𝔼 y, ∑ x, internal D f z v (splitTwist D y).1 (splitShort D x).1 *
       external z v (splitTwist D y).2 (splitShort D x).2) =
    productIn D f z v * productOut z v := by
  let g (p : Blocks l n Bool × Ends l n Bool) :=
    (∑ s, internal D f z v p.1 s) * (∑ s, external z v p.2 s)
  refine (Fintype.expect_equiv (splitTwist D) _ g ?_).trans ?_
  · intro y
    unfold g
    rw [sum_mul_sum,← Fintype.sum_prod_type' _]
    exact Fintype.sum_equiv (splitShort D) _ _ fun _ => rfl
  rw [mean_pair g]
  simp only [g,← mul_expect,← expect_mul,inside_average,outside_average]

lemma reduced_average [NeZero l] (D : Draw l n) (f : Question (Kind l)) (z : Kinds l n)
    (v : Words l n) :
    (𝔼 y, 𝔼 σ, ∑ x ∈ pools z, raw D f z σ y x v) ≤
      bulk z * (productIn D f z v * productOut z v) := by
  rw [← mixed_average, mul_expect]
  refine expect_le_expect fun y _ => ?_
  rw [expect_sum_comm,mul_sum]
  refine (sum_le_sum (fun x hx => raw_average D f z y hx v)).trans ?_
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ =>
    mul_nonneg (bulk_pos z).le (mul_nonneg (internal_nn _ _ _ _ _ _) (external_nn _ _ _ _))

theorem subtotal_average [NeZero l] (D : Draw l n) (f : Question (Kind l)) (z : Kinds l n) :
    (𝔼 σ, 𝔼 y, subtotal D f z σ y) ≤ bulk z * margin D f z := by
  rw [expect_comm]
  unfold subtotal margin
  simp_rw [expect_sum_comm]
  rw [mul_sum]
  exact sum_le_sum fun v _ => by simpa only [expect_sum_comm] using reduced_average D f z v

end Prism
