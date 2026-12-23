module

public import Lemmata.TspBounds.TspKit.PrismMarkedBank

@[expose] public section

namespace Lemmata.TspBounds

/-! The mean of the marked sum for a fixed choice of histograms.
The plan is allowed to depend on those histograms. -/
noncomputable section
namespace Prism.Strata
open TspKit Finset TspCount LocalTest Real
open Typical (Row Switch Twists Route Shorts Longs Bits Node Arc Seat pass decode lift halfspin)
open Weave (Color Name name_card)
open scoped BigOperators Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096
variable {l n : ℕ}
namespace Plan
variable (p : Plan)

def subcount (D : Draw l n) (z : Kinds l n) (σ : Route (5*l) n) (y : Twists (5*l) n) :=
  ∑ v ∈ columns z, ∑ x ∈ pools z, p.score D z σ y x v

lemma subcount_nn (D : Draw l n) (z σ y) : 0 ≤ p.subcount D z σ y :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => p.score_nn _ _ _ _ _ _

lemma term_le (D : Draw l n) (σ : Route (5*l) n) (y : Twists (5*l) n)
    (x : Shorts (5*l) n) (v : Words l n) (h : ∀ i, low (x i)) :
    p.score D (kindOf x v) σ y x v ≤ p.subcount D (kindOf x v) σ y := by
  let z := kindOf x v
  have hx : x ∈ pools z := mem_filter.mpr ⟨mem_univ _,h,fun _ => rfl⟩
  have hv : v ∈ columns z := mem_filter.mpr ⟨mem_univ _,fun _ => rfl⟩
  exact (single_le_sum (f := fun s => p.score D z σ y s v)
    (fun _ _ => p.score_nn _ _ _ _ _ _) hx).trans
    (single_le_sum (f := fun u => ∑ s ∈ pools z, p.score D z σ y s u)
      (fun _ _ => sum_nonneg fun _ _ => p.score_nn _ _ _ _ _ _) hv)

variable [NeZero l] [NeZero n]

lemma score_bound (D : Draw l n) (z : Kinds l n) (v : Words l n) :
    (𝔼 y, 𝔼 σ, ∑ x ∈ pools z, p.score D z σ y x v) ≤
      p.markedBulk z * (productIn D p.charged z v * productOut z v) := by
  rw [← mixed_average,mul_expect]
  refine expect_le_expect fun y _ => ?_
  rw [expect_sum_comm,mul_sum]
  refine (sum_le_sum (fun x hx => p.score_mean D z y hx v)).trans ?_
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ =>
    mul_nonneg (p.markedBulk_pos z).le
      (mul_nonneg (p.admissible.internal_nn _ _ _ _ _) (external_nn _ _ _ _))

lemma subcount_average (D : Draw l n) (z : Kinds l n) :
    (𝔼 σ, 𝔼 y, p.subcount D z σ y) ≤ p.markedBulk z * margin D p.charged z := by
  rw [expect_comm]
  unfold subcount margin
  simp_rw [expect_sum_comm]
  rw [mul_sum]
  exact sum_le_sum fun v _ => by simpa only [expect_sum_comm] using p.score_bound D z v

theorem subcount_bound (z : Kinds l n) :
    (𝔼 D : Draw l n, 𝔼 σ, 𝔼 y, p.subcount D z σ y) ≤
      p.markedBulk z * (outerBulk z * (1/32:ℝ)^(4*l*n)) := by
  refine (expect_le_expect (fun D _ => p.subcount_average D z)).trans ?_
  rw [← mul_expect]
  exact mul_le_mul_of_nonneg_left (margin_bound p.admissible z) (p.markedBulk_pos z).le

end Plan
end Prism.Strata
