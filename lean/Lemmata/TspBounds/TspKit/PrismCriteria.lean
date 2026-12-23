module

public import Lemmata.TspBounds.TspKit.PrismDecay

@[expose] public section

namespace Lemmata.TspBounds

/-! Formulation bound from a local five-row sum and a scalar
inequality on the empirical distribution of labels. -/
noncomputable section
namespace Prism
open TspKit Finset TspCount LocalTest Filter
open scoped BigOperators
set_option synthInstance.maxSize 4096
variable {l n : ℕ}

theorem first_moment [NeZero l] [NeZero n] {f : Question (Kind l)} (hf : Sound f) (hs : Saving f) :
    (𝔼 D : Draw l n, 𝔼 σ, 𝔼 y, bad D σ y) ≤
    2^(3*n)*(Test.budget (Kind l) l n + totalBudget l n) := by
  refine (expect_le_expect (fun D _ => detector D f)).trans ?_
  rw [← mul_expect,expect_add_distrib]
  exact mul_le_mul_of_nonneg_left (add_le_add (Test.estimate _ hf.bounded)
    (count_bound hf hs)) (by positivity)

theorem of_tests
    (h : ∀ᶠ l : ℕ in atTop, ∃ f : Question (Kind l), Sound f ∧ Saving f) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      TspKit.Output N c 1.035011 := by
  obtain ⟨l,⟨hl,hr⟩,f,hf,hs⟩ := (large.and h).exists
  have : NeZero l := ⟨hl.ne'⟩
  apply of_average hl
  filter_upwards [fast hr,eventually_gt_atTop (0:ℕ)] with n he hn
  have : NeZero n := ⟨hn.ne'⟩
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (first_moment hf hs) (by positivity)) he

end Prism
