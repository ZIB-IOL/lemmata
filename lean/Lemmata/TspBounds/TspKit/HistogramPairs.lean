module

public import Lemmata.TspBounds.TspKit.HistogramRandom

@[expose] public section

namespace Lemmata.TspBounds

/-! Two independent shuffles of unrelated nonnegative arrays. The
test of their two words may couple every position. -/
noncomputable section
namespace TspKit.Histogram
open Finset TspCount Real
open scoped BigOperators
set_option maxHeartbeats 1300000
variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq I]
def twice (F : (I → A) → (I → A) → ℝ) (K L : I → A → ℝ) :=
  ∑ x, ∑ y, F x y * sequence K x * sequence L y

variable [Nonempty I] [DecidableEq A]
theorem random_pair {K L : I → A → ℝ} (hk : ∀ i a, 0 ≤ K i a) (hl : ∀ i a, 0 ≤ L i a)
    {F : (I → A) → (I → A) → ℝ} (hf : ∀ x y, 0 ≤ F x y) :
    (𝔼 σ : Equiv.Perm I, 𝔼 τ : Equiv.Perm I, twice F (K ∘ σ) (L ∘ τ)) ≤
      (((Fintype.card I:ℝ)+1)^Fintype.card A)^2 *
        twice F (fun _ => column K) (fun _ => column L) := by
  let c := ((Fintype.card I:ℝ)+1)^Fintype.card A
  have hc : 0 ≤ c := by unfold c;positivity
  have he (x y : I → A) :
      (𝔼 σ : Equiv.Perm I, 𝔼 τ : Equiv.Perm I, F x y * shuffled K σ x * shuffled L τ y) ≤
        c ^ 2 * (F x y * power (column K) x * power (column L) y) := by
    rw [show (𝔼 σ : Equiv.Perm I, 𝔼 τ : Equiv.Perm I, F x y * shuffled K σ x * shuffled L τ y) =
      F x y * (𝔼 σ : Equiv.Perm I, shuffled K σ x) * (𝔼 τ : Equiv.Perm I, shuffled L τ y) by
        simp only [← mul_expect,← expect_mul]]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left (random_word hk x) (hf x y)) (random_word hl y)
      (expect_nonneg fun _ _ => shuffled_nn hl _ _)
      (mul_nonneg (hf _ _) (mul_nonneg hc (power_nn (column_nn hk) _)))).trans_eq ?_
    unfold c
    ring
  simp only [twice,mul_sum,expect_sum_comm]
  exact sum_le_sum fun x _ => sum_le_sum fun y _ => he x y

end TspKit.Histogram
