module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Draw
public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Spectra
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Option

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-! Cost of hitting a list on prescribed random positions. -/

namespace BranchingCore
open Finset BranchingDraw BranchingLists BranchingLayer

open scoped Classical
noncomputable section

variable {V R : Type} [DecidableEq V] [Fintype R] [DecidableEq R]
variable {F : Finset V} {m : ℕ} {θ P : ℝ}

lemma cost_bound (F : Finset V) [Nonempty ↥F] (S : Finset R) (U : Finset (Finset V))
    (hθ : 0 < θ) (hs : (S.card:ℝ) ≤ F.card*θ) (hu : bill U θ ≤ P)
    (hcard : ∀ J ∈ U, m ≤ J.card) :
    avg (fun x : Draw R F => test (∃ J ∈ U, J ⊆ block S x)) ≤
      P * ((S.card:ℝ)/(F.card*θ))^m := by
  let y := (S.card:ℝ)/(F.card*θ)
  have hf : (0:ℝ) < F.card := by
    exact_mod_cast (show 0 < F.card by rw [← Fintype.card_coe]; exact Fintype.card_pos)
  have hy0 : 0 ≤ y := by unfold y; positivity
  have hy1 : y ≤ 1 := (div_le_one (by positivity)).mpr hs
  have he : (S.card:ℝ)/F.card = θ*y := by unfold y; field_simp
  refine (avg_union (S := U) (U := fun J x => test (J ⊆ block S x))
    (fun _ _ _ => test_nn _) (fun x ⟨J,hJ,h⟩ => ⟨J,hJ,(yes h).ge⟩)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hu (pow_nonneg hy0 m))
  rw [bill,sum_mul]
  apply sum_le_sum
  intro J hJ
  refine (label_bound F S J).trans ?_
  calc
    _ ≤ ((S.card:ℝ)/F.card)^J.card := by
      rw [div_pow]
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast Nat.descFactorial_le_pow S.card J.card
    _ = θ^J.card * y^J.card := by rw [he,mul_pow]
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hy0 hy1 (hcard J hJ))
      (by positivity)

end
end BranchingCore

end Lemmata.SpanningTreeXcLowerBound
