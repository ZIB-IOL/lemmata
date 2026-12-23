module

public import Lemmata.TspBounds.TspKit.PrismWarpTest
public import Lemmata.TspBounds.TspKit.PrismWarpCorner

@[expose] public section

namespace Lemmata.TspBounds

/-! Restore the common denominator and the exact local prices. -/
noncomputable section
namespace Prism.Warp.Basis
open TspKit Tensor
set_option maxHeartbeats 1300000
variable {y : Core ℝ}

lemma at_zero (hy : ∀ j, kept (y j)) (i) :
    ∀ j, allowed (Function.update y i 0 j) := by
  intro j
  by_cases h : j = i
  · subst j;rw [Function.update_self];norm_num [allowed]
  rw [Function.update_of_ne h];exact (hy j).ok
lemma at_one (hy : ∀ j, kept (y j)) (i) :
    ∀ j, allowed (Function.update y i 1 j) := by
  intro j
  by_cases h : j = i
  · subst j;rw [Function.update_self];norm_num [allowed]
  rw [Function.update_of_ne h];exact (hy j).ok

theorem on_corner (hy : ∀ j, kept (y j)) (i d) (h : run d i = true) :
    Check y corner i d := by
  have hc := (fold_bounds (at_zero hy i) d).2
  obtain ⟨hl,hu⟩ := fold_bounds (at_zero hy i) (shift (delta i) d)
  have he := (fold_bounds (at_one hy i) d).1
  rw [factor_double] at he
  obtain ⟨h₁,h₂⟩ := folded_spec h hy
  have hp := factor_pos (Function.update y i 0)
  unfold Check Good
  constructor
  · apply le_of_mul_le_mul_left _ hp
    linarith only [hc,hl,h₁]
  apply le_of_mul_le_mul_left _ hp
  linarith only [hc,hu,he,h₂]

theorem of_tests (h : ∀ d i, run d i = true) : Conditions :=
  conditions_of fun _ hy i d => on_corner hy i d (h d i)

end Prism.Warp.Basis
