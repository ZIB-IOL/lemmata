module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

/-!
# The geometric constants

For a lower bound `κ` on the curvature and a distance `r`, the constant `ζ_r` is
`r √|κ| coth(r √|κ|)` if `κ < 0` and `1` otherwise. For an upper bound `κ` on the curvature, the
constant `δ_r` is `r √κ cot(r √κ)` if `κ > 0` and `1` otherwise. On a space of constant curvature
`κ` these are the two eigenvalues of the Hessian of `y ↦ d(x, y)² / 2` at distance `r` from `x`.
-/

namespace Lemmata.Riemannian

/-- **The constant `ζ`.** For `κ < 0` it is `r √(-κ) coth(r √(-κ))`, with the value `1` at
`r = 0`; for `κ ≥ 0` it is `1`. -/
noncomputable def zeta (κ r : ℝ) : ℝ :=
  if κ < 0 ∧ r ≠ 0 then
    r * √(-κ) * Real.cosh (r * √(-κ)) / Real.sinh (r * √(-κ))
  else 1

/-- **The constant `δ`.** For `κ > 0` it is `r √κ cot(r √κ)`, with the value `1` at `r = 0`; for
`κ ≤ 0` it is `1`. -/
noncomputable def delta (κ r : ℝ) : ℝ :=
  if 0 < κ ∧ r ≠ 0 then
    r * √κ * Real.cos (r * √κ) / Real.sin (r * √κ)
  else 1

end Lemmata.Riemannian
