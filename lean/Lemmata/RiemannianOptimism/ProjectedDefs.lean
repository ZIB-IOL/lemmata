module

public import Lemmata.RiemannianOptimism.Defs
public import Lemmata.RiemannianMinMax.Main

@[expose] public section

namespace Lemmata.RiemannianOptimism

open Lemmata.Riemannian Lemmata.RiemannianMinMax

variable {M : Type*} [MetricSpace M] {T : M → Type*} [∀ x, NormedAddCommGroup (T x)]
  [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T]

/-- The reciprocal smoothness bound for the regularized inner objective, with a radius
`D` of the feasible set about the center. -/
noncomputable def projectedProxStep (κ L D γ : ℝ) : ℝ := (L + zeta κ D / γ)⁻¹

/-- Observable coefficient for accuracy after `n + 1` projected steps. `z` contains the
trials *before* projection. The center and exact proximal point do not occur. -/
noncomputable def projectedProxCoefficient (κ s γ : ℝ) (u z : ℕ → M) : ℕ → ℝ
  | 0 => zeta κ (dist (u 0) (z 0)) / (2 * s)
  | n + 1 => (1 - prgdFraction κ (dist (u (n + 1)) (z (n + 1))) s γ⁻¹) *
      projectedProxCoefficient κ s γ u z n

/-- A logarithmic budget for `n + 1` projected steps at relative tolerance `ε`.
`G` bounds only the gradient norm at the starting point. -/
def ProjectedProxLogBudget (κ L D γ G ε : ℝ) (n : ℕ) : Prop :=
  let s := projectedProxStep κ L D γ
  let R := s * (G + L * D + D / γ)
  Real.log (zeta κ R / (2 * s) / ε) ≤ s * γ⁻¹ / zeta κ R * n

/-- Projected proximal run from the center, with an explicit finite horizon. -/
def IsProjectedProxRun (X : Set M) (g : ∀ a, T a) (κ L D γ : ℝ) (x : M) (N : ℕ) (u z : ℕ → M) : Prop :=
  u 0 = x ∧ IsPRGDRun X (proximalGrad g γ x) (projectedProxStep κ L D γ) N u z

/-- The trial-displacement coefficient at the returned point passes the requested test. -/
def IsCertifiedProjectedProxRun (X : Set M) (g : ∀ a, T a) (κ L D γ ε : ℝ) (x : M) (n : ℕ)
    (u z : ℕ → M) : Prop :=
  IsProjectedProxRun X g κ L D γ x (n + 1) u z ∧
    projectedProxCoefficient κ (projectedProxStep κ L D γ) γ u z n ≤ ε

variable {N : Type*} [MetricSpace N] {S : N → Type*} [∀ y, NormedAddCommGroup (S y)]
  [∀ y, InnerProductSpace ℝ (S y)] [GeodesicSpace N S]

/-- The four scalar solves for a RIODA round, at a common precision but with independent
budgets. The loss solves use the played pair from the first two runs. -/
def IsCertifiedProjectedRIODARound (X : Set M) (Y : Set N) (gx : ∀ x, N → T x) (gy : M → ∀ y, S y)
    (κ γ L D ε : ℝ) (x : M) (y : N) (a b c d : ℕ)
    (ua za uc zc : ℕ → M) (ub zb ud zd : ℕ → N) : Prop :=
  IsCertifiedProjectedProxRun X (fun v => gx v y) κ L D γ ε x a ua za ∧
  IsCertifiedProjectedProxRun Y (fun w => -gy x w) κ L D γ ε y b ub zb ∧
  IsCertifiedProjectedProxRun X (fun v => gx v (ub (b + 1))) κ L D γ ε x c uc zc ∧
  IsCertifiedProjectedProxRun Y (fun w => -gy (ua (a + 1)) w) κ L D γ ε y d ud zd

end Lemmata.RiemannianOptimism
