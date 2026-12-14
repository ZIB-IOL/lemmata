module

public import Lemmata.RiemannianAcceleration.Main

@[expose] public section

/-! # Riemacon-SC, the absolute-accuracy method from the min-max paper -/

namespace Lemmata.RiemannianMinMax

open Lemmata.Riemannian Lemmata.RiemannianAcceleration

/-- The effective strong convexity modulus, capped to control the transport costs. -/
noncomputable def riemaconSCModulus (γ ξ μbar : ℝ) : ℝ := min μbar (9 * ξ * γ)⁻¹

/-- The condition number for the proximal parameter `γ` and the effective modulus `μ`. -/
noncomputable def riemaconSCCondition (γ μ : ℝ) : ℝ := (γ * μ)⁻¹

/-- The masses in the paper are `(1 + c)^k` for this growth parameter `c`. -/
noncomputable def riemaconSCGrowth (ξ K : ℝ) : ℝ := (2 * Real.sqrt (ξ * K))⁻¹

/-- The paper's absolute proximal tolerance for target error `ε`.
Here `c = 1/(2√(ξ K))`, so this is `ε/(8√ξ K^(3/2))`. -/
noncomputable def riemaconSCTolerance (K c ε : ℝ) : ℝ := ε * c / (4 * K)

/-- The normalized mirror update at the center, where `u` is the old carried vector and
`Y` is the logarithm of the new proximal output. This is the weighted average with weights
`1,c` of `u` and `(1+2K) Y`. -/
noncomputable def riemaconSCMirror {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (K c : ℝ) (u Y : V) : V := (1 + c)⁻¹ • (u + (c * (1 + 2 * K)) • Y)

variable {M : Type*} [MetricSpace M] {T : M → Type*} [∀ x, NormedAddCommGroup (T x)]
  [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T]

/-- Absolute proximal accuracy; `q` is an exact minimizer witness, not an algorithm output. -/
def IsAbsoluteProx (X : Set M) (f : M → ℝ) (γ ε' : ℝ) (x q y : M) : Prop :=
  IsProximalPoint X f γ x q ∧ y ∈ X ∧ proxValue f γ x y ≤ proxValue f γ x q + ε'

/-- One step with normalized masses `1` and `1+c`, and mirror weight `ξc`. As in the
relative-error method, coupling is a log equation, and clipping is done before the coupling. -/
def IsRiemaconSCStep (X : Set M) (f : M → ℝ) (γ D ξ K c ε' : ℝ) (yp x q y : M)
    (w : T yp) (w' : T y) : Prop :=
  logMap yp x = (ξ * c / (1 + ξ * c)) • radialClip D w ∧
    IsAbsoluteProx X f γ ε' x q y ∧
    w' = moveDual x y (riemaconSCMirror K c (moveDual yp x (radialClip D w)) (logMap x y))

/-- A finite absolute-accuracy Riemacon-SC run with tolerance `ε'` in all proximal solves,
including the initialization. `w` consists of the dual vectors before clipping. -/
def IsRiemaconSCRun (X : Set M) (f : M → ℝ) (γ μ D ξ ε' : ℝ) (N : ℕ) (x q y : ℕ → M)
    (w : ∀ k, T (y k)) : Prop :=
  x 0 ∈ X ∧ IsAbsoluteProx X f γ ε' (x 0) (q 0) (y 0) ∧ w 0 = 0 ∧
    ∀ k < N, IsRiemaconSCStep X f γ D ξ (riemaconSCCondition γ μ)
      (riemaconSCGrowth ξ (riemaconSCCondition γ μ)) ε' (y k) (x (k + 1)) (q (k + 1)) (y (k + 1))
      (w k) (w (k + 1))

/-- The potential of the absolute-error method divided by the current mass. -/
noncomputable def riemaconSCNormalized (f : M → ℝ) (μ ξ : ℝ) (p y : M) (w : T y) : ℝ :=
  f y - f p + μ / 2 * dualEnergy ξ w (logMap y p)

end Lemmata.RiemannianMinMax
