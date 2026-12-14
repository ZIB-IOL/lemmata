module

public import Lemmata.Riemannian.Main

@[expose] public section

/-!
# Riemacon: the inexact accelerated proximal method

A round clips the previous dual vector to the tangent ball of radius `D`, couples the
previous output to that vector to choose the next proximal center, and uses an inexact
proximal point to update the dual vector. The proximal center need not be feasible. We
specify the coupling by its logarithm, so the convergence proof does not need a total
exponential map.
-/

namespace Lemmata.RiemannianAcceleration

open Lemmata.Riemannian
open scoped RealInnerProductSpace

universe u v

/-- The mirror weight at round `k`, numbered from one. -/
noncomputable def riemaconWeight (γ ξ : ℝ) (k : ℕ) : ℝ :=
  2 * γ * ((k : ℝ) + 32 * ξ) / 5

/-- The objective coefficient after round `k`; in particular `A₀ = 200 γ ξ`. -/
noncomputable def riemaconMass (γ ξ : ℝ) (k : ℕ) : ℝ :=
  γ * ((k : ℝ) * ((k : ℝ) + 1 + 64 * ξ) / (5 * ξ) + 200 * ξ)

/-- The relative tolerance schedule. Round zero has value `1`. -/
noncomputable def riemaconDelta (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1) ^ 2

/-- The geometric penalty of Algorithm 1 for a set of diameter at most `D`. -/
noncomputable def riemaconPenalty (κ D : ℝ) : ℝ := 4 * zeta κ (2 * D) - 3

/-- Radial projection onto the closed ball of radius `D` about the origin. -/
noncomputable def radialClip {V : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (D : ℝ) (z : V) : V :=
  if ‖z‖ ≤ D then z else (D / ‖z‖) • z

/-- The dual part of the Lyapunov function, in a single tangent space. -/
noncomputable def dualEnergy {V : Type v} [NormedAddCommGroup V] (ξ : ℝ) (z p : V) : ℝ :=
  ‖z - p‖ ^ 2 / 2 + (ξ - 1) * ‖z‖ ^ 2 / 2

variable {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
  [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T]

/-- The objective of the proximal problem centered at `x`. -/
noncomputable def proxValue (f : M → ℝ) (γ : ℝ) (x y : M) : ℝ := f y + dist y x ^ 2 / (2 * γ)

/-- The error in the affine lower model at `p`, for an approximate proximal point `y` with
exact proximal point `q`. -/
noncomputable def proxError (f : M → ℝ) (γ : ℝ) (x q y p : M) : ℝ :=
  proxValue f γ x y - proxValue f γ x q - γ⁻¹ * ⟪logMap x y - logMap x q, logMap x p⟫

/-- The relative proximal test of Algorithm 1. The exact proximal point `q` is a witness for
the test, not a point that the algorithm needs to evaluate. -/
def IsRiemaconProx (X : Set M) (f : M → ℝ) (γ Δ : ℝ) (x q y : M) : Prop :=
  IsProximalPoint X f γ x q ∧ y ∈ X ∧
    proxValue f γ x y ≤ proxValue f γ x q + Δ * dist x q ^ 2 / (78 * γ)

/-- Change base point by parallel transport and the vector back to the old base. -/
def moveDual (x y : M) (z : T x) : T y := transport x y z + logMap y x

/-- The direction in the mirror step from the inexact proximal point. -/
noncomputable def proxDirection (γ : ℝ) (x y : M) : T x := -(γ⁻¹ • logMap x y)

/-- One step, from output `yp` and dual vector `z` to output `y` and dual vector `z'`.
Here `A` is the old mass and `a` is the new mirror weight; `x` is the new proximal center. -/
def IsRiemaconStep (X : Set M) (f : M → ℝ) (γ D ξ A a Δ : ℝ) (yp x y q : M)
    (z : T yp) (z' : T y) : Prop :=
  logMap yp x = (a / (A + a)) • radialClip D z ∧
    IsRiemaconProx X f γ Δ x q y ∧
    z' = moveDual x y (moveDual yp x (radialClip D z) - (a / ξ) • proxDirection γ x y)

/-- A run of Algorithm 1, starting at center `x 0` with a relative proximal warm start and
zero dual vector. The dual vectors `z` are the unprojected vectors at the outputs `y`. -/
def IsRiemaconRun (X : Set M) (f : M → ℝ) (γ D ξ : ℝ) (x q y : ℕ → M)
    (z : ∀ k, T (y k)) : Prop :=
  x 0 ∈ X ∧ IsRiemaconProx X f γ (riemaconDelta 0) (x 0) (q 0) (y 0) ∧ z 0 = 0 ∧
    ∀ k, IsRiemaconStep X f γ D ξ (riemaconMass γ ξ k) (riemaconWeight γ ξ (k + 1))
      (riemaconDelta (k + 1)) (y k) (x (k + 1)) (y (k + 1)) (q (k + 1)) (z k) (z (k + 1))

/-- The Lyapunov function of Proposition 3 at round `k`, for comparator `p`. -/
noncomputable def riemaconPotential (f : M → ℝ) (γ ξ : ℝ) (k : ℕ) (p y : M) (z : T y) : ℝ :=
  riemaconMass γ ξ k * (f y - f p) + dualEnergy ξ z (logMap y p)

/-- Restarting means running a fresh block, with zero initial dual, from the last output of
the preceding block. All blocks have the same horizon `m`. -/
def IsRiemaconRestartRun (X : Set M) (f : M → ℝ) (γ D ξ : ℝ) (m : ℕ)
    (x q y : ℕ → ℕ → M) (z : ∀ j k, T (y j k)) : Prop :=
  (∀ j, IsRiemaconRun X f γ D ξ (x j) (q j) (y j) (z j)) ∧ ∀ j, x (j + 1) 0 = y j m

/-- The outer loop of Algorithm 2: each new point approximately minimizes `f` over the ball
of diameter `D` centered at the old point. The exact minimizer is recorded as a witness. -/
def IsBallOptimizationRun (f : M → ℝ) (D ε' : ℝ) (N : ℕ) (x q : ℕ → M) : Prop :=
  ∀ k < N, q k ∈ Metric.closedBall (x k) (D / 2) ∧ x (k + 1) ∈ Metric.closedBall (x k) (D / 2) ∧
    (∀ y ∈ Metric.closedBall (x k) (D / 2), f (q k) ≤ f y) ∧ f (x (k + 1)) ≤ f (q k) + ε'

/-- An explicit conservative diameter for the small-ball condition of the external oracle. -/
noncomputable def riemaconBallDiameter (κ R : ℝ) : ℝ :=
  R / (1 + 100 * R ^ 2 * -κ)

end Lemmata.RiemannianAcceleration
