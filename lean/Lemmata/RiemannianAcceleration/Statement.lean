module

public import Lemmata.RiemannianAcceleration.Defs
public import Lemmata.ConstantCurvature.Main

@[expose] public section

/-! # Statements for accelerated Riemannian proximal optimization -/

namespace Lemmata.RiemannianAcceleration

open Lemmata.Riemannian Lemmata.ConstantCurvature

universe u v

/-- **Proposition 3.** In an inexact Riemacon run on a geodesically convex set, the potential
satisfies `(1 - Δ_(k+1)) Ψ_(k+1) ≤ Ψ_k` for a minimizer `p` of the objective. The assumptions
on the geometry are the core's three comparison inequalities, with nonpositive upper curvature
bound. The penalty `ξ` can be larger than its value in the algorithm. -/
def RiemaconLyapunov : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] (κmin κmax : ℝ), CosineUpper M κmin →
    CosineLower M κmax → HessianBound M κmin κmax → κmax ≤ 0 →
    ∀ (X : Set M) (f : M → ℝ) (γ D ξ : ℝ) (p : M) (x q y : ℕ → M) (z : ∀ k, T (y k)),
      GConvexSet X → (∀ u ∈ X, ∀ v ∈ X, dist u v ≤ D) → 0 < γ → 0 ≤ D →
      riemaconPenalty κmin D ≤ ξ → StronglyGeodesicallyConvexOn X f 0 →
      p ∈ X → (∀ u ∈ X, f p ≤ f u) → IsRiemaconRun X f γ D ξ x q y z →
      ∀ k : ℕ, (1 - riemaconDelta (k + 1)) *
        riemaconPotential f γ ξ (k + 1) p (y (k + 1)) (z (k + 1)) ≤
          riemaconPotential f γ ξ k p (y k) (z k)

/-- **Theorem 4, convex case.** Feasible outputs have objective error at most
`1040 ξ² d(x₀,p)² / (γ k²)` after `k ≥ 1` rounds, without a smoothness hypothesis. -/
def RiemaconRate : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] (κmin κmax : ℝ), CosineUpper M κmin →
    CosineLower M κmax → HessianBound M κmin κmax → κmax ≤ 0 →
    ∀ (X : Set M) (f : M → ℝ) (γ D ξ : ℝ) (p : M) (x q y : ℕ → M) (z : ∀ k, T (y k)),
      GConvexSet X → (∀ u ∈ X, ∀ v ∈ X, dist u v ≤ D) → 0 < γ → 0 ≤ D →
      riemaconPenalty κmin D ≤ ξ → StronglyGeodesicallyConvexOn X f 0 →
      p ∈ X → (∀ u ∈ X, f p ≤ f u) → IsRiemaconRun X f γ D ξ x q y z →
      ∀ k : ℕ, 0 < k → y k ∈ X ∧
        f (y k) - f p ≤ 1040 * ξ ^ 2 * dist (x 0) p ^ 2 / (γ * (k : ℝ) ^ 2)

/-- **Theorem 4, strongly convex case.** Restart using blocks of length `m` satisfying
`γ μ m² ≥ 8320 ξ²`. Each block halves the distance to the minimizer and its final objective
gap is at most `μ/8` times the squared distance at the beginning of that block. -/
def RiemaconRestart : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] (κmin κmax : ℝ), CosineUpper M κmin →
    CosineLower M κmax → HessianBound M κmin κmax → κmax ≤ 0 →
    ∀ (X : Set M) (f : M → ℝ) (γ D ξ μ : ℝ) (p : M) (m : ℕ) (x q y : ℕ → ℕ → M)
      (z : ∀ j k, T (y j k)),
      GConvexSet X → (∀ u ∈ X, ∀ v ∈ X, dist u v ≤ D) → 0 < γ → 0 ≤ D →
      riemaconPenalty κmin D ≤ ξ → 0 < μ → StronglyGeodesicallyConvexOn X f μ →
      p ∈ X → (∀ u ∈ X, f p ≤ f u) → 0 < m → 8320 * ξ ^ 2 ≤ γ * μ * (m : ℝ) ^ 2 →
      IsRiemaconRestartRun X f γ D ξ m x q y z →
      ∀ j : ℕ, dist (x j 0) p ^ 2 ≤ (1 / 4) ^ j * dist (x 0 0) p ^ 2 ∧
        f (y j m) - f p ≤ (μ / 8) * (1 / 4) ^ j * dist (x 0 0) p ^ 2

/-- **Theorem 4 on hyperbolic space.** The rate with `ξ = 4 ζ(2D) - 3` for arbitrary
negative curvature and arbitrary real inner product dimension. No comparison hypothesis
remains. -/
def RiemaconHyperbolicRate : Prop :=
  ∀ (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (s : ℝ) [Fact (0 < s)] (X : Set (Scaled s (Hyperbolic V)))
    (f : Scaled s (Hyperbolic V) → ℝ) (γ D : ℝ) (p : Scaled s (Hyperbolic V))
    (x q y : ℕ → Scaled s (Hyperbolic V)) (z : ℕ → V),
    GConvexSet X → (∀ u ∈ X, ∀ v ∈ X, dist u v ≤ D) → 0 < γ → 0 ≤ D →
    StronglyGeodesicallyConvexOn X f 0 → p ∈ X → (∀ u ∈ X, f p ≤ f u) →
    let ξ := riemaconPenalty (-(1 / s ^ 2)) D
    IsRiemaconRun X f γ D ξ x q y z → ∀ k : ℕ, 0 < k → y k ∈ X ∧
      f (y k) - f p ≤ 1040 * ξ ^ 2 * dist (x 0) p ^ 2 / (γ * (k : ℝ) ^ 2)

/-- **Proposition 11 and Theorem 6's outer loop.** Every ball solve achieves `ε'` relative
to the exact minimum on its ball. If `ε' ≤ μ R² / (2 N²)`, all centers stay within `2R` of
`p`. If the initial objective error is at most `L R²/2`, the prescribed inner precision
and an explicit budget of `N` outer steps give `f(x_N) - f(p) ≤ ε`. The ball solves are
hypotheses; no gradient-oracle complexity for an implementation is asserted. -/
def BoostedRiemacon : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] (κmin κmax : ℝ), CosineUpper M κmin →
    CosineLower M κmax → κmax ≤ 0 →
    ∀ (f : M → ℝ) (μ R D ε' : ℝ) (p : M) (N : ℕ) (x q : ℕ → M),
      0 < μ → 0 < R → 0 < D → D ≤ 2 * R → 0 < N → 0 ≤ ε' →
      StronglyGeodesicallyConvexOn (Metric.closedBall p (3 * R)) f μ →
      (∀ v ∈ Metric.closedBall p (3 * R), f p ≤ f v) →
      dist (x 0) p ≤ R → ε' ≤ μ * R ^ 2 / (2 * (N : ℝ) ^ 2) →
      IsBallOptimizationRun f D ε' N x q →
      (∀ n ≤ N, dist (x n) p ≤ R + (n : ℝ) * (R / N) ∧
        f (x n) - f p ≤ (1 - D / (4 * R)) ^ n * (f (x 0) - f p) + (4 * R / D) * ε') ∧
      ∀ (L ε : ℝ), 0 < L → 0 < ε → f (x 0) - f p ≤ L * R ^ 2 / 2 →
        ε' ≤ D * ε / (8 * R) → Real.log (L * R ^ 2 / ε) ≤ (D / (4 * R)) * N →
        f (x N) - f p ≤ ε

end Lemmata.RiemannianAcceleration
