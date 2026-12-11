module

public import Lemmata.RiemannianMinMax.AbsoluteStatement
public import Lemmata.RiemannianMinMax.ProjectedStatement

@[expose] public section

namespace Lemmata.RiemannianMinMax

open Lemmata.Riemannian Lemmata.RiemannianAcceleration

universe u v

variable {M : Type*} [MetricSpace M] {T : M → Type*} [∀ x, NormedAddCommGroup (T x)]
  [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T]

/-- The gradient field of `f` plus the first-order field of the proximal penalty. -/
noncomputable def proximalGrad (g : ∀ a, T a) (γ : ℝ) (x u : M) : T u :=
  g u - γ⁻¹ • logMap u x

/-- One inner projected run at each proximal center, including the initial center. `q k`
is an exact minimizer witness; no accuracy of the projected iterates is assumed here. -/
def IsRiemaconSCProjectedRun (X : Set M) (f : M → ℝ) (g : ∀ a, T a) (γ μ D ξ η : ℝ)
    (N I : ℕ) (x q y : ℕ → M) (w : ∀ k, T (y k)) (u z : ℕ → ℕ → M) : Prop :=
  x 0 ∈ X ∧ w 0 = 0 ∧
  (∀ k ≤ N, IsProximalPoint X f γ (x k) (q k) ∧
    IsPRGDRun X (proximalGrad g γ (x k)) η I (u k) (z k) ∧ y k = u k I) ∧
  ∀ k < N,
    let c := riemaconSCGrowth ξ (riemaconSCCondition γ μ)
    logMap (y k) (x (k + 1)) = (ξ * c / (1 + ξ * c)) • radialClip D (w k) ∧
    w (k + 1) = moveDual (x (k + 1)) (y (k + 1)) (riemaconSCMirror (riemaconSCCondition γ μ) c
      (moveDual (y k) (x (k + 1)) (radialClip D (w k))) (logMap (x (k + 1)) (y (k + 1))))

/-- The first-order moduli of the regularized objective. `B` bounds distances to the
center, which need not belong to the feasible set. -/
def SmoothProxFields : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] {κmin κmax : ℝ},
    CosineUpper M κmin → CosineLower M κmax → κmax ≤ 0 →
    ∀ {X : Set M} {f : M → ℝ} {g : ∀ a, T a} {γ L B : ℝ}, 0 < γ →
      GConvexOn X f g → GSmoothOn X f g L → ∀ x : M, (∀ u ∈ X, dist u x ≤ B) →
      StronglyGConvexOn X (proxValue f γ x) (proximalGrad g γ x) γ⁻¹ ∧
        GSmoothOn X (proxValue f γ x) (proximalGrad g γ x) (L + zeta κmin B / γ)

/-- An explicit finite distance-based budget for the inner projected method. The tolerance
need not depend on the unknown proximal minimizer's distance to the initial inner iterate. -/
def PRGDAbsoluteProx : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] {κmin κmax : ℝ},
    CosineUpper M κmin → CosineLower M κmax → κmax ≤ 0 →
    ∀ {X : Set M}, GConvexSet X → ∀ {f : M → ℝ} {g : ∀ a, T a} {γ L D B G ε' : ℝ},
      0 < γ → 0 ≤ L → 0 ≤ B → 0 ≤ G → 0 < ε' → GConvexOn X f g → GSmoothOn X f g L →
      (∀ u ∈ X, ∀ v ∈ X, dist u v ≤ D) → (∀ u ∈ X, ‖g u‖ ≤ G) →
      ∀ {x q : M}, IsProximalPoint X f γ x q → (∀ u ∈ X, dist u x ≤ B) →
      ∀ {u z : ℕ → M} (n : ℕ),
        let η := (L + zeta κmin B / γ)⁻¹
        let R := η * (G + B / γ)
        IsPRGDRun X (proximalGrad g γ x) η (n + 1) u z →
        Real.log (zeta κmin R / (2 * η) * D ^ 2 / ε') ≤ η * γ⁻¹ / zeta κmin R * n →
        IsAbsoluteProx X f γ ε' x q (u (n + 1))

/-- **Corollary 8, explicit two-level budget.** An inner projected run is supplied at each
center. For the paper's choice `γ = 1/L`, the reciprocal inner step is `L(1+ζ_{2D})`. -/
def RiemaconSCProjectedAccuracy : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] {κmin κmax : ℝ},
    CosineUpper M κmin → CosineLower M κmax → HessianBound M κmin κmax → κmax ≤ 0 →
    ∀ {γ μbar L D ξ G ε : ℝ}, 0 < γ → 0 < μbar → 0 ≤ L → 0 ≤ D →
      4 * zeta κmin (2 * D) - 3 ≤ ξ → 0 ≤ G → 0 < ε →
      ∀ {X : Set M}, GConvexSet X → (∀ u ∈ X, ∀ v ∈ X, dist u v ≤ D) →
      ∀ {f : M → ℝ} {g : ∀ a, T a}, StronglyGConvexOn X f g μbar → GSmoothOn X f g L →
      (∀ u ∈ X, ‖g u‖ ≤ G) → ∀ {p : M}, p ∈ X →
      ∀ {N n : ℕ} {x q y : ℕ → M} {w : ∀ k, T (y k)} {u z : ℕ → ℕ → M},
        let μ := riemaconSCModulus γ ξ μbar
        let K := riemaconSCCondition γ μ
        let c := riemaconSCGrowth ξ K
        let ε' := riemaconSCTolerance K c ε
        let η := (L + zeta κmin (2 * D) / γ)⁻¹
        let R := η * (G + 2 * D / γ)
        IsRiemaconSCProjectedRun X f g γ μ D ξ η N (n + 1) x q y w u z →
        Real.log (zeta κmin R / (2 * η) * D ^ 2 / ε') ≤ η * γ⁻¹ / zeta κmin R * n →
        Real.logb 2 (2 * dist (x 0) p ^ 2 / (γ * ε)) ≤ c * (N : ℝ) → f (y N) - f p ≤ ε

/-- On compact sets the composed projected-run relation is realizable. This uses choice
of metric projections and exact proximal minimizers (the latter are only witnesses). -/
def RiemaconSCProjectedExists : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] [HasExpMap M T]
    {X : Set M} {f : M → ℝ} (g : ∀ a, T a) (γ μ D ξ η : ℝ), IsCompact X → ContinuousOn f X →
    ∀ {x₀ : M}, x₀ ∈ X → ∀ N I : ℕ,
      ∃ (x q y : ℕ → M) (w : ∀ k, T (y k)) (u z : ℕ → ℕ → M), x 0 = x₀ ∧
        IsRiemaconSCProjectedRun X f g γ μ D ξ η N I x q y w u z

end Lemmata.RiemannianMinMax
