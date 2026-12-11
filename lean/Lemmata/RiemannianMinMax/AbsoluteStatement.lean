module

public import Lemmata.RiemannianMinMax.AbsoluteDefs
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section

/-! # Statements for absolute-accuracy Riemacon-SC -/

namespace Lemmata.RiemannianMinMax

open Lemmata.Riemannian Lemmata.RiemannianAcceleration
open scoped RealInnerProductSpace

universe u v

/-- **Lemma 20.** An absolute proximal gap gives a strongly convex lower model in the tangent
space of the center, with the paper's error coefficient. -/
def AbsoluteProxModel : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] {κ : ℝ}, CosineLower M κ → κ ≤ 0 →
    ∀ {X : Set M} {f : M → ℝ} {μ γ ε' : ℝ}, GConvexSet X → 0 < μ → 0 < γ →
      StronglyGeodesicallyConvexOn X f μ → ∀ {x q y p : M}, IsAbsoluteProx X f γ ε' x q y → p ∈ X →
        f y + ⟪proxDirection γ x y, logMap x p - logMap x y⟫ +
          μ / 4 * ‖logMap x p - logMap x y‖ ^ 2 - (2 / (γ * μ) + 2) * ε' ≤ f p

/-- **Lemma 21.** The weighted change of base for the actual mirror update, normalized by the
old mass. The displayed energy uses the new dual vector in its new tangent space. -/
def RiemaconSCTransport : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] {κmin κmax : ℝ},
    CosineUpper M κmin → CosineLower M κmax → HessianBound M κmin κmax → κmax ≤ 0 →
    ∀ {D ξ K c : ℝ}, 0 ≤ D → riemaconPenalty κmin D ≤ ξ → 9 * ξ ≤ K → 0 < c →
      4 * ξ * K * c ^ 2 = 1 → ξ * c ≤ 1 / 6 → ∀ {yp x y p : M} {w : T yp},
      logMap yp x = (ξ * c / (1 + ξ * c)) • radialClip D w → dist yp p ≤ D → dist y p ≤ D →
      let u := moveDual yp x (radialClip D w)
      let m := riemaconSCMirror K c u (logMap x y)
      dualEnergy ξ u (logMap x p) - (1 + c) * dualEnergy ξ m (logMap x p) ≤
        dualEnergy ξ w (logMap yp p) - (1 + c) * dualEnergy ξ (moveDual x y m) (logMap y p)

/-- The perturbed Lyapunov inequality for one round, in mass-normalized form. -/
def RiemaconSCLyapunov : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] {κmin κmax : ℝ},
    CosineUpper M κmin → CosineLower M κmax → HessianBound M κmin κmax → κmax ≤ 0 →
    ∀ {γ μ D ξ ε' : ℝ}, 0 < γ → 0 < μ → 0 ≤ D → riemaconPenalty κmin D ≤ ξ →
      9 * ξ ≤ riemaconSCCondition γ μ → ∀ {X : Set M}, GConvexSet X →
      (∀ u ∈ X, ∀ v ∈ X, dist u v ≤ D) → ∀ {f : M → ℝ}, StronglyGeodesicallyConvexOn X f μ →
      ∀ {yp x q y p : M}, yp ∈ X → p ∈ X → ∀ {w : T yp} {w' : T y},
      let K := riemaconSCCondition γ μ
      let c := riemaconSCGrowth ξ K
      IsRiemaconSCStep X f γ D ξ K c ε' yp x q y w w' →
      (1 + c) * riemaconSCNormalized f μ ξ p y w' ≤
        riemaconSCNormalized f μ ξ p yp w + (1 + c) * (2 * (K + 1)) * ε'

/-- The explicit finite-horizon rate with any nonnegative absolute tolerance. -/
def RiemaconSCAbsoluteRate : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] {κmin κmax : ℝ},
    CosineUpper M κmin → CosineLower M κmax → HessianBound M κmin κmax → κmax ≤ 0 →
    ∀ {γ μ D ξ ε' : ℝ}, 0 < γ → 0 < μ → 0 ≤ D → riemaconPenalty κmin D ≤ ξ →
      9 * ξ ≤ riemaconSCCondition γ μ → 0 ≤ ε' → ∀ {X : Set M}, GConvexSet X →
      (∀ u ∈ X, ∀ v ∈ X, dist u v ≤ D) → ∀ {f : M → ℝ}, StronglyGeodesicallyConvexOn X f μ →
      ∀ {p : M}, p ∈ X → ∀ {N : ℕ} {x q y : ℕ → M} {w : ∀ k, T (y k)},
      IsRiemaconSCRun X f γ μ D ξ ε' N x q y w →
      let K := riemaconSCCondition γ μ
      let c := riemaconSCGrowth ξ K
      ∀ n ≤ N, f (y n) - f p ≤ (1 + c)⁻¹ ^ n * (5 * dist (x 0) p ^ 2 / (9 * γ)) +
        ((1 + c) * (2 * (K + 1)) * ε') / c

/-- **Theorem 7.** With the paper's modulus cap, step weights, binary-logarithm budget and
absolute proximal tolerance, the final objective gap is at most the target accuracy. This is
a guarantee for runs, with no assumption that the point is an unconstrained minimizer. -/
def RiemaconSCAccuracy : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] {κmin κmax : ℝ},
    CosineUpper M κmin → CosineLower M κmax → HessianBound M κmin κmax → κmax ≤ 0 →
    ∀ {γ μbar D ξ ε : ℝ}, 0 < γ → 0 < μbar → 0 ≤ D → riemaconPenalty κmin D ≤ ξ → 0 < ε →
      ∀ {X : Set M}, GConvexSet X → (∀ u ∈ X, ∀ v ∈ X, dist u v ≤ D) →
      ∀ {f : M → ℝ}, StronglyGeodesicallyConvexOn X f μbar → ∀ {p : M}, p ∈ X →
      ∀ {N : ℕ} {x q y : ℕ → M} {w : ∀ k, T (y k)},
      let μ := riemaconSCModulus γ ξ μbar
      let K := riemaconSCCondition γ μ
      let c := riemaconSCGrowth ξ K
      IsRiemaconSCRun X f γ μ D ξ (riemaconSCTolerance K c ε) N x q y w →
      Real.logb 2 (2 * dist (x 0) p ^ 2 / (γ * ε)) ≤ c * (N : ℝ) → f (y N) - f p ≤ ε

/-- Exact choices realize any finite horizon, provided the feasible set is compact and the
space has a total exponential map. -/
def RiemaconSCExists : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] [HasExpMap M T]
    {X : Set M} {f : M → ℝ} {γ μ D ξ ε' : ℝ}, IsCompact X → ContinuousOn f X → 0 ≤ ε' →
    ∀ {x₀ : M}, x₀ ∈ X → ∀ N : ℕ, ∃ (x y : ℕ → M) (w : ∀ k, T (y k)),
      x 0 = x₀ ∧ IsRiemaconSCRun X f γ μ D ξ ε' N x y y w

end Lemmata.RiemannianMinMax
