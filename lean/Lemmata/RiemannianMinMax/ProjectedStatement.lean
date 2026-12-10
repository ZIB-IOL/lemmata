module

public import Lemmata.RiemannianMinMax.Defs

@[expose] public section

/-! # Projected Riemannian gradient descent: Proposition 6 and Lemma 25 -/

namespace Lemmata.RiemannianMinMax

open Lemmata.Riemannian

universe u v

/-- The one-step comparison keeps the Pythagorean projection residual and the strong
convexity correction. This only uses the two cosine inequalities. -/
def PRGDStepModel : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] {κmin κmax : ℝ},
    CosineUpper M κmin → CosineLower M κmax → κmax ≤ 0 →
    ∀ {X : Set M} {f : M → ℝ} {g : ∀ x, T x} {η L μ R : ℝ}, GConvexSet X → 0 ≤ η →
      GSmoothOn X f g L → StronglyGConvexOn X f g μ →
      ∀ {x z y p : M}, x ∈ X → p ∈ X → IsPRGDStep X g η x z y → dist x z ≤ R →
        2 * η * (f y - f p) + dist y p ^ 2 + (1 - η * L) * dist x y ^ 2 ≤
          (zeta κmin R - η * μ) * dist x p ^ 2

/-- **Lemma 25 (warm start).** With `0 < η ≤ 1/L`, the excess value against `p` after one step
is at most `ζ_R d(x,p)²/(2η)`. The radius is a bound on the unprojected displacement. -/
def PRGDWarmStart : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] {κmin κmax : ℝ},
    CosineUpper M κmin → CosineLower M κmax → κmax ≤ 0 →
    ∀ {X : Set M} {f : M → ℝ} {g : ∀ x, T x} {η L μ R : ℝ}, GConvexSet X →
      0 < η → η * L ≤ 1 → 0 ≤ μ → GSmoothOn X f g L → StronglyGConvexOn X f g μ →
      ∀ {x z y p : M}, x ∈ X → p ∈ X → IsPRGDStep X g η x z y → dist x z ≤ R →
        f y - f p ≤ zeta κmin R / (2 * η) * dist x p ^ 2

/-- **Proposition 6, one round.** The contraction factor is `1 - min{1, η μ/ζ_R}` for any
feasible comparator, with any bound `R` on the unprojected displacement in this round. -/
def PRGDStepContract : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] {κmin κmax : ℝ},
    CosineUpper M κmin → CosineLower M κmax → κmax ≤ 0 →
    ∀ {X : Set M} {f : M → ℝ} {g : ∀ x, T x} {η L μ R : ℝ}, GConvexSet X →
      0 < η → η * L ≤ 1 → 0 ≤ μ → GSmoothOn X f g L → StronglyGConvexOn X f g μ →
      ∀ {x z y p : M}, x ∈ X → p ∈ X → IsPRGDStep X g η x z y → dist x z ≤ R →
        f y - f p ≤ (1 - prgdFraction κmin R η μ) * (f x - f p)

/-- **Proposition 6, finite horizon.** With a uniform bound on the trial radius, multiply
the per-step factors. The second bound uses the distance at initialization. -/
def PRGDRate : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] {κmin κmax : ℝ},
    CosineUpper M κmin → CosineLower M κmax → κmax ≤ 0 →
    ∀ {X : Set M} {f : M → ℝ} {g : ∀ x, T x} {η L μ R : ℝ}, GConvexSet X →
      0 < η → η * L ≤ 1 → 0 ≤ μ → GSmoothOn X f g L → StronglyGConvexOn X f g μ →
      ∀ {p : M}, p ∈ X → ∀ {x z : ℕ → M} {N : ℕ},
        IsPRGDRun X g η N x z → 0 ≤ R → (∀ k < N, dist (x k) (z k) ≤ R) →
        let q := 1 - prgdFraction κmin R η μ
        (∀ n ≤ N, f (x n) - f p ≤ q ^ n * (f (x 0) - f p)) ∧
          ∀ n < N, f (x (n + 1)) - f p ≤ q ^ n * (zeta κmin R / (2 * η) * dist (x 0) p ^ 2)

/-- **Proposition 6, accuracy.** Either budget suffices, with coefficient `ζ_R/(ημ)` when
`μ > 0`. The bound from distance uses one projected warm-start step. -/
def PRGDAccuracy : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] {κmin κmax : ℝ},
    CosineUpper M κmin → CosineLower M κmax → κmax ≤ 0 →
    ∀ {X : Set M} {f : M → ℝ} {g : ∀ x, T x} {η L μ R : ℝ}, GConvexSet X →
      0 < η → η * L ≤ 1 → 0 ≤ μ → GSmoothOn X f g L → StronglyGConvexOn X f g μ →
      ∀ {p : M}, p ∈ X → ∀ {x z : ℕ → M} {N : ℕ},
        IsPRGDRun X g η N x z → 0 ≤ R → (∀ k < N, dist (x k) (z k) ≤ R) →
        f p ≤ f (x 0) → ∀ {ε : ℝ}, 0 < ε →
        (let c := η * μ / zeta κmin R
         Real.log ((f (x 0) - f p) / ε) ≤ c * N ∨
           0 < N ∧ Real.log ((zeta κmin R / (2 * η) * dist (x 0) p ^ 2) / ε) ≤ c * (N - 1 : ℕ)) →
        f (x N) - f p ≤ ε

/-- A Lipschitz gradient and a radius from the initial point bound all trial distances in a run.
No bound on the ambient gradient in terms of values of `f` on `X` is invoked. -/
def PRGDTrialRadius : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T]
    {X : Set M} {g : ∀ x, T x} {η G D : ℝ}, 0 ≤ η → 0 ≤ G → GLipschitzGradOn X g G →
    ∀ {x z : ℕ → M} {N : ℕ}, IsPRGDRun X g η N x z → (∀ y ∈ X, dist y (x 0) ≤ D) →
      ∀ k < N, dist (x k) (z k) ≤ η * (‖g (x 0)‖ + G * D)

/-- On a compact feasible set in a space with an exponential map, the projected-run witnesses
exist for any budget. Selection of projections is noncomputable. -/
def PRGDExists : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] [HasExpMap M T]
    {X : Set M} (g : ∀ x, T x) (η : ℝ), IsCompact X → ∀ {x₀ : M}, x₀ ∈ X → ∀ N : ℕ,
      ∃ x z : ℕ → M, x 0 = x₀ ∧ IsPRGDRun X g η N x z

end Lemmata.RiemannianMinMax
