module

public import Lemmata.RiemannianOptimism.Defs

@[expose] public section

/-!
# Riemannian implicit optimism: the results, as statements without proofs

The setting of all statements: a geodesic space `M` with the upper cosine inequality for a
lower curvature bound `κmin` and the lower cosine inequality for an upper curvature bound
`κmax ≤ 0`, a geodesically convex set `X`, losses `ℓ t` with gradients `g t` and hints `h t` with
gradients `gh t`. The statements with inexact updates also use the Hessian bound. Rounds are
counted from zero. Numbers of theorems are those of the paper.
-/

namespace Lemmata.RiemannianOptimism

open Lemmata.Riemannian
open scoped RealInnerProductSpace
open Finset

universe u v

/-! ### Proximal points -/

/-- **The optimality condition of a proximal point, with the gradient.** If `q` is a proximal
point of `x` over a geodesically convex set `X` for a smooth function `h` with the gradient
`gh`, then `η⁻¹ ⟪logMap q x, logMap q y⟫ ≤ ⟪gh q, logMap q y⟫` for all `y ∈ X`. -/
def ProxOptimalityGradient : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] (κ : ℝ), CosineUpper M κ →
    ∀ (X : Set M) (h : M → ℝ) (gh : ∀ x, T x) (L η : ℝ) (x q y : M), GConvexSet X →
      GSmoothOn X h gh L → 0 < η → IsProximalPoint X h η x q → y ∈ X →
      η⁻¹ * ⟪logMap q x, logMap q y⟫ ≤ ⟪gh q, logMap q y⟫

/-- **Accuracy in value gives accuracy in distance.** Let `p` be a proximal point of `z` over
`X` for a geodesically convex function `f`. If `a ∈ X` and the value of the proximal problem at
`a` exceeds the minimal value by at most `ε d(z, p)²`, then `d(a, p)² ≤ 2 η ε d(z, p)²`. -/
def ProxAccuracy : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] (κmin κmax : ℝ), CosineUpper M κmin →
    CosineLower M κmax → κmax ≤ 0 →
    ∀ (X : Set M) (f : M → ℝ) (η ε : ℝ) (z p a : M), GConvexSet X → GeodesicallyConvexOn X f →
      0 < η → IsProximalPoint X f η z p → a ∈ X →
      f a + dist a z ^ 2 / (2 * η) ≤ f p + dist p z ^ 2 / (2 * η) + ε * dist z p ^ 2 →
      dist a p ^ 2 ≤ 2 * η * ε * dist z p ^ 2

/-! ### Exact updates -/

/-- **One step of RIOD with exact updates.** Let `a` and `b` be proximal points of `x` over `X`
for the hint `h` and for the loss `ℓ`, where `ℓ` is strongly convex with modulus `μ ≥ 0` and `h`
is smooth. Then for every `u ∈ X`,
`ℓ(a) - ℓ(u) ≤ ⟪g(a) - gh(a), -logMap a b⟫
  + (d(x, u)² - (1 + μ η) d(b, u)² - d(a, b)² - d(a, x)²) / (2 η)`, and
`ℓ(a) - ℓ(u) ≤ (η/2) ‖g(a) - gh(a)‖² + (d(x, u)² - (1 + μ η) d(b, u)² - d(a, x)²) / (2 η)`. -/
def RIODStepExact : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] (κmin κmax : ℝ), CosineUpper M κmin →
    CosineLower M κmax → κmax ≤ 0 →
    ∀ (X : Set M) (ℓ h : M → ℝ) (g gh : ∀ x, T x) (μ Lh η : ℝ) (x a b u : M), GConvexSet X →
      0 < η → 0 ≤ μ → StronglyGConvexOn X ℓ g μ → GSmoothOn X h gh Lh →
      IsProximalPoint X h η x a → IsProximalPoint X ℓ η x b → u ∈ X →
      ℓ a - ℓ u ≤ ⟪g a - gh a, -logMap a b⟫ +
          1 / (2 * η) * (dist x u ^ 2 - (1 + μ * η) * dist b u ^ 2 - dist a b ^ 2 -
            dist a x ^ 2) ∧
        ℓ a - ℓ u ≤ η / 2 * ‖g a - gh a‖ ^ 2 +
          1 / (2 * η) * (dist x u ^ 2 - (1 + μ * η) * dist b u ^ 2 - dist a x ^ 2)

/-- **The regret of RIOD with exact updates.** For a run with exact updates and every `u ∈ X`,
`∑_{t < N} (ℓ_t(a_t) - ℓ_t(u)) + (μ/2) ∑_{t < N} d(x_{t+1}, u)²
  ≤ d(x_0, u)² / (2 η) + (η/2) ∑_{t < N} ‖g_t(a_t) - gh_t(a_t)‖²`. -/
def RIODExactRegret : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] (κmin κmax : ℝ), CosineUpper M κmin →
    CosineLower M κmax → κmax ≤ 0 →
    ∀ (X : Set M) (ℓ h : ℕ → M → ℝ) (g gh : ℕ → ∀ x, T x) (μ η : ℝ) (Lh : ℕ → ℝ)
      (x a : ℕ → M) (u : M), GConvexSet X → 0 < η → 0 ≤ μ →
      (∀ t, StronglyGConvexOn X (ℓ t) (g t) μ) → (∀ t, GSmoothOn X (h t) (gh t) (Lh t)) →
      IsExactRIODRun X ℓ h η x a → u ∈ X →
      ∀ N : ℕ, ∑ t ∈ range N, (ℓ t (a t) - ℓ t u) +
          μ / 2 * ∑ t ∈ range N, dist (x (t + 1)) u ^ 2 ≤
        dist (x 0) u ^ 2 / (2 * η) + η / 2 * ∑ t ∈ range N, ‖g t (a t) - gh t (a t)‖ ^ 2

/-- **The dynamic regret of RIOD with exact updates.** For a run with exact updates in a set of
diameter at most `D` and comparators `u_t ∈ X`,
`∑_{t < N} (ℓ_t(a_t) - ℓ_t(u_t)) + (μ/2) ∑_{t < N} d(x_{t+1}, u_t)²
  ≤ (d(x_0, u_0)² + 2 D ∑_{t < N - 1} d(u_t, u_{t+1})) / (2 η)
    + (η/2) ∑_{t < N} ‖g_t(a_t) - gh_t(a_t)‖²`. -/
def RIODExactDynamic : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] (κmin κmax : ℝ), CosineUpper M κmin →
    CosineLower M κmax → κmax ≤ 0 →
    ∀ (X : Set M) (D : ℝ) (ℓ h : ℕ → M → ℝ) (g gh : ℕ → ∀ x, T x) (μ η : ℝ) (Lh : ℕ → ℝ)
      (x a u : ℕ → M), GConvexSet X → (∀ y ∈ X, ∀ z ∈ X, dist y z ≤ D) → 0 < η → 0 ≤ μ →
      (∀ t, StronglyGConvexOn X (ℓ t) (g t) μ) → (∀ t, GSmoothOn X (h t) (gh t) (Lh t)) →
      IsExactRIODRun X ℓ h η x a → (∀ t, u t ∈ X) →
      ∀ N : ℕ, ∑ t ∈ range N, (ℓ t (a t) - ℓ t (u t)) +
          μ / 2 * ∑ t ∈ range N, dist (x (t + 1)) (u t) ^ 2 ≤
        (dist (x 0) (u 0) ^ 2 + 2 * D * ∑ t ∈ range (N - 1), dist (u t) (u (t + 1))) /
            (2 * η) + η / 2 * ∑ t ∈ range N, ‖g t (a t) - gh t (a t)‖ ^ 2

/-! ### Inexact updates -/

/-- **One step of RIOD with inexact updates.** Let the loss `ℓ` be strongly convex with modulus
`μ ≥ 0`, `μ η ≤ 1`, and let the hint `h` be convex with an `L`-Lipschitz gradient `gh`. For a
step from `x` with the exact proximal points `q`, `p`, the played point `a` and the new point
`b`, with precision `ε`, `2 η ε < 1/4`, and for all `0 < Δ ≤ 1`, `E > 0` and `u ∈ X`,
`ℓ(a) - ℓ(u) ≤ ⟪g(a) - gh(a), -logMap a b⟫ + (d(x, u)² + (Δ - 1 - μη/2) d(b, u)²) / (2η)
  + ((C - 3/4) d(q, b)² + (C - 1) d(q, x)²) / (2η) + E Δ / 2`
with the constant `C = riodConstant η L κmin (2 η ε) Δ E ‖gh a‖`. If `C + 2 η ε ≤ 1/4`, then
`ℓ(a) - ℓ(u) ≤ η ‖g(a) - gh(a)‖² + (d(x, u)² + (Δ - 1 - μη/2) d(b, u)²) / (2η) + E Δ / 2`. -/
def RIODStep : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] (κmin κmax : ℝ), CosineUpper M κmin →
    CosineLower M κmax → HessianBound M κmin κmax → κmin ≤ 0 → κmax ≤ 0 →
    ∀ (X : Set M) (ℓ h : M → ℝ) (g gh : ∀ x, T x) (μ L η ε Δ E : ℝ) (x q p a b u : M),
      GConvexSet X → 0 < η → 0 ≤ μ → μ * η ≤ 1 → StronglyGConvexOn X ℓ g μ →
      GConvexOn X h gh → GLipschitzGradOn X gh L → IsRIODStep X ℓ h η ε x q p a b → 0 ≤ ε →
      2 * η * ε < 1 / 4 → 0 < Δ → Δ ≤ 1 → 0 < E → u ∈ X →
      ℓ a - ℓ u ≤ ⟪g a - gh a, -logMap a b⟫ +
          1 / (2 * η) * (dist x u ^ 2 + (Δ - 1 - μ * η / 2) * dist b u ^ 2) +
          1 / (2 * η) *
            ((riodConstant η L κmin (2 * η * ε) Δ E ‖gh a‖ - 3 / 4) * dist q b ^ 2 +
              (riodConstant η L κmin (2 * η * ε) Δ E ‖gh a‖ - 1) * dist q x ^ 2) +
          E * Δ / 2 ∧
        (riodConstant η L κmin (2 * η * ε) Δ E ‖gh a‖ + 2 * η * ε ≤ 1 / 4 →
          ℓ a - ℓ u ≤ η * ‖g a - gh a‖ ^ 2 +
            1 / (2 * η) * (dist x u ^ 2 + (Δ - 1 - μ * η / 2) * dist b u ^ 2) + E * Δ / 2)

/-- **The precision of RIOD covers the errors.** For `η > 0`, `κ ≤ 0`, `D > 0` and
`0 ≤ γ ≤ G`, the precision `ε_t = riodPrecision η L κ D G t` satisfies `0 ≤ ε_t`,
`2 η ε_t < 1/4`, and with `Δ = (t + 2)⁻²` and `E = D² / η` the constant of the error terms for a
gradient of norm `γ` satisfies `C + 2 η ε_t ≤ 1/4`. -/
def RIODPrecision : Prop :=
  ∀ (η L κ D G γ : ℝ) (t : ℕ), 0 < η → κ ≤ 0 → 0 < D → 0 ≤ γ → γ ≤ G →
    0 ≤ riodPrecision η L κ D G t ∧ 2 * η * riodPrecision η L κ D G t < 1 / 4 ∧
      riodConstant η L κ (2 * η * riodPrecision η L κ D G t) ((((t : ℝ) + 2) ^ 2)⁻¹)
        (D ^ 2 / η) γ + 2 * η * riodPrecision η L κ D G t ≤ 1 / 4

/-- **Theorem 7, the dynamic regret of RIOD.** Let the set `X` have diameter at most `D`, let
the losses be strongly convex with modulus `μ ≥ 0`, `μ η ≤ 1`, and let the hints be convex with
`L`-Lipschitz gradients of norm at most `G` at the played points. For a run of RIOD with the
precisions `riodPrecision η L κmin D G t` and comparators `u_t ∈ X`,
`∑_{t < N} (ℓ_t(a_t) - ℓ_t(u_t)) + (μ/4) ∑_{t < N} d(x_{t+1}, u_t)²
  ≤ (2 D ∑_{t < N - 1} d(u_t, u_{t+1}) + 3 D²) / (2 η) + η ∑_{t < N} ‖g_t(a_t) - gh_t(a_t)‖²`. -/
def RIODDynamicRegret : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] (κmin κmax : ℝ), CosineUpper M κmin →
    CosineLower M κmax → HessianBound M κmin κmax → κmin ≤ 0 → κmax ≤ 0 →
    ∀ (X : Set M) (D : ℝ) (ℓ h : ℕ → M → ℝ) (g gh : ℕ → ∀ x, T x) (μ L G η : ℝ)
      (x q p a u : ℕ → M), GConvexSet X → 0 < D → (∀ y ∈ X, ∀ z ∈ X, dist y z ≤ D) → 0 < η →
      0 ≤ μ → μ * η ≤ 1 → (∀ t, StronglyGConvexOn X (ℓ t) (g t) μ) →
      (∀ t, GConvexOn X (h t) (gh t)) → (∀ t, GLipschitzGradOn X (gh t) L) →
      IsRIODRun X ℓ h η (riodPrecision η L κmin D G) x q p a → (∀ t, ‖gh t (a t)‖ ≤ G) →
      (∀ t, u t ∈ X) →
      ∀ N : ℕ, ∑ t ∈ range N, (ℓ t (a t) - ℓ t (u t)) +
          μ / 4 * ∑ t ∈ range N, dist (x (t + 1)) (u t) ^ 2 ≤
        (2 * D * ∑ t ∈ range (N - 1), dist (u t) (u (t + 1)) + 3 * D ^ 2) / (2 * η) +
          η * ∑ t ∈ range N, ‖g t (a t) - gh t (a t)‖ ^ 2

/-- **Theorem 1, the regret of RIOD.** In the setting of Theorem 7 with convex losses, for
every `u ∈ X`,
`∑_{t < N} (ℓ_t(a_t) - ℓ_t(u)) ≤ 3 D² / (2 η) + η ∑_{t < N} ‖g_t(a_t) - gh_t(a_t)‖²`. -/
def RIODRegret : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] (κmin κmax : ℝ), CosineUpper M κmin →
    CosineLower M κmax → HessianBound M κmin κmax → κmin ≤ 0 → κmax ≤ 0 →
    ∀ (X : Set M) (D : ℝ) (ℓ h : ℕ → M → ℝ) (g gh : ℕ → ∀ x, T x) (L G η : ℝ)
      (x q p a : ℕ → M) (u : M), GConvexSet X → 0 < D → (∀ y ∈ X, ∀ z ∈ X, dist y z ≤ D) →
      0 < η → (∀ t, GConvexOn X (ℓ t) (g t)) → (∀ t, GConvexOn X (h t) (gh t)) →
      (∀ t, GLipschitzGradOn X (gh t) L) →
      IsRIODRun X ℓ h η (riodPrecision η L κmin D G) x q p a → (∀ t, ‖gh t (a t)‖ ≤ G) →
      u ∈ X →
      ∀ N : ℕ, ∑ t ∈ range N, (ℓ t (a t) - ℓ t u) ≤
        3 * D ^ 2 / (2 * η) + η * ∑ t ∈ range N, ‖g t (a t) - gh t (a t)‖ ^ 2

end Lemmata.RiemannianOptimism
