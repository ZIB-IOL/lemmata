module

public import Lemmata.RiemannianOptimism.Defs
public import Lemmata.ConstantCurvature.Main

@[expose] public section

/-!
# Riemannian implicit optimism: the results, as statements without proofs

The setting of all statements: a geodesic space `M` with the upper cosine inequality for a
lower curvature bound `κmin` and the lower cosine inequality for an upper curvature bound
`κmax ≤ 0`, a geodesically convex set `X`, losses `ℓ t` with gradients `g t` and hints `h t` with
gradients `gh t`. The statements with inexact updates also use the Hessian bound. Rounds are
counted from zero. Numbers of theorems are those of the paper.

For min-max problems there are two such spaces `M` and `N` with sets `X` and `Y`, a function
`f : M → N → ℝ` and its partial gradients `gx` and `gy`. The last statement is about products
of hyperbolic spaces and has no hypothesis on the geometry.
-/

namespace Lemmata.RiemannianOptimism

open Lemmata.Riemannian
open Lemmata.ConstantCurvature (Scaled Hyperbolic)
open scoped RealInnerProductSpace
open Finset

universe u v u' v'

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

/-! ### Min-max problems: one step -/

/-- **Lemma 8, the online-to-min-max reduction.** Let `f` be strongly convex-concave with
modulus `μ ≥ 0`, `μ η ≤ 1`, with `L`-Lipschitz partial gradients. For a step of RIODA with
precision `ε`, `ε' = 2 η ε < 1/4`, for all `0 < Δ ≤ 1`, `Ex, Ey > 0` and `(u, v) ∈ X × Y`,
`f(a, v) - f(u, b) ≤ (d(x, u)² + d(y, v)² + (Δ - 1 - μη/2) (d(x', u)² + d(y', v)²)) / (2η)
  + (L + (Cx - 3/4)/(2η)) d(qx, x')² + (L + (Cy - 3/4)/(2η)) d(qy, y')²
  + (L (1 + 2ε') + (Cx - 1)/(2η)) d(qx, x)² + (L (1 + 2ε') + (Cy - 1)/(2η)) d(qy, y)²
  + (Ex + Ey) Δ / 2`,
where `Cx` and `Cy` are the constants of the error terms of the two players. -/
def OnlineToMinMax : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] {N : Type u'} [MetricSpace N]
    {S : N → Type v'} [∀ x, NormedAddCommGroup (S x)] [∀ x, InnerProductSpace ℝ (S x)]
    [GeodesicSpace N S] (κmin κmax : ℝ), CosineUpper M κmin → CosineLower M κmax →
    HessianBound M κmin κmax → CosineUpper N κmin → CosineLower N κmax →
    HessianBound N κmin κmax → κmin ≤ 0 → κmax ≤ 0 →
    ∀ (X : Set M) (Y : Set N) (f : M → N → ℝ) (gx : ∀ x : M, N → T x) (gy : M → ∀ y : N, S y)
      (μ L η ε Δ Ex Ey : ℝ) (x : M) (y : N) (qx px : M) (qy py : N) (a : M) (b : N) (x' : M)
      (y' : N) (u : M) (v : N), GConvexSet X → GConvexSet Y → 0 < η → 0 ≤ μ → μ * η ≤ 1 →
      0 ≤ L → StronglyConvexConcaveOn X Y f gx gy μ → SaddleLipschitzOn X Y gx gy L → x ∈ X →
      y ∈ Y → IsRIODAStep X Y f η ε x y qx px qy py a b x' y' → 0 ≤ ε → 2 * η * ε < 1 / 4 →
      0 < Δ → Δ ≤ 1 → 0 < Ex → 0 < Ey → u ∈ X → v ∈ Y →
      f a v - f u b ≤
        1 / (2 * η) * (dist x u ^ 2 + dist y v ^ 2 +
          (Δ - 1 - μ * η / 2) * (dist x' u ^ 2 + dist y' v ^ 2)) +
        (L + 1 / (2 * η) * (riodConstant η L κmin (2 * η * ε) Δ Ex ‖gx a y‖ - 3 / 4)) *
          dist qx x' ^ 2 +
        (L + 1 / (2 * η) * (riodConstant η L κmin (2 * η * ε) Δ Ey ‖gy x b‖ - 3 / 4)) *
          dist qy y' ^ 2 +
        (L * (1 + 2 * (2 * η * ε)) +
          1 / (2 * η) * (riodConstant η L κmin (2 * η * ε) Δ Ex ‖gx a y‖ - 1)) *
          dist qx x ^ 2 +
        (L * (1 + 2 * (2 * η * ε)) +
          1 / (2 * η) * (riodConstant η L κmin (2 * η * ε) Δ Ey ‖gy x b‖ - 1)) *
          dist qy y ^ 2 +
        (Ex + Ey) * Δ / 2

/-- **One step of RIODA.** In the setting of Lemma 8, if `4 η L ≤ 1` and the two constants of
the error terms are at most `1/4`, then
`f(a, v) - f(u, b) ≤ (d(x, u)² + d(y, v)² + (Δ - 1 - μη/2) (d(x', u)² + d(y', v)²)) / (2η)
  + (Ex + Ey) Δ / 2`. -/
def RIODAStep : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] {N : Type u'} [MetricSpace N]
    {S : N → Type v'} [∀ x, NormedAddCommGroup (S x)] [∀ x, InnerProductSpace ℝ (S x)]
    [GeodesicSpace N S] (κmin κmax : ℝ), CosineUpper M κmin → CosineLower M κmax →
    HessianBound M κmin κmax → CosineUpper N κmin → CosineLower N κmax →
    HessianBound N κmin κmax → κmin ≤ 0 → κmax ≤ 0 →
    ∀ (X : Set M) (Y : Set N) (f : M → N → ℝ) (gx : ∀ x : M, N → T x) (gy : M → ∀ y : N, S y)
      (μ L η ε Δ Ex Ey : ℝ) (x : M) (y : N) (qx px : M) (qy py : N) (a : M) (b : N) (x' : M)
      (y' : N) (u : M) (v : N), GConvexSet X → GConvexSet Y → 0 < η → 0 ≤ μ → μ * η ≤ 1 →
      0 ≤ L → 4 * η * L ≤ 1 → StronglyConvexConcaveOn X Y f gx gy μ →
      SaddleLipschitzOn X Y gx gy L → x ∈ X → y ∈ Y →
      IsRIODAStep X Y f η ε x y qx px qy py a b x' y' → 0 ≤ ε → 2 * η * ε < 1 / 4 → 0 < Δ →
      Δ ≤ 1 → 0 < Ex → 0 < Ey → u ∈ X → v ∈ Y →
      riodConstant η L κmin (2 * η * ε) Δ Ex ‖gx a y‖ ≤ 1 / 4 →
      riodConstant η L κmin (2 * η * ε) Δ Ey ‖gy x b‖ ≤ 1 / 4 →
      f a v - f u b ≤
        1 / (2 * η) * (dist x u ^ 2 + dist y v ^ 2 +
          (Δ - 1 - μ * η / 2) * (dist x' u ^ 2 + dist y' v ^ 2)) + (Ex + Ey) * Δ / 2

/-- **The precision of RIODA covers the errors.** For `L > 0`, `κ ≤ 0`, `E > 0`, `0 < Δ ≤ 1`
and `0 ≤ γ ≤ G`, the precision `ε = riodaPrecision L κ G E Δ` and `η = 1 / (4 L)` satisfy
`0 ≤ ε`, `2 η ε < 1/4`, and the constant of the error terms for a gradient of norm `γ` is at
most `1/4`. -/
def RIODAPrecision : Prop :=
  ∀ (L κ G E Δ γ : ℝ), 0 < L → κ ≤ 0 → 0 < E → 0 < Δ → Δ ≤ 1 → 0 ≤ γ → γ ≤ G →
    0 ≤ riodaPrecision L κ G E Δ ∧ 2 * (1 / (4 * L)) * riodaPrecision L κ G E Δ < 1 / 4 ∧
      riodConstant (1 / (4 * L)) L κ (2 * (1 / (4 * L)) * riodaPrecision L κ G E Δ) Δ E γ ≤
        1 / 4

/-! ### Min-max problems: rates -/

/-- **Theorem 3 for convex-concave functions.** Let `f` be convex-concave on `X × Y` with
`L`-Lipschitz partial gradients, with a saddle point `(xs, ys)`, and let
`A₀ = d(x_0, xs)² + d(y_0, ys)²`. Consider a run of RIODA with `η = 1 / (4 L)` and the
precisions of the algorithm for the target accuracy `ε₀`, where the partial gradients of the
hints at the played points have norm at most `G`. Then
`d(x_t, xs)² + d(y_t, ys)² ≤ 2 A₀ + ε₀ / (12 L)` for all `t`, the uniform geodesic averages
`(ā_t, b̄_t)` of the played points satisfy
`(t + 1) (f(ā_t, ys) - f(xs, b̄_t)) ≤ 4 L A₀ + ε₀ / 4`, and
`f(ā_t, ys) - f(xs, b̄_t) ≤ ε₀` as soon as `t + 1 ≥ 8 L A₀ / ε₀`. -/
def RIODAConvex : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] {N : Type u'} [MetricSpace N]
    {S : N → Type v'} [∀ x, NormedAddCommGroup (S x)] [∀ x, InnerProductSpace ℝ (S x)]
    [GeodesicSpace N S] (κmin κmax : ℝ), CosineUpper M κmin → CosineLower M κmax →
    HessianBound M κmin κmax → CosineUpper N κmin → CosineLower N κmax →
    HessianBound N κmin κmax → κmin ≤ 0 → κmax ≤ 0 →
    ∀ (X : Set M) (Y : Set N) (f : M → N → ℝ) (gx : ∀ x : M, N → T x) (gy : M → ∀ y : N, S y)
      (L G ε₀ : ℝ) (xs : M) (ys : N) (x : ℕ → M) (y : ℕ → N) (qx px : ℕ → M) (qy py : ℕ → N)
      (a : ℕ → M) (b : ℕ → N), GConvexSet X → GConvexSet Y → 0 < L → 0 < ε₀ →
      StronglyConvexConcaveOn X Y f gx gy 0 → SaddleLipschitzOn X Y gx gy L →
      IsSaddlePointOn X Y f xs ys →
      IsRIODARun X Y f (1 / (4 * L))
        (fun t => riodaPrecision L κmin G (ε₀ / 6) ((((t : ℝ) + 2) ^ 2)⁻¹)) x y qx px qy py a
        b →
      (∀ t, ‖gx (a t) (y t)‖ ≤ G) → (∀ t, ‖gy (x t) (b t)‖ ≤ G) →
      (∀ t, dist (x t) xs ^ 2 + dist (y t) ys ^ 2 ≤
          2 * (dist (x 0) xs ^ 2 + dist (y 0) ys ^ 2) + ε₀ / (12 * L)) ∧
        (∀ t : ℕ, ((t : ℝ) + 1) * (f (geodesicAverage (fun _ => 1) a t) ys -
            f xs (geodesicAverage (fun _ => 1) b t)) ≤
          4 * L * (dist (x 0) xs ^ 2 + dist (y 0) ys ^ 2) + ε₀ / 4) ∧
        ∀ t : ℕ, 8 * L * (dist (x 0) xs ^ 2 + dist (y 0) ys ^ 2) ≤ ε₀ * ((t : ℝ) + 1) →
          f (geodesicAverage (fun _ => 1) a t) ys - f xs (geodesicAverage (fun _ => 1) b t) ≤
            ε₀

/-- **An approximate saddle point on bounded sets.** In the setting of Theorem 3 for
convex-concave functions, without a saddle point, let `X` and `Y` have diameters at most `DX`
and `DY`. Then the uniform geodesic averages `(ā_t, b̄_t)` of the played points form an
`ε`-saddle point with `ε = (4 L (DX² + DY²) + ε₀ / 6) / (t + 1)`: for all `(u, v) ∈ X × Y`,
`f(ā_t, v) - f(u, b̄_t) ≤ ε`. -/
def RIODADualityGap : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] {N : Type u'} [MetricSpace N]
    {S : N → Type v'} [∀ x, NormedAddCommGroup (S x)] [∀ x, InnerProductSpace ℝ (S x)]
    [GeodesicSpace N S] (κmin κmax : ℝ), CosineUpper M κmin → CosineLower M κmax →
    HessianBound M κmin κmax → CosineUpper N κmin → CosineLower N κmax →
    HessianBound N κmin κmax → κmin ≤ 0 → κmax ≤ 0 →
    ∀ (X : Set M) (Y : Set N) (DX DY : ℝ) (f : M → N → ℝ) (gx : ∀ x : M, N → T x)
      (gy : M → ∀ y : N, S y) (L G ε₀ : ℝ) (x : ℕ → M) (y : ℕ → N) (qx px : ℕ → M)
      (qy py : ℕ → N) (a : ℕ → M) (b : ℕ → N), GConvexSet X → GConvexSet Y →
      (∀ u ∈ X, ∀ u' ∈ X, dist u u' ≤ DX) → (∀ v ∈ Y, ∀ v' ∈ Y, dist v v' ≤ DY) → 0 < L →
      0 < ε₀ → StronglyConvexConcaveOn X Y f gx gy 0 → SaddleLipschitzOn X Y gx gy L →
      IsRIODARun X Y f (1 / (4 * L))
        (fun t => riodaPrecision L κmin G (ε₀ / 6) ((((t : ℝ) + 2) ^ 2)⁻¹)) x y qx px qy py a
        b →
      (∀ t, ‖gx (a t) (y t)‖ ≤ G) → (∀ t, ‖gy (x t) (b t)‖ ≤ G) →
      ∀ t : ℕ, IsApproxSaddlePointOn X Y f
        ((4 * L * (DX ^ 2 + DY ^ 2) + ε₀ / 6) / ((t : ℝ) + 1))
        (geodesicAverage (fun _ => 1) a t) (geodesicAverage (fun _ => 1) b t)

/-- **Theorem 3 for strongly convex-concave functions.** Let `f` be strongly convex-concave on
`X × Y` with modulus `0 < μ ≤ L`, with `L`-Lipschitz partial gradients and a saddle point
`(xs, ys)`, and let `A₀ = d(x_0, xs)² + d(y_0, ys)²`. Consider a run of RIODA with
`η = 1 / (4 L)` and the precisions of the algorithm for the target accuracy `ε₀`. Then
`d(x_t, xs)² + d(y_t, ys)² ≤ (1 + μ / (16 L))⁻ᵗ A₀ + ε₀ / (8 L)`, the played points satisfy
`f(a_t, ys) - f(xs, b_t) ≤ 2 L (1 + μ / (16 L))⁻ᵗ A₀ + 5 ε₀ / 16`, and
`f(a_t, ys) - f(xs, b_t) ≤ ε₀` as soon as `t + 1 ≥ (17 L / μ) log (4 L A₀ / ε₀)`. -/
def RIODAStronglyConvex : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] {N : Type u'} [MetricSpace N]
    {S : N → Type v'} [∀ x, NormedAddCommGroup (S x)] [∀ x, InnerProductSpace ℝ (S x)]
    [GeodesicSpace N S] (κmin κmax : ℝ), CosineUpper M κmin → CosineLower M κmax →
    HessianBound M κmin κmax → CosineUpper N κmin → CosineLower N κmax →
    HessianBound N κmin κmax → κmin ≤ 0 → κmax ≤ 0 →
    ∀ (X : Set M) (Y : Set N) (f : M → N → ℝ) (gx : ∀ x : M, N → T x) (gy : M → ∀ y : N, S y)
      (μ L G ε₀ : ℝ) (xs : M) (ys : N) (x : ℕ → M) (y : ℕ → N) (qx px : ℕ → M)
      (qy py : ℕ → N) (a : ℕ → M) (b : ℕ → N), GConvexSet X → GConvexSet Y → 0 < μ → μ ≤ L →
      0 < ε₀ → StronglyConvexConcaveOn X Y f gx gy μ → SaddleLipschitzOn X Y gx gy L →
      IsSaddlePointOn X Y f xs ys →
      IsRIODARun X Y f (1 / (4 * L))
        (fun t => riodaPrecision L κmin G (ε₀ / 4)
          (min ((((t : ℝ) + 2) ^ 2)⁻¹) (μ / (16 * L)))) x y qx px qy py a b →
      (∀ t, ‖gx (a t) (y t)‖ ≤ G) → (∀ t, ‖gy (x t) (b t)‖ ≤ G) →
      (∀ t, dist (x t) xs ^ 2 + dist (y t) ys ^ 2 ≤
          ((1 + μ / (16 * L))⁻¹) ^ t * (dist (x 0) xs ^ 2 + dist (y 0) ys ^ 2) +
            ε₀ / (8 * L)) ∧
        (∀ t, f (a t) ys - f xs (b t) ≤
          2 * L * (((1 + μ / (16 * L))⁻¹) ^ t * (dist (x 0) xs ^ 2 + dist (y 0) ys ^ 2)) +
            5 * ε₀ / 16) ∧
        ∀ t : ℕ, 17 * L * Real.log (4 * L * (dist (x 0) xs ^ 2 + dist (y 0) ys ^ 2) / ε₀) ≤
          ((t : ℝ) + 1) * μ → f (a t) ys - f xs (b t) ≤ ε₀

/-! ### Min-max problems: exact updates -/

/-- **One step of RIODA with exact updates.** Let `f` be strongly convex-concave with modulus
`μ ≥ 0`, with `L`-Lipschitz partial gradients, and let `η L ≤ 1`. If `a`, `b` are proximal
points of `x`, `y` for the hints `f(·, y)`, `-f(x, ·)`, and `x'`, `y'` are proximal points of
`x`, `y` for the losses `f(·, b)`, `-f(a, ·)`, then for all `(u, v) ∈ X × Y`,
`f(a, v) - f(u, b) ≤ (d(x, u)² + d(y, v)² - (1 + μη) (d(x', u)² + d(y', v)²)) / (2η)`. -/
def RIODAExactStep : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] {N : Type u'} [MetricSpace N]
    {S : N → Type v'} [∀ x, NormedAddCommGroup (S x)] [∀ x, InnerProductSpace ℝ (S x)]
    [GeodesicSpace N S] (κmin κmax : ℝ), CosineUpper M κmin → CosineLower M κmax →
    CosineUpper N κmin → CosineLower N κmax → κmax ≤ 0 →
    ∀ (X : Set M) (Y : Set N) (f : M → N → ℝ) (gx : ∀ x : M, N → T x) (gy : M → ∀ y : N, S y)
      (μ L η : ℝ) (x : M) (y : N) (a : M) (b : N) (x' : M) (y' : N) (u : M) (v : N),
      GConvexSet X → GConvexSet Y → 0 < η → 0 ≤ μ → 0 ≤ L → η * L ≤ 1 →
      StronglyConvexConcaveOn X Y f gx gy μ → SaddleLipschitzOn X Y gx gy L → x ∈ X → y ∈ Y →
      IsProximalPoint X (fun z => f z y) η x a → IsProximalPoint Y (fun w => -f x w) η y b →
      IsProximalPoint X (fun z => f z b) η x x' → IsProximalPoint Y (fun w => -f a w) η y y' →
      u ∈ X → v ∈ Y →
      f a v - f u b ≤ 1 / (2 * η) * (dist x u ^ 2 + dist y v ^ 2 -
        (1 + μ * η) * (dist x' u ^ 2 + dist y' v ^ 2))

/-- **RIODA with exact updates on a convex-concave problem.** For a run with exact updates,
`η L ≤ 1`, and every `(u, v) ∈ X × Y`, the uniform geodesic averages `(ā_t, b̄_t)` of the
played points satisfy
`(t + 1) (f(ā_t, v) - f(u, b̄_t)) ≤ (d(x_0, u)² + d(y_0, v)²) / (2η)`. -/
def RIODAExactConvex : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] {N : Type u'} [MetricSpace N]
    {S : N → Type v'} [∀ x, NormedAddCommGroup (S x)] [∀ x, InnerProductSpace ℝ (S x)]
    [GeodesicSpace N S] (κmin κmax : ℝ), CosineUpper M κmin → CosineLower M κmax →
    CosineUpper N κmin → CosineLower N κmax → κmax ≤ 0 →
    ∀ (X : Set M) (Y : Set N) (f : M → N → ℝ) (gx : ∀ x : M, N → T x) (gy : M → ∀ y : N, S y)
      (L η : ℝ) (x : ℕ → M) (y : ℕ → N) (a : ℕ → M) (b : ℕ → N) (u : M) (v : N),
      GConvexSet X → GConvexSet Y → 0 < η → 0 ≤ L → η * L ≤ 1 →
      StronglyConvexConcaveOn X Y f gx gy 0 → SaddleLipschitzOn X Y gx gy L →
      IsExactRIODARun X Y f η x y a b → u ∈ X → v ∈ Y →
      ∀ t : ℕ, ((t : ℝ) + 1) * (f (geodesicAverage (fun _ => 1) a t) v -
          f u (geodesicAverage (fun _ => 1) b t)) ≤
        1 / (2 * η) * (dist (x 0) u ^ 2 + dist (y 0) v ^ 2)

/-- **RIODA with exact updates against a saddle point.** For a run with exact updates,
`η L ≤ 1`, a strongly convex-concave function with modulus `μ ≥ 0` and a saddle point
`(xs, ys)`, with `A₀ = d(x_0, xs)² + d(y_0, ys)²`,
`d(x_t, xs)² + d(y_t, ys)² ≤ (1 + μη)⁻ᵗ A₀` and
`f(a_t, ys) - f(xs, b_t) ≤ (1 + μη)⁻ᵗ A₀ / (2η)`. -/
def RIODAExactSaddle : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] {N : Type u'} [MetricSpace N]
    {S : N → Type v'} [∀ x, NormedAddCommGroup (S x)] [∀ x, InnerProductSpace ℝ (S x)]
    [GeodesicSpace N S] (κmin κmax : ℝ), CosineUpper M κmin → CosineLower M κmax →
    CosineUpper N κmin → CosineLower N κmax → κmax ≤ 0 →
    ∀ (X : Set M) (Y : Set N) (f : M → N → ℝ) (gx : ∀ x : M, N → T x) (gy : M → ∀ y : N, S y)
      (μ L η : ℝ) (xs : M) (ys : N) (x : ℕ → M) (y : ℕ → N) (a : ℕ → M) (b : ℕ → N),
      GConvexSet X → GConvexSet Y → 0 < η → 0 ≤ μ → 0 ≤ L → η * L ≤ 1 →
      StronglyConvexConcaveOn X Y f gx gy μ → SaddleLipschitzOn X Y gx gy L →
      IsSaddlePointOn X Y f xs ys → IsExactRIODARun X Y f η x y a b →
      (∀ t, dist (x t) xs ^ 2 + dist (y t) ys ^ 2 ≤
          ((1 + μ * η)⁻¹) ^ t * (dist (x 0) xs ^ 2 + dist (y 0) ys ^ 2)) ∧
        ∀ t, f (a t) ys - f xs (b t) ≤
          1 / (2 * η) * (((1 + μ * η)⁻¹) ^ t * (dist (x 0) xs ^ 2 + dist (y 0) ys ^ 2))

/-! ### Min-max problems without constraints -/

/-- **A proximal point and a minimizer of a nearby function.** Let `q` be a proximal point of
`x` over `X` for a smooth function `h` with the gradient `gh`, and let `xs` minimize over `X` a
convex function `hs` with the gradient `gs`. If `‖gh q - gs q‖ ≤ δ`, then
`d(q, x)² + d(q, xs)² ≤ d(x, xs)² + 2 η δ d(q, xs)`, and therefore
`d(q, xs) ≤ d(x, xs) + 2 η δ` and `d(q, x)² ≤ d(x, xs)² + (η δ)²`. -/
def ProxNearMinimizer : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] (κmin κmax : ℝ), CosineUpper M κmin →
    CosineLower M κmax → κmax ≤ 0 →
    ∀ (X : Set M) (h hs : M → ℝ) (gh gs : ∀ x, T x) (Lh η δ : ℝ) (x q xs : M), GConvexSet X →
      0 < η → GSmoothOn X h gh Lh → GConvexOn X hs gs → xs ∈ X → (∀ z ∈ X, hs xs ≤ hs z) →
      IsProximalPoint X h η x q → ‖gh q - gs q‖ ≤ δ →
      dist q x ^ 2 + dist q xs ^ 2 ≤ dist x xs ^ 2 + 2 * η * δ * dist q xs ∧
        dist q xs ≤ dist x xs + 2 * (η * δ) ∧ dist q x ^ 2 ≤ dist x xs ^ 2 + (η * δ) ^ 2

/-- **The gradient at an interior proximal point.** In a space with an exponential map, let `q`
be a proximal point of `x` over `X` for a smooth function `h` with the gradient `gh`. If a
closed ball of positive radius around `q` lies in `X`, then `gh q = η⁻¹ • logMap q x`. -/
def ProxGradientInterior : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] [HasExpMap M T] (κ : ℝ),
    CosineUpper M κ →
    ∀ (X : Set M) (h : M → ℝ) (gh : ∀ x, T x) (Lh η r : ℝ) (x q : M), GConvexSet X →
      GSmoothOn X h gh Lh → 0 < η → IsProximalPoint X h η x q → 0 < r →
      Metric.closedBall q r ⊆ X → gh q = η⁻¹ • logMap q x

/-- **Proposition 9, the points of a step and a saddle point.** Let `f` be strongly
convex-concave with modulus `μ ≥ 0`, with `L`-Lipschitz partial gradients and a saddle point
`(xs, ys)`, and let `4 η L ≤ 1`. For a step of RIODA from `(x, y)` with relative precision
`2 η ε ≤ 1/16`, with `dx = d(x, xs)` and `dy = d(y, ys)`:
`d(qx, xs) ≤ dx + dy/2`, `d(qx, x)² ≤ dx² + dy²/16`, `d(a, qx) ≤ d(qx, x)/4`,
`d(a, xs) ≤ (3/2) dx + (5/8) dy`, `d(px, xs) ≤ (21/16) dx + (3/4) dy` and
`d(x', xs) ≤ (121/64) dx + (15/16) dy`, and the same for the other player. -/
def RIODADistances : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] {N : Type u'} [MetricSpace N]
    {S : N → Type v'} [∀ x, NormedAddCommGroup (S x)] [∀ x, InnerProductSpace ℝ (S x)]
    [GeodesicSpace N S] (κmin κmax : ℝ), CosineUpper M κmin → CosineLower M κmax →
    CosineUpper N κmin → CosineLower N κmax → κmax ≤ 0 →
    ∀ (X : Set M) (Y : Set N) (f : M → N → ℝ) (gx : ∀ x : M, N → T x) (gy : M → ∀ y : N, S y)
      (μ L η ε : ℝ) (xs : M) (ys : N) (x : M) (y : N) (qx px : M) (qy py : N) (a : M) (b : N)
      (x' : M) (y' : N), GConvexSet X → GConvexSet Y → 0 < η → 0 ≤ μ → 0 ≤ L →
      4 * η * L ≤ 1 → StronglyConvexConcaveOn X Y f gx gy μ → SaddleLipschitzOn X Y gx gy L →
      IsSaddlePointOn X Y f xs ys → x ∈ X → y ∈ Y →
      IsRIODAStep X Y f η ε x y qx px qy py a b x' y' → 2 * η * ε ≤ 1 / 16 →
      (dist qx xs ≤ dist x xs + dist y ys / 2 ∧ dist qy ys ≤ dist y ys + dist x xs / 2) ∧
        (dist qx x ^ 2 ≤ dist x xs ^ 2 + dist y ys ^ 2 / 16 ∧
          dist qy y ^ 2 ≤ dist y ys ^ 2 + dist x xs ^ 2 / 16) ∧
        (dist a qx ≤ dist qx x / 4 ∧ dist b qy ≤ dist qy y / 4) ∧
        (dist a xs ≤ 3 / 2 * dist x xs + 5 / 8 * dist y ys ∧
          dist b ys ≤ 3 / 2 * dist y ys + 5 / 8 * dist x xs) ∧
        (dist px xs ≤ 21 / 16 * dist x xs + 3 / 4 * dist y ys ∧
          dist py ys ≤ 21 / 16 * dist y ys + 3 / 4 * dist x xs) ∧
        (dist x' xs ≤ 121 / 64 * dist x xs + 15 / 16 * dist y ys ∧
          dist y' ys ≤ 121 / 64 * dist y ys + 15 / 16 * dist x xs)

/-- **The precision of RIODA for unconstrained problems covers the errors.** For `L > 0`,
`κ ≤ 0`, `c ≥ 1` and `η = 1 / (4 L)`, the precision `ε = riodaPrecisionUnconstrained L κ R c`
satisfies `0 ≤ ε` and `2 η ε ≤ 1/16`. If `Δ⁻¹ ≤ 2 c`, `d² ≤ 2 R²` and `0 ≤ G ≤ (17/4) L d`,
then for every `e > 0` the constant of the error terms for `Δ`, `E = (L/2) d² + e` and a
gradient of norm `G` is at most `1/4`. -/
def RIODAUnconstrainedPrecision : Prop :=
  ∀ (L κ R c Δ e d G : ℝ), 0 < L → κ ≤ 0 → 1 ≤ c → Δ⁻¹ ≤ 2 * c → 0 < e → d ^ 2 ≤ 2 * R ^ 2 →
    0 ≤ G → G ≤ 17 / 4 * L * d →
    0 ≤ riodaPrecisionUnconstrained L κ R c ∧
      2 * (1 / (4 * L)) * riodaPrecisionUnconstrained L κ R c ≤ 1 / 16 ∧
      riodConstant (1 / (4 * L)) L κ (2 * (1 / (4 * L)) * riodaPrecisionUnconstrained L κ R c) Δ
        (L / 2 * d ^ 2 + e) G ≤ 1 / 4

/-- **One step of RIODA on an unconstrained problem.** Let both spaces have exponential maps.
Let `f` be strongly convex-concave on `X × Y` with modulus `0 ≤ μ ≤ 4 L`, with `L`-Lipschitz
partial gradients and a saddle point `(xs, ys)`, and let `X` and `Y` contain the closed balls
of radius `3 R` around `xs` and `ys`. Consider a step of RIODA from `(x, y)` with
`d(x, xs)² + d(y, ys)² ≤ 2 R²`, with `η = 1 / (4 L)` and the precision of the algorithm for a
number `c ≥ 1`, and let `(2 c)⁻¹ ≤ Δ ≤ 1`. Then `d(a, xs) ≤ 3 R` and `d(b, ys) ≤ 3 R`, and for
all `(u, v) ∈ X × Y`,
`f(a, v) - f(u, b) ≤ 2 L (d(x, u)² + d(y, v)² + (Δ - 1 - μ / (8 L)) (d(x', u)² + d(y', v)²))`. -/
def RIODAUnconstrainedStep : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] [HasExpMap M T] {N : Type u'}
    [MetricSpace N] {S : N → Type v'} [∀ x, NormedAddCommGroup (S x)]
    [∀ x, InnerProductSpace ℝ (S x)] [GeodesicSpace N S] [HasExpMap N S] (κmin κmax : ℝ),
    CosineUpper M κmin → CosineLower M κmax → HessianBound M κmin κmax → CosineUpper N κmin →
    CosineLower N κmax → HessianBound N κmin κmax → κmin ≤ 0 → κmax ≤ 0 →
    ∀ (X : Set M) (Y : Set N) (f : M → N → ℝ) (gx : ∀ x : M, N → T x) (gy : M → ∀ y : N, S y)
      (μ L R c Δ : ℝ) (xs : M) (ys : N) (x : M) (y : N) (qx px : M) (qy py : N) (a : M) (b : N)
      (x' : M) (y' : N), GConvexSet X → GConvexSet Y → 0 < L → 0 < R → 0 ≤ μ → μ ≤ 4 * L →
      StronglyConvexConcaveOn X Y f gx gy μ → SaddleLipschitzOn X Y gx gy L →
      IsSaddlePointOn X Y f xs ys → Metric.closedBall xs (3 * R) ⊆ X →
      Metric.closedBall ys (3 * R) ⊆ Y → x ∈ X → y ∈ Y →
      IsRIODAStep X Y f (1 / (4 * L)) (riodaPrecisionUnconstrained L κmin R c) x y qx px qy py
        a b x' y' →
      1 ≤ c → 0 < Δ → Δ ≤ 1 → Δ⁻¹ ≤ 2 * c → dist x xs ^ 2 + dist y ys ^ 2 ≤ 2 * R ^ 2 →
      dist a xs ≤ 3 * R ∧ dist b ys ≤ 3 * R ∧ ∀ u ∈ X, ∀ v ∈ Y, f a v - f u b ≤
        2 * L * (dist x u ^ 2 + dist y v ^ 2 +
          (Δ - 1 - μ / (8 * L)) * (dist x' u ^ 2 + dist y' v ^ 2))

/-- **Theorem 5 for convex-concave functions.** Let both spaces have exponential maps. Let `f`
be convex-concave on `X × Y` with `L`-Lipschitz partial gradients and a saddle point
`(xs, ys)`, let `A₀ = d(x_0, xs)² + d(y_0, ys)² ≤ R²`, and let `X` and `Y` contain the closed
balls of radius `3 R` around `xs` and `ys`. For a run of RIODA with `η = 1 / (4 L)` and the
precisions `riodaPrecisionUnconstrained L κmin R (2 (t + 2)²)`:
`d(x_t, xs)² + d(y_t, ys)² ≤ 2 A₀`, the played points satisfy `d(a_t, xs) ≤ 3 R` and
`d(b_t, ys) ≤ 3 R`, their uniform geodesic averages satisfy
`(t + 1) (f(ā_t, ys) - f(xs, b̄_t)) ≤ 4 L A₀`, and `f(ā_t, ys) - f(xs, b̄_t) ≤ ε₀` as soon as
`t + 1 ≥ 4 L A₀ / ε₀`. -/
def RIODAUnconstrainedConvex : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] [HasExpMap M T] {N : Type u'}
    [MetricSpace N] {S : N → Type v'} [∀ x, NormedAddCommGroup (S x)]
    [∀ x, InnerProductSpace ℝ (S x)] [GeodesicSpace N S] [HasExpMap N S] (κmin κmax : ℝ),
    CosineUpper M κmin → CosineLower M κmax → HessianBound M κmin κmax → CosineUpper N κmin →
    CosineLower N κmax → HessianBound N κmin κmax → κmin ≤ 0 → κmax ≤ 0 →
    ∀ (X : Set M) (Y : Set N) (f : M → N → ℝ) (gx : ∀ x : M, N → T x) (gy : M → ∀ y : N, S y)
      (L R : ℝ) (xs : M) (ys : N) (x : ℕ → M) (y : ℕ → N) (qx px : ℕ → M) (qy py : ℕ → N)
      (a : ℕ → M) (b : ℕ → N), GConvexSet X → GConvexSet Y → 0 < L → 0 < R →
      StronglyConvexConcaveOn X Y f gx gy 0 → SaddleLipschitzOn X Y gx gy L →
      IsSaddlePointOn X Y f xs ys → Metric.closedBall xs (3 * R) ⊆ X →
      Metric.closedBall ys (3 * R) ⊆ Y →
      IsRIODARun X Y f (1 / (4 * L))
        (fun t => riodaPrecisionUnconstrained L κmin R (2 * ((t : ℝ) + 2) ^ 2)) x y qx px qy py
        a b →
      dist (x 0) xs ^ 2 + dist (y 0) ys ^ 2 ≤ R ^ 2 →
      (∀ t, dist (x t) xs ^ 2 + dist (y t) ys ^ 2 ≤
          2 * (dist (x 0) xs ^ 2 + dist (y 0) ys ^ 2)) ∧
        (∀ t, dist (a t) xs ≤ 3 * R ∧ dist (b t) ys ≤ 3 * R) ∧
        (∀ t : ℕ, ((t : ℝ) + 1) * (f (geodesicAverage (fun _ => 1) a t) ys -
            f xs (geodesicAverage (fun _ => 1) b t)) ≤
          4 * L * (dist (x 0) xs ^ 2 + dist (y 0) ys ^ 2)) ∧
        ∀ (ε₀ : ℝ) (t : ℕ),
          4 * L * (dist (x 0) xs ^ 2 + dist (y 0) ys ^ 2) ≤ ε₀ * ((t : ℝ) + 1) →
          f (geodesicAverage (fun _ => 1) a t) ys - f xs (geodesicAverage (fun _ => 1) b t) ≤
            ε₀

/-- **Theorem 5 for strongly convex-concave functions.** In the setting of Theorem 5, let `f`
be strongly convex-concave with modulus `0 < μ ≤ L`. For a run of RIODA with `η = 1 / (4 L)`
and the precision `riodaPrecisionUnconstrained L κmin R (8 L / μ)` in every round:
`d(x_t, xs)² + d(y_t, ys)² ≤ (1 + μ / (16 L))⁻ᵗ A₀`, the played points satisfy
`d(a_t, xs) ≤ 3 R`, `d(b_t, ys) ≤ 3 R` and
`f(a_t, ys) - f(xs, b_t) ≤ 2 L (1 + μ / (16 L))⁻ᵗ A₀`. In particular
`f(a_t, ys) - f(xs, b_t) ≤ ε₀` as soon as `t ≥ (17 L / μ) log (2 L A₀ / ε₀)`, and, if
`log (2 L R² / ε₀) ≥ 2 μ / L`, as soon as `t + 1 ≥ (17 L / μ) log (2 L R² / ε₀)`. -/
def RIODAUnconstrainedStronglyConvex : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] [HasExpMap M T] {N : Type u'}
    [MetricSpace N] {S : N → Type v'} [∀ x, NormedAddCommGroup (S x)]
    [∀ x, InnerProductSpace ℝ (S x)] [GeodesicSpace N S] [HasExpMap N S] (κmin κmax : ℝ),
    CosineUpper M κmin → CosineLower M κmax → HessianBound M κmin κmax → CosineUpper N κmin →
    CosineLower N κmax → HessianBound N κmin κmax → κmin ≤ 0 → κmax ≤ 0 →
    ∀ (X : Set M) (Y : Set N) (f : M → N → ℝ) (gx : ∀ x : M, N → T x) (gy : M → ∀ y : N, S y)
      (μ L R : ℝ) (xs : M) (ys : N) (x : ℕ → M) (y : ℕ → N) (qx px : ℕ → M) (qy py : ℕ → N)
      (a : ℕ → M) (b : ℕ → N), GConvexSet X → GConvexSet Y → 0 < μ → μ ≤ L → 0 < R →
      StronglyConvexConcaveOn X Y f gx gy μ → SaddleLipschitzOn X Y gx gy L →
      IsSaddlePointOn X Y f xs ys → Metric.closedBall xs (3 * R) ⊆ X →
      Metric.closedBall ys (3 * R) ⊆ Y →
      IsRIODARun X Y f (1 / (4 * L))
        (fun _ => riodaPrecisionUnconstrained L κmin R (8 * L / μ)) x y qx px qy py a b →
      dist (x 0) xs ^ 2 + dist (y 0) ys ^ 2 ≤ R ^ 2 →
      (∀ t, dist (x t) xs ^ 2 + dist (y t) ys ^ 2 ≤
          ((1 + μ / (16 * L))⁻¹) ^ t * (dist (x 0) xs ^ 2 + dist (y 0) ys ^ 2)) ∧
        (∀ t, dist (a t) xs ≤ 3 * R ∧ dist (b t) ys ≤ 3 * R) ∧
        (∀ t, f (a t) ys - f xs (b t) ≤
          2 * L * (((1 + μ / (16 * L))⁻¹) ^ t * (dist (x 0) xs ^ 2 + dist (y 0) ys ^ 2))) ∧
        (∀ (ε₀ : ℝ) (t : ℕ), 0 < ε₀ →
          17 * L * Real.log (2 * L * (dist (x 0) xs ^ 2 + dist (y 0) ys ^ 2) / ε₀) ≤
            (t : ℝ) * μ → f (a t) ys - f xs (b t) ≤ ε₀) ∧
        ∀ (ε₀ : ℝ) (t : ℕ), 0 < ε₀ → 2 * μ / L ≤ Real.log (2 * L * R ^ 2 / ε₀) →
          17 * L * Real.log (2 * L * R ^ 2 / ε₀) ≤ ((t : ℝ) + 1) * μ →
          f (a t) ys - f xs (b t) ≤ ε₀

/-! ### In hyperbolic space -/

/-- **Theorem 3 in hyperbolic spaces.** Let `V` and `W` be real inner product spaces and
`s, s' > 0`, so that `Scaled s (Hyperbolic V)` and `Scaled s' (Hyperbolic W)` are hyperbolic
spaces of curvature `-1/s²` and `-1/s'²`, and let `κ` be at most both curvatures. Let `f` be
convex-concave on `X × Y` with `L`-Lipschitz partial gradients and a saddle point `(xs, ys)`.
For a run of RIODA with `η = 1 / (4 L)` and the precisions of the algorithm for the curvature
bound `κ` and the target accuracy `ε₀`, the uniform geodesic averages of the played points
satisfy `(t + 1) (f(ā_t, ys) - f(xs, b̄_t)) ≤ 4 L A₀ + ε₀ / 4` with
`A₀ = d(x_0, xs)² + d(y_0, ys)²`, and `f(ā_t, ys) - f(xs, b̄_t) ≤ ε₀` as soon as
`t + 1 ≥ 8 L A₀ / ε₀`. There is no hypothesis on the geometry. -/
def RIODAHyperbolicSpace : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {W : Type u'}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] (s s' : ℝ) [Fact (0 < s)] [Fact (0 < s')]
    (κ : ℝ), κ ≤ -(1 / s ^ 2) → κ ≤ -(1 / s' ^ 2) →
    ∀ (X : Set (Scaled s (Hyperbolic V))) (Y : Set (Scaled s' (Hyperbolic W)))
      (f : Scaled s (Hyperbolic V) → Scaled s' (Hyperbolic W) → ℝ)
      (gx : Scaled s (Hyperbolic V) → Scaled s' (Hyperbolic W) → V)
      (gy : Scaled s (Hyperbolic V) → Scaled s' (Hyperbolic W) → W) (L G ε₀ : ℝ)
      (xs : Scaled s (Hyperbolic V)) (ys : Scaled s' (Hyperbolic W))
      (x : ℕ → Scaled s (Hyperbolic V)) (y : ℕ → Scaled s' (Hyperbolic W))
      (qx px : ℕ → Scaled s (Hyperbolic V)) (qy py : ℕ → Scaled s' (Hyperbolic W))
      (a : ℕ → Scaled s (Hyperbolic V)) (b : ℕ → Scaled s' (Hyperbolic W)),
      GConvexSet X → GConvexSet Y → 0 < L → 0 < ε₀ →
      StronglyConvexConcaveOn X Y f gx gy 0 → SaddleLipschitzOn X Y gx gy L →
      IsSaddlePointOn X Y f xs ys →
      IsRIODARun X Y f (1 / (4 * L))
        (fun t => riodaPrecision L κ G (ε₀ / 6) ((((t : ℝ) + 2) ^ 2)⁻¹)) x y qx px qy py a b →
      (∀ t, ‖gx (a t) (y t)‖ ≤ G) → (∀ t, ‖gy (x t) (b t)‖ ≤ G) →
      (∀ t : ℕ, ((t : ℝ) + 1) * (f (geodesicAverage (fun _ => 1) a t) ys -
          f xs (geodesicAverage (fun _ => 1) b t)) ≤
        4 * L * (dist (x 0) xs ^ 2 + dist (y 0) ys ^ 2) + ε₀ / 4) ∧
        ∀ t : ℕ, 8 * L * (dist (x 0) xs ^ 2 + dist (y 0) ys ^ 2) ≤ ε₀ * ((t : ℝ) + 1) →
          f (geodesicAverage (fun _ => 1) a t) ys - f xs (geodesicAverage (fun _ => 1) b t) ≤
            ε₀

/-- **Theorem 5 in hyperbolic spaces.** Let `V` and `W` be real inner product spaces,
`s, s' > 0`, and let `κ` be at most the curvatures `-1/s²` and `-1/s'²` of the hyperbolic
spaces `Scaled s (Hyperbolic V)` and `Scaled s' (Hyperbolic W)`. Let `X` and `Y` be
geodesically convex sets in them, for instance the whole spaces, let `f` be convex-concave on
`X × Y` with `L`-Lipschitz partial gradients and a saddle point `(xs, ys)`, let
`A₀ = d(x_0, xs)² + d(y_0, ys)² ≤ R²`, and let `X` and `Y` contain the closed balls of radius
`3 R` around `xs` and `ys`. For a run of RIODA with `η = 1 / (4 L)` and the precisions of the
algorithm for unconstrained problems, the played points satisfy `d(a_t, xs) ≤ 3 R` and
`d(b_t, ys) ≤ 3 R`, and their uniform geodesic averages satisfy
`(t + 1) (f(ā_t, ys) - f(xs, b̄_t)) ≤ 4 L A₀`. There is no hypothesis on the geometry. -/
def RIODAUnconstrainedHyperbolicSpace : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {W : Type u'}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] (s s' : ℝ) [Fact (0 < s)] [Fact (0 < s')]
    (κ : ℝ), κ ≤ -(1 / s ^ 2) → κ ≤ -(1 / s' ^ 2) →
    ∀ (X : Set (Scaled s (Hyperbolic V))) (Y : Set (Scaled s' (Hyperbolic W)))
      (f : Scaled s (Hyperbolic V) → Scaled s' (Hyperbolic W) → ℝ)
      (gx : Scaled s (Hyperbolic V) → Scaled s' (Hyperbolic W) → V)
      (gy : Scaled s (Hyperbolic V) → Scaled s' (Hyperbolic W) → W) (L R : ℝ)
      (xs : Scaled s (Hyperbolic V)) (ys : Scaled s' (Hyperbolic W))
      (x : ℕ → Scaled s (Hyperbolic V)) (y : ℕ → Scaled s' (Hyperbolic W))
      (qx px : ℕ → Scaled s (Hyperbolic V)) (qy py : ℕ → Scaled s' (Hyperbolic W))
      (a : ℕ → Scaled s (Hyperbolic V)) (b : ℕ → Scaled s' (Hyperbolic W)),
      GConvexSet X → GConvexSet Y → 0 < L → 0 < R → StronglyConvexConcaveOn X Y f gx gy 0 →
      SaddleLipschitzOn X Y gx gy L → IsSaddlePointOn X Y f xs ys →
      Metric.closedBall xs (3 * R) ⊆ X → Metric.closedBall ys (3 * R) ⊆ Y →
      IsRIODARun X Y f (1 / (4 * L))
        (fun t => riodaPrecisionUnconstrained L κ R (2 * ((t : ℝ) + 2) ^ 2)) x y qx px qy py a
        b →
      dist (x 0) xs ^ 2 + dist (y 0) ys ^ 2 ≤ R ^ 2 →
      (∀ t, dist (a t) xs ≤ 3 * R ∧ dist (b t) ys ≤ 3 * R) ∧
        ∀ t : ℕ, ((t : ℝ) + 1) * (f (geodesicAverage (fun _ => 1) a t) ys -
            f xs (geodesicAverage (fun _ => 1) b t)) ≤
          4 * L * (dist (x 0) xs ^ 2 + dist (y 0) ys ^ 2)

end Lemmata.RiemannianOptimism
