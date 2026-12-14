module

public import Lemmata.RiemannianOptimism.Defs

@[expose] public section

/-!
# One step of RIOD

The inequality for one round of the method, with exact and with inexact updates. The proof for
inexact updates follows the paper: the exact proximal points `q` and `p` satisfy first-order
optimality conditions, the played point `a` and the new point `b` are close to them, and the
errors are bounded by multiples of `d(q, x)²` and `d(q, b)²`, which occur with negative sign.
-/

namespace Lemmata.RiemannianOptimism

open Lemmata.Riemannian
open scoped RealInnerProductSpace

universe u v

variable {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
  [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T]

/-! ### Proximal points -/

/-- **The optimality condition of a proximal point, with the gradient.** If `q` is a proximal
point of `x` over the geodesically convex set `X` for a smooth function `h` with the gradient
`gh`, then `η⁻¹ ⟪logMap q x, logMap q y⟫ ≤ ⟪gh q, logMap q y⟫` for all `y ∈ X`. -/
theorem inner_le_of_isProximalPoint {κ : ℝ} (hU : CosineUpper M κ) {X : Set M}
    (hX : GConvexSet X) {h : M → ℝ} {gh : ∀ x, T x} {L η : ℝ} (hs : GSmoothOn X h gh L)
    (hη : 0 < η) {x q : M} (hq : IsProximalPoint X h η x q) {y : M} (hy : y ∈ X) :
    η⁻¹ * ⟪logMap q x, logMap q y⟫ ≤ ⟪gh q, logMap q y⟫ := by
  have key : 0 ≤ ⟪gh q, logMap q y⟫ - η⁻¹ * ⟪logMap q x, logMap q y⟫ :=
    nonneg_of_forall_add_mul_nonneg
      (K := L / 2 * dist q y ^ 2 + zeta κ (dist q x) * dist q y ^ 2 / (2 * η)) fun t ht => by
      have ht' : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
      have hz := hX q hq.1 y hy t ht'
      have h1 := hq.2 _ hz
      have h2 := hs q hq.1 _ hz
      have h3 := hU q (geodesic q y t) x
      rw [logMap_geodesic q y ht', real_inner_smul_left, dist_left_geodesic q y ht',
        real_inner_comm] at h3
      rw [logMap_geodesic q y ht', real_inner_smul_right, dist_left_geodesic q y ht'] at h2
      have h4 : dist (geodesic q y t) x ^ 2 / (2 * η) ≤
          (zeta κ (dist q x) * (t * dist q y) ^ 2 + dist q x ^ 2 -
            2 * (t * ⟪logMap q x, logMap q y⟫)) / (2 * η) := by
        rw [div_le_div_iff_of_pos_right (by positivity)]
        linarith
      have e1 : (zeta κ (dist q x) * (t * dist q y) ^ 2 + dist q x ^ 2 -
            2 * (t * ⟪logMap q x, logMap q y⟫)) / (2 * η) =
          t ^ 2 * (zeta κ (dist q x) * dist q y ^ 2 / (2 * η)) + dist q x ^ 2 / (2 * η) -
            t * (η⁻¹ * ⟪logMap q x, logMap q y⟫) := by
        field_simp
      rw [e1] at h4
      have h5 : 0 ≤ t * (⟪gh q, logMap q y⟫ - η⁻¹ * ⟪logMap q x, logMap q y⟫ +
          t * (L / 2 * dist q y ^ 2 + zeta κ (dist q x) * dist q y ^ 2 / (2 * η))) := by
        nlinarith
      exact nonneg_of_mul_nonneg_right h5 ht.1
  linarith

/-- **Accuracy in value gives accuracy in distance.** Let `p` be a proximal point of `z` over
`X` for a geodesically convex function, for an upper curvature bound `κ ≤ 0`. A point `a ∈ X`
whose value of the proximal problem exceeds the minimal value by at most `ε d(z, p)²` satisfies
`d(a, p)² ≤ 2 η ε d(z, p)²`. -/
theorem sq_dist_le_of_isProximalPoint {κmin κmax : ℝ} (hU : CosineUpper M κmin)
    (hL : CosineLower M κmax) (hκ : κmax ≤ 0) {X : Set M} (hX : GConvexSet X) {f : M → ℝ}
    (hf : GeodesicallyConvexOn X f) {η ε : ℝ} (hη : 0 < η) {z p a : M}
    (hp : IsProximalPoint X f η z p) (ha : a ∈ X)
    (hval : f a + dist a z ^ 2 / (2 * η) ≤ f p + dist p z ^ 2 / (2 * η) + ε * dist z p ^ 2) :
    dist a p ^ 2 ≤ 2 * η * ε * dist z p ^ 2 := by
  have hsub := hU.isSubgradientOn_of_isProximalPoint hX (geodesicallyConvexOn_iff.mp hf) hη hp
  have h := hL.prox_add_le_of_nonpos hκ hη hsub ha
  have h1 : dist p a ^ 2 / (2 * η) ≤ ε * dist z p ^ 2 := by linarith
  rw [div_le_iff₀ (by positivity)] at h1
  rw [dist_comm a p]
  linarith

/-! ### Exact updates -/

/-- **One step with exact updates.** Let `a` and `b` be proximal points of `x` over `X` for the
hint `h` and for the loss `ℓ`. Then for every `u ∈ X`,
`ℓ(a) - ℓ(u) ≤ ⟪g(a) - gh(a), -logMap a b⟫
  + (d(x, u)² - (1 + μ η) d(b, u)² - d(a, b)² - d(a, x)²) / (2 η)`. -/
theorem riod_step_exact_aux {κmin κmax : ℝ} (hU : CosineUpper M κmin) (hL : CosineLower M κmax)
    (hκ : κmax ≤ 0) {X : Set M} (hX : GConvexSet X) {ℓ h : M → ℝ} {g gh : ∀ x, T x}
    {μ Lh η : ℝ} (hη : 0 < η) (hμ : 0 ≤ μ) (hℓ : StronglyGConvexOn X ℓ g μ)
    (hh : GSmoothOn X h gh Lh) {x a b u : M} (ha : IsProximalPoint X h η x a)
    (hb : IsProximalPoint X ℓ η x b) (hu : u ∈ X) :
    ℓ a - ℓ u ≤ ⟪g a - gh a, -logMap a b⟫ +
      1 / (2 * η) * (dist x u ^ 2 - (1 + μ * η) * dist b u ^ 2 - dist a b ^ 2 -
        dist a x ^ 2) := by
  obtain ⟨c, hc⟩ : ∃ c, c = 1 / (2 * η) := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; positivity
  have hcη : c * η = 1 / 2 := by rw [hc]; field_simp
  have hinv : η⁻¹ = 2 * c := by rw [hc]; field_simp
  rw [← hc]
  -- the loss at `b` against the comparator
  have hsub := hU.isSubgradientOn_of_isProximalPoint hX (hℓ.stronglyGeodesicallyConvexOn hX)
    hη hb
  have h1 := hsub u hu
  rw [real_inner_smul_left, hinv] at h1
  have h2 := hL.of_nonpos hκ b x u
  -- the hint at `a` against `b`
  have h3 := inner_le_of_isProximalPoint hU hX hh hη ha hb.1
  rw [hinv] at h3
  have h4 := hL.of_nonpos hκ a x b
  -- the loss at `a` against `b`
  have h5 := hℓ a ha.1 b hb.1
  have h6 : 0 ≤ μ / 2 * dist a b ^ 2 := by positivity
  have h7 : c * (dist b x ^ 2 + dist b u ^ 2 - dist x u ^ 2) ≤
      c * (2 * ⟪logMap b x, logMap b u⟫) := mul_le_mul_of_nonneg_left h2 hc0.le
  have h8 : c * (dist a x ^ 2 + dist a b ^ 2 - dist x b ^ 2) ≤
      c * (2 * ⟪logMap a x, logMap a b⟫) := mul_le_mul_of_nonneg_left h4 hc0.le
  have h9 : μ / 2 * dist b u ^ 2 = c * (μ * η * dist b u ^ 2) := by
    calc μ / 2 * dist b u ^ 2 = c * η * (μ * dist b u ^ 2) := by rw [hcη]; ring
      _ = c * (μ * η * dist b u ^ 2) := by ring
  rw [inner_sub_left, inner_neg_right, inner_neg_right]
  rw [dist_comm x b] at h8
  nlinarith

/-- **One step with exact updates, the optimism term bounded.** In the same situation,
`ℓ(a) - ℓ(u) ≤ (η / 2) ‖g(a) - gh(a)‖² + (d(x, u)² - (1 + μ η) d(b, u)² - d(a, x)²) / (2 η)`. -/
theorem riod_step_exact_norm {κmin κmax : ℝ} (hU : CosineUpper M κmin)
    (hL : CosineLower M κmax) (hκ : κmax ≤ 0) {X : Set M} (hX : GConvexSet X) {ℓ h : M → ℝ}
    {g gh : ∀ x, T x} {μ Lh η : ℝ} (hη : 0 < η) (hμ : 0 ≤ μ) (hℓ : StronglyGConvexOn X ℓ g μ)
    (hh : GSmoothOn X h gh Lh) {x a b u : M} (ha : IsProximalPoint X h η x a)
    (hb : IsProximalPoint X ℓ η x b) (hu : u ∈ X) :
    ℓ a - ℓ u ≤ η / 2 * ‖g a - gh a‖ ^ 2 +
      1 / (2 * η) * (dist x u ^ 2 - (1 + μ * η) * dist b u ^ 2 - dist a x ^ 2) := by
  have h := riod_step_exact_aux hU hL hκ hX hη hμ hℓ hh ha hb hu
  have h1 : ⟪g a - gh a, -logMap a b⟫ ≤ ‖g a - gh a‖ * dist a b := by
    have := real_inner_le_norm (g a - gh a) (-logMap a b)
    rwa [norm_neg, norm_logMap] at this
  have h2 : ‖g a - gh a‖ * dist a b ≤
      η / 2 * ‖g a - gh a‖ ^ 2 + 1 / (2 * η) * dist a b ^ 2 := by
    have h3 : 0 ≤ (η * ‖g a - gh a‖ - dist a b) ^ 2 := sq_nonneg _
    have h4 : η / 2 * ‖g a - gh a‖ ^ 2 + 1 / (2 * η) * dist a b ^ 2 - ‖g a - gh a‖ * dist a b =
        1 / (2 * η) * (η * ‖g a - gh a‖ - dist a b) ^ 2 := by
      field_simp
      ring
    have h5 : 0 ≤ 1 / (2 * η) * (η * ‖g a - gh a‖ - dist a b) ^ 2 := by positivity
    linarith
  have h6 : 1 / (2 * η) * (dist x u ^ 2 - (1 + μ * η) * dist b u ^ 2 - dist a b ^ 2 -
      dist a x ^ 2) = 1 / (2 * η) * (dist x u ^ 2 - (1 + μ * η) * dist b u ^ 2 - dist a x ^ 2) -
        1 / (2 * η) * dist a b ^ 2 := by ring
  linarith

end Lemmata.RiemannianOptimism
