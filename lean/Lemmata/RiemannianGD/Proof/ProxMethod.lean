module

public import Lemmata.RiemannianGD.Proof.ProxStep
public import Lemmata.RiemannianGD.Proof.Sequences

@[expose] public section

/-!
# The proximal point method and its inexact version

* The exact method (Proposition 6): the points do not move away from a minimizer, the last
  point has gap at most `d(z₀, z*)² / (2 η t)`, and under strong convexity the squared distance
  contracts by `1 / (1 + η μ)`.
* The inexact method (Theorem 7), first for a solution `zs` of a variational inequality: a
  point `zs` and vectors `v t` at the new points with `g t ≤ ⟪-v t, logMap (z (t + 1)) zs⟫` for
  numbers `g t ≥ 0`. For a minimization problem `v t` is a subgradient and `g t` the gap; for a
  saddle point problem on a product space `v t` is the pair of partial subgradients, with the
  sign of the second one reversed.
* The inexact method for minimization.
-/

namespace Lemmata.RiemannianGD

open Lemmata.Riemannian
open scoped RealInnerProductSpace

universe u v

variable {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
  [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T]

/-! ### The exact method -/

section Exact

variable {κmin κmax : ℝ} {X : Set M} {f : M → ℝ} {zs : M} {η μ : ℝ}

/-- **One exact proximal step.** Let `f` be strongly geodesically convex with modulus `μ` on the
geodesically convex set `X`, let `zs` minimize `f` over `X` and `p` be the proximal point of
`z`. Then `2 η (f(p) - f(zs)) + (1 + η μ) d(p, zs)² ≤ d(z, zs)²`. -/
theorem rppa_step (hU : CosineUpper M κmin) (hL : CosineLower M κmax) (hX : GConvexSet X)
    (hf : StronglyGeodesicallyConvexOn X f μ) (hzs : zs ∈ X) (hmin : ∀ y ∈ X, f zs ≤ f y)
    (hη : 0 < η) {z p : M} (hp : IsProximalPoint X f η z p)
    (hπ : 0 < κmax → 2 * dist z zs * √κmax < Real.pi)
    (hδ : 0 ≤ delta κmax (2 * dist z zs)) :
    2 * η * (f p - f zs) + (1 + η * μ) * dist p zs ^ 2 ≤ dist z zs ^ 2 := by
  have hfej := hp.dist_le hη hzs (hmin p hp.1)
  have hD : ∀ s ∈ Set.Icc (0 : ℝ) 1, dist zs (geodesic p z s) ≤ 2 * dist z zs := fun s hs => by
    have h := dist_geodesic_le_add_right p z zs hs
    rw [dist_comm zs z] at h hfej
    linarith
  have h1 := hL p z zs _ hD hπ
  have h2 := hU.isSubgradientOn_of_isProximalPoint hX hf hη hp zs hzs
  rw [real_inner_smul_left] at h2
  have h3 := mul_le_mul_of_nonneg_left h2 (mul_pos zero_lt_two hη).le
  have e : 2 * η * (f p + η⁻¹ * ⟪logMap p z, logMap p zs⟫ + μ / 2 * dist p zs ^ 2) =
      2 * η * f p + 2 * ⟪logMap p z, logMap p zs⟫ + η * μ * dist p zs ^ 2 := by
    field_simp
  rw [e] at h3
  nlinarith [mul_nonneg hδ (sq_nonneg (dist p z))]

variable {R : ℝ} {z : ℕ → M}

/-- **The exact proximal point method.** For a function that is strongly geodesically convex
with modulus `μ ≥ 0` on `X`: the points stay within distance `R` of the minimizer,
`2 η (f(z (t + 1)) - f(zs)) + (1 + η μ) d(z (t + 1), zs)² ≤ d(z t, zs)²`, and
`2 η t (f(z t) - f(zs)) + d(z t, zs)² ≤ d(z 0, zs)²`. -/
theorem rppa_rate (hU : CosineUpper M κmin) (hL : CosineLower M κmax) (hX : GConvexSet X)
    (hf : StronglyGeodesicallyConvexOn X f μ) (hμ : 0 ≤ μ) (hzs : zs ∈ X)
    (hmin : ∀ y ∈ X, f zs ≤ f y) (hη : 0 < η)
    (hp : ∀ t, IsProximalPoint X f η (z t) (z (t + 1))) (hz0 : z 0 ∈ X)
    (h0 : dist (z 0) zs ≤ R) (hπ : 0 < κmax → 2 * R * √κmax < Real.pi)
    (hδ : 0 ≤ delta κmax (2 * R)) (t : ℕ) :
    dist (z t) zs ≤ R ∧
      2 * η * (f (z (t + 1)) - f zs) + (1 + η * μ) * dist (z (t + 1)) zs ^ 2 ≤
        dist (z t) zs ^ 2 ∧
      2 * η * (t * (f (z t) - f zs)) + dist (z t) zs ^ 2 ≤ dist (z 0) zs ^ 2 := by
  have hconv : GeodesicallyConvexOn X f := hf.geodesicallyConvexOn hμ
  have hR : ∀ t, dist (z t) zs ≤ R := fun t =>
    (rppa_dist_le hU hL hX hconv hzs hmin hη hp h0 hπ hδ t).2
  have hmem : ∀ t, z t ∈ X := fun t => by
    rcases t with _ | t
    · exact hz0
    · exact (hp t).1
  have hgap : ∀ t, 0 ≤ f (z t) - f zs := fun t => sub_nonneg.mpr (hmin _ (hmem t))
  have hstep : ∀ t, 2 * η * (f (z (t + 1)) - f zs) + (1 + η * μ) * dist (z (t + 1)) zs ^ 2 ≤
      dist (z t) zs ^ 2 := fun t => by
    have h2 : 2 * dist (z t) zs ≤ 2 * R := by linarith [hR t]
    exact rppa_step hU hL hX hf hzs hmin hη (hp t)
      (fun hκ => (mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _)).trans_lt (hπ hκ))
      (hδ.trans (delta_anti κmax (by positivity) h2 hπ))
  -- the function values decrease
  have hdesc : ∀ t, f (z (t + 1)) ≤ f (z t) := fun t => by
    have h := (hp t).2 (z t) (hmem t)
    rw [dist_self] at h
    have h2 : 0 ≤ dist (z (t + 1)) (z t) ^ 2 / (2 * η) := by positivity
    have h3 : (0 : ℝ) ^ 2 / (2 * η) = 0 := by simp
    linarith
  refine ⟨hR t, hstep t, ?_⟩
  · induction t with
    | zero => simp
    | succ t ih =>
      have h1 := hstep t
      have h2 := hdesc t
      have h3 : 0 ≤ η * μ * dist (z (t + 1)) zs ^ 2 := by positivity
      have h4 : (t : ℝ) * (f (z (t + 1)) - f zs) ≤ t * (f (z t) - f zs) :=
        mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg t)
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left h4 (mul_pos zero_lt_two hη).le]

end Exact

/-! ### The inexact method for a variational inequality -/

section Abstract

variable {κ : ℝ} {zs : M} {η R : ℝ} {z p : ℕ → M} {v : ∀ t, T (z (t + 1))} {g : ℕ → ℝ}

/-- **The inexact proximal point method, convex case.** Let `p t` behave like the exact proximal
point of `z t`: `d(p t, z t) ≤ d(zs, z t)` and `⟪logMap (p t) (z t), logMap (p t) zs⟫ ≤ 0`. Let
the new point satisfy the two criteria of the method with the tolerance `(t + 2)⁻²`, and let
`0 ≤ g t ≤ ⟪-v t, logMap (z (t + 1)) zs⟫` whenever the new point is in the ball of radius `5 R`
around `zs`. Then `d(z t, zs)² ≤ 2 R²` and `2 η (g 0 + … + g (t - 1)) + d(z t, zs)² ≤ 3 R²`. -/
theorem rippa_vi_convex (hL : CosineLower M κ) (hη : 0 ≤ η) (hR : 0 ≤ R)
    (hπ : 0 < κ → 5 * R * √κ < Real.pi) (hδ : 0 ≤ delta κ (5 * R))
    (h0 : dist (z 0) zs ≤ R) (hfej : ∀ t, dist (p t) (z t) ≤ dist zs (z t))
    (hobt : ∀ t, ⟪logMap (p t) (z t), logMap (p t) zs⟫ ≤ 0)
    (hc1 : ∀ t, dist (z (t + 1)) (p t) ≤ dist (z t) (p t) / 2)
    (hc2 : ∀ t, ‖η • v t - logMap (z (t + 1)) (z t)‖ ^ 2 ≤
      (((t : ℝ) + 2) ^ 2)⁻¹ * delta κ (5 * R) * dist (z (t + 1)) (z t) ^ 2)
    (hvi : ∀ t, dist (z (t + 1)) zs ≤ 5 * R →
      0 ≤ g t ∧ g t ≤ ⟪-v t, logMap (z (t + 1)) zs⟫) (t : ℕ) :
    dist (z t) zs ^ 2 ≤ 2 * R ^ 2 ∧
      2 * η * ∑ i ∈ Finset.range t, g i + dist (z t) zs ^ 2 ≤ 3 * R ^ 2 := by
  refine inexact_prox_convex (a := fun t => dist (z t) zs ^ 2) (fun t => sq_nonneg _) hη
    (pow_le_pow_left₀ dist_nonneg h0 2) (fun t ht => ?_) t
  obtain ⟨h5, hstep⟩ := rippa_step hL hπ hδ hR ht (hfej t) (hobt t) (hc1 t)
    (by positivity) (hc2 t)
  obtain ⟨hg0, hg⟩ := hvi t h5
  refine ⟨hg0, ?_⟩
  have h1 := mul_le_mul_of_nonneg_left hg (mul_nonneg zero_le_two hη)
  change 2 * η * g t + (1 - (((t : ℝ) + 2) ^ 2)⁻¹) * dist (z (t + 1)) zs ^ 2 ≤
    dist (z t) zs ^ 2
  linarith

/-- **The inexact proximal point method, strongly convex case.** As before, with the tolerance
`η μ / 2` and `g t + (μ/2) d(z (t + 1), zs)² ≤ ⟪-v t, logMap (z (t + 1)) zs⟫`. Then
`2 η g t + (1 + η μ / 2) d(z (t + 1), zs)² ≤ d(z t, zs)²` and
`d(z t, zs)² ≤ d(z 0, zs)² / (1 + η μ / 2) ^ t`. -/
theorem rippa_vi_strongly (hL : CosineLower M κ) {μ : ℝ} (hη : 0 ≤ η) (hμ : 0 ≤ μ)
    (hR : 0 ≤ R) (hπ : 0 < κ → 5 * R * √κ < Real.pi) (hδ : 0 ≤ delta κ (5 * R))
    (h0 : dist (z 0) zs ≤ R) (hfej : ∀ t, dist (p t) (z t) ≤ dist zs (z t))
    (hobt : ∀ t, ⟪logMap (p t) (z t), logMap (p t) zs⟫ ≤ 0)
    (hc1 : ∀ t, dist (z (t + 1)) (p t) ≤ dist (z t) (p t) / 2)
    (hc2 : ∀ t, ‖η • v t - logMap (z (t + 1)) (z t)‖ ^ 2 ≤
      η * μ / 2 * delta κ (5 * R) * dist (z (t + 1)) (z t) ^ 2)
    (hvi : ∀ t, dist (z (t + 1)) zs ≤ 5 * R →
      0 ≤ g t ∧ g t + μ / 2 * dist (z (t + 1)) zs ^ 2 ≤ ⟪-v t, logMap (z (t + 1)) zs⟫)
    (t : ℕ) :
    (0 ≤ g t ∧ 2 * η * g t + (1 + η * μ / 2) * dist (z (t + 1)) zs ^ 2 ≤ dist (z t) zs ^ 2) ∧
      dist (z t) zs ^ 2 ≤ dist (z 0) zs ^ 2 / (1 + η * μ / 2) ^ t := by
  have hq : 0 ≤ η * μ / 2 := by positivity
  refine inexact_prox_linear (a := fun t => dist (z t) zs ^ 2) (fun t => sq_nonneg _) hη hq
    (pow_le_pow_left₀ dist_nonneg h0 2) (fun t ht => ?_) t
  obtain ⟨h5, hstep⟩ := rippa_step hL hπ hδ hR ht (hfej t) (hobt t) (hc1 t) hq (hc2 t)
  obtain ⟨hg0, hg⟩ := hvi t h5
  refine ⟨hg0, ?_⟩
  have h1 := mul_le_mul_of_nonneg_left hg (mul_nonneg zero_le_two hη)
  change 2 * η * g t + (1 + η * μ / 2) * dist (z (t + 1)) zs ^ 2 ≤ dist (z t) zs ^ 2
  nlinarith

/-- **The inexact proximal point method for `κ ≤ 0`, convex case.** For an upper curvature
bound `κ ≤ 0` the exact proximal points and the first criterion are not needed: if
`‖η • v t - logMap (z (t + 1)) (z t)‖² ≤ (t + 2)⁻² d(z (t + 1), z t)²` and
`0 ≤ g t ≤ ⟪-v t, logMap (z (t + 1)) zs⟫` for all `t`, the conclusions of the convex case
hold. -/
theorem rippa_vi_convex_of_nonpos (hL : CosineLower M κ) (hκ : κ ≤ 0) (hη : 0 ≤ η)
    (h0 : dist (z 0) zs ≤ R)
    (hc2 : ∀ t, ‖η • v t - logMap (z (t + 1)) (z t)‖ ^ 2 ≤
      (((t : ℝ) + 2) ^ 2)⁻¹ * dist (z (t + 1)) (z t) ^ 2)
    (hvi : ∀ t, 0 ≤ g t ∧ g t ≤ ⟪-v t, logMap (z (t + 1)) zs⟫) (t : ℕ) :
    dist (z t) zs ^ 2 ≤ 2 * R ^ 2 ∧
      2 * η * ∑ i ∈ Finset.range t, g i + dist (z t) zs ^ 2 ≤ 3 * R ^ 2 := by
  refine inexact_prox_convex (a := fun t => dist (z t) zs ^ 2) (fun t => sq_nonneg _) hη
    (pow_le_pow_left₀ dist_nonneg h0 2) (fun t _ => ?_) t
  have hstep := prox_step_inexact_of_nonpos hL hκ (zs := zs) (by positivity) (hc2 t)
  obtain ⟨hg0, hg⟩ := hvi t
  refine ⟨hg0, ?_⟩
  have h1 := mul_le_mul_of_nonneg_left hg (mul_nonneg zero_le_two hη)
  change 2 * η * g t + (1 - (((t : ℝ) + 2) ^ 2)⁻¹) * dist (z (t + 1)) zs ^ 2 ≤
    dist (z t) zs ^ 2
  linarith

/-- **The inexact proximal point method for `κ ≤ 0`, strongly convex case.** -/
theorem rippa_vi_strongly_of_nonpos (hL : CosineLower M κ) (hκ : κ ≤ 0) {μ : ℝ} (hη : 0 ≤ η)
    (hμ : 0 ≤ μ) (h0 : dist (z 0) zs ≤ R)
    (hc2 : ∀ t, ‖η • v t - logMap (z (t + 1)) (z t)‖ ^ 2 ≤
      η * μ / 2 * dist (z (t + 1)) (z t) ^ 2)
    (hvi : ∀ t, 0 ≤ g t ∧
      g t + μ / 2 * dist (z (t + 1)) zs ^ 2 ≤ ⟪-v t, logMap (z (t + 1)) zs⟫) (t : ℕ) :
    (0 ≤ g t ∧ 2 * η * g t + (1 + η * μ / 2) * dist (z (t + 1)) zs ^ 2 ≤ dist (z t) zs ^ 2) ∧
      dist (z t) zs ^ 2 ≤ dist (z 0) zs ^ 2 / (1 + η * μ / 2) ^ t := by
  have hq : 0 ≤ η * μ / 2 := by positivity
  refine inexact_prox_linear (a := fun t => dist (z t) zs ^ 2) (fun t => sq_nonneg _) hη hq
    (pow_le_pow_left₀ dist_nonneg h0 2) (fun t _ => ?_) t
  have hstep := prox_step_inexact_of_nonpos hL hκ (zs := zs) hq (hc2 t)
  obtain ⟨hg0, hg⟩ := hvi t
  refine ⟨hg0, ?_⟩
  have h1 := mul_le_mul_of_nonneg_left hg (mul_nonneg zero_le_two hη)
  change 2 * η * g t + (1 + η * μ / 2) * dist (z (t + 1)) zs ^ 2 ≤ dist (z t) zs ^ 2
  nlinarith

/-- **A bound against any comparator, for `κ ≤ 0`.** Let the second criterion hold with the
tolerance `(t + 2)⁻²`, let `u` be any point, and let `h t ≤ ⟪-v t, logMap (z (t + 1)) u⟫`; the
numbers `h t` may be negative. If `B` bounds the distances `d(z t, u)`, then
`2 η (h 0 + … + h (t - 1)) + d(z t, u)² ≤ d(z 0, u)² + B²`. -/
theorem rippa_vi_comparator_of_nonpos (hL : CosineLower M κ) (hκ : κ ≤ 0) (hη : 0 ≤ η)
    (hc2 : ∀ t, ‖η • v t - logMap (z (t + 1)) (z t)‖ ^ 2 ≤
      (((t : ℝ) + 2) ^ 2)⁻¹ * dist (z (t + 1)) (z t) ^ 2)
    {u : M} {h : ℕ → ℝ} (hvi : ∀ t, h t ≤ ⟪-v t, logMap (z (t + 1)) u⟫) {B : ℝ}
    (hB : ∀ t, dist (z t) u ≤ B) (t : ℕ) :
    2 * η * ∑ i ∈ Finset.range t, h i + dist (z t) u ^ 2 ≤ dist (z 0) u ^ 2 + B ^ 2 := by
  have hsum : ∀ t, 2 * η * ∑ i ∈ Finset.range t, h i + dist (z t) u ^ 2 ≤
      dist (z 0) u ^ 2 + B ^ 2 * ∑ i ∈ Finset.range t, (((i : ℝ) + 2) ^ 2)⁻¹ := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      have hstep := prox_step_inexact_of_nonpos hL hκ (zs := u) (by positivity) (hc2 t)
      have h1 := mul_le_mul_of_nonneg_left (hvi t) (mul_nonneg zero_le_two hη)
      have h2 : dist (z (t + 1)) u ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ dist_nonneg (hB (t + 1)) 2
      have h3 : (((t : ℝ) + 2) ^ 2)⁻¹ * dist (z (t + 1)) u ^ 2 ≤ (((t : ℝ) + 2) ^ 2)⁻¹ * B ^ 2 :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      nlinarith
  have h1 := hsum t
  have h2 := Lemmata.Riemannian.sum_inv_add_two_sq_le_one t
  nlinarith [sq_nonneg B]

end Abstract

/-! ### The inexact method for minimization -/

section Minimization

variable {κmin κmax : ℝ} {X : Set M} {f : M → ℝ} {zs : M} {η R : ℝ} {z p : ℕ → M}
  {v : ∀ t, T (z (t + 1))}

/-- **Theorem 7 for minimization, convex case.** Let `f` be geodesically convex on a
geodesically convex set `X` that contains the ball of radius `5 R` around a minimizer `zs`. Let
`p t` be the proximal point of `z t`, let `v t` be a subgradient at `z (t + 1)`, and let the
two criteria hold with the tolerance `(t + 2)⁻²`. Then `d(z t, zs)² ≤ 2 R²` and
`2 η ((f(z 1) - f(zs)) + … + (f(z t) - f(zs))) + d(z t, zs)² ≤ 3 R²`. -/
theorem rippa_convex (hU : CosineUpper M κmin) (hL : CosineLower M κmax) (hX : GConvexSet X)
    (hball : Metric.closedBall zs (5 * R) ⊆ X) (hf : GeodesicallyConvexOn X f)
    (hmin : ∀ y ∈ X, f zs ≤ f y) (hη : 0 < η) (hR : 0 ≤ R)
    (hπ : 0 < κmax → 5 * R * √κmax < Real.pi) (hδ : 0 ≤ delta κmax (5 * R))
    (h0 : dist (z 0) zs ≤ R) (hp : ∀ t, IsProximalPoint X f η (z t) (p t))
    (hsub : ∀ t, IsSubgradientOn X f 0 (z (t + 1)) (v t))
    (hc1 : ∀ t, dist (z (t + 1)) (p t) ≤ dist (z t) (p t) / 2)
    (hc2 : ∀ t, ‖η • v t - logMap (z (t + 1)) (z t)‖ ^ 2 ≤
      (((t : ℝ) + 2) ^ 2)⁻¹ * delta κmax (5 * R) * dist (z (t + 1)) (z t) ^ 2) (t : ℕ) :
    dist (z t) zs ^ 2 ≤ 2 * R ^ 2 ∧
      2 * η * ∑ i ∈ Finset.range t, (f (z (i + 1)) - f zs) + dist (z t) zs ^ 2 ≤
        3 * R ^ 2 := by
  have hzs : zs ∈ X := hball (Metric.mem_closedBall_self (by positivity))
  refine rippa_vi_convex hL hη.le hR hπ hδ h0
    (fun t => (hp t).dist_le hη hzs (hmin _ (hp t).1))
    (fun t => inner_le_zero_of_isProximalPoint hU hX hf hzs hmin hη (hp t)) hc1 hc2
    (fun t ht => ?_) t
  have h1 := hsub t zs hzs
  rw [inner_neg_left]
  exact ⟨sub_nonneg.mpr (hmin _ (hball (Metric.mem_closedBall.mpr ht))), by linarith⟩

/-- **Theorem 7 for minimization, the average.** In the same situation, the uniform geodesic
average `z̄` of `z 1, …, z N` satisfies `2 η N (f(z̄) - f(zs)) ≤ 3 R²`. -/
theorem rippa_convex_average (hU : CosineUpper M κmin) (hL : CosineLower M κmax)
    (hX : GConvexSet X) (hball : Metric.closedBall zs (5 * R) ⊆ X)
    (hf : GeodesicallyConvexOn X f) (hmin : ∀ y ∈ X, f zs ≤ f y) (hη : 0 < η) (hR : 0 ≤ R)
    (hπ : 0 < κmax → 5 * R * √κmax < Real.pi) (hδ : 0 ≤ delta κmax (5 * R))
    (h0 : dist (z 0) zs ≤ R) (hp : ∀ t, IsProximalPoint X f η (z t) (p t))
    (hsub : ∀ t, IsSubgradientOn X f 0 (z (t + 1)) (v t))
    (hc1 : ∀ t, dist (z (t + 1)) (p t) ≤ dist (z t) (p t) / 2)
    (hc2 : ∀ t, ‖η • v t - logMap (z (t + 1)) (z t)‖ ^ 2 ≤
      (((t : ℝ) + 2) ^ 2)⁻¹ * delta κmax (5 * R) * dist (z (t + 1)) (z t) ^ 2) {N : ℕ}
    (hN : 0 < N) :
    2 * η * N * (f (geodesicAverage (fun _ => 1) (fun i => z (i + 1)) (N - 1)) - f zs) ≤
      3 * R ^ 2 := by
  have hall := rippa_convex hU hL hX hball hf hmin hη hR hπ hδ h0 hp hsub hc1 hc2
  have hmem : ∀ i, z (i + 1) ∈ X := fun i => by
    apply hball
    rw [Metric.mem_closedBall]
    have h := le_of_sq_le_two_mul_sq hR (hall (i + 1)).1
    linarith
  have hJ := hf.geodesicAverage_uniform_le hX (x := fun i => z (i + 1)) (N - 1)
    (fun i _ => hmem i)
  rw [Nat.sub_add_cancel hN] at hJ
  have hcast : ((N - 1 : ℕ) : ℝ) + 1 = N := by
    have h : ((N - 1 + 1 : ℕ) : ℝ) = N := by rw [Nat.sub_add_cancel hN]
    push_cast at h
    exact h
  rw [hcast] at hJ
  have hsum : (N : ℝ) * (f (geodesicAverage (fun _ => 1) (fun i => z (i + 1)) (N - 1)) - f zs) ≤
      ∑ i ∈ Finset.range N, (f (z (i + 1)) - f zs) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    linarith
  have h1 := (hall N).2
  have h2 := mul_le_mul_of_nonneg_left hsum (mul_pos zero_lt_two hη).le
  nlinarith [sq_nonneg (dist (z N) zs)]

/-- **Theorem 7 for minimization, strongly convex case.** With subgradients of modulus `μ ≥ 0`
on the ball of radius `√2 R` around `zs` and the tolerance `η μ / 2`:
`(1 + η μ / 2) d(z (t + 1), zs)² ≤ d(z t, zs)²` and `d(z t, zs)² ≤ R² / (1 + η μ / 2) ^ t`. -/
theorem rippa_stronglyConvex (hU : CosineUpper M κmin) (hL : CosineLower M κmax)
    (hX : GConvexSet X) (hball : Metric.closedBall zs (5 * R) ⊆ X)
    (hf : GeodesicallyConvexOn X f) (hmin : ∀ y ∈ X, f zs ≤ f y) (hη : 0 < η) (hR : 0 ≤ R)
    {μ : ℝ} (hμ : 0 ≤ μ) (hπ : 0 < κmax → 5 * R * √κmax < Real.pi)
    (hδ : 0 ≤ delta κmax (5 * R)) (h0 : dist (z 0) zs ≤ R)
    (hp : ∀ t, IsProximalPoint X f η (z t) (p t))
    (hsub : ∀ t, IsSubgradientOn (Metric.closedBall zs (√2 * R)) f μ (z (t + 1)) (v t))
    (hc1 : ∀ t, dist (z (t + 1)) (p t) ≤ dist (z t) (p t) / 2)
    (hc2 : ∀ t, ‖η • v t - logMap (z (t + 1)) (z t)‖ ^ 2 ≤
      η * μ / 2 * delta κmax (5 * R) * dist (z (t + 1)) (z t) ^ 2) (t : ℕ) :
    (1 + η * μ / 2) * dist (z (t + 1)) zs ^ 2 ≤ dist (z t) zs ^ 2 ∧
      dist (z t) zs ^ 2 ≤ R ^ 2 / (1 + η * μ / 2) ^ t := by
  have hzs : zs ∈ X := hball (Metric.mem_closedBall_self (by positivity))
  have h := rippa_vi_strongly (g := fun t => f (z (t + 1)) - f zs) hL hη.le hμ hR hπ hδ h0
    (fun t => (hp t).dist_le hη hzs (hmin _ (hp t).1))
    (fun t => inner_le_zero_of_isProximalPoint hU hX hf hzs hmin hη (hp t)) hc1 hc2
    (fun t ht => by
      have h1 := hsub t zs (Metric.mem_closedBall_self (by positivity))
      rw [inner_neg_left]
      exact ⟨sub_nonneg.mpr (hmin _ (hball (Metric.mem_closedBall.mpr ht))), by linarith⟩) t
  obtain ⟨⟨hg0, hstep⟩, hpow⟩ := h
  refine ⟨?_, hpow.trans ?_⟩
  · nlinarith [mul_nonneg hη.le hg0]
  · exact div_le_div_of_nonneg_right (pow_le_pow_left₀ dist_nonneg h0 2)
      (pow_pos (by positivity) t).le

/-- **Theorem 7 for minimization, the number of steps in the strongly convex case.** For
`μ > 0` and `ε > 0`: `d(z t, zs)² ≤ ε` for all `t ≥ (1 + 2 / (η μ)) log (R² / ε)`. -/
theorem rippa_stronglyConvex_complexity (hU : CosineUpper M κmin) (hL : CosineLower M κmax)
    (hX : GConvexSet X) (hball : Metric.closedBall zs (5 * R) ⊆ X)
    (hf : GeodesicallyConvexOn X f) (hmin : ∀ y ∈ X, f zs ≤ f y) (hη : 0 < η) (hR : 0 < R)
    {μ : ℝ} (hμ : 0 < μ) (hπ : 0 < κmax → 5 * R * √κmax < Real.pi)
    (hδ : 0 ≤ delta κmax (5 * R)) (h0 : dist (z 0) zs ≤ R)
    (hp : ∀ t, IsProximalPoint X f η (z t) (p t))
    (hsub : ∀ t, IsSubgradientOn (Metric.closedBall zs (√2 * R)) f μ (z (t + 1)) (v t))
    (hc1 : ∀ t, dist (z (t + 1)) (p t) ≤ dist (z t) (p t) / 2)
    (hc2 : ∀ t, ‖η • v t - logMap (z (t + 1)) (z t)‖ ^ 2 ≤
      η * μ / 2 * delta κmax (5 * R) * dist (z (t + 1)) (z t) ^ 2) {ε : ℝ} (hε : 0 < ε)
    {t : ℕ} (ht : (1 + 2 / (η * μ)) * Real.log (R ^ 2 / ε) ≤ t) :
    dist (z t) zs ^ 2 ≤ ε := by
  have h := (rippa_stronglyConvex hU hL hX hball hf hmin hη hR.le hμ.le hπ hδ h0 hp hsub hc1
    hc2 t).2
  refine h.trans (div_pow_le_of_log_le (q := η * μ / 2) (by positivity) (by positivity) hε ?_)
  have e : 1 + 1 / (η * μ / 2) = 1 + 2 / (η * μ) := by field_simp
  rwa [e]

end Minimization

end Lemmata.RiemannianGD
