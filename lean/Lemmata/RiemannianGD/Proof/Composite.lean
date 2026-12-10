module

public import Lemmata.RiemannianGD.Defs
public import Lemmata.RiemannianGD.Proof.Sequences

@[expose] public section

/-!
# The composite method, and the inexact proximal step for smooth functions

* Composite gradient descent for `F = f + g` (Proposition 5): if `f` is convex and `L`-smooth
  and `F` is strongly geodesically convex with modulus `μ`, one step contracts the gap of `F` by
  `1 - α + α² L / μ` for every `α ∈ [0, 1]`, hence by `1 - min (μ / (4 L)) (1 / 2)`.
* The error of an inexact proximal step for a function with a Lipschitz gradient (Lemma 14): it
  is at most `(η L + max ζ_D (-δ_D))` times the distance to the exact proximal point, and the
  criterion of the inexact proximal point method holds if this distance is small relative to
  the distance from the current point to the exact proximal point.
* The composite method applied to the proximal problem reaches this accuracy after a number of
  steps that does not depend on `L` (Proposition 8).
-/

namespace Lemmata.RiemannianGD

open Lemmata.Riemannian
open scoped RealInnerProductSpace

universe u v

variable {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
  [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T]

/-! ### The composite method -/

section Composite

variable {X : Set M} {f g : M → ℝ} {gf : ∀ x, T x} {L μ : ℝ} {xs : M}

/-- **One step of the composite method.** For every `α ∈ [0, 1]`, the gap of `F = f + g` after
the step is at most `1 - α + α² L / μ` times the gap before. -/
theorem composite_step_aux (hX : GConvexSet X) (hc : GConvexOn X f gf)
    (hs : GSmoothOn X f gf L) (hL : 0 ≤ L)
    (hF : StronglyGeodesicallyConvexOn X (fun y => f y + g y) μ) (hμ : 0 < μ) (hxs : xs ∈ X)
    (hmin : ∀ y ∈ X, f xs + g xs ≤ f y + g y) {x x' : M} (hx : x ∈ X)
    (hstep : IsCompositeStep X gf g L x x') {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    f x' + g x' - (f xs + g xs) ≤
      (1 - α + α ^ 2 * (L / μ)) * (f x + g x - (f xs + g xs)) := by
  obtain ⟨y, hy⟩ : ∃ y, y = geodesic x xs α := ⟨_, rfl⟩
  have hyX : y ∈ X := hy ▸ hX x hx xs hxs α hα
  have h1 := hs x hx x' hstep.1
  have h2 := hstep.2 y hyX
  have h3 := hc x hx y hyX
  have h4 : f y + g y ≤ (1 - α) * (f x + g x) + α * (f xs + g xs) -
      μ / 2 * (α * (1 - α)) * dist x xs ^ 2 := by
    rw [hy]
    exact hF x hx xs hxs α hα
  have h5 : dist x y = α * dist x xs := by rw [hy, dist_left_geodesic x xs hα]
  have h6 : f xs + g xs + μ / 2 * dist xs x ^ 2 ≤ f x + g x :=
    hF.add_le_of_isMinOn hX hxs hmin hx
  obtain ⟨gap, hgap⟩ : ∃ gap, gap = f x + g x - (f xs + g xs) := ⟨_, rfl⟩
  have hd : dist x xs ^ 2 ≤ 2 / μ * gap := by
    rw [dist_comm xs x] at h6
    have e : 2 / μ * gap = gap / (μ / 2) := by field_simp
    rw [e, le_div_iff₀ (by positivity), hgap]
    linarith
  have h7 : L / 2 * (α * dist x xs) ^ 2 ≤ α ^ 2 * (L / μ) * gap := by
    have h8 := mul_le_mul_of_nonneg_left hd (mul_nonneg (by linarith : 0 ≤ L / 2) (sq_nonneg α))
    have e : L / 2 * α ^ 2 * (2 / μ * gap) = α ^ 2 * (L / μ) * gap := by field_simp
    rw [e] at h8
    calc L / 2 * (α * dist x xs) ^ 2 = L / 2 * α ^ 2 * dist x xs ^ 2 := by ring
      _ ≤ _ := h8
  have h9 : 0 ≤ μ / 2 * (α * (1 - α)) * dist x xs ^ 2 :=
    mul_nonneg (mul_nonneg (by linarith) (mul_nonneg hα.1 (sub_nonneg.mpr hα.2))) (sq_nonneg _)
  rw [h5] at h2
  rw [← hgap]
  have e2 : (1 - α + α ^ 2 * (L / μ)) * gap = (1 - α) * gap + α ^ 2 * (L / μ) * gap := by ring
  rw [e2, hgap]
  rw [hgap] at h7
  linarith

/-- **Proposition 5, one step.** A step of the composite method contracts the gap of `F` by the
factor `1 - min (μ / (4 L)) (1 / 2)`. -/
theorem composite_contraction (hX : GConvexSet X) (hc : GConvexOn X f gf)
    (hs : GSmoothOn X f gf L) (hL : 0 < L)
    (hF : StronglyGeodesicallyConvexOn X (fun y => f y + g y) μ) (hμ : 0 < μ) (hxs : xs ∈ X)
    (hmin : ∀ y ∈ X, f xs + g xs ≤ f y + g y) {x x' : M} (hx : x ∈ X)
    (hstep : IsCompositeStep X gf g L x x') :
    f x' + g x' - (f xs + g xs) ≤
      (1 - min (μ / (4 * L)) (1 / 2)) * (f x + g x - (f xs + g xs)) := by
  have hgap : 0 ≤ f x + g x - (f xs + g xs) := sub_nonneg.mpr (hmin x hx)
  rcases le_or_gt μ (2 * L) with h | h
  · have hα : μ / (2 * L) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one (by positivity)).mpr h⟩
    have h1 := composite_step_aux hX hc hs hL.le hF hμ hxs hmin hx hstep hα
    have e : 1 - μ / (2 * L) + (μ / (2 * L)) ^ 2 * (L / μ) = 1 - μ / (4 * L) := by
      field_simp
      ring
    rw [e] at h1
    have hm : min (μ / (4 * L)) (1 / 2) = μ / (4 * L) :=
      min_eq_left (by rw [div_le_iff₀ (by positivity)]; linarith)
    rw [hm]
    exact h1
  · have hα : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have h1 := composite_step_aux hX hc hs hL.le hF hμ hxs hmin hx hstep hα
    have hm : min (μ / (4 * L)) (1 / 2) = 1 / 2 :=
      min_eq_right (by rw [le_div_iff₀ (by positivity)]; linarith)
    have h2 : L / μ ≤ 1 / 2 := by rw [div_le_iff₀ hμ]; linarith
    have e : (1 : ℝ) - 1 + 1 ^ 2 * (L / μ) = L / μ := by ring
    rw [e] at h1
    rw [hm]
    nlinarith

variable {x : ℕ → M}

/-- The points of a run of the composite method lie in the set. -/
theorem composite_mem (hx0 : x 0 ∈ X) (hrun : ∀ t, IsCompositeStep X gf g L (x t) (x (t + 1)))
    (t : ℕ) : x t ∈ X := by
  rcases t with _ | t
  · exact hx0
  · exact (hrun t).1

/-- **Proposition 5.** The gap of `F` after `t` steps of the composite method is at most
`(1 - min (μ / (4 L)) (1 / 2)) ^ t` times the initial gap. -/
theorem composite_rate_aux (hX : GConvexSet X) (hc : GConvexOn X f gf)
    (hs : GSmoothOn X f gf L) (hL : 0 < L)
    (hF : StronglyGeodesicallyConvexOn X (fun y => f y + g y) μ) (hμ : 0 < μ) (hxs : xs ∈ X)
    (hmin : ∀ y ∈ X, f xs + g xs ≤ f y + g y) (hx0 : x 0 ∈ X)
    (hrun : ∀ t, IsCompositeStep X gf g L (x t) (x (t + 1))) (t : ℕ) :
    f (x t) + g (x t) - (f xs + g xs) ≤
      (1 - min (μ / (4 * L)) (1 / 2)) ^ t * (f (x 0) + g (x 0) - (f xs + g xs)) :=
  geometric_bound (a := fun t => f (x t) + g (x t) - (f xs + g xs))
    (fun t => sub_nonneg.mpr (hmin _ (composite_mem hx0 hrun t)))
    (fun t => composite_contraction hX hc hs hL hF hμ hxs hmin (composite_mem hx0 hrun t)
      (hrun t)) t

/-- **Proposition 5, the number of steps.** The gap of `F` is at most `ε` as soon as
`min (μ / (4 L)) (1 / 2) · t ≥ log (gap₀ / ε)`. -/
theorem composite_complexity_aux (hX : GConvexSet X) (hc : GConvexOn X f gf)
    (hs : GSmoothOn X f gf L) (hL : 0 < L)
    (hF : StronglyGeodesicallyConvexOn X (fun y => f y + g y) μ) (hμ : 0 < μ) (hxs : xs ∈ X)
    (hmin : ∀ y ∈ X, f xs + g xs ≤ f y + g y) (hx0 : x 0 ∈ X)
    (hrun : ∀ t, IsCompositeStep X gf g L (x t) (x (t + 1))) {ε : ℝ} (hε : 0 < ε) {t : ℕ}
    (ht : Real.log ((f (x 0) + g (x 0) - (f xs + g xs)) / ε) ≤
      min (μ / (4 * L)) (1 / 2) * t) :
    f (x t) + g (x t) - (f xs + g xs) ≤ ε := by
  have h := composite_rate_aux hX hc hs hL hF hμ hxs hmin hx0 hrun t
  rcases eq_or_lt_of_le (sub_nonneg.mpr (hmin _ hx0)) with h0 | h0
  · rw [← h0, mul_zero] at h
    exact h.trans hε.le
  · exact h.trans (pow_mul_le_of_log_le ((min_le_right _ _).trans (by norm_num)) h0 hε ht)

end Composite

/-! ### The error of an inexact proximal step -/

/-- **Lemma 14, the error.** Let `p` be a stationary point of the proximal problem at `z`,
`η • grad p = logMap p z`, and let the gradient at `z'` differ from the transported gradient at
`p` by at most `L d(z', p)`. If `D` bounds the distances from `z` along the geodesic from `z'`
to `p`, then
`‖η • grad z' - logMap z' z‖ ≤ (η L + max ζ_D (-δ_D)) d(z', p)`. -/
theorem prox_error_le {κmin κmax : ℝ} (hH : HessianBound M κmin κmax) {grad : ∀ x, T x}
    {η L D : ℝ} (hη : 0 ≤ η) {z z' p : M} (hstat : η • grad p = logMap p z)
    (hlip : ‖grad z' - transport p z' (grad p)‖ ≤ L * dist z' p)
    (hD : ∀ t ∈ Set.Icc (0 : ℝ) 1, dist z (geodesic z' p t) ≤ D)
    (hπ : 0 < κmax → D * √κmax < Real.pi) :
    ‖η • grad z' - logMap z' z‖ ≤
      (η * L + max (zeta κmin D) (-delta κmax D)) * dist z' p := by
  have h1 := hH.norm_transport_logMap_sub_le_max z' p z hD hπ
  have e : η • grad z' - logMap z' z =
      η • (grad z' - transport p z' (grad p)) +
        (transport p z' (logMap p z) - logMap z' z) := by
    rw [← hstat, map_smul]
    module
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hη]
  nlinarith [mul_le_mul_of_nonneg_left hlip hη]

/-- **Lemma 14, from distances to the criterion.** If the error `e` of the new point `z'` is at
most `K d(z', p)` and `d(z', p)² ≤ C d(z, p)²` with `C (2 K² + 2 b) ≤ b`, then
`e² ≤ b d(z', z)²`. -/
theorem sq_le_of_dist_sq_le {z z' p : M} {K b C e : ℝ} (he : e ≤ K * dist z' p) (he0 : 0 ≤ e)
    (hC : 0 ≤ C) (hb : 0 ≤ b) (hCK : C * (2 * K ^ 2 + 2 * b) ≤ b)
    (hdist : dist z' p ^ 2 ≤ C * dist z p ^ 2) : e ^ 2 ≤ b * dist z' z ^ 2 := by
  have htri : dist z p ^ 2 ≤ 2 * dist z' z ^ 2 + 2 * dist z' p ^ 2 := by
    have h := dist_triangle z z' p
    rw [dist_comm z z'] at h
    nlinarith [sq_nonneg (dist z' z - dist z' p), dist_nonneg (x := z) (y := p)]
  have h1 : (1 - 2 * C) * dist z' p ^ 2 ≤ 2 * C * dist z' z ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left htri hC]
  have h2 : e ^ 2 ≤ K ^ 2 * dist z' p ^ 2 := by
    have h := pow_le_pow_left₀ he0 he 2
    rwa [mul_pow] at h
  rcases lt_or_ge (2 * C) 1 with hlt | hge
  · have h3 : K ^ 2 * ((1 - 2 * C) * dist z' p ^ 2) ≤ K ^ 2 * (2 * C * dist z' z ^ 2) :=
      mul_le_mul_of_nonneg_left h1 (sq_nonneg K)
    have h4 : 2 * C * K ^ 2 ≤ b * (1 - 2 * C) := by nlinarith
    have h5 : (1 - 2 * C) * (K ^ 2 * dist z' p ^ 2) ≤ (1 - 2 * C) * (b * dist z' z ^ 2) := by
      nlinarith [mul_le_mul_of_nonneg_right h4 (sq_nonneg (dist z' z))]
    have h6 := le_of_mul_le_mul_left h5 (by linarith : 0 < 1 - 2 * C)
    linarith
  · have hK0 : K ^ 2 ≤ 0 := by
      nlinarith [mul_nonneg hb (by linarith : (0 : ℝ) ≤ 2 * C - 1),
        mul_nonneg (sq_nonneg K) (by linarith : (0 : ℝ) ≤ 2 * C - 1)]
    have hK' : K = 0 := pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm hK0 (sq_nonneg K))
    rw [hK', zero_mul] at he
    have he' : e = 0 := le_antisymm he he0
    have e0 : (0 : ℝ) ^ 2 = 0 := by norm_num
    rw [he', e0]
    exact mul_nonneg hb (sq_nonneg _)

/-- **Lemma 14.** In the situation of `prox_error_le`, let `K = η L + max ζ_D (-δ_D)`. If
`d(z', p)² ≤ C d(z, p)²` with `C (2 K² + 2 Δ β) ≤ Δ β`, then the second criterion of the
inexact proximal point method holds, `‖η • grad z' - logMap z' z‖² ≤ Δ β d(z', z)²`; and if
`C ≤ 1/4`, so does the first, `d(z', p) ≤ d(z, p) / 2`. -/
theorem prox_criterion_aux {κmin κmax : ℝ} (hH : HessianBound M κmin κmax) {grad : ∀ x, T x}
    {η L D Δ β C : ℝ} (hη : 0 ≤ η) (hC : 0 ≤ C) (hΔ : 0 ≤ Δ) (hβ : 0 ≤ β)
    {z z' p : M} (hstat : η • grad p = logMap p z)
    (hlip : ‖grad z' - transport p z' (grad p)‖ ≤ L * dist z' p)
    (hD : ∀ t ∈ Set.Icc (0 : ℝ) 1, dist z (geodesic z' p t) ≤ D)
    (hπ : 0 < κmax → D * √κmax < Real.pi)
    (hCK : C * (2 * (η * L + max (zeta κmin D) (-delta κmax D)) ^ 2 + 2 * (Δ * β)) ≤ Δ * β)
    (hdist : dist z' p ^ 2 ≤ C * dist z p ^ 2) :
    ‖η • grad z' - logMap z' z‖ ^ 2 ≤ Δ * β * dist z' z ^ 2 ∧
      (C ≤ 1 / 4 → dist z' p ≤ dist z p / 2) := by
  refine ⟨sq_le_of_dist_sq_le (prox_error_le hH hη hstat hlip hD hπ) (norm_nonneg _) hC
    (mul_nonneg hΔ hβ) hCK hdist, fun hC4 => ?_⟩
  have h1 : dist z' p ^ 2 ≤ (dist z p / 2) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hC4 (sq_nonneg (dist z p))]
  exact (abs_le_of_sq_le_sq' h1 (by positivity)).2

/-! ### The composite method for the proximal problem -/

section CompositeProx

variable {κ : ℝ} {X : Set M} {f : M → ℝ} {gf : ∀ x, T x} {L D : ℝ} {z p : M} {y : ℕ → M}

/-- **Proposition 8, composite gradient descent.** Let `f` be convex and `L`-smooth on the
geodesically convex set `X`, let `p` minimize `f + (L/2) d(·, z)²` over `X` with
`gf p = L • logMap p z`, and let `δ = δ_D > 0`, where `D` bounds the distances from `z` along
the geodesics between points of `X`. The composite method for `f` and `g = (L/2) d(·, z)²`,
started at `z`, satisfies `d(y s, p)² ≤ (2/δ) (1 - δ/4)^s d(z, p)²`. -/
theorem composite_prox_aux (hLow : CosineLower M κ) (hX : GConvexSet X) (hL : 0 < L)
    (hc : GConvexOn X f gf) (hs : GSmoothOn X f gf L) (hz : z ∈ X) (hp : p ∈ X)
    (hD : ∀ a ∈ X, ∀ b ∈ X, ∀ t ∈ Set.Icc (0 : ℝ) 1, dist z (geodesic a b t) ≤ D)
    (hπ : 0 < κ → D * √κ < Real.pi) (hδ : 0 < delta κ D)
    (hpmin : ∀ w ∈ X, f p + L * (dist p z ^ 2 / 2) ≤ f w + L * (dist w z ^ 2 / 2))
    (hstat : gf p = L • logMap p z) (hy0 : y 0 = z)
    (hrun : ∀ s, IsCompositeStep X gf (fun w => L * (dist w z ^ 2 / 2)) L (y s) (y (s + 1)))
    (s : ℕ) :
    dist (y s) p ^ 2 ≤ 2 / delta κ D * (1 - delta κ D / 4) ^ s * dist z p ^ 2 := by
  have hD0 : 0 ≤ D := bound_nonneg (hD z hz z hz)
  have hδ1 : delta κ D ≤ 1 := delta_le_one κ hD0 hπ
  obtain ⟨μ, hμdef⟩ : ∃ μ, μ = L * delta κ D := ⟨_, rfl⟩
  have hμ : 0 < μ := hμdef ▸ mul_pos hL hδ
  have hF : StronglyGeodesicallyConvexOn X (fun x => f x + L * (dist x z ^ 2 / 2)) μ := by
    have h := ((gConvexOn_iff.mp hc).add
      ((hLow.stronglyGConvexOn_sqDist z hD hπ).smul hL.le)).stronglyGeodesicallyConvexOn hX
    rwa [zero_add, ← hμdef] at h
  have hy0X : y 0 ∈ X := hy0 ▸ hz
  have hrate : f (y s) + L * (dist (y s) z ^ 2 / 2) - (f p + L * (dist p z ^ 2 / 2)) ≤
      (1 - min (μ / (4 * L)) (1 / 2)) ^ s *
        (f (y 0) + L * (dist (y 0) z ^ 2 / 2) - (f p + L * (dist p z ^ 2 / 2))) :=
    composite_rate_aux hX hc hs hL hF hμ hp hpmin hy0X hrun s
  have hq : min (μ / (4 * L)) (1 / 2) = delta κ D / 4 := by
    have e : μ / (4 * L) = delta κ D / 4 := by
      rw [hμdef]
      field_simp
    rw [e]
    exact min_eq_left (by linarith)
  rw [hq, hy0] at hrate
  have hgrow : f p + L * (dist p z ^ 2 / 2) + μ / 2 * dist p (y s) ^ 2 ≤
      f (y s) + L * (dist (y s) z ^ 2 / 2) :=
    hF.add_le_of_isMinOn hX hp hpmin (composite_mem hy0X hrun s)
  have hinit : f z + L * (dist z z ^ 2 / 2) - (f p + L * (dist p z ^ 2 / 2)) ≤
      L * dist z p ^ 2 := by
    have h1 := hs p hp z hz
    rw [hstat, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_logMap] at h1
    rw [dist_self, dist_comm z p]
    linarith
  have hq0 : 0 ≤ (1 - delta κ D / 4) ^ s := pow_nonneg (by linarith) s
  have h1 : μ / 2 * dist (y s) p ^ 2 ≤ (1 - delta κ D / 4) ^ s * (L * dist z p ^ 2) := by
    have h2 := mul_le_mul_of_nonneg_left hinit hq0
    rw [dist_comm p (y s)] at hgrow
    linarith
  have e : 2 / delta κ D * (1 - delta κ D / 4) ^ s * dist z p ^ 2 =
      (1 - delta κ D / 4) ^ s * (L * dist z p ^ 2) / (μ / 2) := by
    rw [hμdef]
    field_simp
  rw [e, le_div_iff₀ (by positivity)]
  linarith

/-- **Proposition 8, the number of steps.** In the same situation, `d(y s, p)² ≤ C d(z, p)²` as
soon as `(δ/4) s ≥ log (2 / (δ C))`. -/
theorem composite_prox_steps (hLow : CosineLower M κ) (hX : GConvexSet X) (hL : 0 < L)
    (hc : GConvexOn X f gf) (hs : GSmoothOn X f gf L) (hz : z ∈ X) (hp : p ∈ X)
    (hD : ∀ a ∈ X, ∀ b ∈ X, ∀ t ∈ Set.Icc (0 : ℝ) 1, dist z (geodesic a b t) ≤ D)
    (hπ : 0 < κ → D * √κ < Real.pi) (hδ : 0 < delta κ D)
    (hpmin : ∀ w ∈ X, f p + L * (dist p z ^ 2 / 2) ≤ f w + L * (dist w z ^ 2 / 2))
    (hstat : gf p = L • logMap p z) (hy0 : y 0 = z)
    (hrun : ∀ s, IsCompositeStep X gf (fun w => L * (dist w z ^ 2 / 2)) L (y s) (y (s + 1)))
    {C : ℝ} (hC : 0 < C) {s : ℕ} (hs' : Real.log (2 / delta κ D / C) ≤ delta κ D / 4 * s) :
    dist (y s) p ^ 2 ≤ C * dist z p ^ 2 := by
  have h := composite_prox_aux hLow hX hL hc hs hz hp hD hπ hδ hpmin hstat hy0 hrun s
  have hD0 : 0 ≤ D := bound_nonneg (hD z hz z hz)
  have hδ1 : delta κ D ≤ 1 := delta_le_one κ hD0 hπ
  have h1 := pow_mul_le_of_log_le (q := delta κ D / 4) (by linarith)
    (by positivity : 0 < 2 / delta κ D) hC hs'
  have h2 : 2 / delta κ D * (1 - delta κ D / 4) ^ s * dist z p ^ 2 ≤ C * dist z p ^ 2 := by
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    rw [mul_comm]
    exact h1
  exact h.trans h2

/-- **Proposition 8, composite gradient descent implements the criteria.** In the situation of
`composite_prox_aux`, let the Hessian bound hold and let the gradient of `f` be `L`-Lipschitz on
`X`, which makes `f` an `L`-smooth function. Let `0 < C ≤ 1/4` with
`C (2 (1 + ζ_D)² + 2 Δ β) ≤ Δ β`. After `s` steps with `(δ_D / 4) s ≥ log (2 / (δ_D C))`, the
point `y s` satisfies both criteria of the inexact proximal point method for the step from `z`
with `η = 1 / L`. -/
theorem composite_implements_aux {κmin : ℝ} (hLow : CosineLower M κ)
    (hH : HessianBound M κmin κ) (hX : GConvexSet X) (hL : 0 < L) (hc : GConvexOn X f gf)
    (hlip : GLipschitzGradOn X gf L) (hz : z ∈ X) (hp : p ∈ X)
    (hD : ∀ a ∈ X, ∀ b ∈ X, ∀ t ∈ Set.Icc (0 : ℝ) 1, dist z (geodesic a b t) ≤ D)
    (hπ : 0 < κ → D * √κ < Real.pi) (hδ : 0 < delta κ D)
    (hpmin : ∀ w ∈ X, f p + L * (dist p z ^ 2 / 2) ≤ f w + L * (dist w z ^ 2 / 2))
    (hstat : gf p = L • logMap p z) (hy0 : y 0 = z)
    (hrun : ∀ s, IsCompositeStep X gf (fun w => L * (dist w z ^ 2 / 2)) L (y s) (y (s + 1)))
    {C Δ β : ℝ} (hC : 0 < C) (hC4 : C ≤ 1 / 4) (hΔ : 0 ≤ Δ) (hβ : 0 ≤ β)
    (hCK : C * (2 * (1 + zeta κmin D) ^ 2 + 2 * (Δ * β)) ≤ Δ * β) {s : ℕ}
    (hs' : Real.log (2 / delta κ D / C) ≤ delta κ D / 4 * s) :
    dist (y s) p ≤ dist z p / 2 ∧
      ‖(1 / L) • gf (y s) - logMap (y s) z‖ ^ 2 ≤ Δ * β * dist (y s) z ^ 2 := by
  have hs : GSmoothOn X f gf L := hlip.gSmoothOn (gConvexOn_iff.mp hc) hX
  have hdist := composite_prox_steps hLow hX hL hc hs hz hp hD hπ hδ hpmin hstat hy0 hrun hC hs'
  have hyX : y s ∈ X := composite_mem (hy0 ▸ hz) hrun s
  have hD0 : 0 ≤ D := bound_nonneg (hD z hz z hz)
  have hmax : max (zeta κmin D) (-delta κ D) = zeta κmin D :=
    max_eq_left (by linarith [zeta_pos κmin hD0])
  have hstat' : (1 / L) • gf p = logMap p z := by
    rw [hstat, smul_smul, one_div, inv_mul_cancel₀ hL.ne', one_smul]
  have hK : C * (2 * (1 / L * L + max (zeta κmin D) (-delta κ D)) ^ 2 + 2 * (Δ * β)) ≤
      Δ * β := by
    rw [hmax, one_div, inv_mul_cancel₀ hL.ne']
    exact hCK
  have h := prox_criterion_aux hH (grad := gf) (one_div_nonneg.mpr hL.le) hC.le hΔ hβ hstat'
    (hlip (y s) hyX p hp) (hD (y s) hyX p hp) hπ hK hdist
  exact ⟨h.2 hC4, h.1⟩

end CompositeProx

end Lemmata.RiemannianGD
