module

public import Lemmata.RiemannianGD.Defs

@[expose] public section

/-!
# The Moreau envelope

For a point `x` with a proximal point `p`, the Moreau envelope is `f(p) + d(p, x)² / (2η)`.

* Theorem 11: with the field `g(x) = -η⁻¹ • logMap x (prox x)`, the envelope satisfies the
  smoothness inequality with the constant `ζ_{d(x, prox x)} / η`. The proof uses the upper
  cosine inequality only.
* For an upper curvature bound `κ ≤ 0`, the field `g` is Lipschitz with the constant
  `(1 + ζ_D) / η`, and it is the gradient of the envelope in the sense of a two-sided
  first-order bound (Lemma 10 in a quantitative form).
* The proximal point method is gradient descent on the envelope with step size `η`.
-/

namespace Lemmata.RiemannianGD

open Lemmata.Riemannian
open scoped RealInnerProductSpace

universe u v

variable {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
  [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T]

variable {X : Set M} {f : M → ℝ} {η : ℝ}

omit [∀ x, NormedAddCommGroup (T x)] [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] in
/-- The Moreau envelope at a point with a proximal point is the value there. -/
theorem moreauEnvelope_eq {x p : M} (hp : IsProximalPoint X f η x p) :
    moreauEnvelope X f η x = f p + dist p x ^ 2 / (2 * η) := by
  have : Nonempty X := ⟨⟨p, hp.1⟩⟩
  refine le_antisymm ?_ (le_ciInf fun z => hp.2 z z.2)
  exact ciInf_le ⟨f p + dist p x ^ 2 / (2 * η), by
    rintro _ ⟨z, rfl⟩
    exact hp.2 z z.2⟩ (⟨p, hp.1⟩ : X)

omit [∀ x, NormedAddCommGroup (T x)] [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] in
/-- The envelope at `y` is at most the value of the proximal problem of `y` at any point of the
set. -/
theorem moreauEnvelope_le {y q : M} (hq : IsProximalPoint X f η y q) {z : M} (hz : z ∈ X) :
    moreauEnvelope X f η y ≤ f z + dist z y ^ 2 / (2 * η) := by
  rw [moreauEnvelope_eq hq]
  exact hq.2 z hz

/-- **Theorem 11.** Under the upper cosine inequality, for points `x`, `y` with proximal points
`p`, `q`:
`M(y) ≤ M(x) + ⟪-η⁻¹ • logMap x p, logMap x y⟫ + (ζ_{d(x,p)} / (2η)) d(x, y)²`. -/
theorem moreau_smooth_aux {κ : ℝ} (hU : CosineUpper M κ) (hη : 0 < η) {x y p q : M}
    (hp : IsProximalPoint X f η x p) (hq : IsProximalPoint X f η y q) :
    moreauEnvelope X f η y ≤ moreauEnvelope X f η x + ⟪-(η⁻¹ • logMap x p), logMap x y⟫ +
      zeta κ (dist x p) / (2 * η) * dist x y ^ 2 := by
  have h1 := moreauEnvelope_le hq hp.1
  have h2 := hU x y p
  rw [moreauEnvelope_eq hp, inner_neg_left, real_inner_smul_left, real_inner_comm]
  rw [dist_comm p y, dist_comm p x] at *
  have h3 : dist y p ^ 2 / (2 * η) ≤
      (zeta κ (dist x p) * dist x y ^ 2 + dist x p ^ 2 - 2 * ⟪logMap x y, logMap x p⟫) /
        (2 * η) := by
    rw [div_le_div_iff_of_pos_right (by positivity)]
    linarith
  have e : (zeta κ (dist x p) * dist x y ^ 2 + dist x p ^ 2 - 2 * ⟪logMap x y, logMap x p⟫) /
      (2 * η) = dist x p ^ 2 / (2 * η) - η⁻¹ * ⟪logMap x y, logMap x p⟫ +
        zeta κ (dist x p) / (2 * η) * dist x y ^ 2 := by
    field_simp
    ring
  rw [e] at h3
  linarith

/-- **Theorem 11, on a set.** If every point `x` of `X'` has the proximal point `prox x`, at
distance at most `D`, the envelope is `(ζ_D / η)`-smooth on `X'` with the field
`-η⁻¹ • logMap x (prox x)`. -/
theorem moreau_gSmoothOn {κ : ℝ} (hU : CosineUpper M κ) (hη : 0 < η) {X' : Set M}
    {prox : M → M} (hprox : ∀ x ∈ X', IsProximalPoint X f η x (prox x)) {D : ℝ}
    (hD : ∀ x ∈ X', dist x (prox x) ≤ D) :
    GSmoothOn X' (moreauEnvelope X f η) (fun x => -(η⁻¹ • logMap x (prox x)))
      (zeta κ D / η) := fun x hx y hy => by
  have h := moreau_smooth_aux hU hη (hprox x hx) (hprox y hy)
  have hz := zeta_mono κ dist_nonneg (hD x hx)
  have h1 : zeta κ (dist x (prox x)) / (2 * η) * dist x y ^ 2 ≤
      zeta κ D / η / 2 * dist x y ^ 2 := by
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    rw [div_div, mul_comm η 2]
    exact div_le_div_of_nonneg_right hz (by positivity)
  linarith

section Nonpositive

variable {κmin κmax : ℝ}

/-- **The gradient of the envelope is Lipschitz**, for `κmax ≤ 0`: for points `x`, `y` with
proximal points `p`, `q` and `D ≥ d(x, q), d(y, q)`,
`‖η⁻¹ • logMap x p - transport y x (η⁻¹ • logMap y q)‖ ≤ ((1 + ζ_D) / η) d(x, y)`. -/
theorem moreau_grad_lipschitz_aux (hU : CosineUpper M κmin) (hL : CosineLower M κmax)
    (hH : HessianBound M κmin κmax) (hκ : κmax ≤ 0) (hX : GConvexSet X)
    (hf : GeodesicallyConvexOn X f) (hη : 0 < η) {x y p q : M}
    (hp : IsProximalPoint X f η x p) (hq : IsProximalPoint X f η y q) {D : ℝ}
    (hDx : dist x q ≤ D) (hDy : dist y q ≤ D) :
    ‖η⁻¹ • logMap x p - transport y x (η⁻¹ • logMap y q)‖ ≤
      (1 + zeta κmin D) / η * dist x y := by
  have h1 : ‖transport y x (logMap y q) - logMap x q‖ ≤ zeta κmin D * dist x y := by
    refine hH.norm_transport_logMap_sub_le hκ x y q fun t ht => ?_
    refine (hL.dist_geodesic_le_max hκ x y q ht).trans (max_le ?_ ?_)
    · rwa [dist_comm]
    · rwa [dist_comm]
  have h2 : ‖logMap x q - logMap x p‖ ≤ dist x y := by
    refine (hL.norm_logMap_sub_le hκ x q p).trans ?_
    rw [dist_comm]
    exact hp.dist_le_dist hU hL hκ hX hf hη hq
  have e : η⁻¹ • logMap x p - transport y x (η⁻¹ • logMap y q) =
      -(η⁻¹ • ((transport y x (logMap y q) - logMap x q) + (logMap x q - logMap x p))) := by
    rw [map_smul]
    module
  rw [e, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hη)]
  have h3 := norm_add_le (transport y x (logMap y q) - logMap x q) (logMap x q - logMap x p)
  have h4 : η⁻¹ * ‖transport y x (logMap y q) - logMap x q + (logMap x q - logMap x p)‖ ≤
      η⁻¹ * ((1 + zeta κmin D) * dist x y) :=
    mul_le_mul_of_nonneg_left (by linarith) (inv_pos.mpr hη).le
  have e2 : η⁻¹ * ((1 + zeta κmin D) * dist x y) = (1 + zeta κmin D) / η * dist x y := by
    field_simp
  rwa [e2] at h4

/-- **The gradient of the envelope** (Lemma 10 in a quantitative form), for `κmax ≤ 0`: for
points `x`, `y` with proximal points `p`, `q` and `D ≥ d(x, p), d(x, q), d(y, q)`,
`|M(y) - M(x) - ⟪-η⁻¹ • logMap x p, logMap x y⟫| ≤ ((3 ζ_D + 2) / (2η)) d(x, y)²`. -/
theorem moreau_gradient_aux (hU : CosineUpper M κmin) (hL : CosineLower M κmax)
    (hH : HessianBound M κmin κmax) (hκ : κmax ≤ 0) (hX : GConvexSet X)
    (hf : GeodesicallyConvexOn X f) (hη : 0 < η) {x y p q : M}
    (hp : IsProximalPoint X f η x p) (hq : IsProximalPoint X f η y q) {D : ℝ}
    (hDp : dist x p ≤ D) (hDx : dist x q ≤ D) (hDy : dist y q ≤ D) :
    |moreauEnvelope X f η y - moreauEnvelope X f η x - ⟪-(η⁻¹ • logMap x p), logMap x y⟫| ≤
      (3 * zeta κmin D + 2) / (2 * η) * dist x y ^ 2 := by
  have hD0 : 0 ≤ D := dist_nonneg.trans hDp
  have hz1 := one_le_zeta κmin hD0
  have hup := moreau_smooth_aux hU hη hp hq
  have hlow := moreau_smooth_aux hU hη hq hp
  have hzp := zeta_mono κmin dist_nonneg hDp
  have hzq := zeta_mono κmin dist_nonneg hDy
  have hlip := moreau_grad_lipschitz_aux hU hL hH hκ hX hf hη hp hq hDx hDy
  -- the inner product at `y`, moved to `x`
  have e1 : ⟪-(η⁻¹ • logMap y q), logMap y x⟫ =
      ⟪transport y x (η⁻¹ • logMap y q), logMap x y⟫ := by
    rw [inner_transport, transport_logMap, inner_neg_right, inner_neg_left]
  have e2 : ⟪transport y x (η⁻¹ • logMap y q), logMap x y⟫ =
      ⟪η⁻¹ • logMap x p, logMap x y⟫ -
        ⟪η⁻¹ • logMap x p - transport y x (η⁻¹ • logMap y q), logMap x y⟫ := by
    rw [inner_sub_left]
    ring
  have h5 : |⟪η⁻¹ • logMap x p - transport y x (η⁻¹ • logMap y q), logMap x y⟫| ≤
      (1 + zeta κmin D) / η * dist x y * dist x y := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [norm_logMap]
    exact mul_le_mul_of_nonneg_right hlip dist_nonneg
  rw [e1, e2, dist_comm y x] at hlow
  rw [inner_neg_left] at hup ⊢
  have hd2 : 0 ≤ dist x y ^ 2 := sq_nonneg _
  have c1 : zeta κmin (dist x p) / (2 * η) * dist x y ^ 2 ≤
      zeta κmin D / (2 * η) * dist x y ^ 2 :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hzp (by positivity)) hd2
  have c2 : zeta κmin (dist y q) / (2 * η) * dist x y ^ 2 ≤
      zeta κmin D / (2 * η) * dist x y ^ 2 :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hzq (by positivity)) hd2
  have e3 : (3 * zeta κmin D + 2) / (2 * η) * dist x y ^ 2 =
      zeta κmin D / (2 * η) * dist x y ^ 2 + (1 + zeta κmin D) / η * dist x y * dist x y := by
    field_simp
    ring
  have c3 : zeta κmin D / (2 * η) * dist x y ^ 2 ≤
      (3 * zeta κmin D + 2) / (2 * η) * dist x y ^ 2 := by
    rw [e3]
    have : 0 ≤ (1 + zeta κmin D) / η * dist x y * dist x y :=
      mul_nonneg (mul_nonneg (div_nonneg (by linarith) hη.le) dist_nonneg) dist_nonneg
    linarith
  rw [abs_le]
  have h6 := abs_le.mp h5
  constructor
  · rw [e3]
    linarith [h6.2]
  · linarith

end Nonpositive

/-- **The proximal point method is gradient descent on the envelope.** A sequence is a run of
gradient descent with step size `η ≠ 0` for the field `-η⁻¹ • logMap x (prox x)` if and only if
`z (t + 1) = prox (z t)` for all `t`. -/
theorem isRGDRun_moreau_iff (hη : η ≠ 0) (prox : M → M) (z : ℕ → M) :
    IsRGDRun (fun x => -(η⁻¹ • logMap x (prox x))) η z ↔ ∀ t, z (t + 1) = prox (z t) := by
  have e : ∀ t, -(η • -(η⁻¹ • logMap (z t) (prox (z t)))) = logMap (z t) (prox (z t)) :=
    fun t => by
      rw [smul_neg, neg_neg, smul_smul, mul_inv_cancel₀ hη, one_smul]
  constructor
  · intro h t
    have h1 := h t
    rw [e t] at h1
    exact logMap_injective (z t) h1
  · intro h t
    rw [e t, h t]

end Lemmata.RiemannianGD
