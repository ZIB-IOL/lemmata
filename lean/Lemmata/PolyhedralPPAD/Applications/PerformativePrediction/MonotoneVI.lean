module

public import Mathlib

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Monotone variational inequalities: the analytic core of `lem:monotone`

Manuscript: Appendix `app:algorithms`, Lemma `lem:monotone` and its proof, and the norm
conversion `‖F(x) − F(y)‖₂ ≤ b₀‖·‖_* ≤ b₀²K‖x − y‖₂` in the proof of `thm:perfupper`.

This file proves the *existence* of the point that `lem:monotone` computes, by the same
regularization and projection map as the manuscript. See `OracleInstance.lean` for bit costs.

* `exists_proj`, `proj_nonexp_cvx`: Euclidean projection onto a nonempty complete convex set and
  its nonexpansiveness;
* `proj_step_sq`: for a `μ`-strongly monotone, `K`-Lipschitz `G` and `λ = μ/K²` the map
  `S(x) = Π(x − λG(x))` satisfies `‖S(x) − S(y)‖² ≤ (1 − μ²/K²)‖x − y‖²`
  (the factor `1 − 2λμ + λ²K²` of the manuscript);
* `exists_vi_strong`: a fixed point of `S` (Banach) solves the variational inequality of `G`
  exactly;
* `exists_vi_monotone`: regularizing a monotone Lipschitz field by `μ(x − c)` gives, for every
  `η > 0`, a point with `max_{u∈X} ⟨F(x), x − u⟩ ≤ η` (Euclidean `lem:monotone`, existence);
* `rep`, `rep_apply`, `rep_norm_le`, `rep_lip`: the Euclidean representative of a dual vector
  in a chart `e : E ≃L W` with `‖v‖ ≤ b₀‖e v‖₂`, and `‖rep f‖₂ ≤ b₀‖f‖_*`, giving the Lipschitz
  constant `b₀²K`;
* `exists_vi_dual`: the general-norm form, for `F : E → E^*` monotone and `K`-Lipschitz into the
  dual norm;
* `exists_vi_findim`: the same for any finite-dimensional normed space (a chart always exists).
-/

namespace Lemmata.PolyhedralPPAD.Performative

open Set
open scoped RealInnerProductSpace

section Hilbert

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- Euclidean projection onto a nonempty complete convex set, by its variational
characterization. -/
lemma exists_proj {X : Set W} (hne : X.Nonempty) (hc : IsComplete X) (hX : Convex ℝ X) :
    ∃ P : W → W, ∀ a, P a ∈ X ∧ ∀ w ∈ X, ⟪a - P a, w - P a⟫ ≤ 0 := by
  choose P hP hmin using exists_norm_eq_iInf_of_complete_convex hne hc hX
  exact ⟨P, fun a => ⟨hP a, (norm_eq_iInf_iff_real_inner_le_zero hX (hP a)).1 (hmin a)⟩⟩

/-- The projection is nonexpansive. -/
lemma proj_nonexp_cvx {X : Set W} {P : W → W}
    (hP : ∀ a, P a ∈ X ∧ ∀ w ∈ X, ⟪a - P a, w - P a⟫ ≤ 0) (a b : W) :
    ‖P a - P b‖ ≤ ‖a - b‖ := by
  have h1 := (hP a).2 _ (hP b).1
  have h2 := (hP b).2 _ (hP a).1
  set d := P a - P b
  have e1 : P b - P a = -d := by simp [d]
  rw [e1, inner_neg_right] at h1
  have key : ‖d‖ ^ 2 ≤ ⟪a - b, d⟫ := by
    have e : ⟪a - b, d⟫ = ⟪a - P a, d⟫ - ⟪b - P b, d⟫ + ⟪d, d⟫ := by
      rw [← inner_sub_left, ← inner_add_left]; congr 1; simp only [d]; abel
    rw [e, real_inner_self_eq_norm_sq]; linarith
  have hc := real_inner_le_norm (a - b) d
  rcases (norm_nonneg d).eq_or_lt with h0 | h0
  · rw [← h0]; exact norm_nonneg _
  · nlinarith

/-- The contraction estimate for the projected step. -/
lemma proj_step_sq {X : Set W} {P : W → W}
    (hP : ∀ a, P a ∈ X ∧ ∀ w ∈ X, ⟪a - P a, w - P a⟫ ≤ 0) {G : W → W} {μ K : ℝ}
    (hμ : 0 ≤ μ) (hK : 0 < K)
    (hmono : ∀ x ∈ X, ∀ y ∈ X, μ * ‖x - y‖ ^ 2 ≤ ⟪G x - G y, x - y⟫)
    (hlip : ∀ x ∈ X, ∀ y ∈ X, ‖G x - G y‖ ≤ K * ‖x - y‖) {x y : W} (hx : x ∈ X) (hy : y ∈ X) :
    ‖P (x - (μ / K ^ 2) • G x) - P (y - (μ / K ^ 2) • G y)‖ ^ 2
      ≤ (1 - μ ^ 2 / K ^ 2) * ‖x - y‖ ^ 2 := by
  set l := μ / K ^ 2
  have hn := proj_nonexp_cvx hP (x - l • G x) (y - l • G y)
  have e : x - l • G x - (y - l • G y) = (x - y) - l • (G x - G y) := by
    rw [smul_sub]; abel
  rw [e] at hn
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hn 2
  refine hsq.trans ?_
  rw [norm_sub_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    real_inner_comm]
  have hm := hmono x hx y hy
  have hl := pow_le_pow_left₀ (norm_nonneg _) (hlip x hx y hy) 2
  have hK2 : 0 < K ^ 2 := by positivity
  have hl0 : l ^ 2 * ‖G x - G y‖ ^ 2 ≤ l ^ 2 * (K * ‖x - y‖) ^ 2 :=
    mul_le_mul_of_nonneg_left hl (sq_nonneg _)
  have e2 : l ^ 2 * (K * ‖x - y‖) ^ 2 = μ * l * ‖x - y‖ ^ 2 := by
    simp only [l]; field_simp
  have e3 : (1 - μ ^ 2 / K ^ 2) * ‖x - y‖ ^ 2
      = ‖x - y‖ ^ 2 - 2 * (l * (μ * ‖x - y‖ ^ 2)) + μ * l * ‖x - y‖ ^ 2 := by
    simp only [l]; field_simp; ring
  rw [e3]
  have hl0' : 0 ≤ l := div_nonneg hμ hK2.le
  nlinarith [mul_le_mul_of_nonneg_left hm hl0']

omit [InnerProductSpace ℝ W] in
/-- Banach's fixed point theorem on a complete set, with a real contraction constant. -/
lemma exists_fixed_of_contr {X : Set W} (hne : X.Nonempty) (hc : IsComplete X) {S : W → W}
    (hS : MapsTo S X X) {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1)
    (hcontr : ∀ x ∈ X, ∀ y ∈ X, ‖S x - S y‖ ≤ k * ‖x - y‖) : ∃ z ∈ X, S z = z := by
  obtain ⟨x0, hx0⟩ := hne
  have hC : ContractingWith ⟨k, hk0⟩ (hS.restrict S X X) := by
    refine ⟨by exact_mod_cast hk1, LipschitzWith.of_dist_le_mul fun a b => ?_⟩
    simp only [Subtype.dist_eq, MapsTo.val_restrict_apply, dist_eq_norm]
    exact hcontr a a.2 b b.2
  obtain ⟨z, hz, hfix, -⟩ := hC.exists_fixedPoint' hc hS hx0 (edist_ne_top _ _)
  exact ⟨z, hz, hfix⟩

/-- **Strongly monotone variational inequalities have exact solutions** (fixed point of the
projected step). -/
theorem exists_vi_strong {X : Set W} (hne : X.Nonempty) (hc : IsComplete X) (hX : Convex ℝ X)
    {G : W → W} {μ K : ℝ} (hμ : 0 < μ) (hK : 0 < K)
    (hmono : ∀ x ∈ X, ∀ y ∈ X, μ * ‖x - y‖ ^ 2 ≤ ⟪G x - G y, x - y⟫)
    (hlip : ∀ x ∈ X, ∀ y ∈ X, ‖G x - G y‖ ≤ K * ‖x - y‖) :
    ∃ z ∈ X, ∀ u ∈ X, 0 ≤ ⟪G z, u - z⟫ := by
  obtain ⟨P, hP⟩ := exists_proj hne hc hX
  -- replace `K` by `K' = max K μ ≥ μ`, still a Lipschitz constant
  set K' := max K μ
  have hK' : 0 < K' := lt_max_of_lt_left hK
  have hlip' : ∀ x ∈ X, ∀ y ∈ X, ‖G x - G y‖ ≤ K' * ‖x - y‖ := fun x hx y hy =>
    (hlip x hx y hy).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  set q := 1 - μ ^ 2 / K' ^ 2
  have hq0 : 0 ≤ q := by
    have : μ ^ 2 ≤ K' ^ 2 := pow_le_pow_left₀ hμ.le (le_max_right _ _) 2
    have : μ ^ 2 / K' ^ 2 ≤ 1 := (div_le_one (by positivity)).2 this
    simp only [q]; linarith
  have hq1 : q < 1 := by simp only [q]; have : 0 < μ ^ 2 / K' ^ 2 := by positivity
                         linarith
  set k := (1 + q) / 2
  have hk0 : 0 ≤ k := by positivity
  have hk1 : k < 1 := by simp only [k]; linarith
  have hkq : q ≤ k ^ 2 := by simp only [k]; nlinarith [sq_nonneg (1 - q)]
  set S : W → W := fun x => P (x - (μ / K' ^ 2) • G x)
  have hS : MapsTo S X X := fun x _ => (hP _).1
  have hcontr : ∀ x ∈ X, ∀ y ∈ X, ‖S x - S y‖ ≤ k * ‖x - y‖ := by
    intro x hx y hy
    have h1 := proj_step_sq hP hμ.le hK' hmono hlip' hx hy
    have h2 : ‖S x - S y‖ ^ 2 ≤ (k * ‖x - y‖) ^ 2 := by
      rw [mul_pow]; exact h1.trans (mul_le_mul_of_nonneg_right hkq (sq_nonneg _))
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h2
  obtain ⟨z, hz, hfix⟩ := exists_fixed_of_contr hne hc hS hk0 hk1 hcontr
  refine ⟨z, hz, fun u hu => ?_⟩
  have h := (hP (z - (μ / K' ^ 2) • G z)).2 u hu
  change ⟪_ - S z, u - S z⟫ ≤ 0 at h
  rw [hfix, sub_sub_cancel_left, inner_neg_left, inner_smul_left] at h
  have hl : 0 < μ / K' ^ 2 := by positivity
  simp only [RCLike.conj_to_real] at h
  nlinarith

/-- **`lem:monotone`, existence.** A monotone Lipschitz field on a nonempty compact convex set
has, for every `η > 0`, a point with `⟨F(x), x − u⟩ ≤ η` for all `u ∈ X`. -/
theorem exists_vi_monotone {X : Set W} (hcpt : IsCompact X) (hX : Convex ℝ X) {c : W}
    (hc : c ∈ X) {F : W → W} {K : ℝ} (hK : 0 ≤ K)
    (hmono : ∀ x ∈ X, ∀ y ∈ X, 0 ≤ ⟪F x - F y, x - y⟫)
    (hlip : ∀ x ∈ X, ∀ y ∈ X, ‖F x - F y‖ ≤ K * ‖x - y‖) {η : ℝ} (hη : 0 < η) :
    ∃ x ∈ X, ∀ u ∈ X, ⟪F x, x - u⟫ ≤ η := by
  obtain ⟨r, hr⟩ := hcpt.isBounded.subset_closedBall c
  have hr' : ∀ x ∈ X, ‖x - c‖ ≤ r := fun x hx => by
    simpa [dist_eq_norm] using hr hx
  have hr0 : 0 ≤ r := (norm_nonneg _).trans (hr' c hc)
  set μ := η / (4 * r ^ 2 + 1)
  have hμ : 0 < μ := by positivity
  set G : W → W := fun x => F x + μ • (x - c)
  have hGm : ∀ x ∈ X, ∀ y ∈ X, μ * ‖x - y‖ ^ 2 ≤ ⟪G x - G y, x - y⟫ := by
    intro x hx y hy
    have e : G x - G y = (F x - F y) + μ • (x - y) := by
      simp only [G, smul_sub]; abel
    rw [e, inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq]
    simp only [RCLike.conj_to_real]
    linarith [hmono x hx y hy]
  have hGl : ∀ x ∈ X, ∀ y ∈ X, ‖G x - G y‖ ≤ (K + μ) * ‖x - y‖ := by
    intro x hx y hy
    have e : G x - G y = (F x - F y) + μ • (x - y) := by
      simp only [G, smul_sub]; abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg hμ.le]
    linarith [hlip x hx y hy]
  obtain ⟨z, hz, hvi⟩ := exists_vi_strong ⟨c, hc⟩ hcpt.isComplete hX hμ (by linarith) hGm hGl
  refine ⟨z, hz, fun u hu => ?_⟩
  have h := hvi u hu
  simp only [G, inner_add_left, inner_smul_left, RCLike.conj_to_real] at h
  have hi := real_inner_le_norm (z - c) (u - z)
  have huz : ‖u - z‖ ≤ 2 * r := by
    rw [show u - z = (u - c) - (z - c) by abel]
    exact (norm_sub_le _ _).trans (by linarith [hr' u hu, hr' z hz])
  have hb : ⟪z - c, u - z⟫ ≤ 4 * r ^ 2 := by
    nlinarith [hr' z hz, norm_nonneg (u - z), norm_nonneg (z - c)]
  have e : ⟪F z, z - u⟫ = -⟪F z, u - z⟫ := by rw [← inner_neg_right, neg_sub]
  have hμb : μ * (4 * r ^ 2) < η := by
    simp only [μ]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hb hμ.le]

end Hilbert

section Dual

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]

/-- Euclidean representative of a dual vector in the chart `e`: `⟨rep f, w⟩ = f(e⁻¹ w)`. -/
noncomputable def rep (e : E ≃L[ℝ] W) (f : E →L[ℝ] ℝ) : W :=
  (InnerProductSpace.toDual ℝ W).symm (f.comp (e.symm : W →L[ℝ] E))

lemma rep_apply (e : E ≃L[ℝ] W) (f : E →L[ℝ] ℝ) (w : W) : ⟪rep e f, w⟫ = f (e.symm w) := by
  simp [rep, InnerProductSpace.toDual_symm_apply]

lemma rep_sub (e : E ≃L[ℝ] W) (f g : E →L[ℝ] ℝ) : rep e (f - g) = rep e f - rep e g := by
  simp [rep, ContinuousLinearMap.sub_comp]

/-- `‖rep f‖₂ ≤ b₀‖f‖_*` when `‖v‖ ≤ b₀‖e v‖₂`. -/
lemma rep_norm_le (e : E ≃L[ℝ] W) {b₀ : ℝ} (hb : 0 ≤ b₀) (he : ∀ v, ‖v‖ ≤ b₀ * ‖e v‖)
    (f : E →L[ℝ] ℝ) : ‖rep e f‖ ≤ b₀ * ‖f‖ := by
  rw [rep, LinearIsometryEquiv.norm_map]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
  have h1 := he (e.symm w)
  rw [ContinuousLinearEquiv.apply_symm_apply] at h1
  simp only [ContinuousLinearMap.coe_comp, ContinuousLinearEquiv.coe_coe, Function.comp_apply]
  calc |f (e.symm w)| ≤ ‖f‖ * ‖e.symm w‖ := f.le_opNorm _
    _ ≤ ‖f‖ * (b₀ * ‖w‖) := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
    _ = b₀ * ‖f‖ * ‖w‖ := by ring

/-- The norm conversion of `thm:perfupper`: a `K`-Lipschitz field into the dual norm has a
`b₀²K`-Lipschitz Euclidean representative. -/
lemma rep_lip (e : E ≃L[ℝ] W) {b₀ K : ℝ} (hb : 0 ≤ b₀) (hK : 0 ≤ K) (he : ∀ v, ‖v‖ ≤ b₀ * ‖e v‖)
    {X : Set E} {F : E → E →L[ℝ] ℝ} (hlip : ∀ x ∈ X, ∀ y ∈ X, ‖F x - F y‖ ≤ K * ‖x - y‖)
    {w w' : W} (hw : e.symm w ∈ X) (hw' : e.symm w' ∈ X) :
    ‖rep e (F (e.symm w)) - rep e (F (e.symm w'))‖ ≤ b₀ ^ 2 * K * ‖w - w'‖ := by
  rw [← rep_sub]
  have h1 := rep_norm_le e hb he (F (e.symm w) - F (e.symm w'))
  have h2 := hlip _ hw _ hw'
  have h3 := he (e.symm w - e.symm w')
  rw [← map_sub, ContinuousLinearEquiv.apply_symm_apply] at h3
  rw [map_sub] at h3
  calc _ ≤ b₀ * ‖F (e.symm w) - F (e.symm w')‖ := h1
    _ ≤ b₀ * (K * ‖e.symm w - e.symm w'‖) := mul_le_mul_of_nonneg_left h2 hb
    _ ≤ b₀ * (K * (b₀ * ‖w - w'‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hK) hb
    _ = _ := by ring

/-- **`lem:monotone`, existence, general norm.** In a chart `e : E ≃L W` with
`‖v‖ ≤ b₀‖e v‖₂`, a monotone field `F : E → E^*`, `K`-Lipschitz into the dual norm on a
nonempty compact convex `X`, has for every `η > 0` a point with `F(x)(x − u) ≤ η` on `X`. -/
theorem exists_vi_dual (e : E ≃L[ℝ] W) {b₀ : ℝ} (hb : 0 ≤ b₀) (he : ∀ v, ‖v‖ ≤ b₀ * ‖e v‖)
    {X : Set E} (hcpt : IsCompact X) (hX : Convex ℝ X) {c : E} (hc : c ∈ X)
    {F : E → E →L[ℝ] ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hmono : ∀ x ∈ X, ∀ y ∈ X, 0 ≤ (F x - F y) (x - y))
    (hlip : ∀ x ∈ X, ∀ y ∈ X, ‖F x - F y‖ ≤ K * ‖x - y‖) {η : ℝ} (hη : 0 < η) :
    ∃ x ∈ X, ∀ u ∈ X, F x (x - u) ≤ η := by
  set Y := e '' X
  have hYc : IsCompact Y := hcpt.image e.continuous
  have hYx : Convex ℝ Y := hX.linear_image (e : E →ₗ[ℝ] W)
  have hmem : ∀ w ∈ Y, e.symm w ∈ X := by
    rintro _ ⟨x, hx, rfl⟩; simpa using hx
  set G : W → W := fun w => rep e (F (e.symm w))
  have hGm : ∀ x ∈ Y, ∀ y ∈ Y, 0 ≤ ⟪G x - G y, x - y⟫ := by
    intro x hx y hy
    rw [← rep_sub, rep_apply, map_sub]
    exact hmono _ (hmem x hx) _ (hmem y hy)
  have hGl : ∀ x ∈ Y, ∀ y ∈ Y, ‖G x - G y‖ ≤ b₀ ^ 2 * K * ‖x - y‖ := fun x hx y hy =>
    rep_lip e hb hK he hlip (hmem x hx) (hmem y hy)
  obtain ⟨z, hz, hvi⟩ := exists_vi_monotone hYc hYx (mem_image_of_mem e hc) (by positivity)
    hGm hGl hη
  refine ⟨e.symm z, hmem z hz, fun u hu => ?_⟩
  have := hvi (e u) (mem_image_of_mem e hu)
  simpa [G, rep_apply, map_sub] using this

/-- `lem:monotone`, existence, in any finite-dimensional normed space (a Euclidean chart with
some `b₀` always exists; `a₀, b₀` only enter the running time). -/
theorem exists_vi_findim [FiniteDimensional ℝ E] {X : Set E} (hcpt : IsCompact X)
    (hX : Convex ℝ X) {c : E} (hc : c ∈ X) {F : E → E →L[ℝ] ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hmono : ∀ x ∈ X, ∀ y ∈ X, 0 ≤ (F x - F y) (x - y))
    (hlip : ∀ x ∈ X, ∀ y ∈ X, ‖F x - F y‖ ≤ K * ‖x - y‖) {η : ℝ} (hη : 0 < η) :
    ∃ x ∈ X, ∀ u ∈ X, F x (x - u) ≤ η := by
  let e : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  have he : ∀ v, ‖v‖ ≤ ‖e.symm.toContinuousLinearMap‖ * ‖e v‖ := fun v => by
    simpa using e.symm.toContinuousLinearMap.le_opNorm (e v)
  exact exists_vi_dual e (norm_nonneg _) he hcpt hX hc hK hmono hlip hη

end Dual

end Lemmata.PolyhedralPPAD.Performative
