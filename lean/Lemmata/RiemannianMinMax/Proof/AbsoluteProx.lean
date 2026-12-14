module

public import Lemmata.RiemannianMinMax.AbsoluteDefs

public section

namespace Lemmata.RiemannianMinMax

open Lemmata.Riemannian Lemmata.RiemannianAcceleration
open scoped RealInnerProductSpace

private theorem absolute_prox_young {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (d e : V) {μ m : ℝ} (hμ : 0 < μ) (hm : 0 ≤ m) :
    0 ≤ μ / 4 * ‖d‖ ^ 2 + m * ⟪d, e⟫ + (m ^ 2 / μ) * ‖e‖ ^ 2 := by
  have h := sq_nonneg ‖μ • d + (2 * m) • e‖
  rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hμ.le, abs_of_nonneg (by positivity : 0 ≤ 2 * m)] at h
  apply nonneg_of_mul_nonneg_right _ hμ
  have he : μ * (m ^ 2 / μ * ‖e‖ ^ 2) = m ^ 2 * ‖e‖ ^ 2 := by field_simp
  rw [mul_add, mul_add, he]
  nlinarith only [h]

/-- **Lemma 20** of arXiv:2305.16186. An absolute proximal gap gives an approximate strong affine
lower model in the tangent space at the center. Only the lower cosine inequality is needed. -/
theorem absolute_prox_model_aux {M : Type*} [MetricSpace M] {T : M → Type*}
    [∀ x, NormedAddCommGroup (T x)] [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T]
    {κ : ℝ} (hL : CosineLower M κ) (hκ : κ ≤ 0) {X : Set M} (hX : GConvexSet X)
    {f : M → ℝ} {μ γ ε : ℝ} (hμ : 0 < μ) (hγ : 0 < γ)
    (hf : StronglyGeodesicallyConvexOn X f μ) {x q y p : M}
    (hprox : IsAbsoluteProx X f γ ε x q y) (hp : p ∈ X) :
    f y + ⟪proxDirection γ x y, logMap x p - logMap x y⟫ +
      μ / 4 * ‖logMap x p - logMap x y‖ ^ 2 - (2 / (γ * μ) + 2) * ε ≤ f p := by
  obtain ⟨hq, hy, herr⟩ := hprox
  let F (z : M) := f z + dist z x ^ 2 / (2 * γ)
  let m := γ⁻¹ + μ
  have hm : 0 < m := add_pos (inv_pos.mpr hγ) hμ
  have hF : StronglyGeodesicallyConvexOn X F m := by
    intro a ha b hb t ht
    have h := hf a ha b hb t ht
    have hd := hL.sq_dist_geodesic_le hκ a b x ht
    rw [dist_comm x (geodesic a b t), dist_comm x a, dist_comm x b] at hd
    have hd' := div_le_div_of_nonneg_right hd (by positivity : 0 ≤ 2 * γ)
    have he (v : ℝ) : v / (2 * γ) = γ⁻¹ / 2 * v := by field_simp
    simp only [F, m, he] at hd' ⊢
    linarith only [h, hd']
  let d := logMap x p - logMap x y
  let e := logMap x y - logMap x q
  have herr' : F y ≤ F q + ε := herr
  have hqgrow (w : M) (hw : w ∈ X) : F q + m / 2 * dist q w ^ 2 ≤ F w :=
    hF.add_le_of_isMinOn hX hq.1 hq.2 hw
  have hsq (w : M) : ‖logMap x w - logMap x q‖ ^ 2 ≤ dist q w ^ 2 := by
    rw [dist_comm q w]
    exact pow_le_pow_left₀ (norm_nonneg _) (hL.norm_logMap_sub_le hκ x w q) 2
  have he2 : m / 2 * ‖e‖ ^ 2 ≤ ε := by
    have he := mul_le_mul_of_nonneg_left (hsq y) (by positivity : 0 ≤ m / 2)
    change m / 2 * ‖logMap x y - logMap x q‖ ^ 2 ≤ ε
    linarith only [he, hqgrow y hy, herr']
  have hde : logMap x p - logMap x q = d + e := by dsimp [d, e]; abel
  have hpp := (mul_le_mul_of_nonneg_left (hsq p) (by positivity : 0 ≤ m / 2))
  rw [hde] at hpp
  have hvalue : F y + m / 2 * ‖d + e‖ ^ 2 - ε ≤ F p := by
    linarith only [hpp, herr', hqgrow p hp]
  have hnormP : dist p x ^ 2 = dist y x ^ 2 + 2 * ⟪logMap x y, d⟫ + ‖d‖ ^ 2 := by
    have heq : logMap x y + d = logMap x p := by dsimp [d]; abel
    rw [dist_comm p x, dist_comm y x, ← norm_logMap x p, ← norm_logMap x y, ← heq, norm_add_sq_real]
  have hLval : f y - γ⁻¹ * ⟪logMap x y, d⟫ + μ / 2 * ‖d‖ ^ 2 +
      m * ⟪d, e⟫ + m / 2 * ‖e‖ ^ 2 - ε ≤ f p := by
    have heq (r : ℝ) : r / (2 * γ) = γ⁻¹ / 2 * r := by field_simp
    dsimp [F] at hvalue
    rw [hnormP, norm_add_sq_real, heq, heq] at hvalue
    dsimp only [m] at hvalue ⊢
    linarith only [hvalue]
  let C := m / μ - 1 / 2
  have hC : 0 ≤ C := by
    dsimp [C]
    apply sub_nonneg.mpr
    rw [le_div_iff₀ hμ]
    dsimp [m]
    linarith only [inv_nonneg.mpr hγ.le, hμ]
  have hY := absolute_prox_young d e hμ hm.le
  have hE := mul_le_mul_of_nonneg_left he2 (by positivity : 0 ≤ 2 * C)
  have hc' : (m ^ 2 / μ - m / 2) * ‖e‖ ^ 2 = (2 * C) * (m / 2 * ‖e‖ ^ 2) := by
    dsimp [C]
    ring
  rw [← hc'] at hE
  have hcoeff : 2 * C + 1 = 2 / (γ * μ) + 2 := by
    dsimp [C, m]
    field_simp
    ring
  rw [proxDirection, inner_neg_left, real_inner_smul_left, ← hcoeff]
  change f y - γ⁻¹ * ⟪logMap x y, d⟫ + μ / 4 * ‖d‖ ^ 2 - (2 * C + 1) * ε ≤ f p
  linarith only [hLval, hY, hE]

/-- The initial potential is bounded using the proximal objective itself (not a projected
step). Keep its squared-distance penalty to pay for the dual term at `w = 0`. -/
theorem riemaconSC_initial {M : Type*} [MetricSpace M] {T : M → Type*}
    [∀ x, NormedAddCommGroup (T x)] [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T]
    {X : Set M} {f : M → ℝ} {μ γ ξ ε' : ℝ} (hμ : 0 ≤ μ) (hγ : 0 < γ) (hcap : γ * μ ≤ 1 / 9)
    {x q y p : M} (hprox : IsAbsoluteProx X f γ ε' x q y) (hp : p ∈ X) :
    riemaconSCNormalized f μ ξ p y 0 ≤ 5 * dist x p ^ 2 / (9 * γ) + ε' := by
  have hqp : proxValue f γ x q ≤ proxValue f γ x p := hprox.1.le hp
  have hg := hprox.2.2.trans (add_le_add hqp (le_refl ε'))
  simp only [proxValue, dist_comm p x] at hg
  have hdist : dist y p ^ 2 ≤ 2 * dist y x ^ 2 + 2 * dist x p ^ 2 := by
    have h := pow_le_pow_left₀ dist_nonneg (dist_triangle y x p) 2
    nlinarith only [h, sq_nonneg (dist y x - dist x p)]
  have hμcap : μ ≤ 1 / (9 * γ) := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [hcap]
  have hq : μ / 2 ≤ 1 / (2 * γ) := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [hcap]
  have hp' : μ / 2 + 1 / (2 * γ) ≤ 5 / (9 * γ) := by
    have e : (1 / (9 * γ)) / 2 + 1 / (2 * γ) = 5 / (9 * γ) := by field_simp; ring
    linarith only [hμcap, e]
  simp only [riemaconSCNormalized, dualEnergy, zero_sub, norm_neg, norm_logMap, norm_zero,
    zero_pow two_ne_zero, mul_zero, zero_div, add_zero]
  rw [← div_mul_eq_mul_div]
  simp only [div_eq_mul_inv, one_mul] at hg hq hp' ⊢
  linarith only [hg, mul_le_mul_of_nonneg_left hdist (show 0 ≤ μ / 4 by positivity),
    mul_le_mul_of_nonneg_right hq (sq_nonneg (dist y x)),
    mul_le_mul_of_nonneg_right hp' (sq_nonneg (dist x p))]

end Lemmata.RiemannianMinMax
