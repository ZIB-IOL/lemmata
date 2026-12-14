module

public import Lemmata.RiemannianMinMax.Proof.AbsoluteMirror

public section

/-! # The two changes of base for absolute Riemacon-SC

Use the actual mirror coefficient `1 + 2K`. With `s = ξc` and `t = 1+c`, the ratio of the
second change of base is `r = t / (c(1+2K))`. In the normalized transport cost the factor
`r/(1-r)/t` is `2s/(1-2s) ≤ 3s`, paid by the same credit as for the relative-error method.
-/

namespace Lemmata.RiemannianMinMax

open Lemmata.Riemannian Lemmata.RiemannianAcceleration

private theorem riemaconSC_transport_ratio {ξ K c : ℝ} (hξ : 1 ≤ ξ) (hK : 9 * ξ ≤ K)
    (hc : 0 < c) (hscale : 4 * ξ * K * c ^ 2 = 1) (hs : ξ * c ≤ 1 / 6) :
    let r := (1 + c) / (c * (1 + 2 * K))
    r ∈ Set.Ico (0 : ℝ) 1 ∧ r / (1 - r) / (1 + c) ≤ 3 * (ξ * c) := by
  intro r
  let s := ξ * c
  let t := 1 + c
  let b := c * (1 + 2 * K)
  have hξ₀ : 0 < ξ := by linarith only [hξ]
  have hK₀ : 0 < K := by linarith only [hξ₀, hK]
  have hs₀ : 0 < s := by dsimp [s]; positivity
  have ht : 0 < t := by dsimp [t]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  have he : 2 * s * (b - t) = 1 - 2 * s := by
    dsimp [s, b, t]
    linarith only [hscale]
  have hgap : 0 < b - t := by
    by_contra! hle
    have h := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2 * s by positivity) hle
    linarith only [h, he, hs]
  have hrr : r ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨div_nonneg ht.le hb.le, (div_lt_one hb).mpr (sub_pos.mp hgap)⟩
  refine ⟨hrr, ?_⟩
  change r / (1 - r) / t ≤ 3 * s
  have eq : r / (1 - r) / t = 1 / (b - t) := by
    have hden : 1 - r = (b - t) / b := by change 1 - t / b = (b - t) / b; field_simp
    rw [hden]
    change t / b / ((b - t) / b) / t = 1 / (b - t)
    field_simp
  rw [eq, div_le_iff₀ hgap]
  linarith only [he, hs]

variable {M : Type*} [MetricSpace M] {T : M → Type*} [∀ x, NormedAddCommGroup (T x)]
  [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T]

/-- **Lemma 21 with the normalized masses.** The clipped old energy pays for the second
change of base for the actual mirror update of Algorithm 4. -/
theorem riemaconSC_transport_aux {κmin κmax D ξ K c : ℝ} (hU : CosineUpper M κmin)
    (hL : CosineLower M κmax) (hH : HessianBound M κmin κmax) (hκ : κmax ≤ 0)
    (hD : 0 ≤ D) (hξ : riemaconPenalty κmin D ≤ ξ) (hK : 9 * ξ ≤ K) (hc : 0 < c)
    (hscale : 4 * ξ * K * c ^ 2 = 1) (hs : ξ * c ≤ 1 / 6)
    {yp x y p : M} {w : T yp} (hx : logMap yp x = (ξ * c / (1 + ξ * c)) • radialClip D w)
    (hprev : dist yp p ≤ D) (hy : dist y p ≤ D) :
    let u := moveDual yp x (radialClip D w)
    let m := riemaconSCMirror K c u (logMap x y)
    dualEnergy ξ u (logMap x p) - (1 + c) * dualEnergy ξ m (logMap x p) ≤
      dualEnergy ξ w (logMap yp p) - (1 + c) * dualEnergy ξ (moveDual x y m) (logMap y p) := by
  intro u m
  have hpen := riemacon_penalty_bounds κmin hD
  have hξ₁ : 1 ≤ ξ := hpen.1.trans hξ
  have hξζ : zeta κmin (2 * D) ≤ ξ := by
    have hζ := one_le_zeta κmin (show 0 ≤ 2 * D by positivity)
    change 4 * zeta κmin (2 * D) - 3 ≤ ξ at hξ
    linarith only [hζ, hξ]
  have hξ₀ : 0 < ξ := zero_lt_one.trans_le hξ₁
  have hK₀ : 0 < K := by linarith only [hK, hξ₀]
  let s := ξ * c
  let t := 1 + c
  let b := c * (1 + 2 * K)
  let r := t / b
  let base : T x := (b / t) • logMap x y
  let offset : T x := t⁻¹ • u
  have ha : 0 < s := by dsimp [s]; positivity
  have ht : 0 < t := by dsimp [t]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  have hα : s / (1 + s) ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity,
    (div_le_one (by positivity)).mpr (by linarith)⟩
  have hxp := riemacon_center_dist_le hD hα hx hprev
  have hcredit := riemacon_exact_transport_credit hU hD hξ (A := 1) zero_lt_one ha
    hx hprev hxp
  change dualEnergy ξ u (logMap x p) + (ξ - 1) / 4 * (3 * (s / 1)) * ‖u‖ ^ 2 ≤ _ at hcredit
  rw [div_one] at hcredit
  obtain ⟨hrr, hratio⟩ := riemaconSC_transport_ratio hξ₁ hK hc hscale hs
  change r ∈ Set.Ico (0 : ℝ) 1 at hrr
  change r / (1 - r) / t ≤ 3 * s at hratio
  have hh : logMap x y = r • base := by
    have eq : r * (b / t) = 1 := by dsimp only [r]; field_simp
    change logMap x y = r • ((b / t) • logMap x y)
    rw [smul_smul, eq, one_smul]
  have hm : m = base + offset := by
    change t⁻¹ • (u + b • logMap x y) = (b / t) • logMap x y + t⁻¹ • u
    rw [smul_add, smul_smul, add_comm, div_eq_mul_inv, mul_comm b]
  have hgeo : ∀ τ ∈ Set.Icc (0 : ℝ) 1, dist p (geodesic x y τ) ≤ 2 * D := by
    intro τ hτ
    apply (hL.dist_geodesic_le_max hκ x y p hτ).trans
    rw [dist_comm p x, dist_comm p y]
    exact max_le hxp (by linarith only [hy, hD])
  have hmove := moving_quadratics_inexact_le x y p base offset hU hH hrr hh hgeo
    (fun h => False.elim ((not_lt.mpr hκ) h)) hξζ
  rw [delta_of_nonpos hκ] at hmove
  have hum : moveDual x y m = transport x y base + logMap y x + transport x y offset := by
    rw [moveDual, hm, map_add]
    abel
  let C := (ξ - 1) / 4 * (r / (1 - r)) * ‖offset‖ ^ 2
  have hcost : dualEnergy ξ (moveDual x y m) (logMap y p) ≤ dualEnergy ξ m (logMap x p) + C := by
    rw [dualEnergy, dualEnergy, hum, hm]
    dsimp only [C]
    linarith only [hmove]
  have hoff : ‖offset‖ ^ 2 = t⁻¹ ^ 2 * ‖u‖ ^ 2 := by
    dsimp only [offset]
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hscaled : t * C = (ξ - 1) / 4 * (r / (1 - r) / t) * ‖u‖ ^ 2 := by
    dsimp only [C]
    rw [hoff]
    have hd : 1 - r ≠ 0 := (sub_pos.mpr hrr.2).ne'
    field_simp
  have hbudget : t * C ≤ (ξ - 1) / 4 * (3 * s) * ‖u‖ ^ 2 := by
    rw [hscaled]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hratio
      (div_nonneg (sub_nonneg.mpr hξ₁) (by norm_num))) (sq_nonneg _)
  have hcost' := mul_le_mul_of_nonneg_left hcost ht.le
  change dualEnergy ξ u (logMap x p) - t * dualEnergy ξ m (logMap x p) ≤
    dualEnergy ξ w (logMap yp p) - t * dualEnergy ξ (moveDual x y m) (logMap y p)
  linarith only [hcredit, hbudget, hcost']

end Lemmata.RiemannianMinMax
