module

public import Lemmata.Riemannian.Defs.Constants
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

@[expose] public section

/-!
# Properties of the geometric constants

The functions `x ↦ x coth x` and `x ↦ x cot x`, extended by the value `1` at `0`: the first is at
least `1`, increasing on `[0, ∞)` and lies between `x` and `1 + x`; the second is at most `1` and
decreasing on `[0, π)`. The properties of `ζ` and `δ` follow.
-/

namespace Lemmata.Riemannian

open Real

/-! ### `x coth x` -/

/-- `x coth x`, with the value `1` at `0`. -/
noncomputable def xcoth (x : ℝ) : ℝ := if x = 0 then 1 else x * cosh x / sinh x

theorem xcoth_zero : xcoth 0 = 1 := by simp [xcoth]

theorem xcoth_of_ne {x : ℝ} (hx : x ≠ 0) : xcoth x = x * cosh x / sinh x := by simp [xcoth, hx]

/-- `sinh x ≤ x cosh x` for `x ≥ 0`. -/
theorem sinh_le_mul_cosh {x : ℝ} (hx : 0 ≤ x) : sinh x ≤ x * cosh x := by
  have hmono : MonotoneOn (fun y : ℝ => y * cosh y - sinh y) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun y hy => ?_
    rw [interior_Ici] at hy
    have hd : HasDerivAt (fun y : ℝ => y * cosh y - sinh y)
        (1 * cosh y + y * sinh y - cosh y) y :=
      ((hasDerivAt_id y).mul (hasDerivAt_cosh y)).sub (hasDerivAt_sinh y)
    rw [hd.deriv]
    have h1 : 0 < sinh y := sinh_pos_iff.mpr hy
    nlinarith [hy.le]
  have h := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  simp only [zero_mul, sinh_zero, sub_zero] at h
  linarith

theorem one_le_xcoth {x : ℝ} (hx : 0 ≤ x) : 1 ≤ xcoth x := by
  rcases eq_or_lt_of_le hx with h0 | h0
  · rw [← h0, xcoth_zero]
  rw [xcoth_of_ne h0.ne', le_div_iff₀ (sinh_pos_iff.mpr h0), one_mul]
  exact sinh_le_mul_cosh hx

theorem le_xcoth {x : ℝ} (hx : 0 ≤ x) : x ≤ xcoth x := by
  rcases eq_or_lt_of_le hx with h0 | h0
  · rw [← h0, xcoth_zero]
    exact zero_le_one
  rw [xcoth_of_ne h0.ne', le_div_iff₀ (sinh_pos_iff.mpr h0)]
  exact mul_le_mul_of_nonneg_left (sinh_lt_cosh x).le hx

theorem xcoth_le {x : ℝ} (hx : 0 ≤ x) : xcoth x ≤ 1 + x := by
  rcases eq_or_lt_of_le hx with h0 | h0
  · rw [← h0, xcoth_zero, add_zero]
  rw [xcoth_of_ne h0.ne', div_le_iff₀ (sinh_pos_iff.mpr h0)]
  have h1 : cosh x - sinh x = exp (-x) := cosh_sub_sinh x
  have h2 : exp (-x) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have h3 : x ≤ sinh x := self_le_sinh_iff.mpr hx
  nlinarith [mul_le_mul_of_nonneg_left h2 hx]

/-- `x coth x < 1 + x` for `x > 0`. -/
theorem xcoth_lt {x : ℝ} (hx : 0 < x) : xcoth x < 1 + x := by
  rw [xcoth_of_ne hx.ne', div_lt_iff₀ (sinh_pos_iff.mpr hx)]
  have h1 : cosh x - sinh x = exp (-x) := cosh_sub_sinh x
  have h2 : exp (-x) < 1 := exp_lt_one_iff.mpr (by linarith)
  have h3 : x ≤ sinh x := self_le_sinh_iff.mpr hx.le
  nlinarith [mul_lt_mul_of_pos_left h2 hx]

/-- `(c x) coth (c x) ≤ c (x coth x)` for `c ≥ 1`. -/
theorem xcoth_mul_le {c x : ℝ} (hc : 1 ≤ c) (hx : 0 ≤ x) : xcoth (c * x) ≤ c * xcoth x := by
  rcases eq_or_lt_of_le hx with h0 | h0
  · rw [← h0, mul_zero, xcoth_zero, mul_one]
    exact hc
  have hc0 : 0 < c := zero_lt_one.trans_le hc
  have hcx : 0 < c * x := mul_pos hc0 h0
  have hs1 : 0 < sinh x := sinh_pos_iff.mpr h0
  have hs2 : 0 < sinh (c * x) := sinh_pos_iff.mpr hcx
  rw [xcoth_of_ne hcx.ne', xcoth_of_ne h0.ne', div_le_iff₀ hs2]
  have h1 : 0 ≤ sinh (c * x - x) := sinh_nonneg_iff.mpr (by nlinarith)
  rw [sinh_sub] at h1
  have h2 : c * (x * cosh x / sinh x) * sinh (c * x) =
      c * x * (cosh x * sinh (c * x)) / sinh x := by ring
  rw [h2, le_div_iff₀ hs1]
  nlinarith [mul_nonneg hcx.le h1]

/-- `x coth x` is increasing on `[0, ∞)`. -/
theorem xcoth_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : xcoth x ≤ xcoth y := by
  rcases eq_or_lt_of_le hx with h0 | h0
  · rw [← h0, xcoth_zero]
    exact one_le_xcoth (hx.trans hxy)
  have hy0 : 0 < y := h0.trans_le hxy
  have hmono : MonotoneOn (fun z : ℝ => z * cosh z / sinh z) (Set.Ioi 0) := by
    have hne : ∀ z ∈ Set.Ioi (0 : ℝ), sinh z ≠ 0 := fun z hz => (sinh_pos_iff.mpr hz).ne'
    refine monotoneOn_of_deriv_nonneg (convex_Ioi 0)
      (ContinuousOn.div (by fun_prop) (by fun_prop) hne) ?_ fun z hz => ?_
    · rw [interior_Ioi]
      exact DifferentiableOn.div (by fun_prop) (by fun_prop) hne
    · rw [interior_Ioi] at hz
      have hs : 0 < sinh z := sinh_pos_iff.mpr hz
      have hd : HasDerivAt (fun z : ℝ => z * cosh z / sinh z)
          (((1 * cosh z + z * sinh z) * sinh z - z * cosh z * cosh z) / sinh z ^ 2) z :=
        ((hasDerivAt_id z).mul (hasDerivAt_cosh z)).div (hasDerivAt_sinh z) hs.ne'
      rw [hd.deriv]
      refine div_nonneg ?_ (sq_nonneg _)
      have h1 : cosh z ^ 2 - sinh z ^ 2 = 1 := cosh_sq_sub_sinh_sq z
      have h2 : z ≤ sinh z := self_le_sinh_iff.mpr (le_of_lt hz)
      have h3 : 1 ≤ cosh z := one_le_cosh z
      nlinarith [mul_le_mul h2 h3 zero_le_one hs.le]
  have h := hmono (Set.mem_Ioi.mpr h0) (Set.mem_Ioi.mpr hy0) hxy
  rwa [xcoth_of_ne h0.ne', xcoth_of_ne hy0.ne']

/-! ### `x cot x` -/

/-- `x cot x`, with the value `1` at `0`. -/
noncomputable def xcot (x : ℝ) : ℝ := if x = 0 then 1 else x * cos x / sin x

theorem xcot_zero : xcot 0 = 1 := by simp [xcot]

theorem xcot_of_ne {x : ℝ} (hx : x ≠ 0) : xcot x = x * cos x / sin x := by simp [xcot, hx]

/-- `x cos x ≤ sin x` for `0 ≤ x ≤ π`. -/
theorem mul_cos_le_sin {x : ℝ} (hx : 0 ≤ x) (hxπ : x ≤ π) : x * cos x ≤ sin x := by
  have hmono : MonotoneOn (fun y : ℝ => sin y - y * cos y) (Set.Icc 0 π) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 π) (by fun_prop) (by fun_prop) fun y hy => ?_
    rw [interior_Icc] at hy
    have hd : HasDerivAt (fun y : ℝ => sin y - y * cos y)
        (cos y - (1 * cos y + y * -sin y)) y :=
      (hasDerivAt_sin y).sub ((hasDerivAt_id y).mul (hasDerivAt_cos y))
    rw [hd.deriv]
    have h1 : 0 < sin y := sin_pos_of_pos_of_lt_pi hy.1 hy.2
    nlinarith [hy.1.le]
  have h := hmono (Set.left_mem_Icc.mpr pi_pos.le) ⟨hx, hxπ⟩ hx
  simp only [sin_zero, zero_mul, sub_zero] at h
  linarith

theorem xcot_le_one {x : ℝ} (hx : 0 ≤ x) (hxπ : x < π) : xcot x ≤ 1 := by
  rcases eq_or_lt_of_le hx with h0 | h0
  · rw [← h0, xcot_zero]
  rw [xcot_of_ne h0.ne', div_le_iff₀ (sin_pos_of_pos_of_lt_pi h0 hxπ), one_mul]
  exact mul_cos_le_sin hx hxπ.le

/-- `x cot x` is decreasing on `[0, π)`. -/
theorem xcot_anti {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hyπ : y < π) : xcot y ≤ xcot x := by
  rcases eq_or_lt_of_le hx with h0 | h0
  · rw [← h0, xcot_zero]
    exact xcot_le_one (hx.trans hxy) hyπ
  have hy0 : 0 < y := h0.trans_le hxy
  have hanti : AntitoneOn (fun z : ℝ => z * cos z / sin z) (Set.Ioo 0 π) := by
    have hne : ∀ z ∈ Set.Ioo (0 : ℝ) π, sin z ≠ 0 :=
      fun z hz => (sin_pos_of_pos_of_lt_pi hz.1 hz.2).ne'
    refine antitoneOn_of_deriv_nonpos (convex_Ioo 0 π)
      (ContinuousOn.div (by fun_prop) (by fun_prop) hne) ?_ fun z hz => ?_
    · rw [interior_Ioo]
      exact DifferentiableOn.div (by fun_prop) (by fun_prop) hne
    · rw [interior_Ioo] at hz
      have hs : 0 < sin z := sin_pos_of_pos_of_lt_pi hz.1 hz.2
      have hd : HasDerivAt (fun z : ℝ => z * cos z / sin z)
          (((1 * cos z + z * -sin z) * sin z - z * cos z * cos z) / sin z ^ 2) z :=
        ((hasDerivAt_id z).mul (hasDerivAt_cos z)).div (hasDerivAt_sin z) hs.ne'
      rw [hd.deriv]
      refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
      have h1 : sin z ^ 2 + cos z ^ 2 = 1 := sin_sq_add_cos_sq z
      have h2 : sin z < z := sin_lt hz.1
      have h3 : cos z ≤ 1 := cos_le_one z
      nlinarith [mul_le_mul_of_nonneg_left h3 hs.le]
  have h := hanti ⟨h0, hxy.trans_lt hyπ⟩ ⟨hy0, hyπ⟩ hxy
  rwa [xcot_of_ne h0.ne', xcot_of_ne hy0.ne']

/-! ### The constants -/

theorem zeta_eq (κ r : ℝ) : zeta κ r = if κ < 0 then xcoth (r * √(-κ)) else 1 := by
  by_cases hκ : κ < 0
  · have hs : √(-κ) ≠ 0 := (Real.sqrt_pos.mpr (neg_pos.mpr hκ)).ne'
    by_cases hr : r = 0
    · simp [zeta, hκ, hr, xcoth_zero]
    · have hx : r * √(-κ) ≠ 0 := mul_ne_zero hr hs
      simp [zeta, hκ, hr, xcoth_of_ne hx]
  · simp [zeta, hκ]

theorem zeta_of_nonneg {κ : ℝ} (hκ : 0 ≤ κ) (r : ℝ) : zeta κ r = 1 := by
  rw [zeta_eq, ite_eq_right (not_lt.mpr hκ)]

theorem zeta_zero (κ : ℝ) : zeta κ 0 = 1 := by
  rw [zeta_eq]
  split_ifs
  · rw [zero_mul, xcoth_zero]
  · rfl

theorem one_le_zeta (κ : ℝ) {r : ℝ} (hr : 0 ≤ r) : 1 ≤ zeta κ r := by
  rw [zeta_eq]
  split_ifs
  · exact one_le_xcoth (mul_nonneg hr (Real.sqrt_nonneg _))
  · exact le_rfl

theorem zeta_pos (κ : ℝ) {r : ℝ} (hr : 0 ≤ r) : 0 < zeta κ r :=
  zero_lt_one.trans_le (one_le_zeta κ hr)

/-- `ζ` is increasing in the distance. -/
theorem zeta_mono (κ : ℝ) {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) : zeta κ r ≤ zeta κ s := by
  rw [zeta_eq, zeta_eq]
  split_ifs
  · exact xcoth_mono (mul_nonneg hr (Real.sqrt_nonneg _))
      (mul_le_mul_of_nonneg_right hrs (Real.sqrt_nonneg _))
  · exact le_rfl

/-- `ζ_r ≤ 1 + r √|κ|`. -/
theorem zeta_le (κ : ℝ) {r : ℝ} (hr : 0 ≤ r) : zeta κ r ≤ 1 + r * √(-κ) := by
  rw [zeta_eq]
  split_ifs
  · exact xcoth_le (mul_nonneg hr (Real.sqrt_nonneg _))
  · linarith [mul_nonneg hr (Real.sqrt_nonneg (-κ))]

/-- `ζ_r < 1 + r √|κ|` for `κ < 0` and `r > 0`. -/
theorem zeta_lt {κ : ℝ} (hκ : κ < 0) {r : ℝ} (hr : 0 < r) : zeta κ r < 1 + r * √(-κ) := by
  rw [zeta_eq, ite_eq_left hκ]
  exact xcoth_lt (mul_pos hr (Real.sqrt_pos.mpr (neg_pos.mpr hκ)))

/-- `ζ_{c r} ≤ c ζ_r` for `c ≥ 1`. -/
theorem zeta_mul_le (κ : ℝ) {c r : ℝ} (hc : 1 ≤ c) (hr : 0 ≤ r) :
    zeta κ (c * r) ≤ c * zeta κ r := by
  rw [zeta_eq, zeta_eq]
  split_ifs
  · rw [mul_assoc]
    exact xcoth_mul_le hc (mul_nonneg hr (Real.sqrt_nonneg _))
  · linarith

/-- `r √|κ| ≤ ζ_r`. -/
theorem le_zeta (κ : ℝ) {r : ℝ} (hr : 0 ≤ r) : r * √(-κ) ≤ zeta κ r := by
  rw [zeta_eq]
  split_ifs with hκ
  · exact le_xcoth (mul_nonneg hr (Real.sqrt_nonneg _))
  · rw [Real.sqrt_eq_zero_of_nonpos (by linarith), mul_zero]
    exact zero_le_one

theorem delta_eq (κ r : ℝ) : delta κ r = if 0 < κ then xcot (r * √κ) else 1 := by
  by_cases hκ : 0 < κ
  · have hs : √κ ≠ 0 := (Real.sqrt_pos.mpr hκ).ne'
    by_cases hr : r = 0
    · simp [delta, hκ, hr, xcot_zero]
    · have hx : r * √κ ≠ 0 := mul_ne_zero hr hs
      simp [delta, hκ, hr, xcot_of_ne hx]
  · simp [delta, hκ]

theorem delta_of_nonpos {κ : ℝ} (hκ : κ ≤ 0) (r : ℝ) : delta κ r = 1 := by
  rw [delta_eq, ite_eq_right (not_lt.mpr hκ)]

theorem delta_zero (κ : ℝ) : delta κ 0 = 1 := by
  rw [delta_eq]
  split_ifs
  · rw [zero_mul, xcot_zero]
  · rfl

theorem delta_le_one (κ : ℝ) {r : ℝ} (hr : 0 ≤ r) (hπ : 0 < κ → r * √κ < π) :
    delta κ r ≤ 1 := by
  rw [delta_eq]
  split_ifs with hκ
  · exact xcot_le_one (mul_nonneg hr (Real.sqrt_nonneg _)) (hπ hκ)
  · exact le_rfl

/-- `δ` is decreasing in the distance. -/
theorem delta_anti (κ : ℝ) {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) (hπ : 0 < κ → s * √κ < π) :
    delta κ s ≤ delta κ r := by
  rw [delta_eq, delta_eq]
  split_ifs with hκ
  · exact xcot_anti (mul_nonneg hr (Real.sqrt_nonneg _))
      (mul_le_mul_of_nonneg_right hrs (Real.sqrt_nonneg _)) (hπ hκ)
  · exact le_rfl

/-- `ζ` is decreasing in the curvature bound: a smaller lower bound gives a larger constant. -/
theorem zeta_anti_curvature {κ κ' : ℝ} (hκ : κ' ≤ κ) {r : ℝ} (hr : 0 ≤ r) :
    zeta κ r ≤ zeta κ' r := by
  rcases lt_or_ge κ 0 with h | h
  · rw [zeta_eq, zeta_eq, ite_eq_left h, ite_eq_left (lt_of_le_of_lt hκ h)]
    exact xcoth_mono (mul_nonneg hr (Real.sqrt_nonneg _))
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) hr)
  · rw [zeta_of_nonneg h]
    exact one_le_zeta κ' hr

/-- `δ` is decreasing in the curvature bound: a larger upper bound gives a smaller constant. -/
theorem delta_anti_curvature {κ κ' : ℝ} (hκ : κ ≤ κ') {r : ℝ} (hr : 0 ≤ r)
    (hπ : 0 < κ' → r * √κ' < π) : delta κ' r ≤ delta κ r := by
  rcases lt_or_ge 0 κ with h | h
  · have h' : 0 < κ' := lt_of_lt_of_le h hκ
    rw [delta_eq, delta_eq, ite_eq_left h, ite_eq_left h']
    exact xcot_anti (mul_nonneg hr (Real.sqrt_nonneg _))
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hκ) hr) (hπ h')
  · rw [delta_of_nonpos h]
    exact delta_le_one κ' hr hπ

theorem delta_le_zeta (κmin κmax : ℝ) {r : ℝ} (hr : 0 ≤ r) (hπ : 0 < κmax → r * √κmax < π) :
    delta κmax r ≤ zeta κmin r :=
  (delta_le_one κmax hr hπ).trans (one_le_zeta κmin hr)

end Lemmata.Riemannian
