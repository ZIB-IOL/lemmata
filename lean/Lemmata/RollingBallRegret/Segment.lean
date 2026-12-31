module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Tactic

/-! Radial clipping and Euclidean segment line search used by one microstep. -/

@[expose] public section
namespace Lemmata.RollingBallRegret

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Euclidean projection onto the radius-`r` ball around zero. -/
noncomputable def clip (r : ℝ) (v : E) : E :=
  if ‖v‖ ≤ r then v else (r / ‖v‖) • v

theorem norm_clip_le {r : ℝ} (hr : 0 ≤ r) (v : E) : ‖clip r v‖ ≤ r := by
  unfold clip
  split_ifs with h
  · exact h
  · have hv : 0 < ‖v‖ := lt_of_le_of_lt hr (lt_of_not_ge h)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hr hv.le), div_mul_cancel₀ _ hv.ne']

theorem clip_error {r : ℝ} (hr : 0 ≤ r) (v : E) : ‖v - clip r v‖ = max 0 (‖v‖ - r) := by
  unfold clip
  split_ifs with h
  · simp [max_eq_left (sub_nonpos.mpr h)]
  · have hvr := lt_of_not_ge h
    have hv := hr.trans_lt hvr
    rw [show v - (r / ‖v‖) • v = (1 - r / ‖v‖) • v by rw [sub_smul, one_smul],
      norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ((div_le_one hv).mpr hvr.le)),
      sub_mul, one_mul, div_mul_cancel₀ _ hv.ne', max_eq_right (sub_nonneg.mpr hvr.le)]

/-- Scalar coefficient of the nearest point on a segment. Here `w` is the
unscaled directional gap and `l` is the segment length. -/
noncomputable def lineStep (w l : ℝ) : ℝ := min 1 (max 0 (w / l ^ 2))

theorem lineStep_nonneg (w l : ℝ) : 0 ≤ lineStep w l :=
  le_min zero_le_one (le_max_left ..)

theorem lineStep_le_one (w l : ℝ) : lineStep w l ≤ 1 := min_le_left ..

/-- Scalar line-search progress. Both the interior and endpoint cases
control the movement and the square of the positive directional gap. -/
theorem lineStep_progress {w l B D : ℝ} (hl : 0 ≤ l) (hB : 0 < B) (hD : 0 < D)
    (hlB : l ≤ B) (hBD : B ≤ D) (hw : |w| ≤ 2 * D * l) :
    let α := lineStep w l
    let gain := α * w - α ^ 2 * l ^ 2 / 2
    (α * l) ^ 2 ≤ 2 * gain ∧ (max 0 w) ^ 2 ≤ 4 * B * D * gain := by
  dsimp only
  by_cases hn : w ≤ 0
  · simp [lineStep, max_eq_left hn, max_eq_left (div_nonpos_of_nonpos_of_nonneg hn (sq_nonneg l))]
  have hp := lt_of_not_ge hn
  have hlp : 0 < l := lt_of_le_of_ne hl (by
    intro hz; rw [← hz, mul_zero] at hw; linarith [le_abs_self w])
  have hwl : w ≤ 2 * D * l := (le_abs_self _).trans hw
  rw [max_eq_right hp.le]
  by_cases hi : w ≤ l ^ 2
  · have hα : lineStep w l = w / l ^ 2 := by
      rw [lineStep, max_eq_right (div_nonneg hp.le (sq_nonneg _)),
        min_eq_right ((div_le_one (sq_pos_of_pos hlp)).mpr hi)]
    rw [hα]
    have hgain : w / l ^ 2 * w - (w / l ^ 2) ^ 2 * l ^ 2 / 2 = w ^ 2 / (2 * l ^ 2) := by
      field_simp; ring
    rw [hgain]
    have hlD : l ^ 2 ≤ B * D := calc
      _ = l * l := sq l
      _ ≤ _ := mul_le_mul hlB (hlB.trans hBD) hl hB.le
    constructor
    · apply le_of_eq; field_simp
    · rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
      nlinarith only [mul_nonneg (sq_nonneg w) (sub_nonneg.mpr hlD), mul_nonneg (sq_nonneg w)
        (mul_nonneg hB.le hD.le)]
  · have hhi := le_of_lt (lt_of_not_ge hi)
    have hα : lineStep w l = 1 := by
      rw [lineStep, min_eq_left (le_max_of_le_right ((one_le_div (sq_pos_of_pos hlp)).mpr hhi))]
    rw [hα]
    have hwB : w ≤ 2 * B * D := by nlinarith [mul_le_mul_of_nonneg_left hlB hD.le]
    constructor
    · nlinarith
    · nlinarith only [mul_nonneg (sub_nonneg.mpr hwB) hp.le,
        mul_nonneg (mul_nonneg hB.le hD.le) (sub_nonneg.mpr hhi)]

/-- Expanding both squared distances gives the scalar line-search gain. -/
theorem segment_gain (c z v : E) (α : ℝ) :
    (‖c - z‖ ^ 2 - ‖c + α • v - z‖ ^ 2) / 2 =
      α * ⟪z - c, v⟫ - α ^ 2 * ‖v‖ ^ 2 / 2 := by
  rw [show c + α • v - z = c - z + α • v by abel,
    norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  simp only [inner_sub_left]
  ring

/-- One-step moving-posterior potential identity, before expectations. -/
theorem potential_step (c p z d v : E) :
    ‖c + d - (p + v)‖ ^ 2 / 2 =
      ‖c - p‖ ^ 2 / 2 - (‖c - z‖ ^ 2 - ‖c + d - z‖ ^ 2) / 2 +
      ⟪z - p, d⟫ - ⟪c - p, v⟫ - ⟪d, v⟫ + ‖v‖ ^ 2 / 2 := by
  rw [show c + d - (p + v) = ((c - p) + d) - v by abel,
    show c + d - z = (c - z) + d by abel]
  simp only [norm_sub_sq_real, norm_add_sq_real, inner_sub_left, inner_add_left]
  ring

end Lemmata.RollingBallRegret
