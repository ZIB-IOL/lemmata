module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic

/-! # A sharp elementary estimate for the centered sine difference quotient -/
public section
namespace Lemmata.ThreeSpaceColorBounds
open Real Set

private theorem nonneg_from_deriv {f g : ℝ → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (df : ∀ x, HasDerivAt f (g x) x) (hg : ∀ x ∈ Icc 0 a, 0 ≤ g x)
    (hf : f 0 = 0) : ∀ x ∈ Icc 0 a, 0 ≤ f x := by
  have monotone : MonotoneOn f (Icc 0 a) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 a)
      (continuous_iff_continuousAt.mpr (fun x => (df x).continuousAt)).continuousOn
      (fun x _ => (df x).hasDerivWithinAt) (fun x hx => hg x (interior_subset hx))
  intro x hx
  simpa [hf] using monotone (left_mem_Icc.mpr ha) hx hx.1

/-- This inequality is equivalent to the radius-three-quarters disk bound on
the integral of exp(i s v) for 0 ≤ s ≤ 1 after subtracting one quarter. -/
theorem wave_trig_nonneg (v : ℝ) : 0 ≤ v^2 + v*sin v - 4*(1-cos v) := by
  suffices pos : ∀ x : ℝ, 0 ≤ x → 0 ≤ x^2+x*sin x-4*(1-cos x) by
    rcases le_total 0 v with hv | hv
    · exact pos v hv
    · simpa using pos (-v) (neg_nonneg.mpr hv)
  intro x hx
  by_cases hxπ : x ≤ 2*π
  · have hb : ∀ t ∈ Icc 0 (2*π), 0 ≤ 2*sin (t/2)-t*cos (t/2) := by
      apply nonneg_from_deriv (g := fun t => (t/2)*sin (t/2)) (by positivity)
      · intro t
        convert (((hasDerivAt_id t).div_const 2).sin.const_mul 2).sub
          ((hasDerivAt_id t).mul ((hasDerivAt_id t).div_const 2).cos) using 1 <;> first | rfl | (simp; ring)
      · intro t ht
        exact mul_nonneg (by linarith [ht.1]) (sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1]) (by linarith [ht.2]))
      · norm_num
    have hd : ∀ t ∈ Icc 0 (2*π), 0 ≤ 2*t-3*sin t+t*cos t := by
      apply nonneg_from_deriv (g := fun t => 2-2*cos t-t*sin t) (by positivity)
      · intro t
        convert (((hasDerivAt_id t).const_mul 2).sub ((hasDerivAt_sin t).const_mul 3)).add
          ((hasDerivAt_id t).mul (hasDerivAt_cos t)) using 1 <;> first | rfl | (simp; ring)
      · intro t ht
        have h := mul_nonneg (sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1] : 0 ≤ t/2)
          (by linarith [ht.2])) (hb t ht)
        have h₂ : 2*(t/2) = t := by ring
        have hs := sin_two_mul (t/2)
        have hc := cos_two_mul (t/2)
        rw [h₂] at hs hc
        rw [hs,hc]
        nlinarith [sin_sq_add_cos_sq (t/2)]
      · norm_num
    apply nonneg_from_deriv (f := fun t => t^2+t*sin t-4*(1-cos t))
      (g := fun t => 2*t-3*sin t+t*cos t) (by positivity : 0 ≤ 2*π) _ hd (by norm_num) x ⟨hx,hxπ⟩
    intro t
    convert (((hasDerivAt_id t).pow 2).add ((hasDerivAt_id t).mul (hasDerivAt_sin t))).sub
      (((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_cos t)).const_mul 4) using 1 <;> first | rfl | (simp; ring)
  · have hbig : 4 ≤ x := by linarith [pi_gt_three]
    nlinarith [mul_nonneg hx (show 0 ≤ sin x + 1 by linarith [neg_one_le_sin x]),
      neg_one_le_cos x, mul_nonneg (sub_nonneg.mpr hbig) (show 0 ≤ x+3 by linarith)]

/-- The projections onto every phase of the centered complex multiplier are
bounded by three quarters. The denominator here is the angular increment. -/
theorem wave_quotient_bound (t v : ℝ) (hv : v ≠ 0) :
    |(sin (t+v)-sin t)/v - cos t/4| ≤ 3/4 := by
  let a := sin v / v - 1/4
  let b := (cos v - 1)/v
  have disk : a^2+b^2 ≤ (3/4:ℝ)^2 := by
    dsimp [a,b]
    field_simp
    rw [div_le_iff₀ (sq_pos_of_ne_zero hv)]
    nlinarith [wave_trig_nonneg v, sin_sq_add_cos_sq v, sq_pos_of_ne_zero hv]
  have proj : (cos t*a+sin t*b)^2 ≤ a^2+b^2 := by
    have hid : (cos t*a+sin t*b)^2 + (sin t*a-cos t*b)^2 =
        (sin t^2+cos t^2)*(a^2+b^2) := by ring
    rw [sin_sq_add_cos_sq,one_mul] at hid
    linarith [sq_nonneg (sin t*a-cos t*b)]
  have he : (sin (t+v)-sin t)/v - cos t/4 = cos t*a+sin t*b := by
    rw [sin_add]; dsimp [a,b]; ring
  rw [he]
  exact (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 3/4)).mp
    (by simpa only [sq_abs] using proj.trans disk)

theorem centered_sinc_bound {r : ℝ} (hr : 0 < r) (t : ℝ) :
    |r*sinc (r*t)-sinc t-(r-1)/4*cos t| ≤ (3/4)*|r-1| := by
  by_cases h : r = 1
  · simp [h]
  by_cases ht : t = 0
  · subst t
    simp only [mul_zero,sinc_zero,mul_one,cos_zero]
    rw [show r-1-(r-1)/4 = (3/4)*(r-1) by ring, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3/4)]
  have hh : r-1 ≠ 0 := sub_ne_zero.mpr h
  have hv := wave_quotient_bound t ((r-1)*t) (mul_ne_zero hh ht)
  rw [show t+(r-1)*t=r*t by ring] at hv
  have he : r*sinc (r*t)-sinc t-(r-1)/4*cos t =
      (r-1)*((sin (r*t)-sin t)/((r-1)*t)-cos t/4) := by
    rw [sinc_of_ne_zero (mul_ne_zero hr.ne' ht), sinc_of_ne_zero ht]; field_simp
  rw [he,abs_mul,mul_comm (3/4)]
  exact mul_le_mul_of_nonneg_left hv (abs_nonneg _)

end Lemmata.ThreeSpaceColorBounds
