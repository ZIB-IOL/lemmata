module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

public section

namespace Lemmata.ThreeSpaceNine

open Real Set MeasureTheory

/-- Laplace integral for the degree-`l` zonal multiplier at height one half. -/
@[expose] noncomputable def latitudePhase (t : ℝ) : ℂ :=
  ⟨1/2, Real.sqrt 3 / 2 * Real.cos t⟩

@[expose] noncomputable def latitudeMultiplier (l : ℕ) : ℂ :=
  (∫ t in 0..π, latitudePhase t ^ l) / (π : ℂ)

private theorem phase_continuous : Continuous latitudePhase := by
  have he (t : ℝ) : latitudePhase t = (1/2 : ℂ) + ((sqrt 3 / 2 * cos t : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [latitudePhase,-Complex.ofReal_cos]
  simp_rw [funext he]
  fun_prop

private theorem phase_norm_sq (t : ℝ) : ‖latitudePhase t‖ ^ 2 = 1 - 3/4 * sin t ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  change 1/2 * (1/2) + (sqrt 3 / 2 * cos t) * (sqrt 3 / 2 * cos t) = _
  nlinarith [Real.sin_sq_add_cos_sq t, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3),
    congrArg (fun r : ℝ => r * cos t ^ 2) (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3))]

private theorem phase_norm_reflect (t : ℝ) : ‖latitudePhase (π-t)‖ = ‖latitudePhase t‖ := by
  have h : ‖latitudePhase (π-t)‖^2 = ‖latitudePhase t‖^2 := by simp [phase_norm_sq, Real.sin_pi_sub]
  nlinarith [norm_nonneg (latitudePhase t),norm_nonneg (latitudePhase (π-t))]

private theorem phase_pow_bound (l : ℕ) {t : ℝ} (ht : t ∈ Icc 0 (π/2)) :
    ‖latitudePhase t‖ ^ l ≤ (1 + (sqrt l / π * t)^2)⁻¹ := by
  let a := ‖latitudePhase t‖
  let d := (t/π)^2
  have ha : 0 ≤ a := norm_nonneg _
  have hs := phase_norm_sq t
  change a^2 = _ at hs
  have ha1 : a ≤ 1 := by nlinarith [sq_nonneg (sin t)]
  have hw := Real.mul_le_sin ht.1 ht.2
  have hsin := sq_le_sq' (by linarith [Real.sin_nonneg_of_mem_Icc (show t ∈ Icc 0 π from
    ⟨ht.1,by linarith [ht.2,pi_pos]⟩), mul_nonneg (by positivity : 0 ≤ 2 / π) ht.1]) hw
  have hdiff : d ≤ 1-a := by
    change (t/π)^2 ≤ _
    have he : (2 / π * t)^2 = 4*(t/π)^2 := by ring
    rw [he] at hsin
    nlinarith [sq_nonneg (1-a), sq_nonneg (t/π)]
  have hd : 0 ≤ d := sq_nonneg _
  have hp : a * (1+d) ≤ 1 := by nlinarith [mul_nonneg hd (sub_nonneg.mpr ha1)]
  have hh := mul_le_mul_of_nonneg_left (one_add_mul_le_pow (a := d) (by linarith) l) (pow_nonneg ha l)
  have he : (sqrt l / π * t)^2 = l*d := by
    dsimp [d]
    rw [mul_pow,div_pow,Real.sq_sqrt (Nat.cast_nonneg _),div_pow]
    ring
  rw [he, ← one_div,le_div_iff₀ (by positivity)]
  exact hh.trans (by rw [← mul_pow]; exact pow_le_one₀ (mul_nonneg ha (by linarith)) hp)

private theorem phase_half_integral (l : ℕ) (hl : 0 < l) :
    (∫ t in 0..π/2, ‖latitudePhase t‖ ^ l) ≤ π^2 / (2 * sqrt l) := by
  let k := sqrt l / π
  have hk : 0 < k := by dsimp [k]; positivity
  have hm := intervalIntegral.integral_mono_on (μ := volume) (a := (0:ℝ)) (b := π/2) (by positivity)
    ((phase_continuous.norm.pow l).intervalIntegrable ..)
    (g := fun t => (1+(k*t)^2)⁻¹) ((show Continuous (fun t : ℝ => (1+(k*t)^2)⁻¹) from
      (continuous_const.add ((continuous_const.mul continuous_id).pow 2)).inv₀
        (fun t => by have := sq_nonneg (k*t); dsimp; linarith)).intervalIntegrable ..)
    (fun t ht => phase_pow_bound l ht)
  apply hm.trans
  rw [intervalIntegral.integral_comp_mul_left (fun v : ℝ => (1+v^2)⁻¹) hk.ne',
    integral_inv_one_add_sq, mul_zero, Real.arctan_zero,sub_zero,smul_eq_mul]
  have h := mul_le_mul_of_nonneg_left (Real.arctan_lt_pi_div_two (k*(π/2))).le (inv_nonneg.mpr hk.le)
  convert h using 1
  dsimp [k]
  rw [inv_div]
  ring

/-- The fixed-latitude multiplier has the inverse-square-root decay needed
for the half-order rotation estimate. -/
theorem latitudeMultiplier_bound (l : ℕ) (hl : 0 < l) :
    ‖latitudeMultiplier l‖ ≤ π / sqrt l := by
  have hp := phase_half_integral l hl
  have hsym : (∫ t in π/2..π, ‖latitudePhase t‖ ^ l) = ∫ t in 0..π/2, ‖latitudePhase t‖ ^ l := by
    have H := intervalIntegral.integral_comp_sub_left (fun t : ℝ => ‖latitudePhase t‖ ^ l)
      (a := π/2) (b := π) π
    simpa [phase_norm_reflect,show π-π/2 = π/2 by ring] using H
  have h := intervalIntegral.norm_integral_le_integral_norm (μ := volume) (f := fun t => latitudePhase t ^ l) pi_pos.le
  simp only [norm_pow] at h
  rw [← intervalIntegral.integral_add_adjacent_intervals (f := fun t => ‖latitudePhase t‖^l) ((phase_continuous.norm.pow l).intervalIntegrable
    (μ := volume) 0 (π/2)) ((phase_continuous.norm.pow l).intervalIntegrable (μ := volume) (π/2) π),hsym] at h
  rw [latitudeMultiplier,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pi_pos,
    div_le_iff₀ pi_pos]
  calc
    _ ≤ _ := h
    _ ≤ π^2 / (2 * sqrt l) + π^2 / (2 * sqrt l) := add_le_add hp hp
    _ = _ := by ring

end Lemmata.ThreeSpaceNine
