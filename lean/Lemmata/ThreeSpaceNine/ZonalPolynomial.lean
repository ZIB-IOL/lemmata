module

public import Lemmata.ThreeSpaceNine.LatitudeMultiplier
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Tactic.NormNum.RealSqrt

@[expose] public section

namespace Lemmata.ThreeSpaceNine

open Real Set MeasureTheory Polynomial

/-- The angular moments of the horizontal coordinate of a uniform circle. -/
noncomputable def cosineMoment (k : ℕ) : ℝ := (∫ t in 0..π, cos t ^ k) / π

theorem cosineMoment_odd {k : ℕ} (hk : Odd k) : cosineMoment k = 0 := by
  have H := intervalIntegral.integral_comp_sub_left (fun t : ℝ => cos t ^ k) (a := 0) (b := π) π
  simp only [Real.cos_pi_sub, hk.neg_pow, intervalIntegral.integral_neg, sub_self, sub_zero] at H
  unfold cosineMoment
  rw [show (∫ t in 0..π, cos t ^ k) = 0 by linarith]
  simp

noncomputable def momentFactor (b : ℝ) (l k : ℕ) :=
  (l.choose k : ℝ) * b^(l-k) * (sqrt (1-b^2))^k * cosineMoment k

/-- Averaging a zonal power over a latitude gives a polynomial in the
height of its center relative to the pole of the power. -/
noncomputable def zonalPolynomial (b : ℝ) (l : ℕ) : ℝ[X] :=
  ∑ k ∈ Finset.range (l+1),
    C (momentFactor b l k) * (X ^ (l-k) * (1-X^2)^(k/2))

private theorem quadratic_degree : (1-X^2 : ℝ[X]).natDegree ≤ 2 := by compute_degree

theorem zonalPolynomial_degree (b : ℝ) (l : ℕ) : (zonalPolynomial b l).natDegree ≤ l := by
  apply natDegree_sum_le_of_forall_le
  intro k hk
  apply (natDegree_C_mul_le ..).trans
  apply natDegree_mul_le.trans
  apply (Nat.add_le_add (natDegree_X_pow_le _) (natDegree_pow_le.trans (Nat.mul_le_mul_left _ quadratic_degree))).trans
  have := Finset.mem_range.mp hk
  omega

theorem zonalPolynomial_eval (b z : ℝ) (hz : z ∈ Icc (-1:ℝ) 1) (l : ℕ) :
    (zonalPolynomial b l).eval z =
      (∫ t in 0..π, (b*z+sqrt (1-b^2)*sqrt (1-z^2)*cos t)^l) / π := by
  let c (k : ℕ) := (l.choose k : ℝ) * (b*z)^(l-k) * (sqrt (1-b^2)*sqrt (1-z^2))^k
  have h (t) : (b*z+sqrt (1-b^2)*sqrt (1-z^2)*cos t)^l =
      ∑ k ∈ Finset.range (l+1), c k * cos t ^ k := by
    rw [add_comm,add_pow]
    apply Finset.sum_congr rfl
    intro k _
    simp only [c,mul_pow]
    ring
  simp_rw [h]
  rw [intervalIntegral.integral_finsetSum (fun k _ => (show Continuous (fun t : ℝ => c k * cos t ^ k) by fun_prop).intervalIntegrable ..),
    Finset.sum_div]
  simp only [zonalPolynomial,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,eval_sub,eval_one]
  apply Finset.sum_congr rfl
  intro k hk
  rw [intervalIntegral.integral_const_mul]
  have hnon : 0 ≤ 1-z^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hz.2) (show 0 ≤ 1+z by linarith [hz.1])]
  by_cases hpar : Even k
  · obtain ⟨j,hj⟩ := hpar
    have hpow : sqrt (1-z^2)^k = (1-z^2)^(k/2) := by
      rw [show k = 2*j by omega,pow_mul,Real.sq_sqrt hnon]
      simp
    simp only [momentFactor,c,cosineMoment,mul_pow,hpow]
    ring
  · have hzero := cosineMoment_odd (Nat.not_even_iff_odd.mp hpar)
    have hI : (∫ t in 0..π, cos t ^ k) = 0 := (div_eq_zero_iff.mp hzero).resolve_right pi_ne_zero
    simp [momentFactor,hzero,hI]

/-- The top coefficient is independent of the pole and is the latitude
operator's scalar on the degree-`l` quotient. -/
theorem zonalPolynomial_coeff (b : ℝ) (l : ℕ) :
    (zonalPolynomial b l).coeff l =
      ∑ k ∈ Finset.range (l+1), momentFactor b l k * (-1)^(k/2) := by
  simp only [zonalPolynomial,finsetSum_coeff,coeff_C_mul]
  apply Finset.sum_congr rfl
  intro k hk
  by_cases hpar : Even k
  · congr 1
    have hkl := Finset.mem_range.mp hk
    obtain ⟨j,hj⟩ := hpar
    rw [coeff_X_pow_mul', ite_eq_left (Nat.sub_le ..),
      show l-(l-k) = k/2*2 by omega, coeff_pow_of_natDegree_le quadratic_degree]
    norm_num [coeff_one]
  · simp [momentFactor,cosineMoment_odd (Nat.not_even_iff_odd.mp hpar)]

/-- The complex Laplace integral for the top coefficient of the latitude mean. -/
noncomputable def zonalPhase (b t : ℝ) : ℂ :=
  (b : ℂ) + ((sqrt (1-b^2) * cos t : ℝ) : ℂ) * Complex.I

theorem zonalPolynomial_laplace (b : ℝ) (l : ℕ) :
    (((zonalPolynomial b l).coeff l : ℝ) : ℂ) = (∫ t in 0..π, zonalPhase b t ^ l) / (π : ℂ) := by
  let c (k : ℕ) : ℂ := (l.choose k : ℂ) * (b : ℂ)^(l-k) * ((sqrt (1-b^2) : ℂ)*Complex.I)^k
  have he (t) : zonalPhase b t ^ l = ∑ k ∈ Finset.range (l+1), c k * ((cos t ^ k : ℝ) : ℂ) := by
    unfold zonalPhase
    rw [add_comm,add_pow]
    apply Finset.sum_congr rfl
    intro k _
    simp only [c,Complex.ofReal_mul,Complex.ofReal_pow,mul_pow]
    ring
  simp_rw [he]
  rw [zonalPolynomial_coeff, Complex.ofReal_sum, intervalIntegral.integral_finsetSum
    (fun k _ => (show Continuous (fun t : ℝ => c k * ((cos t ^ k : ℝ) : ℂ)) by fun_prop).intervalIntegrable ..),
    Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k _
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_ofReal]
  by_cases hk : Even k
  · obtain ⟨j,hj⟩ := hk
    have hI : Complex.I^k = (-1 : ℂ)^(k/2) := by
      rw [show k = 2*j by omega,pow_mul,Complex.I_sq]
      simp
    simp only [c,momentFactor,cosineMoment,Complex.ofReal_mul,Complex.ofReal_div,
      Complex.ofReal_pow,Complex.ofReal_natCast,Complex.ofReal_neg,Complex.ofReal_one,mul_pow,hI]
    ring
  · have hzero := cosineMoment_odd (Nat.not_even_iff_odd.mp hk)
    have hI : (∫ t in 0..π, cos t ^ k) = 0 := (div_eq_zero_iff.mp hzero).resolve_right pi_ne_zero
    simp [momentFactor,hzero,hI]

/-- At height one half, the averaging polynomial carries the fixed-angle decay. -/
theorem zonalPolynomial_half_bound (l : ℕ) (hl : 0 < l) :
    |(zonalPolynomial (1/2) l).coeff l| ≤ π / sqrt l := by
  have he (t) : zonalPhase (1/2) t = latitudePhase t := by
    have hs : sqrt (1-(1/2:ℝ)^2) = sqrt 3 / 2 := by
      rw [show 1-(1/2:ℝ)^2 = 3/4 by norm_num,Real.sqrt_div (by norm_num)]
      norm_num
    unfold zonalPhase
    rw [hs]
    apply Complex.ext <;> simp [latitudePhase,-Complex.ofReal_cos]
  have h := zonalPolynomial_laplace (1/2) l
  simp_rw [he] at h
  rw [← Real.norm_eq_abs,← Complex.norm_real,h]
  exact latitudeMultiplier_bound l hl

private theorem phase_disk_bounds {b : ℝ} (hb : b ∈ Icc (-1:ℝ) 1) (t : ℝ) :
    ‖zonalPhase b t‖ ≤ 1 ∧ ‖zonalPhase b t - 1‖ ≤ sqrt (2*(1-b)) := by
  let v := sqrt (1-b^2)*cos t
  have hn : 0 ≤ 1-b^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hb.2) (show 0 ≤ 1+b by linarith [hb.1])]
  have hvs : v^2 ≤ 1-b^2 := by
    dsimp [v]
    rw [mul_pow,Real.sq_sqrt hn]
    exact mul_le_of_le_one_right hn (by nlinarith [sin_sq_add_cos_sq t,sq_nonneg (sin t)])
  have he : zonalPhase b t = Complex.mk b v := by
    apply Complex.ext <;> simp [zonalPhase,v,-Complex.ofReal_cos]
  have h₁ : ‖zonalPhase b t‖^2 = b^2 + v^2 := by rw [he,Complex.sq_norm,Complex.normSq_apply]; simp [sq]
  have h₂ : ‖zonalPhase b t - 1‖^2 = (b-1)^2 + v^2 := by
    rw [he,Complex.sq_norm,Complex.normSq_apply]
    simp [sq]
  constructor
  · nlinarith [norm_nonneg (zonalPhase b t)]
  · exact Real.le_sqrt_of_sq_le (by nlinarith)

private theorem power_sub_one_bound (z : ℂ) (hz : ‖z‖ ≤ 1) (l : ℕ) :
    ‖z^l-1‖ ≤ l*‖z-1‖ := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [pow_succ,show z^l*z-1 = (z^l-1)*z+(z-1) by ring]
    calc
      _ ≤ ‖(z^l-1)*z‖+‖z-1‖ := norm_add_le ..
      _ ≤ l*‖z-1‖+‖z-1‖ := by rw [norm_mul]; exact add_le_add ((mul_le_of_le_one_right (norm_nonneg _) hz).trans ih) le_rfl
      _ = _ := by push_cast; ring

/-- At height `b`, a degree-`l` multiplier changes from its diagonal value
by at most `l` times the Euclidean chord length. -/
theorem zonalPolynomial_diagonal_bound {b : ℝ} (hb : b ∈ Icc (-1:ℝ) 1) (l : ℕ) :
    |(zonalPolynomial b l).coeff l - 1| ≤ l*sqrt (2*(1-b)) := by
  have hc : Continuous (zonalPhase b) := by unfold zonalPhase; fun_prop
  have H (t : ℝ) : ‖zonalPhase b t ^ l - 1‖ ≤ l*sqrt (2*(1-b)) :=
    (power_sub_one_bound _ (phase_disk_bounds hb t).1 l).trans (mul_le_mul_of_nonneg_left
      (phase_disk_bounds hb t).2 (Nat.cast_nonneg _))
  have h := (intervalIntegral.norm_integral_le_integral_norm (μ := volume)
    (f := fun t => zonalPhase b t ^ l - 1) pi_pos.le).trans (intervalIntegral.integral_mono_on pi_pos.le
      ((hc.pow l).sub continuous_const |>.norm |>.intervalIntegrable ..)
      (continuous_const.intervalIntegrable ..) (fun t _ => H t))
  rw [intervalIntegral.integral_sub (f := fun t => zonalPhase b t ^ l) (g := fun _ => (1 : ℂ)) (hc.pow l |>.intervalIntegrable ..) (continuous_const.intervalIntegrable ..),
    intervalIntegral.integral_const,intervalIntegral.integral_const] at h
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
  have he : (((zonalPolynomial b l).coeff l : ℂ) - 1) =
      ((∫ t in 0..π, zonalPhase b t^l) - (π:ℂ)) / π := by
    rw [zonalPolynomial_laplace]; field_simp
  rw [← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_sub,Complex.ofReal_one,he,norm_div,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos pi_pos,div_le_iff₀ pi_pos]
  simpa [Complex.real_smul,smul_eq_mul,mul_comm] using h

end Lemmata.ThreeSpaceNine
