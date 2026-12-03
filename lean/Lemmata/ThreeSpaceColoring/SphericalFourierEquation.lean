module

public import Lemmata.ThreeSpaceColoring.DirectionalMeasure
public import Lemmata.ThreeSpaceColoring.RadialCalculus

/-! # Differential equation for the spherical Fourier kernel

Adapted from OpenAI, `OAI.Analysis.Fourier.Radial`, Apache-2.0.
The sphere results here use normalized surface measure in dimension three. -/

public section

namespace Lemmata.ThreeSpaceColoring

open MeasureTheory Set Metric Filter
open scoped Topology ENNReal Pointwise

noncomputable section

theorem ae_sphere_inner_bound (v : Space) :
    ∀ᵐ ω ∂directionLaw, |inner ℝ v ω| ≤ ‖v‖ := by
  filter_upwards [ae_directionLaw_norm] with ω hω
  simpa only [hω, mul_one] using abs_real_inner_le_norm v ω

theorem integrable_sphere_inner (v : Space) :
    Integrable (fun ω => inner ℝ v ω) directionLaw := by
  apply (integrable_const (μ := directionLaw) ‖v‖).mono' (by fun_prop)
  exact ae_sphere_inner_bound v

@[expose] def sphereCosineLineDeriv (x v : Space) (t : ℝ) : ℝ :=
  ∫ ω, -(inner ℝ v ω) * Real.sin (inner ℝ (x + t • v) ω) ∂directionLaw

@[expose] def sphereCosineLineSecond (x v : Space) (t : ℝ) : ℝ :=
  ∫ ω, -(inner ℝ v ω) ^ 2 * Real.cos (inner ℝ (x + t • v) ω) ∂directionLaw

theorem hasDerivAt_sphereCosineLine (x v : Space) (t : ℝ) :
    HasDerivAt (fun s => sphereCosineKernel (x + s • v)) (sphereCosineLineDeriv x v t) t := by
  have H := hasDerivAt_cosineIntegral
    (w := fun _ : Space => (1 : ℝ))
    (a := fun ω => inner ℝ x ω) (b := fun ω => inner ℝ v ω)
    (integrable_const _) (by fun_prop) (by fun_prop) (ae_sphere_inner_bound v) t
  simpa only [sphereCosineKernel, sphereCosineLineDeriv, one_mul, neg_mul,
    inner_add_left, real_inner_smul_left] using H

theorem hasDerivAt_sphereCosineLineDeriv (x v : Space) (t : ℝ) :
    HasDerivAt (sphereCosineLineDeriv x v) (sphereCosineLineSecond x v t) t := by
  have H := hasDerivAt_sineIntegral (integrable_sphere_inner v).neg
    (a := fun ω => inner ℝ x ω) (b := fun ω => inner ℝ v ω)
    (by fun_prop) (by fun_prop) (ae_sphere_inner_bound v) t
  convert H using 1
  · funext s
    simp only [sphereCosineLineDeriv, inner_add_left, real_inner_smul_left, Pi.neg_apply]
  · apply integral_congr_ae
    filter_upwards [] with ω
    simp only [inner_add_left, real_inner_smul_left, Pi.neg_apply]
    ring

theorem hasDerivAt_axisSphereCosineKernel (v : Space) (t : ℝ) :
    HasDerivAt (axisSphereCosineKernel v) (sphereCosineLineDeriv 0 v t) t := by
  change HasDerivAt (fun s => sphereCosineKernel (s • v)) _ t
  simpa only [zero_add] using hasDerivAt_sphereCosineLine 0 v t

theorem norm_orthogonal_line {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {v w : E} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hvw : inner ℝ v w = 0) (r t : ℝ) :
    ‖r • v + t • w‖ = radialTransverseCurve r t := by
  have H : ‖r • v + t • w‖ ^ 2 = r ^ 2 + t ^ 2 := by
    rw [norm_add_sq_real]
    simp only [norm_smul, Real.norm_eq_abs, hv, hw, mul_one,
      real_inner_smul_left, real_inner_smul_right, hvw, mul_zero, add_zero,
      sq_abs]
  calc
    _ = Real.sqrt (‖r • v + t • w‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ = radialTransverseCurve r t := congrArg Real.sqrt H

theorem sphereCosine_transverse_deriv {v w : Space}
    (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hvw : inner ℝ v w = 0)
    {r : ℝ} (hr : 0 < r) (t : ℝ) :
    sphereCosineLineDeriv (r • v) w t =
      sphereCosineLineDeriv 0 v (radialTransverseCurve r t) *
        (t / radialTransverseCurve r t) := by
  have H := (hasDerivAt_axisSphereCosineKernel v (radialTransverseCurve r t)).comp t
    (hasDerivAt_radialTransverseCurve hr t)
  have Heq : (fun s => sphereCosineKernel (r • v + s • w)) =
      (fun s => axisSphereCosineKernel v (radialTransverseCurve r s)) := by
    funext s
    rw [sphereCosineKernel_radial hv, norm_orthogonal_line hv hw hvw]
  apply (hasDerivAt_sphereCosineLine (r • v) w t).unique
  rw [Heq]
  exact H

theorem sphereCosine_transverse_second {v w : Space}
    (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hvw : inner ℝ v w = 0)
    {r : ℝ} (hr : 0 < r) :
    sphereCosineLineSecond (r • v) w 0 = sphereCosineLineDeriv 0 v r / r := by
  have H := hasDerivAt_radialTransverseSecond hr
    (hasDerivAt_sphereCosineLineDeriv 0 v r)
  apply (hasDerivAt_sphereCosineLineDeriv (r • v) w 0).unique
  have Heq : sphereCosineLineDeriv (r • v) w =
      (fun t => sphereCosineLineDeriv 0 v (radialTransverseCurve r t) *
        (t / radialTransverseCurve r t)) := by
    funext t
    exact sphereCosine_transverse_deriv hv hw hvw hr t
  rw [Heq]
  exact H

theorem integrable_sphereCosine_second (x v : Space) :
    Integrable (fun ω => -(inner ℝ v ω) ^ 2 * Real.cos (inner ℝ x ω))
      directionLaw := by
  apply (integrable_const (μ := directionLaw) (‖v‖ ^ 2)).mono'
    (by fun_prop)
  filter_upwards [ae_sphere_inner_bound v] with ω hω
  simp only [Real.norm_eq_abs, abs_mul, abs_neg, abs_pow]
  calc
    _ ≤ ‖v‖ ^ 2 * 1 := mul_le_mul (by gcongr) (Real.abs_cos_le_one _)
      (abs_nonneg _) (sq_nonneg _)
    _ = _ := mul_one _

theorem sum_sphereCosineLineSecond
    (b : OrthonormalBasis (Fin 3) ℝ Space) (x : Space) :
    ∑ j, sphereCosineLineSecond x (b j) 0 = -sphereCosineKernel x := by
  simp only [sphereCosineLineSecond, zero_smul, add_zero]
  rw [← MeasureTheory.integral_finsetSum _ (fun j _ => integrable_sphereCosine_second x (b j))]
  calc
    _ = ∫ ω, -Real.cos (inner ℝ x ω) ∂directionLaw := by
      apply integral_congr_ae
      filter_upwards [ae_directionLaw_norm] with ω hω
      rw [← Finset.sum_mul, Finset.sum_neg_distrib, b.sum_sq_inner_right, hω]
      ring
    _ = -sphereCosineKernel x := integral_neg _

theorem sphereCosineLineSecond_axis (v : Space) (r : ℝ) :
    sphereCosineLineSecond (r • v) v 0 = sphereCosineLineSecond 0 v r := by
  simp only [sphereCosineLineSecond, zero_smul, add_zero, zero_add]

theorem sphereCosine_bessel_equation
    (b : OrthonormalBasis (Fin 3) ℝ Space) (i : Fin 3)
    {r : ℝ} (hr : 0 < r) :
    sphereCosineLineSecond 0 (b i) r =
      -((3 : ℝ) - 1) / r * sphereCosineLineDeriv 0 (b i) r -
        axisSphereCosineKernel (b i) r := by
  have H := sum_sphereCosineLineSecond b (r • b i)
  have heq (j : Fin 3) : sphereCosineLineSecond (r • b i) (b j) 0 =
      sphereCosineLineDeriv 0 (b i) r / r +
        if j = i then sphereCosineLineSecond 0 (b i) r -
          sphereCosineLineDeriv 0 (b i) r / r else 0 := by
    by_cases hji : j = i
    · subst j
      rw [sphereCosineLineSecond_axis, ite_eq_left rfl]
      ring
    · rw [ite_eq_right hji, add_zero]
      exact sphereCosine_transverse_second (b.norm_eq_one i) (b.norm_eq_one j)
        (b.inner_eq_zero (Ne.symm hji)) hr
  simp_rw [heq] at H
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at H
  change _ = -axisSphereCosineKernel (b i) r at H
  linear_combination H

theorem hasDerivAt_sphereCosine_bessel
    (b : OrthonormalBasis (Fin 3) ℝ Space) (i : Fin 3)
    {r : ℝ} (hr : 0 < r) :
    HasDerivAt (sphereCosineLineDeriv 0 (b i))
      (-((3 : ℝ) - 1) / r * sphereCosineLineDeriv 0 (b i) r -
        axisSphereCosineKernel (b i) r) r := by
  rw [← sphereCosine_bessel_equation b i hr]
  exact hasDerivAt_sphereCosineLineDeriv 0 (b i) r

end

end Lemmata.ThreeSpaceColoring
