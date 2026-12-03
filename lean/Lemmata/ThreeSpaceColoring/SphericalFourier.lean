module

public import Lemmata.ThreeSpaceColoring.SphericalFourierEquation
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-! # The Fourier multiplier of normalized surface measure in dimension three -/

public section

namespace Lemmata.ThreeSpaceColoring

open MeasureTheory Set Filter
open scoped Topology

/-- The radial Fourier integral of normalized surface measure is the sinc function. -/
theorem sphereCosineKernel_eq_sinc (x : Space) :
    sphereCosineKernel x = Real.sinc ‖x‖ := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  let v := b 0
  let f := axisSphereCosineKernel v
  let d := sphereCosineLineDeriv 0 v
  have hf (r : ℝ) : HasDerivAt f (d r) r := hasDerivAt_axisSphereCosineKernel v r
  have hd (r : ℝ) (hr : 0 < r) : HasDerivAt d (-2/r*d r - f r) r := by
    convert hasDerivAt_sphereCosine_bessel b 0 hr using 1
    norm_num [f, d, v]
  have hfc : Continuous f := continuous_iff_continuousAt.mpr fun r => (hf r).continuousAt
  have hdc : Continuous d := continuous_iff_continuousAt.mpr
    fun r => (hasDerivAt_sphereCosineLineDeriv 0 v r).continuousAt
  let u (r : ℝ) := r * f r - Real.sin r
  let z (r : ℝ) := f r + r * d r - Real.cos r
  have hu (r : ℝ) : HasDerivAt u (z r) r := by
    have H := (((hasDerivAt_id r).mul (hf r)).sub (Real.hasDerivAt_sin r))
    change HasDerivAt u (1 * f r + r * d r - Real.cos r) r at H
    simpa only [one_mul, z] using H
  have hz (r : ℝ) (hr : 0 < r) : HasDerivAt z (-u r) r := by
    have H := (((hf r).add ((hasDerivAt_id r).mul (hd r hr))).sub (Real.hasDerivAt_cos r))
    change HasDerivAt z (d r + (1 * d r + r * (-2/r*d r - f r)) - -Real.sin r) r at H
    convert H using 1
    dsimp only [u]
    field_simp
    ring
  let energy (r : ℝ) := (u r)^2 + (z r)^2
  have hE (r : ℝ) (hr : 0 < r) : HasDerivAt energy 0 r := by
    have H := (((hu r).pow 2).add ((hz r hr).pow 2))
    change HasDerivAt energy _ r at H
    convert H using 1
    ring
  have hEc : Continuous energy := by dsimp [energy,u,z]; fun_prop
  obtain ⟨a, ha⟩ := isOpen_Ioi.exists_is_const_of_deriv_eq_zero isPreconnected_Ioi
    (fun r hr => (hE r hr).differentiableAt.differentiableWithinAt) (fun r hr => (hE r hr).deriv)
  have heq : EqOn energy (fun _ => a) (Ici 0) := by
    rw [← closure_Ioi (a := (0 : ℝ))]
    exact (show EqOn energy (fun _ => a) (Ioi 0) from fun r hr => ha r hr).closure hEc continuous_const
  have hf0 : f 0 = 1 := by simp [f, axisSphereCosineKernel, sphereCosineKernel]
  have ha0 : a = 0 := by simpa [energy, u, z, hf0] using (heq (show 0 ∈ Ici (0 : ℝ) from le_rfl)).symm
  have hzero := heq (show ‖x‖ ∈ Ici (0 : ℝ) from norm_nonneg _)
  change (u ‖x‖)^2 + (z ‖x‖)^2 = a at hzero
  have hsin : ‖x‖ * f ‖x‖ = Real.sin ‖x‖ := by
    have hu0 : u ‖x‖ = 0 := by nlinarith [sq_nonneg (z ‖x‖), sq_nonneg (u ‖x‖)]
    exact sub_eq_zero.mp hu0
  rw [sphereCosineKernel_radial (v := v) (b.norm_eq_one 0)]
  change f ‖x‖ = Real.sinc ‖x‖
  by_cases hx : ‖x‖ = 0
  · simp [hx, hf0]
  · rw [Real.sinc_of_ne_zero hx, eq_div_iff hx, mul_comm]
    exact hsin

end Lemmata.ThreeSpaceColoring
