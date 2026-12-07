module

public import Lemmata.ThreeSpaceColorBounds.Spheres.Circle
public import Lemmata.ThreeSpaceColorBounds.Spheres.Frames

/-! Similarity charts for successive round sections and the terminal angular circle. -/
@[expose] public section
namespace Lemmata.ThreeSpaceColorBounds.Spheres
open Metric Set Real
open Lemmata.ThreeSpaceColoring (AngularCircle)
variable {m j : ℕ}
noncomputable section

def chartVec (h t : ℝ) (u : E m) : E (m+1) :=
  WithLp.toLp 2 (Fin.cons h (fun i => t * u i))

private theorem chart_norm (h t : ℝ) (u : E m) : ‖chartVec h t u‖^2 = h^2 + t^2 * ‖u‖^2 := by
  simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ (n := m)]
  change h ^ 2 + (∑ i, (t * u i)^2) = _
  simp only [mul_pow, Finset.mul_sum]

private theorem chart_dist (h t : ℝ) (ht : 0 ≤ t) (u v : E m) :
    dist (chartVec h t u) (chartVec h t v) = t * dist u v := by
  rw [dist_eq_norm, dist_eq_norm]
  have he : chartVec h t u - chartVec h t v = chartVec 0 t (u-v) := by
    ext i
    refine Fin.cases ?_ (fun a => ?_) i
    · change h - h = 0
      ring
    · change t * u a - t * v a = t * (u a - v a)
      ring
  rw [he, ← sq_eq_sq₀ (norm_nonneg _) (mul_nonneg ht (norm_nonneg _)), chart_norm, mul_pow]
  ring

def sectionScale (j : ℕ) := sqrt (1 - (height j)^2)

theorem scale_pos (hj : 0 < j) : 0 < sectionScale j := by
  have h := height_range hj
  apply Real.sqrt_pos.mpr
  nlinarith [mul_pos (sub_pos.mpr h.2) (show 0 < 1+height j by linarith [h.1])]

private theorem scale_sq (hj : 0 < j) : sectionScale j ^ 2 = 1 - (height j)^2 :=
  Real.sq_sqrt (Real.sqrt_pos.mp (scale_pos hj)).le

def sectionAtPole (hj : 0 < j) (u : S m) : S (m+1) :=
  ⟨chartVec (height j) (sectionScale j) u.val, mem_sphere_zero_iff_norm.mpr (by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [chart_norm, scale_sq hj, norm_eq_of_mem_sphere u]
    ring)⟩

theorem dist_section (hj : 0 < j) (u v : S m) :
    dist (sectionAtPole hj u) (sectionAtPole hj v) = sectionScale j * dist u v :=
  chart_dist _ _ (scale_pos hj).le u.val v.val

theorem section_unit (hj : 0 < j) (u : S m) :
    radius j * dist (sectionAtPole hj u) (pole m) = 1 := by
  apply (sq_eq_sq₀ (mul_nonneg (radius_pos hj).le dist_nonneg) zero_le_one).mp
  have h : (sectionAtPole hj u).val - (pole m).val = chartVec (height j-1) (sectionScale j) u.val := by
    ext i
    refine Fin.cases ?_ (fun a => ?_) i
    · simp [pole, sectionAtPole, chartVec]
    · simp [pole, sectionAtPole, chartVec]
  rw [mul_pow]
  change radius j ^ 2 * dist (sectionAtPole hj u).val (pole m).val ^ 2 = _
  rw [dist_eq_norm, h, chart_norm, scale_sq hj, norm_eq_of_mem_sphere u]
  convert unit_step_sq hj using 1 <;> ring

def angularPoint (t : AngularCircle) : S 2 :=
  ⟨WithLp.toLp 2 ![Angle.cos t, Angle.sin t], mem_sphere_zero_iff_norm.mpr (by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    exact (Angle.cos_sq_add_sin_sq t).trans (one_pow 2).symm)⟩

theorem continuous_angularPoint : Continuous angularPoint := by
  apply Continuous.subtype_mk
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact Angle.continuous_cos
  · exact Angle.continuous_sin

theorem angularPoint_injective : Function.Injective angularPoint := by
  intro t s he
  have hc := congrArg (fun u : S 2 => u.val 0) he
  have hs := congrArg (fun u : S 2 => u.val 1) he
  change Angle.cos t = Angle.cos s at hc
  change Angle.sin t = Angle.sin s at hs
  change (t : Angle) = (s : Angle)
  rw [← Angle.coe_toReal t, ← Angle.coe_toReal s]
  apply Angle.cos_sin_inj
  · exact (Angle.cos_toReal t).trans (hc.trans (Angle.cos_toReal s).symm)
  · exact (Angle.sin_toReal t).trans (hs.trans (Angle.sin_toReal s).symm)

theorem angular_unit_step (hj : 0 < j) (t : AngularCircle) :
    radius j * dist (angularPoint t) (angularPoint (t + (angle j : AngularCircle))) = 1 := by
  apply (sq_eq_sq₀ (mul_nonneg (radius_pos hj).le dist_nonneg) zero_le_one).mp
  rw [mul_pow]
  have chord : dist (angularPoint t) (angularPoint (t + (angle j : AngularCircle))) ^ 2 =
      2 - 2*height j := by
    change dist (angularPoint t).val (angularPoint (t + (angle j : AngularCircle))).val ^ 2 = _
    rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    let a : Angle := angle j
    let w : Angle := t
    change (Angle.cos w - Angle.cos (w+a))^2 + (Angle.sin w - Angle.sin (w+a))^2 = _
    rw [Angle.cos_add, Angle.sin_add, ← cos_angle hj]
    change _ = 2 - 2 * Angle.cos a
    linear_combination (1-2*Angle.cos a+(Angle.cos a)^2+(Angle.sin a)^2) * Angle.cos_sq_add_sin_sq t + Angle.cos_sq_add_sin_sq a
  rw [chord, unit_step_sq hj, one_pow]
end
end Lemmata.ThreeSpaceColorBounds.Spheres
