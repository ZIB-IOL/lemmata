module

public import Lemmata.ThreeSpaceColoring.Latitude
public import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace

@[expose] public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring Real Set MeasureTheory MeasureTheory.Measure Metric Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace

/-- Stereographic plane coordinates with the north pole omitted. -/
noncomputable def stereoWeight (z : ℂ) : ℝ := 1+Complex.normSq z
theorem stereoWeight_pos (z : ℂ) : 0 < stereoWeight z := by
  dsimp only [stereoWeight]; linarith [Complex.normSq_nonneg z]
theorem one_le_stereoWeight (z : ℂ) : 1 ≤ stereoWeight z := by
  dsimp only [stereoWeight]; linarith [Complex.normSq_nonneg z]

noncomputable def fromPlane (z : ℂ) : UnitSphere :=
  ⟨WithLp.toLp 2 ![2*z.re/stereoWeight z,2*z.im/stereoWeight z,1-2/stereoWeight z],by
    rw [mem_sphere,dist_zero_right,← sq_eq_sq₀ (norm_nonneg _) zero_le_one,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three]
    change (2*z.re/stereoWeight z)^2+(2*z.im/stereoWeight z)^2+(1-2/stereoWeight z)^2 = 1^2
    field_simp [(stereoWeight_pos z).ne']
    simp only [stereoWeight,Complex.normSq_apply]; ring⟩

noncomputable def toPlane (u : UnitSphere) : ℂ :=
  ⟨(u:Space) 0/(1-(u:Space) 2),(u:Space) 1/(1-(u:Space) 2)⟩

theorem toPlane_fromPlane (z : ℂ) : toPlane (fromPlane z) = z := by
  apply Complex.ext
  · change (2*z.re/stereoWeight z)/(1-(1-2/stereoWeight z)) = z.re
    field_simp [(stereoWeight_pos z).ne']; ring
  · change (2*z.im/stereoWeight z)/(1-(1-2/stereoWeight z)) = z.im
    field_simp [(stereoWeight_pos z).ne']; ring

private theorem unit_coords (u : UnitSphere) : (u:Space) 0 ^ 2 + (u:Space) 1 ^ 2 + (u:Space) 2 ^ 2 = 1 := by
  have H := EuclideanSpace.real_norm_sq_eq (u:Space)
  rw [mem_sphere_zero_iff_norm.mp u.prop,one_pow,Fin.sum_univ_three] at H
  exact H.symm

private theorem height_ne_one {u : UnitSphere} (h : u ≠ northPole) : 1-(u:Space) 2 ≠ 0 := by
  intro hz
  have hu : (u:Space) 2 = 1 := by linarith
  have H := unit_coords u
  rw [hu] at H
  have hx : (u:Space) 0 = 0 := by nlinarith [sq_nonneg ((u:Space) 0),sq_nonneg ((u:Space) 1)]
  have hy : (u:Space) 1 = 0 := by nlinarith [sq_nonneg ((u:Space) 1)]
  apply h
  apply Subtype.ext
  ext i; fin_cases i <;> simp [northPole,hx,hy,hu]

theorem fromPlane_toPlane {u : UnitSphere} (h : u ≠ northPole) : fromPlane (toPlane u) = u := by
  have hz := height_ne_one h
  have he : stereoWeight (toPlane u) = 2/(1-(u:Space) 2) := by
    simp only [stereoWeight,Complex.normSq_apply,toPlane]
    field_simp [hz]; nlinarith [unit_coords u]
  apply Subtype.ext
  ext i
  fin_cases i
  · change 2*((u:Space) 0/(1-(u:Space) 2))/stereoWeight (toPlane u) = (u:Space) 0
    rw [he]; field_simp
  · change 2*((u:Space) 1/(1-(u:Space) 2))/stereoWeight (toPlane u) = (u:Space) 1
    rw [he]; field_simp
  · change 1-2/stereoWeight (toPlane u) = (u:Space) 2
    rw [he]; field_simp; ring

theorem continuous_fromPlane : Continuous fromPlane := by
  unfold fromPlane
  apply Continuous.subtype_mk
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro i
  have hw : Continuous stereoWeight := continuous_const.add Complex.continuous_normSq
  fin_cases i
  · exact (continuous_const.mul Complex.continuous_re).div hw (fun z => (stereoWeight_pos z).ne')
  · exact (continuous_const.mul Complex.continuous_im).div hw (fun z => (stereoWeight_pos z).ne')
  · exact continuous_const.sub (continuous_const.div hw (fun z => (stereoWeight_pos z).ne'))

theorem measurable_toPlane : Measurable toPlane := by
  let xy (u : UnitSphere) := ((u:Space) 0/(1-(u:Space) 2),(u:Space) 1/(1-(u:Space) 2))
  have hm : Measurable xy := by unfold xy; fun_prop
  exact Complex.equivRealProdCLM.symm.continuous.measurable.comp hm

/-- The chord distance formula in these coordinates, without square roots. -/
theorem fromPlane_dist_sq (z w : ℂ) : dist (fromPlane z) (fromPlane w)^2 *
    (stereoWeight z * stereoWeight w) = 4 * dist z w^2 := by
  change dist ((fromPlane z):Space) ((fromPlane w):Space)^2 * _ = _
  rw [dist_eq_norm,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three,dist_eq_norm,Complex.sq_norm]
  change ((2*z.re/stereoWeight z-2*w.re/stereoWeight w)^2+
    (2*z.im/stereoWeight z-2*w.im/stereoWeight w)^2+
    ((1-2/stereoWeight z)-(1-2/stereoWeight w))^2)*_ = _
  field_simp [(stereoWeight_pos z).ne',(stereoWeight_pos w).ne']
  simp only [stereoWeight,Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
  ring

theorem fromPlane_ne_north (z : ℂ) : fromPlane z ≠ northPole := by
  intro h
  have he := congrArg (fun u : UnitSphere => (u:Space) 2) h
  change 1-2/stereoWeight z = 1 at he
  linarith [div_pos (by norm_num : (0:ℝ) < 2) (stereoWeight_pos z)]

theorem continuousAt_toPlane {u : UnitSphere} (h : u ≠ northPole) : ContinuousAt toPlane u := by
  let xy (v : UnitSphere) := ((v:Space) 0/(1-(v:Space) 2),(v:Space) 1/(1-(v:Space) 2))
  have hd := height_ne_one h
  have hm : ContinuousAt xy u := by unfold xy; fun_prop (disch := assumption)
  exact Complex.equivRealProdCLM.symm.continuous.continuousAt.comp hm

theorem lipschitz_fromPlane : LipschitzWith 2 fromPlane := by
  apply LipschitzWith.of_dist_le_mul
  intro z w
  change dist (fromPlane z) (fromPlane w) ≤ 2*dist z w
  apply (sq_le_sq₀ dist_nonneg (by positivity)).mp
  have H := fromPlane_dist_sq z w
  have h := mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le (one_le_stereoWeight z)
    (one_le_stereoWeight w)) (sq_nonneg (dist (fromPlane z) (fromPlane w)))
  nlinarith

theorem dist_le_fromPlane_on_disk {z w : ℂ} {R : ℝ} (hz : ‖z‖ ≤ R) (hw : ‖w‖ ≤ R) :
    dist z w ≤ (1+R^2)*dist (fromPlane z) (fromPlane w) := by
  have bound (u : ℂ) (h : ‖u‖ ≤ R) : stereoWeight u ≤ 1+R^2 := by
    unfold stereoWeight; rw [← Complex.sq_norm]; gcongr
  have h := mul_le_mul (bound z hz) (bound w hw) (stereoWeight_pos w).le (by positivity)
  have he := fromPlane_dist_sq z w
  have H := mul_le_mul_of_nonneg_left h (sq_nonneg (dist (fromPlane z) (fromPlane w)))
  rw [he] at H
  apply (sq_le_sq₀ dist_nonneg (mul_nonneg (by positivity) dist_nonneg)).mp
  nlinarith [sq_nonneg (dist z w)]

end Lemmata.ThreeSpaceNine
