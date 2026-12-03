module

public import Lemmata.ThreeSpaceColoring.WeakEdge

/-! # Heights along a tilted neighbor circle -/

public section

namespace Lemmata.ThreeSpaceColoring

open MeasureTheory Set Real Metric Filter
open scoped ENNReal

/-- Nonsingular affine changes of a real variable preserve null sets. -/
theorem quasiMeasurePreserving_affine {a b : ℝ} (hb : b ≠ 0) :
    QuasiMeasurePreserving (fun t : ℝ => a+b*t) volume volume := by
  refine ⟨by fun_prop,Measure.AbsolutelyContinuous.mk (fun S hS hz => ?_)⟩
  rw [Measure.map_apply (by fun_prop) hS]
  change volume ((b*·) ⁻¹' ((a+·) ⁻¹' S)) = 0
  rw [Real.volume_preimage_mul_left hb,measure_preimage_add, hz,mul_zero]

theorem quasiMeasurePreserving_cos_angle :
    QuasiMeasurePreserving (fun t : AngularCircle => Angle.cos t) angleLaw volume := by
  have hh : heightLaw ≪ volume := Measure.smul_absolutelyContinuous.trans Measure.restrict_le_self.absolutelyContinuous
  have h : QuasiMeasurePreserving twoStepHeight angleLaw volume :=
    ⟨(continuous_const.add (continuous_const.mul Angle.continuous_cos) : Continuous twoStepHeight).measurable,
      twoStepHeight_ac.trans hh⟩
  have he : (fun t : AngularCircle => Angle.cos t) =
      (fun z : ℝ => -1/3+(4/3)*z) ∘ twoStepHeight := by
    funext t
    change Angle.cos t = -1/3+(4/3)*(1/4+3/4*Angle.cos t)
    ring
  rw [he]
  exact (quasiMeasurePreserving_affine (by norm_num : (4/3:ℝ) ≠ 0)).comp h

/-- A nonpolar center has a neighbor circle with an absolutely continuous
height marginal. In particular it avoids every null family of latitudes. -/
theorem quasiMeasurePreserving_neighbor_height (U : FrameGroup)
    (ht : |(rotate U northPole : Space) 2| < 1) :
    QuasiMeasurePreserving (fun t => (rotate U (neighborCircle t) : Space) 2) angleLaw volume := by
  let q := rotate U⁻¹ northPole
  let z := (q : Space) 2
  have hq : rotate U q = northPole := by
    change rotate U (rotate U⁻¹ northPole) = northPole
    rw [← rotate_mul,mul_inv_cancel]; rfl
  have he (v : UnitSphere) : (rotate U v : Space) 2 = inner ℝ (q : Space) (v : Space) := by
    rw [← inner_north,← hq]
    exact Unitary.inner_map_map U _ _
  have hz : (rotate U northPole : Space) 2 = z := by rw [he,real_inner_comm,inner_north]
  let R := sqrt (1-z^2) * sqrt (1-(1/2:ℝ)^2)
  have hp : R ≠ 0 := by
    have hh := abs_lt.mp (hz ▸ ht)
    have hp : 0 < (1-z)*(1+z) := mul_pos (sub_pos.mpr hh.2) (by linarith [hh.1])
    exact mul_ne_zero (sqrt_pos_of_pos (by nlinarith : 0 < 1-z^2)).ne' (sqrt_pos_of_pos (by norm_num)).ne'
  let a := longitude q
  have hf (t : AngularCircle) : (rotate U (neighborCircle t) : Space) 2 =
      z/2 + R*Angle.cos (t-a) := by
    rw [he,← latitude_height_longitude q,PiLp.inner_apply,Fin.sum_univ_three]
    change (sqrt (1-(1/2:ℝ)^2)*Angle.cos t)*(sqrt (1-z^2)*Angle.cos a) +
      (sqrt (1-(1/2:ℝ)^2)*Angle.sin t)*(sqrt (1-z^2)*Angle.sin a)+(1/2)*z = _
    have hcos (u v : Angle) : Angle.cos (u-v) = Angle.cos u * Angle.cos v + Angle.sin u * Angle.sin v := by
      rw [sub_eq_add_neg u v, Angle.cos_add,Angle.cos_neg,Angle.sin_neg]; ring
    let u : Angle := t
    let v : Angle := a
    change (sqrt (1-(1/2:ℝ)^2)*Angle.cos u)*(sqrt (1-z^2)*Angle.cos v) +
      (sqrt (1-(1/2:ℝ)^2)*Angle.sin u)*(sqrt (1-z^2)*Angle.sin v)+(1/2)*z = z/2 + R*Angle.cos (u-v)
    rw [hcos u v]
    dsimp [R]; ring
  have hshift : QuasiMeasurePreserving (fun t : AngularCircle => t-a) angleLaw angleLaw := by
    simpa only [sub_eq_add_neg] using (measurePreserving_add_right angleLaw (-a)).quasiMeasurePreserving
  rw [funext hf]
  exact (quasiMeasurePreserving_affine hp).comp (quasiMeasurePreserving_cos_angle.comp hshift)

end Lemmata.ThreeSpaceColoring
