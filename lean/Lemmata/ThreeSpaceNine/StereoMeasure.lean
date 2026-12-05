module

public import Lemmata.ThreeSpaceNine.StereoPlane
public import Lemmata.ThreeSpaceNine.SurfaceCaps
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring Real Set MeasureTheory MeasureTheory.Measure Metric Filter
open scoped ENNReal NNReal Topology

/-- Surface probability in stereographic coordinates. -/
noncomputable def stereoLaw : Measure ℂ := surface.map toPlane

instance : IsProbabilityMeasure stereoLaw := (Measure.isProbabilityMeasure_map_iff measurable_toPlane.aemeasurable).mpr inferInstance

theorem measurePreserving_fromPlane : MeasurePreserving fromPlane stereoLaw surface := by
  refine ⟨continuous_fromPlane.measurable,?_⟩
  rw [stereoLaw,Measure.map_map continuous_fromPlane.measurable measurable_toPlane]
  have h : (fromPlane ∘ toPlane) =ᵐ[surface] id :=
    (measure_eq_zero_iff_ae_notMem.mp (surface_singleton northPole)).mono fun u hu => fromPlane_toPlane hu
  rw [Measure.map_congr h,Measure.map_id]

private theorem le_on_plane_of_ball_comparison (μ ν : Measure ℂ) [SFinite μ] [IsLocallyFiniteMeasure ν]
    (S : Set ℂ) (h : ∀ z ∈ S, ∀ᶠ r in 𝓝[>] (0:ℝ), μ (closedBall z r) ≤ ν (closedBall z r)) :
    μ S ≤ ν S := by
  let v := Besicovitch.vitaliFamily μ
  apply v.measure_le_of_frequently_le ν Measure.AbsolutelyContinuous.rfl
  intro z hz
  apply v.frequently_filterAt_iff.mpr
  intro ε hε
  have he : ∀ᶠ r in 𝓝[>] (0:ℝ), r ∈ Ioo 0 ε := Ioo_mem_nhdsGT hε
  obtain ⟨r,⟨hr,hrε⟩,hle⟩ := (he.and (h z hz)).exists
  exact ⟨closedBall z r,⟨r,hr,rfl⟩,closedBall_subset_closedBall hrε.le,hle⟩

private theorem complex_cap (z : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    volume (closedBall z r) = ENNReal.ofReal (r^2*π) := by
  rw [Complex.volume_closedBall,ENNReal.ofReal_mul (sq_nonneg _),ENNReal.ofReal_pow hr,← NNReal.coe_real_pi,ENNReal.ofReal_coe_nnreal]

theorem stereoLaw_le_volume : stereoLaw ≤ volume := by
  apply Measure.le_iff.mpr
  intro S _
  apply le_on_plane_of_ball_comparison
  intro z _
  filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds (show (0:ℝ) < 1 by norm_num)).filter_mono
    (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)] with r hr hs
  have hr' : 0 < r := hr
  rw [stereoLaw,Measure.map_apply measurable_toPlane measurableSet_closedBall,complex_cap _ hr'.le]
  calc
    _ ≤ surface (closedBall (fromPlane z) (2*r)) := by
      apply measure_mono_ae
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp (surface_singleton northPole)] with u hu hm
      have H := lipschitz_fromPlane.dist_le_mul (toPlane u) z
      rw [fromPlane_toPlane hu] at H
      exact H.trans (mul_le_mul_of_nonneg_left (mem_closedBall.mp hm) (by norm_num))
    _ = _ := surface_closedBall _ (by positivity) (by linarith)
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by nlinarith [mul_nonneg (sq_nonneg r) (show 0 ≤ π-1 by linarith [pi_gt_three])])

/-- On each bounded disk planar area is dominated by a fixed multiple of
stereographically projected surface area. -/
theorem volume_disk_le_stereoLaw (R : ℝ) (hR : 0 ≤ R) :
    volume.restrict (closedBall (0:ℂ) R) ≤ ENNReal.ofReal (4*π*(1+(R+1)^2)^2) • stereoLaw := by
  let L : ℝ := 1+(R+1)^2
  have hL : 0 < L := by dsimp [L]; positivity
  let K := ENNReal.ofReal (4*π*L^2)
  let ν := K • stereoLaw
  let : IsFiniteMeasure ν := ⟨by simp [ν,K,Measure.smul_apply,smul_eq_mul]⟩
  apply Measure.le_iff.mpr
  intro S hS
  rw [Measure.restrict_apply hS]
  refine le_trans ?_ (measure_mono (μ := ν) (show S ∩ closedBall (0:ℂ) R ⊆ S from fun _ h => h.1))
  apply le_on_plane_of_ball_comparison
  intro z hz
  have hzR : ‖z‖ ≤ R := by simpa using hz.2
  have hnear : ∀ᶠ u in 𝓝 (fromPlane z), u ≠ northPole ∧ toPlane u ∈ ball z 1 := by
    have hc := (continuousAt_toPlane (fromPlane_ne_north z)).eventually
      (show ball z 1 ∈ 𝓝 (toPlane (fromPlane z)) by rw [toPlane_fromPlane]; exact ball_mem_nhds _ zero_lt_one)
    exact (eventually_ne_nhds (fromPlane_ne_north z)).and hc
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp hnear
  have hcut : 0 < min δ 1 * L := mul_pos (lt_min hδ zero_lt_one) hL
  filter_upwards [Ioo_mem_nhdsGT hcut] with r hr
  have hrad : r/L < min δ 1 := (div_lt_iff₀ hL).mpr hr.2
  have hsmall : r/L < δ := hrad.trans_le (min_le_left ..)
  have hc : closedBall (fromPlane z) (r/L) ⊆ toPlane ⁻¹' closedBall z r := by
    intro u hu
    obtain ⟨hne,hw⟩ := hsub (mem_ball.mpr ((mem_closedBall.mp hu).trans_lt hsmall))
    have hwR : ‖toPlane u‖ ≤ R+1 := by linarith [norm_sub_norm_le (toPlane u) z,show ‖toPlane u-z‖ < 1 from by simpa only [mem_ball,dist_eq_norm] using hw]
    have H := dist_le_fromPlane_on_disk (R := R+1) hwR (show ‖z‖ ≤ R+1 by linarith)
    rw [fromPlane_toPlane hne] at H
    exact (H.trans (mul_le_mul_of_nonneg_left (mem_closedBall.mp hu) hL.le)).trans_eq (by change L*(r/L) = r; field_simp [hL.ne'])
  have H := measure_mono (μ := surface) hc
  rw [surface_closedBall _ (div_nonneg hr.1.le hL.le) (lt_of_lt_of_le hrad (by linarith [min_le_right δ (1:ℝ)])),
    ← Measure.map_apply measurable_toPlane measurableSet_closedBall] at H
  change _ ≤ (K • stereoLaw) _
  rw [complex_cap _ hr.1.le,Measure.smul_apply,smul_eq_mul]
  refine le_trans ?_ (mul_le_mul_right H K)
  rw [show K = ENNReal.ofReal (4*π*L^2) from rfl,← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  apply le_of_eq; field_simp [hL.ne']

theorem fromPlane_disk_domination (R : ℝ) (hR : 0 ≤ R) :
    (volume.restrict (closedBall (0:ℂ) R)).map fromPlane ≤ ENNReal.ofReal (4*π*(1+(R+1)^2)^2) • surface := by
  have H := Measure.map_mono (f := fromPlane) (volume_disk_le_stereoLaw R hR) continuous_fromPlane.measurable
  rwa [Measure.map_smul,measurePreserving_fromPlane.map_eq] at H
  exact continuous_fromPlane.measurable.aemeasurable

theorem quasiMeasurePreserving_fromPlane : QuasiMeasurePreserving fromPlane volume surface := by
  refine ⟨continuous_fromPlane.measurable,?_⟩
  apply Measure.AbsolutelyContinuous.mk
  intro B hB hzero
  rw [Measure.map_apply continuous_fromPlane.measurable hB]
  let S := fromPlane ⁻¹' B
  have hn (n : ℕ) : volume (S ∩ closedBall 0 (n:ℝ)) = 0 := by
    have H := Measure.absolutelyContinuous_of_le_smul (fromPlane_disk_domination n (Nat.cast_nonneg _)) hzero
    rwa [Measure.map_apply continuous_fromPlane.measurable hB,Measure.restrict_apply (continuous_fromPlane.measurable hB)] at H
  have H := measure_iUnion_null hn
  simpa only [← inter_iUnion,iUnion_closedBall_nat,inter_univ] using H

end Lemmata.ThreeSpaceNine
