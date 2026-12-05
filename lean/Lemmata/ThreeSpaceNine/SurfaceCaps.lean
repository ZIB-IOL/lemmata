module

public import Lemmata.ThreeSpaceNine.ChordCharts
public import Mathlib.MeasureTheory.Covering.DensityTheorem

@[expose] public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring Real Set MeasureTheory MeasureTheory.Measure Metric Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace

theorem measurePreserving_inner_height (p : UnitSphere) :
    MeasurePreserving (fun u : UnitSphere => ⟪(p:Space),(u:Space)⟫) surface heightLaw := by
  refine ⟨by fun_prop,?_⟩
  have H := map_inner_directionLaw (mem_sphere_zero_iff_norm.mp p.prop)
  rw [directionLaw,Measure.map_map (by fun_prop) measurable_subtype_coe] at H
  exact H

theorem sphere_dist_sq (p u : UnitSphere) :
    dist p u^2 = 2-2*⟪(p:Space),(u:Space)⟫ := by
  change dist (p:Space) (u:Space)^2 = _
  rw [dist_eq_norm,norm_sub_sq_real,mem_sphere_zero_iff_norm.mp p.prop,mem_sphere_zero_iff_norm.mp u.prop]
  ring

/-- Uniform probability of a closed spherical cap in the ambient chord metric. -/
theorem surface_closedBall (p : UnitSphere) {r : ℝ} (hr : 0 ≤ r) (hr' : r < 2) :
    surface (closedBall p r) = ENNReal.ofReal (r^2/4) := by
  let f (u : UnitSphere) := ⟪(p:Space),(u:Space)⟫
  have he : closedBall p r = f ⁻¹' Ici (chordHeight r) := by
    ext u
    rw [mem_closedBall,dist_comm]
    change dist p u ≤ r ↔ chordHeight r ≤ ⟪(p:Space),(u:Space)⟫
    rw [← sq_le_sq₀ dist_nonneg hr,sphere_dist_sq]
    unfold chordHeight; constructor <;> intro H <;> linarith
  have hc : -1 < chordHeight r := by
    unfold chordHeight
    nlinarith [mul_pos (sub_pos.mpr hr') (show 0 < 2+r by linarith)]
  have he' : Ici (chordHeight r) ∩ Ioc (-1:ℝ) 1 = Icc (chordHeight r) 1 := by
    ext t
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,hc.trans_le h.1,h.2⟩⟩
  rw [he,(measurePreserving_inner_height p).measure_preimage measurableSet_Ici.nullMeasurableSet,
    heightLaw,Measure.smul_apply,Measure.restrict_apply measurableSet_Ici,he',Real.volume_Icc]
  simp only [smul_eq_mul,chordHeight,sub_sub_cancel]
  rw [show r^2/4 = 2⁻¹*(r^2/2) by ring,ENNReal.ofReal_mul (by norm_num)]
  rw [ENNReal.ofReal_inv_of_pos (by norm_num)]
  norm_num

theorem surface_singleton (p : UnitSphere) : surface {p} = 0 := by
  simpa using surface_closedBall p (r := 0) le_rfl (by norm_num)

instance : IsUnifLocDoublingMeasure surface where
  exists_measure_closedBall_le_mul'' := by
    refine ⟨4,?_⟩
    filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds (show (0:ℝ) < 1 by norm_num)).filter_mono
      (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)] with r hr hs p
    have hr' : 0 < r := hr
    rw [surface_closedBall p (by positivity) (by linarith),surface_closedBall p hr'.le (by linarith),
      show (2*r)^2/4 = 4*(r^2/4) by ring,ENNReal.ofReal_mul (by norm_num)]
    norm_num

end Lemmata.ThreeSpaceNine
