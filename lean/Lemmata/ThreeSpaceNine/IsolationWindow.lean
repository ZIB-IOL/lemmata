module

public import Lemmata.ThreeSpaceNine.ChartSupport
public import Lemmata.ThreeSpaceNine.PersistentPairLocal
public import Lemmata.ThreeSpaceNine.ChartInteractions

@[expose] public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring Real Set MeasureTheory MeasureTheory.Measure Metric Filter Asymptotics
open scoped ENNReal NNReal Topology

/-- All missing spherical pairs have negligible planar interactions on a
single disk. Any class absent from the essential support at the base pole
can simultaneously be made null there. -/
theorem exists_isolation_window (C : SpherePalette 5) {V : FrameGroup} {p : UnitSphere}
    (hne : p ≠ rotate V northPole) {J : Finset (Fin 5)}
    (hinactive : ∀ i ∉ J, p ∉ (surface.restrict (C.carrier i)).support) :
    ∃ R > 0, let D := ball (chartPlane V p) R
      let A := fun i => D ∩ chartSphere V ⁻¹' C.carrier i
      (∀ i ∉ J, volume (A i) = 0) ∧ ∀ i j,
        ¬ PersistentPairAt (C.carrier i) (C.carrier j) p →
        (fun h => (volume.prod volume).real (pairWindow (A i) (A j) D h)) =o[𝓝[>] (0:ℝ)] (fun h => h^3) := by
  classical
  let z := chartPlane V p
  have H (i j : Fin 5) : ∃ r > 0, ¬ PersistentPairAt (C.carrier i) (C.carrier j) p →
      (fun h => (surface.prod surface).real (pairWindow (C.carrier i) (C.carrier j) (ball p r) h))
        =o[𝓝[>] (0:ℝ)] (fun h => h^3) := by
    by_cases h : PersistentPairAt (C.carrier i) (C.carrier j) p
    · exact ⟨1,one_pos,fun hn => (hn h).elim⟩
    · simp only [PersistentPairAt,not_forall,Classical.not_not] at h
      obtain ⟨r,hr,he⟩ := h
      exact ⟨r,hr,fun _ => he⟩
  choose r hr hs using H
  have hchart : Tendsto (chartSphere V) (𝓝 z) (𝓝 p) := chartSphere_plane hne ▸ (continuous_chartSphere V).continuousAt
  have hpos : ∀ᶠ w in 𝓝 z, ∀ i j, chartSphere V w ∈ ball p (r i j) :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => hchart.eventually (ball_mem_nhds _ (hr i j))
  have hab (i : Fin 5) : ∀ᶠ w in 𝓝 z, i ∉ J → chartSphere V w ∉ (surface.restrict (C.carrier i)).support := by
    by_cases hi : i ∈ J
    · exact .of_forall fun _ h => (h hi).elim
    · filter_upwards [hchart.eventually (Measure.isClosed_support.isOpen_compl.mem_nhds (hinactive i hi))] with w hw _
      exact hw
  obtain ⟨R,hR,hmaps⟩ := Metric.mem_nhds_iff.mp (hpos.and (eventually_all.mpr hab))
  let D := ball z R
  let A := fun i => D ∩ chartSphere V ⁻¹' C.carrier i
  have he (i j : Fin 5) (h : ℝ) : pairWindow (A i) (A j) D h =
      pairWindow (chartSphere V ⁻¹' C.carrier i) (chartSphere V ⁻¹' C.carrier j) D h := by
    simp [pairWindow,A,← inter_assoc]
  refine ⟨R,hR,?_,?_⟩
  · intro i hi
    have H := Measure.measure_compl_support (μ := surface.restrict (C.carrier i))
    rw [Measure.restrict_apply Measure.isClosed_support.isOpen_compl.measurableSet] at H
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [(nonsingular_chartSphere V).ae (measure_eq_zero_iff_ae_notMem.mp H)] with w hw hwD
    exact hw ⟨(hmaps hwD.1).2 i hi,hwD.2⟩
  · intro i j hij
    change (fun h => (volume.prod volume).real (pairWindow (A i) (A j) D h)) =o[_] _
    simp only [he]
    have hb : D ⊆ closedBall (0:ℂ) (R+‖z‖) := fun w hw => (dist_triangle w z 0).trans
      (by simpa only [dist_zero_right,add_comm ‖z‖] using add_le_add_right (mem_ball.mp hw).le ‖z‖)
    exact projected_pairWindow_littleO V measurableSet_ball (by positivity) hb measurableSet_ball
      (C.measurable i) (C.measurable j) (fun w hw => (hmaps hw).1 i j) (hs i j hij)

end Lemmata.ThreeSpaceNine
