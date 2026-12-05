module

public import Lemmata.ThreeSpaceNine.PairWindows
public import Lemmata.ThreeSpaceColoring.WeakPalette
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Combinatorics.SimpleGraph.Basic

@[expose] public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring Real Set MeasureTheory MeasureTheory.Measure Metric Filter Asymptotics
open scoped ENNReal NNReal Topology

private theorem pairWindow_region_mono (A D : Set UnitSphere) {U V : Set UnitSphere} (h : U ⊆ V) (r : ℝ) :
    pairWindow A D U r ⊆ pairWindow A D V r :=
  fun _ hz => ⟨⟨⟨h hz.1.1.1,hz.1.1.2⟩,⟨h hz.1.2.1,hz.1.2.2⟩⟩,hz.2⟩

theorem pairWindow_littleO_mono {A D U V : Set UnitSphere} (hu : U ⊆ V)
    (hV : (fun r => (surface.prod surface).real (pairWindow A D V r)) =o[𝓝[>] (0:ℝ)] (fun r => r^3)) :
    (fun r => (surface.prod surface).real (pairWindow A D U r)) =o[𝓝[>] (0:ℝ)] (fun r => r^3) := by
  apply IsLittleO.of_bound
  intro ε hε
  filter_upwards [hV.bound hε] with r hr
  simp only [Real.norm_of_nonneg measureReal_nonneg] at hr ⊢
  exact (measureReal_mono (pairWindow_region_mono A D hu r)).trans hr

/-- Absence of a persistent pair holds on an open neighborhood. -/
theorem isClosed_persistentPairAt (A D : Set UnitSphere) : IsClosed {p | PersistentPairAt A D p} := by
  rw [← isOpen_compl_iff]
  apply Metric.isOpen_iff.mpr
  intro p hp
  change ¬ PersistentPairAt A D p at hp
  simp only [PersistentPairAt,not_forall,Classical.not_not] at hp
  obtain ⟨R,hR,hl⟩ := hp
  refine ⟨R,hR,fun y hy h => ?_⟩
  obtain ⟨r,hr,hsub⟩ := exists_ball_subset_ball hy
  exact h r hr (pairWindow_littleO_mono hsub hl)

/-- A persistent edge has both endpoints in essential support. -/
theorem PersistentPairAt.supports {A D : Set UnitSphere} (hmA : MeasurableSet A) (hmD : MeasurableSet D)
    {p : UnitSphere} (hp : PersistentPairAt A D p) :
    p ∈ (surface.restrict A).support ∧ p ∈ (surface.restrict D).support := by
  suffices first : ∀ {S T : Set UnitSphere}, PersistentPairAt S T p → p ∈ (surface.restrict S).support from
    ⟨first hp,first ((persistentPairAt_comm hmA hmD p).mp hp)⟩
  intro S T h
  apply (mem_support_iff_forall _).mpr
  intro U hU
  by_contra! hz
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp hU
  have hzero : surface (ball p r ∩ S) = 0 := by
    rw [← Measure.restrict_apply measurableSet_ball]
    exact nonpos_iff_eq_zero.mp ((measure_mono hsub).trans hz)
  have he (a : ℝ) : (surface.prod surface) (pairWindow S T (ball p r) a) = 0 := by
    apply measure_mono_null (inter_subset_left ..)
    rw [Measure.prod_prod,hzero,zero_mul]
  apply h r hr
  simpa only [measureReal_def,he,ENNReal.toReal_zero] using
    (isLittleO_zero _ _ : (fun _ : ℝ => (0:ℝ)) =o[𝓝[>] (0:ℝ)] (fun r : ℝ => r^3))

/-- The persistent graph is locally a subgraph of its value at the base pole. -/
theorem eventually_persistentPair_subset {k : ℕ} (C : SpherePalette k) (p : UnitSphere) :
    ∀ᶠ y in 𝓝 p, ∀ i j, PersistentPairAt (C.carrier i) (C.carrier j) y →
      PersistentPairAt (C.carrier i) (C.carrier j) p := by
  apply (eventually_all.mpr fun i => eventually_all.mpr fun j => ?_)
  by_cases h : PersistentPairAt (C.carrier i) (C.carrier j) p
  · exact .of_forall fun _ _ => h
  · filter_upwards [(isClosed_persistentPairAt _ _).isOpen_compl.mem_nhds h] with y hy he
    exact (hy he).elim

/-- Distinct labels are adjacent if their close-pair interaction persists
in every neighborhood of this pole. -/
def persistentGraph {k : ℕ} (C : SpherePalette k) (p : UnitSphere) : SimpleGraph (Fin k) where
  Adj i j := i ≠ j ∧ PersistentPairAt (C.carrier i) (C.carrier j) p
  symm := ⟨fun i j h => ⟨h.1.symm,(persistentPairAt_comm (C.measurable i) (C.measurable j) p).mp h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

end Lemmata.ThreeSpaceNine
