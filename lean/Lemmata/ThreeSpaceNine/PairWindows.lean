module

public import Lemmata.ThreeSpaceColoring.SphericalSections
public import Mathlib.Analysis.Asymptotics.Defs

@[expose] public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring Set MeasureTheory MeasureTheory.Measure Metric Filter Asymptotics
open scoped Topology

/-- Ordered pairs in a region, one endpoint in each specified class. -/
def pairWindow {X : Type*} [PseudoMetricSpace X] (A D B : Set X) (h : ℝ) : Set (X × X) :=
  ((B ∩ A) ×ˢ (B ∩ D)) ∩ {p | dist p.1 p.2 < h}

theorem measurableSet_pairWindow {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [SecondCountableTopology X] {A D B : Set X} (hA : MeasurableSet A)
    (hD : MeasurableSet D) (hB : MeasurableSet B) (h : ℝ) : MeasurableSet (pairWindow A D B h) :=
  ((hB.inter hA).prod (hB.inter hD)).inter (measurableSet_lt
    (continuous_fst.dist continuous_snd).measurable measurable_const)

/-- An edge persists when its local close-pair mass fails to be little-o of
the cube of the chord scale in every ball around the center. -/
def PersistentPairAt (A D : Set UnitSphere) (p : UnitSphere) : Prop :=
  ∀ R > 0, ¬ (fun h => (surface.prod surface).real (pairWindow A D (ball p R) h))
    =o[𝓝[>] (0:ℝ)] (fun h => h^3)

theorem pairWindow_swap (A D B : Set UnitSphere) (h : ℝ) :
    Prod.swap ⁻¹' pairWindow A D B h = pairWindow D A B h := by
  ext q
  exact and_congr and_comm (by simp only [Prod.fst_swap,Prod.snd_swap,mem_ofPred_eq,dist_comm])

theorem persistentPairAt_comm {A D : Set UnitSphere} (hA : MeasurableSet A) (hD : MeasurableSet D)
    (p : UnitSphere) : PersistentPairAt A D p ↔ PersistentPairAt D A p := by
  have he (R h : ℝ) : (surface.prod surface).real (pairWindow A D (ball p R) h) =
      (surface.prod surface).real (pairWindow D A (ball p R) h) := by
    rw [← pairWindow_swap,measureReal_def,measureReal_def,measurePreserving_swap.measure_preimage
      (measurableSet_pairWindow hD hA measurableSet_ball h).nullMeasurableSet]
  simp only [PersistentPairAt,he]

end Lemmata.ThreeSpaceNine
