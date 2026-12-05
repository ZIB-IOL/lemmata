module

public import Lemmata.ThreeSpaceNine.ThresholdMap
public import Lemmata.ThreeSpaceNine.SphereComponents
public import Lemmata.ThreeSpaceNine.ComponentCover
public import Lemmata.ThreeSpaceNine.RainbowCircles

public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring Metric Filter Set MeasureTheory
open scoped ENNReal Topology

theorem sum_rotationFraction {k : ℕ} (C : SpherePalette k) (n : ℕ) (u : UnitSphere) :
    ∑ i, rotationFraction (C.carrier i) n u = 1 := by
  let A (i : Fin k) := (fun U => rotate U u) ⁻¹' C.carrier i
  have he : (⋃ i, A i) =ᵐ[smallFrameLaw n] univ := (smallFrameLaw_ac n).ae_le
    (((measurePreserving_orbit u).quasiMeasurePreserving.ae C.cover).mono fun U h =>
      propext ⟨fun _ => trivial,fun _ => mem_iUnion.mpr h⟩)
  have hd : Pairwise (fun i j => Disjoint (A i) (A j)) := fun i j h => (C.disjoint h).preimage _
  change ∑ i, (smallFrameLaw n).real (A i) = 1
  rw [← measureReal_iUnion_fintype hd (fun i => (C.measurable i).preimage (measurePreserving_orbit u).measurable),
    measureReal_congr he,probReal_univ]

/-- The continuous sphere map obtained by thresholding the five common-rotation fractions. -/
noncomputable def sphereThreshold (C : SpherePalette 5) (n : ℕ) {α : ℝ} (hα : 5*α < 1) :
    C(UnitSphere,Fin 5 → ℝ) :=
  simplexThreshold (k := 5) (fun i => ⟨_,continuous_rotationFraction (C.measurable i) n⟩)
    (sum_rotationFraction C n) (by exact_mod_cast hα)

theorem sphereThreshold_properties (C : SpherePalette 5) (n : ℕ) {α : ℝ} (hα : 5*α < 1) (x : UnitSphere) :
    (∀ i, 0 ≤ sphereThreshold C n hα x i) ∧ (∑ i, sphereThreshold C n hα x i) = 1 ∧
      ∀ i, 0 < sphereThreshold C n hα x i ↔ α < rotationFraction (C.carrier i) n x :=
  simplexThreshold_properties (k := 5) (fun i => ⟨_,continuous_rotationFraction (C.measurable i) n⟩)
    (sum_rotationFraction C n) (by exact_mod_cast hα) x

/-- A sequence of continuous maps to the one-skeleton cannot agree with the
threshold maps outside disjoint exceptional caps of summable total radii. -/
theorem sphere_no_graph_approximations (C : SpherePalette 5) {α : ℝ} (hα : 0 < α) (hcut : 5*α < 1)
    {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) (B : ℕ → Finset (UnitSphere × ℝ))
    (hb : ∀ n, ∀ a ∈ B n, 0 < a.2 ∧ a.2 < 1/2)
    (hd : ∀ n, (↑(B n) : Set (UnitSphere × ℝ)).PairwiseDisjoint (fun a => closedBall a.1 a.2))
    (hs : Summable (fun n => ∑ a ∈ B n, a.2))
    (F : ℕ → C(UnitSphere,Fin 5 → ℝ))
    (hF : ∀ n x, F n x ∈ faceSpace (fun t => t.card ≤ 2))
    (he : ∀ n x, (∀ a ∈ B n, x ∉ ball a.1 a.2) → F n x = sphereThreshold C (k n) hcut x) : False := by
  classical
  have small := eventually_all.mpr fun i => sphere_eventually_small_components
    (C.measurable i) (C.independent i) hα (show (0:ℝ) < 1/4 by norm_num) hk B hb hd hs
  obtain ⟨n,hn⟩ := small.exists
  let U (i : Fin 5) := {x | 0 < F n x i}
  have ho (i) : IsOpen (U i) := isOpen_lt continuous_const ((continuous_apply i).comp (F n).continuous)
  have hc (x) : ∃ i, x ∈ U i := by
    by_contra! h
    have H := Finset.sum_nonpos (s := Finset.univ) (f := F n x) (fun i _ => not_lt.mp (h i))
    linarith [(hF n x).2.1]
  obtain ⟨i,S,hS,hconn,x,hx,y,hy,hxy⟩ := sphere_connected_crossing U ho hc (fun z => (hF n z).2.2)
  have H := hn i S hconn (fun z hz h => ((sphereThreshold_properties C _ hcut z).2.2 i).mp
    (by rw [← he n z h]; exact hS hz)) x hx y hy
  have hsqrt := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  change Real.sqrt 2 ≤ dist x y at hxy
  nlinarith [Real.sqrt_nonneg 2]

end Lemmata.ThreeSpaceNine
