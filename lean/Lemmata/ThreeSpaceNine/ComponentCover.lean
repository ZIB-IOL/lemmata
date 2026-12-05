module

public import Lemmata.ThreeSpaceNine.CubeCover
public import Lemmata.ThreeSpaceNine.SphereCover
public import Mathlib.Topology.Algebra.Module.LocallyConvex

public section

namespace Lemmata.ThreeSpaceNine

open Set Metric ThreeSpaceColoring
open scoped Classical

/-- A finite open cover of a compact locally connected space can be refined
by connected components, without increasing the number of labels at any point. -/
theorem finite_component_refinement {X : Type*} [TopologicalSpace X] [LocallyConnectedSpace X]
    [CompactSpace X] {k : ℕ} (U : Fin k → Set X) (ho : ∀ i, IsOpen (U i))
    (hcov : ∀ x, ∃ i, x ∈ U i) :
    ∃ (m : ℕ) (V : Fin m → Set X) (c : Fin m → Fin k),
      (∀ j, IsOpen (V j) ∧ IsPreconnected (V j) ∧ V j ⊆ U (c j)) ∧
      (∀ x, ∃ j, x ∈ V j) ∧ ∀ x,
        (Finset.univ.filter (fun j => x ∈ V j)).card ≤
        (Finset.univ.filter (fun i => x ∈ U i)).card := by
  classical
  let I := (i : Fin k) × {s : Set X // ∃ z, s = connectedComponentIn (U i) z}
  let W (a : I) := a.2.val
  have hw (a : I) : IsOpen (W a) ∧ IsPreconnected (W a) ∧ W a ⊆ U a.1 := by
    obtain ⟨z, he⟩ := a.2.property
    change IsOpen a.2.val ∧ IsPreconnected a.2.val ∧ a.2.val ⊆ U a.1
    rw [he]
    exact ⟨(ho a.1).connectedComponentIn, isPreconnected_connectedComponentIn,
      connectedComponentIn_subset _ _⟩
  have same {a b : I} {x : X} (ha : x ∈ W a) (hb : x ∈ W b) (hi : a.1 = b.1) : a = b := by
    rcases a with ⟨i, s, u, rfl⟩
    rcases b with ⟨j, t, v, rfl⟩
    change i = j at hi
    subst j
    change x ∈ connectedComponentIn (U i) u at ha
    change x ∈ connectedComponentIn (U i) v at hb
    have := (connectedComponentIn_eq ha).trans (connectedComponentIn_eq hb).symm
    congr 2
  obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover W (fun a => (hw a).1) (by
    intro x _
    obtain ⟨i, hi⟩ := hcov x
    exact mem_iUnion.mpr ⟨⟨i, ⟨_, x, rfl⟩⟩, mem_connectedComponentIn hi⟩)
  let e := (Fintype.equivFin S).symm
  let V (j) := W (e j).val
  let c (j) := (e j).val.1
  refine ⟨_, V, c, fun j => hw _, ?_, ?_⟩
  · intro x
    obtain ⟨a, ha, hx⟩ := mem_iUnion₂.mp (hS (mem_univ x))
    exact ⟨e.symm ⟨a, ha⟩, by simpa [V] using hx⟩
  · intro x
    apply Finset.card_le_card_of_injOn c
    · intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hw _).2.2 (Finset.mem_filter.mp hj).2⟩
    · intro j hj l hl he
      apply e.injective
      exact Subtype.ext (same (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp hl).2 he)

/-- Some connected positive-label set joins opposite faces of the cube whenever
at most three of the labels are present at any point. -/
theorem cube_connected_crossing {k : ℕ} (U : Fin k → Set (@Cubical.unit_cube 3))
    (ho : ∀ i, IsOpen (U i)) (hcov : ∀ x, ∃ i, x ∈ U i)
    (hcard : ∀ x, (Finset.univ.filter (fun i => x ∈ U i)).card ≤ 3) :
    ∃ i, ∃ S ⊆ U i, IsPreconnected S ∧ ∃ j : Fin 3,
      ∃ x ∈ S, ∃ y ∈ S, x.val j = 0 ∧ y.val j = 1 := by
  classical
  let : CompactSpace (@Cubical.unit_cube 3) :=
    isCompact_iff_compactSpace.mp (isCompact_Icc : IsCompact (Icc (0 : Fin 3 → ℝ) 1))
  let : LocallyPathConnectedSpace (@Cubical.unit_cube 3) :=
    (convex_Icc (𝕜 := ℝ) (0 : Fin 3 → ℝ) 1).locallyPathConnectedSpace
  obtain ⟨m, V, c, hV, hcover, hmult⟩ := finite_component_refinement U ho hcov
  by_contra! h
  obtain ⟨x, hx⟩ := cube_cover_multiplicity V (fun j => (hV j).1) hcover (by
    intro t j x hx y hy hxj hyj
    exact h (c t) (V t) (hV t).2.2 (hV t).2.1 j x hx y hy hxj hyj)
  exact (not_lt_of_ge ((hmult x).trans (hcard x))) hx

/-- If at most two labels of an open sphere cover meet anywhere, some connected
part of a single label reaches the chord distance between orthogonal directions. -/
theorem sphere_connected_crossing {k : ℕ} (U : Fin k → Set UnitSphere)
    (ho : ∀ i, IsOpen (U i)) (hcov : ∀ x, ∃ i, x ∈ U i)
    (hcard : ∀ x, (Finset.univ.filter (fun i => x ∈ U i)).card ≤ 2) :
    ∃ i, ∃ S ⊆ U i, IsPreconnected S ∧ ∃ x ∈ S, ∃ y ∈ S, Real.sqrt 2 ≤ dist x.val y.val := by
  classical
  let : LocallyConnectedSpace UnitSphere := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) UnitSphere
  obtain ⟨m, V, c, hV, hcover, hmult⟩ := finite_component_refinement U ho hcov
  by_contra! h
  obtain ⟨x, hx⟩ := sphere_cover_multiplicity V (fun j => (hV j).1) hcover (by
    intro t x hx y hy
    exact h (c t) (V t) (hV t).2.2 (hV t).2.1 x hx y hy)
  exact (not_lt_of_ge ((hmult x).trans (hcard x))) hx

end Lemmata.ThreeSpaceNine
