module

public import Lemmata.ThreeSpaceNine.HaarChords

public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring MeasureTheory MeasureTheory.Measure Set Metric Filter
open scoped ENNReal Topology

/-- Labels with a positive coordinate in at least one of a specified family
of traces. A finite family suffices to witness avoidance of all persistent faces. -/
noncomputable def directionalPalette {k : ℕ} {ι : Type*} (T : ι → SphereTrace k)
    (u : UnitSphere) : Finset (Fin k) := by
  classical
  exact Finset.univ.filter fun i => ∃ j, 0 < clipped ((T j).mass i) u

@[simp] theorem mem_directionalPalette {k : ℕ} {ι : Type*} (T : ι → SphereTrace k)
    (u : UnitSphere) (i : Fin k) :
    i ∈ directionalPalette T u ↔ ∃ j, 0 < clipped ((T j).mass i) u := by
  classical
  simp [directionalPalette]

theorem measurableSet_mem_directionalPalette {k : ℕ} {ι : Type*} [Countable ι] (T : ι → SphereTrace k)
    (i : Fin k) : MeasurableSet {u | i ∈ directionalPalette T u} := by
  simp only [mem_directionalPalette, Set.ofPred_exists]
  exact MeasurableSet.iUnion fun j => measurableSet_lt measurable_const (measurable_clipped _)

/-- The chosen traces jointly exclude their positive labels from spatial
points reached by taking a second, independent unit step. -/
theorem directionalPalette_excludes {k : ℕ} {ι : Type*} [Countable ι] {C : ColorClasses k} {x : Space}
    {T : ι → SphereTrace k} (ht : ∀ j, IsTraceAt C x (T j)) :
    ∀ᵐ p : UnitSphere × UnitSphere ∂surface.prod surface, ∀ i ∈ directionalPalette T p.1,
      x + ((p.1 : Space) + (p.2 : Space)) ∉ C.carrier i := by
  filter_upwards [ae_all_iff.mpr (fun j => ae_all_iff.mpr ((ht j).ambient_exclusion))]
    with p hp i hi hmem
  obtain ⟨j,hj⟩ := (mem_directionalPalette ..).mp hi
  exact hj.ne' (hp j i hmem)

/-- The active labels at the endpoints of an invariant random unit chord
are disjoint, including labels obtained from different trace sequences. -/
theorem directionalPalette_disjoint {k : ℕ} {ι : Type*} [Countable ι] {C : ColorClasses k} {x : Space}
    {T : ι → SphereTrace k} (ht : ∀ j, IsTraceAt C x (T j)) :
    ∀ᵐ U ∂frameLaw, Disjoint (directionalPalette T (rotate U northPole))
      (directionalPalette T (rotate U (neighborCircle 0))) := by
  filter_upwards [ae_all_iff.mpr (fun j => ae_all_iff.mpr (fun l =>
    ae_all_iff.mpr ((ht j).cross_compatible (ht l))))] with U hU
  apply Finset.disjoint_left.mpr
  intro i hi hj
  obtain ⟨j,hj'⟩ := (mem_directionalPalette ..).mp hi
  obtain ⟨l,hl'⟩ := (mem_directionalPalette ..).mp hj
  exact hU j l i ⟨hj',hl'⟩

/-- Almost every direction has at most three active spatial labels, even if
the positive coordinates are drawn from different translated-sphere traces. -/
theorem directionalPalette_card_le_three {ι : Type*} [Countable ι] {C : ColorClasses 8} {x : Space}
    {T : ι → SphereTrace 8} (ht : ∀ j, IsTraceAt C x (T j)) :
    ∀ᵐ u ∂surface, (directionalPalette T u).card ≤ 3 := by
  classical
  have hcov := ((measurePreserving_add_left volume x).quasiMeasurePreserving.comp
    quasiMeasurePreserving_sphere_sum).ae C.cover
  filter_upwards [ae_ae_of_ae_prod (directionalPalette_excludes ht), ae_ae_of_ae_prod hcov]
    with u hu hc
  by_contra! h
  obtain ⟨s,hs,hcard⟩ := Finset.exists_subset_card_eq (show 4 ≤ (directionalPalette T u).card by omega)
  let t := Finset.univ \ s
  have hcard' : t.card = 4 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), hcard]
    decide
  let e : Fin 4 ≃ ↥t := Fintype.equivOfCardEq (by simpa using hcard'.symm)
  let y := x + (u : Space)
  apply sphere_four_impossible
  refine ⟨{ carrier := fun a => sectionClass (C.carrier (e a).val) y
            measurable := fun a => measurableSet_sectionClass (C.measurable _) _
            disjoint := fun _ _ hab => (C.disjoint (fun he => hab (e.injective (Subtype.ext he)))).preimage _
            independent := fun a v hv w hw => C.section_independent y (e a).val v w hv hw
            cover := ?_ }⟩
  filter_upwards [hu,hc] with v hv hcv
  obtain ⟨i,hi⟩ := hcv
  have hi' : i ∉ s := fun his => hv i (hs his) hi
  have hit : i ∈ t := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hi'⟩
  refine ⟨e.symm ⟨i,hit⟩, ?_⟩
  change y + (v : Space) ∈ C.carrier (e (e.symm ⟨i,hit⟩)).val
  simpa [y, add_assoc] using hi

/-- Each weak trace has a positive coordinate in almost every direction. -/
theorem SphereTrace.ae_positive {k : ℕ} (T : SphereTrace k) :
    ∀ᵐ u ∂surface, ∃ i, 0 < clipped (T.mass i) u := by
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ T.mass, oneL2_ae surface,
    ae_all_iff.mpr (fun i => clipped_ae (T.range i))] with u hsum hone hclip
  rw [T.total] at hsum
  by_contra! h
  have hzero (i) := (hclip i).symm.trans (le_antisymm (h i) (clipped_range ..).1)
  simp [hone, hzero] at hsum

end Lemmata.ThreeSpaceNine
