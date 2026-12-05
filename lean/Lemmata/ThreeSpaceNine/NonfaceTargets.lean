module

public import Lemmata.ThreeSpaceNine.NonfaceSelection
public import Lemmata.ThreeSpaceNine.FiveGroups

public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring Set MeasureTheory Filter
open scoped Classical

/-- A measurable selector taking adjacent directions to disjoint states cannot
be concentrated on a family whose disjointness graph admits four colors. -/
theorem impossible_four_colorable_states (c : UnitSphere → Finset (Fin 8)) (hc : Measurable c)
    (hedge : ∀ᵐ U ∂frameLaw, Disjoint (c (rotate U northPole)) (c (rotate U (neighborCircle 0))))
    (S : Set (Finset (Fin 8))) (hs : ∀ᵐ u ∂surface, c u ∈ S)
    (f : Finset (Fin 8) → Fin 4)
    (hf : ∀ a ∈ S, ∀ b ∈ S, Disjoint a b → f a ≠ f b) : False := by
  apply sphere_four_impossible
  have hw : WeakSphereColoring (f ∘ c) := by
    filter_upwards [hedge, (measurePreserving_orbit northPole).quasiMeasurePreserving.ae hs,
      (measurePreserving_orbit (neighborCircle 0)).quasiMeasurePreserving.ae hs] with U he hu hv
    exact hf _ hu _ hv he
  obtain ⟨B, _⟩ := ae_cores_of_weak_sphere (f ∘ c) ((measurable_of_finite f).comp hc) hw
  exact ⟨B⟩

/-- The disjointness graph of the small minimal nonfaces of any persistent
subcomplex cannot be four-colorable. -/
theorem nonface_target_not_four_colorable (C : ColorClasses 8) (x : Space)
    (L : Finset (Fin 8) → Prop) (hL : ∀ s, L s → PersistentAt C s x) (h0 : L ∅)
    (f : Finset (Fin 8) → Fin 4) :
    ∃ a b, (Minimal (fun s => ¬L s) a ∧ a.card ≤ 3) ∧
      (Minimal (fun s => ¬L s) b ∧ b.card ≤ 3) ∧ Disjoint a b ∧ f a = f b := by
  obtain ⟨c, hc, hs, he, _⟩ := exists_minimal_nonface_selection C x L hL h0
  by_contra h
  apply impossible_four_colorable_states c hc he {a | Minimal (fun s => ¬L s) a ∧ a.card ≤ 3}
    (hs.mono fun _ hu => ⟨hu.1, hu.2.2⟩) f
  intro a ha b hb hd he
  exact h ⟨a, b, ha, hb, hd, he⟩

/-- If every proper subface of a four-label tetrahedron persisted, almost every
direction could be colored using one of the four remaining spatial labels. -/
theorem persistent_boundary_tetrahedron_impossible (C : ColorClasses 8) (x : Space)
    (t : Finset (Fin 8)) (ht : t.card = 4) : ¬ ∀ s ⊂ t, PersistentAt C s x := by
  intro hp
  let L (s : Finset (Fin 8)) := s ⊂ t
  have h0 : L ∅ := Finset.empty_ssubset.mpr (Finset.card_pos.mp (by omega))
  let D := Finset.univ \ t
  have hD : D.card = 4 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), ht]; decide
  let e : D ≃ Fin 4 := Fintype.equivOfCardEq (by simpa using hD)
  let pick (s : Finset (Fin 8)) : Fin 4 :=
    if h : ∃ i : D, i.val ∈ s then e h.choose else 0
  have ex (s) (hn : ¬L s) (hcard : s.card ≤ 3) : ∃ i : D, i.val ∈ s := by
    by_contra he
    apply hn
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨?_, fun h => by rw [h, ht] at hcard; omega⟩
    intro i hi
    by_contra hit
    exact he ⟨⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hit⟩⟩, hi⟩
  have hmem {s} (h : ∃ i : D, i.val ∈ s) : (e.symm (pick s)).val ∈ s := by
    simpa only [pick, dite_eq_left h, e.symm_apply_apply] using h.choose_spec
  obtain ⟨a,b,ha,hb,hd,he⟩ := nonface_target_not_four_colorable C x L hp h0 pick
  have hu := hmem (ex a ha.1.1 ha.2)
  have hv := hmem (ex b hb.1.1 hb.2)
  rw [← he] at hv
  exact Finset.disjoint_left.mp hd hu hv

/-- A subcomplex defined by avoiding five fixed groups gives the no-rainbow
partition directly. This includes joins of simplex boundaries. -/
theorem no_rainbow_of_group_subcomplex (C : ColorClasses 8) (x : Space)
    (group : Fin 5 → Finset (Fin 8)) (hne : ∀ j, (group j).Nonempty)
    (hcover : ∀ i, ∃ j, i ∈ group j)
    (hp : ∀ s, (∀ j, ¬group j ⊆ s) → PersistentAt C s x) :
    ∃ B : SpherePalette 5, NoRainbowCircle B.carrier := by
  let L (s : Finset (Fin 8)) := ∀ j, ¬group j ⊆ s
  have h0 : L ∅ := fun j h => (hne j).ne_empty (Finset.subset_empty.mp h)
  obtain ⟨c, hc, hs, he, ha⟩ := exists_minimal_nonface_selection C x L hp h0
  apply sphere_partition_of_five_groups C x c hc he ha group hne hcover
  filter_upwards [hs] with u hu
  have h := hu.1.1
  change ¬∀ j, ¬group j ⊆ c u at h
  push Not at h
  obtain ⟨j, hj⟩ := h
  exact ⟨j, (minimal_iff.mp hu.1).2 (fun hn => hn j Finset.Subset.rfl) hj⟩

end Lemmata.ThreeSpaceNine
