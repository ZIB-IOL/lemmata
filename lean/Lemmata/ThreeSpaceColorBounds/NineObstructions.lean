module

public import Lemmata.ThreeSpaceColorBounds.SphereTargets
public import Lemmata.ThreeSpaceNine.SphereRainbow

/-! # Fivefold overlap and forbidden families of fourfold overlaps

The compactness argument for the product of ball densities extends Pelleriti's
fourfold estimate on eight colors. His five-class rainbow-circle theorem also
forces one fourfold overlap to decay locally in every prescribed five labels.
-/
@[expose] public section
namespace Lemmata.ThreeSpaceColorBounds.Persistence
open Lemmata.ThreeSpaceColoring Lemmata.ThreeSpaceNine Lemmata.ThreeSpaceColorBounds.SphereReduction
open MeasureTheory Metric Set Filter Asymptotics
open scoped ENNReal Topology Classical

/-- If no weak limit can simultaneously lose all labels of s, some one of them
has a uniform positive share of the area of every spherical palette. -/
theorem uniform_mass_of_trace_exclusion {k : ℕ} (s : Finset (Fin k))
    (hno : ∀ T : SphereTrace k, ¬ ∀ i ∈ s, T.mass i = 0) :
    ∃ η > (0:ℝ), ∀ P : SpherePalette k, ∃ i ∈ s, η ≤ surface.real (P.carrier i) := by
  by_contra! h
  choose P hP using fun n => h (reciprocalRadius n) (reciprocalRadius_pos n)
  obtain ⟨T,φ,hφ,hw⟩ := exists_sphere_trace P
  apply hno T
  intro i hi
  apply trace_mass_zero (C := P ∘ φ) (hw i)
  apply (squeeze_zero (fun _ => measureReal_nonneg) (fun n => (hP n i hi).le)
    (tendsto_nhdsWithin_iff.mp reciprocalRadius_tendsto).1).comp hφ.tendsto_atTop

/-- A forbidden trace support gives quadratic little-o decay on every compact
region of a spatial palette of the same size. -/
theorem overlap_of_trace_exclusion {k : ℕ} (C : ColorClasses k) (s : Finset (Fin k))
    (hno : ∀ T : SphereTrace k, ¬ ∀ i ∈ s, T.mass i = 0) {K : Set Space} (hK : IsCompact K) :
    (fun r => ∫ y in K, faceWeight C s r y) =o[𝓝[>] (0:ℝ)] (fun r => r^2) := by
  obtain ⟨η,hη,h⟩ := uniform_mass_of_trace_exclusion s hno
  apply faceWeight_littleO_of_spherical_lower_bound C s hK hη
  apply ae_restrict_of_ae
  filter_upwards [C.ae_cover_sections] with x hx
  let P : SpherePalette k := {
    carrier := fun i => sectionClass (C.carrier i) x
    measurable := fun i => measurableSet_sectionClass (C.measurable i) _
    disjoint := fun _ _ hij => (C.disjoint hij).preimage _
    cover := hx
    independent := fun i u hu v hv => C.section_independent x i u v hu hv }
  exact h P

/-- Any five prescribed labels of a nine-class spatial palette have joint
smoothed overlap o(r²) on each compact set as the averaging radius r tends to zero. -/
theorem fivefold_overlap_littleO (C : ColorClasses 9) {s : State} (hs : s.card = 5)
    {K : Set Space} (hK : IsCompact K) :
    (fun r => ∫ y in K, faceWeight C s r y) =o[𝓝[>] (0:ℝ)] (fun r => r^2) := by
  apply overlap_of_trace_exclusion C s _ hK
  intro T hz
  exact T.not_four (Finset.univ \ s)
    (by simp [Finset.card_sdiff_of_subset (Finset.subset_univ _),hs])
    (fun i hi => hz i (by simpa using hi))

theorem persistent_card_le_four {C : ColorClasses 9} {x : Space} {s : State}
    (hp : PersistentAt C s x) : s.card ≤ 4 := by
  by_contra! h
  obtain ⟨t, hts, ht⟩ := Finset.exists_subset_card_eq (show 5 ≤ s.card by omega)
  exact (hp.mono hts) 1 zero_lt_one (fivefold_overlap_littleO C ht (isCompact_closedBall _ _))

/-- For every cover of the spatial labels by five nonempty groups, some label
set containing none of the groups fails to persist at the prescribed point.
Pelleriti's five-color rainbow circle rules out persistence of all these sets. -/
theorem missing_face_of_five_groups {k : ℕ} (C : ColorClasses k) (x : Space)
    (group : Fin 5 → Finset (Fin k)) (hne : ∀ j, (group j).Nonempty)
    (hc : ∀ i, ∃ j, i ∈ group j) :
    ∃ s, (∀ j, ¬group j ⊆ s) ∧ ¬ PersistentAt C s x := by
  by_contra! h
  obtain ⟨P,hP⟩ := rainbow_free_of_persistent_groups C x group hne hc h
  obtain ⟨b,hb,U,t,ht⟩ := five_classes_rainbow_circle P
  exact hP b hb U t ht

/-- Every five labels contain a four-label subset with little-o overlap in some
ball about the chosen point. Equivalently a persistent complex on nine labels
cannot contain the boundary of a four-dimensional simplex. -/
theorem some_fourfold_overlap_small (C : ColorClasses 9) (x : Space) (t : State) (ht : t.card = 5) :
    ∃ i ∈ t, ∃ R > 0, (fun r => ∫ y in closedBall x R, faceWeight C (t.erase i) r y)
      =o[𝓝[>] (0:ℝ)] (fun r => r^2) := by
  let D := Finset.univ \ t
  have hd : D.card = 4 := by simp [D,Finset.card_sdiff_of_subset (Finset.subset_univ _),ht]
  let e : Fin 4 ≃ D := Fintype.equivOfCardEq (by simpa using hd.symm)
  let group : Fin 5 → State := Fin.cases t (fun j => {(e j).val})
  have hne (j) : (group j).Nonempty := by
    refine Fin.cases ?_ (fun _ => Finset.singleton_nonempty _) j
    change t.Nonempty
    exact Finset.card_pos.mp (ht ▸ (by decide : 0 < 5))
  have hc (i) : ∃ j, i ∈ group j := by
    by_cases hi : i ∈ t
    · exact ⟨0,hi⟩
    · let u : D := ⟨i,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hi⟩⟩
      exact ⟨(e.symm u).succ, by simp [group,u]⟩
  obtain ⟨s,hs,hfail⟩ := missing_face_of_five_groups C x group hne hc
  have hsub : s ⊆ t := by
    intro i hi
    by_contra hn
    let u : D := ⟨i,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hn⟩⟩
    apply hs (e.symm u).succ
    simpa [group,u] using hi
  have miss : ¬t ⊆ s := hs 0
  obtain ⟨i,hit,his⟩ := Finset.not_subset.mp miss
  have hface : ¬PersistentAt C (t.erase i) x := fun H => hfail (H.mono
    (fun j hj => Finset.mem_erase.mpr ⟨fun he => his (he ▸ hj),hsub hj⟩))
  unfold PersistentAt at hface
  push Not at hface
  exact ⟨i,hit,hface⟩

end Lemmata.ThreeSpaceColorBounds.Persistence
