module

public import Lemmata.ThreeSpaceColorBounds.TriangleCore
public import Lemmata.ThreeSpaceNine.NonfaceSelection
public import Lemmata.ThreeSpaceNine.RainbowCircles

/-!
# Finite obstructions and rainbow circles on the nine-color route

The directional palette and the almost-everywhere circle-omission theorem come
from Nico Pelleriti. The finite target is now allowed five colors and the
rainbow-circle conclusion allows any finite family of groups.
-/
@[expose] public section
namespace Lemmata.ThreeSpaceColorBounds.Persistence
open Lemmata.ThreeSpaceColoring Lemmata.ThreeSpaceNine Lemmata.ThreeSpaceColorBounds.SphereReduction
open MeasureTheory MeasureTheory.Measure Metric Set Filter
open scoped ENNReal Topology Classical

/-- Borel independent classes covering almost every direction can be completed
to surface-measurable classes covering every direction. -/
theorem sphereColorable_of_palette {k : ℕ} [NeZero k] (P : SpherePalette k) :
    SphereColorable k := by
  obtain ⟨T, _, _, _⟩ := exists_sphere_trace (fun _ => P)
  exact measurable_of_trace T Finset.univ (by simp) (by simp)

/-- The union of the active labels of any countable family of traces has at most
three elements almost everywhere if five measurable spherical colors are impossible. -/
theorem active_card_le_three (noFive : ¬ SphereColorable 5) {ι : Type*} [Countable ι] {C : ColorClasses 9} {x : Space}
    {T : ι → SphereTrace 9} (ht : ∀ j, IsTraceAt C x (T j)) :
    ∀ᵐ u ∂surface, (directionalPalette T u).card ≤ 3 := by
  classical
  have hcov := ((measurePreserving_add_left volume x).quasiMeasurePreserving.comp
    quasiMeasurePreserving_sphere_sum).ae C.cover
  filter_upwards [ae_ae_of_ae_prod (directionalPalette_excludes ht), ae_ae_of_ae_prod hcov]
    with u hu hc
  by_contra! h
  obtain ⟨s,hs,hcard⟩ := Finset.exists_subset_card_eq (show 4 ≤ (directionalPalette T u).card by omega)
  let t := Finset.univ \ s
  have hcard' : t.card = 5 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), hcard]
    decide
  let e : Fin 5 ≃ ↥t := Fintype.equivOfCardEq (by simpa using hcard'.symm)
  let y := x + (u : Space)
  apply noFive
  apply sphereColorable_of_palette
  refine {
            carrier := fun a => sectionClass (C.carrier (e a).val) y
            measurable := fun a => measurableSet_sectionClass (C.measurable _) _
            disjoint := fun _ _ hab => (C.disjoint (fun he => hab (e.injective (Subtype.ext he)))).preimage _
            independent := fun a v hv w hw => C.section_independent y (e a).val v w hv hw
            cover := ?_ }
  filter_upwards [hu,hc] with v hv hcv
  obtain ⟨i,hi⟩ := hcv
  have hi' : i ∉ s := fun his => hv i (hs his) hi
  have hit : i ∈ t := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hi'⟩
  refine ⟨e.symm ⟨i,hit⟩, ?_⟩
  change y + (v : Space) ∈ C.carrier (e (e.symm ⟨i,hit⟩)).val
  simpa [y, add_assoc] using hi

/-- Choose measurable minimal nonfaces of any subfamily of persistent faces. -/
theorem select_nonface (noFive : ¬ SphereColorable 5) (C : ColorClasses 9) (x : Space)
    (L : Finset (Fin 9) → Prop) (hL : ∀ s, L s → PersistentAt C s x) (h0 : L ∅) :
    ∃ c : UnitSphere → Finset (Fin 9), Measurable c ∧
      (∀ᵐ u ∂surface, Minimal (fun s => ¬ L s) (c u) ∧ (c u).Nonempty ∧ (c u).card ≤ 3) ∧
      (∀ᵐ U ∂frameLaw, Disjoint (c (rotate U northPole)) (c (rotate U (neighborCircle 0)))) ∧
      ∀ᵐ p : UnitSphere × UnitSphere ∂surface.prod surface, ∀ i ∈ c p.1,
        x + ((p.1 : Space) + (p.2 : Space)) ∉ C.carrier i := by
  classical
  let T := avoidingTrace (C := C) (x := x)
  let P := directionalPalette T
  have hp : Measurable P := measurable_finset_iff.mpr fun i =>
    measurableSet_setOfPred.mp (measurableSet_mem_directionalPalette T i)
  let choose (s : Finset (Fin 9)) :=
    if h : ¬ L s then (exists_minimal_le_of_wellFoundedLT (fun u => ¬ L u) s h).choose else ∅
  have hs (s) (h : ¬ L s) : choose s ⊆ s ∧ Minimal (fun u => ¬ L u) (choose s) := by
    simpa [choose,h] using (exists_minimal_le_of_wellFoundedLT (fun u => ¬ L u) s h).choose_spec
  have hnon : ∀ᵐ u ∂surface, ¬ L (P u) := by
    filter_upwards [ae_outside_persistent_faces C x] with u hu hlu
    exact hu ⟨P u, hL _ hlu⟩ Finset.Subset.rfl
  refine ⟨choose ∘ P, (measurable_of_finite choose).comp hp, ?_, ?_, ?_⟩
  · filter_upwards [hnon,active_card_le_three noFive (T := T) avoidingTrace_isTraceAt] with u hu hc
    obtain ⟨hsub,hmin⟩ := hs _ hu
    refine ⟨hmin,Finset.nonempty_iff_ne_empty.mpr (fun he => hmin.1 (by change choose (P u) = ∅ at he; rwa [he])), ?_⟩
    exact (Finset.card_le_card hsub).trans hc
  · filter_upwards [directionalPalette_disjoint (T := T) avoidingTrace_isTraceAt,
      (measurePreserving_orbit northPole).quasiMeasurePreserving.ae hnon,
      (measurePreserving_orbit (neighborCircle 0)).quasiMeasurePreserving.ae hnon] with U hU h1 h2
    exact hU.mono (hs _ h1).1 (hs _ h2).1
  · filter_upwards [directionalPalette_excludes (T := T) avoidingTrace_isTraceAt,
      (measurePreserving_fst (μ := surface) (ν := surface)).quasiMeasurePreserving.ae hnon]
      with p hp hu i hi
    exact hp i ((hs _ hu).1 hi)

/-- For any persistent subcomplex on nine labels, the disjointness graph of its
minimal nonfaces of size at most three needs at least six colors if the
unit sphere needs six measurable colors. A function assigns five colors to the
states; the conclusion gives a monochromatic disjoint pair. -/
theorem nonface_target_needs_six (noFive : ¬ SphereColorable 5)
    (C : ColorClasses 9) (x : Space)
    (L : State → Prop) (hL : ∀ s, L s → PersistentAt C s x) (h0 : L ∅)
    (f : State → Fin 5) :
    ∃ a b, (Minimal (fun s => ¬L s) a ∧ a.card ≤ 3) ∧
      (Minimal (fun s => ¬L s) b ∧ b.card ≤ 3) ∧ Disjoint a b ∧ f a = f b := by
  obtain ⟨c,hc,hs,he,_⟩ := select_nonface noFive C x L hL h0
  by_contra hb
  apply noFive
  have hw : WeakSphereColoring (f ∘ c) := by
    filter_upwards [he,(measurePreserving_orbit northPole).quasiMeasurePreserving.ae hs,
      (measurePreserving_orbit (neighborCircle 0)).quasiMeasurePreserving.ae hs] with U hd hu hv hEq
    exact hb ⟨_,_,⟨hu.1,hu.2.2⟩,⟨hv.1,hv.2.2⟩,hd,hEq⟩
  obtain ⟨d,_,hd,hm⟩ := weak_spherical_completion (f ∘ c) ((measurable_of_finite f).comp hc) hw
  exact ⟨d,hd,hm⟩

/-- Four labels whose every proper subface persists already force five spherical colors to suffice. -/
theorem five_of_persistent_tetrahedron_boundary (C : ColorClasses 9) (x : Space)
    (t : Finset (Fin 9)) (ht : t.card = 4)
    (hp : ∀ s ⊂ t, PersistentAt C s x) : SphereColorable 5 := by
  by_contra noFive
  let L (s : Finset (Fin 9)) := s ⊂ t
  have h0 : L ∅ := Finset.empty_ssubset.mpr (Finset.card_pos.mp (by omega))
  let D := Finset.univ \ t
  have hD : D.card = 5 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), ht]; decide
  let e : D ≃ Fin 5 := Fintype.equivOfCardEq (by simpa using hD)
  let pick (s : Finset (Fin 9)) : Fin 5 :=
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
  obtain ⟨a,b,ha,hb,hd,he⟩ := nonface_target_needs_six noFive C x L hp h0 pick
  have hu := hmem (ex a ha.1.1 ha.2)
  have hv := hmem (ex b hb.1.1 hb.2)
  rw [← he] at hv
  exact Finset.disjoint_left.mp hd hu hv

/-- Pass from disjoint selected groups to a Borel sphere palette with the circle-omission property. -/
theorem palette_of_groups {k m : ℕ} [NeZero m] (C : ColorClasses k) (x : Space)
    (c : UnitSphere → Finset (Fin k)) (hc : Measurable c)
    (hchord : ∀ᵐ U ∂frameLaw, Disjoint (c (rotate U northPole)) (c (rotate U (neighborCircle 0))))
    (he : ∀ᵐ p : UnitSphere × UnitSphere ∂surface.prod surface, ∀ i ∈ c p.1,
      x + ((p.1 : Space) + (p.2 : Space)) ∉ C.carrier i)
    (group : Fin m → Finset (Fin k)) (hne : ∀ j, (group j).Nonempty)
    (hcover : ∀ i, ∃ j, i ∈ group j) (hstates : ∀ᵐ u ∂surface, ∃ j, c u = group j) :
    ∃ B : SpherePalette m, NoRainbowCircle B.carrier := by
  classical
  let pick (s : Finset (Fin k)) : Fin m := if h : ∃ j, s = group j then h.choose else 0
  let d := pick ∘ c
  have hd : Measurable d := (measurable_of_finite pick).comp hc
  have heq : ∀ᵐ u ∂surface, c u = group (d u) := by
    filter_upwards [hstates] with u hu
    simpa [d,pick,hu] using hu.choose_spec
  have hp : WeakSphereColoring d := by
    filter_upwards [hchord,(measurePreserving_orbit northPole).quasiMeasurePreserving.ae heq,
      (measurePreserving_orbit (neighborCircle 0)).quasiMeasurePreserving.ae heq] with U h h₁ h₂
    intro he
    rw [h₁,h₂,he] at h
    obtain ⟨i,hi⟩ := hne (d (rotate U (neighborCircle 0)))
    exact Finset.disjoint_left.mp h hi hi
  let A (j : Fin m) := d ⁻¹' {j}
  have hA (j) : MeasurableSet (A j) := (measurableSet_singleton j).preimage hd
  have hmiss : OmitsOnAlmostEveryCircle A := by
    have H := ae_circle_omits_spatial_label C x (group ∘ d) ((measurable_of_finite group).comp hd) (by
      filter_upwards [he,(measurePreserving_fst (μ := surface) (ν := surface)).quasiMeasurePreserving.ae heq]
        with p hex hE i hi
      apply hex i
      rwa [hE])
    filter_upwards [H] with b hb
    filter_upwards [hb] with U hU
    obtain ⟨i,_,hi⟩ := hU
    obtain ⟨j,hj⟩ := hcover i
    refine ⟨j,hi.mono fun a ha he => ?_⟩
    change d _ = j at he
    apply ha
    change i ∈ group (d _)
    rwa [he]
  obtain ⟨B,hB⟩ := ae_cores_of_weak_sphere d hd hp
  let D (j : Fin m) := {u | Tendsto (fun n => frameFraction (A j) (reciprocalRadius n) u) atTop (𝓝 1)}
  have hmD (j) : MeasurableSet (D j) :=
    measurableSet_tendsto (𝓝 1) (fun n : ℕ => measurable_frameFraction (hA j) (reciprocalRadius n))
  let B' : SpherePalette m := {
    carrier := fun j => B.carrier j ∩ D j
    measurable := fun j => (B.measurable j).inter (hmD j)
    disjoint := fun _ _ h => (B.disjoint h).mono inter_subset_left inter_subset_left
    cover := by
      filter_upwards [B.cover,ae_all_iff.mpr hB,ae_all_iff.mpr (fun j => ae_frameFraction_one (hA j))]
        with u hu hcore hdens
      obtain ⟨j,hj⟩ := hu
      exact ⟨j,hj,hdens j ((hcore j).mp hj)⟩
    independent := fun j u hu v hv => B.independent j u hu.1 v hv.1 }
  refine ⟨B',fun b hb U t hr => ?_⟩
  exact no_rainbow_circle_of_omission A hA hmiss b hb U t (fun j => (hr j).2)

/-- A join of boundaries in the persistent complex forces a spherical palette
on the groups for which every plane circle misses at least one group.
In particular six groups on nine labels give a six-color spherical obstruction. -/
theorem rainbow_free_of_persistent_groups {k m : ℕ} [NeZero m]
    (C : ColorClasses k) (x : Space) (group : Fin m → Finset (Fin k))
    (hne : ∀ j, (group j).Nonempty) (hcover : ∀ i, ∃ j, i ∈ group j)
    (hp : ∀ s, (∀ j, ¬group j ⊆ s) → PersistentAt C s x) :
    ∃ B : SpherePalette m, NoRainbowCircle B.carrier := by
  classical
  let T := avoidingTrace (C := C) (x := x)
  let P := directionalPalette T
  have hm : Measurable P := measurable_finset_iff.mpr fun i =>
    measurableSet_setOfPred.mp (measurableSet_mem_directionalPalette T i)
  have covers : ∀ᵐ u ∂surface, ∃ j, group j ⊆ P u := by
    filter_upwards [ae_outside_persistent_faces C x] with u hu
    by_contra! h
    exact hu ⟨P u, hp _ h⟩ Finset.Subset.rfl
  let pick (s : Finset (Fin k)) : Fin m := if h : ∃ j, group j ⊆ s then h.choose else 0
  let state (u : UnitSphere) := group (pick (P u))
  have sub : ∀ᵐ u ∂surface, state u ⊆ P u := covers.mono (fun u hu => by
    simpa [state,pick,hu] using hu.choose_spec)
  apply palette_of_groups C x state ((measurable_of_finite (group ∘ pick)).comp hm) _ _ group hne hcover
    (.of_forall fun u => ⟨pick (P u), rfl⟩)
  · filter_upwards [directionalPalette_disjoint (T := T) avoidingTrace_isTraceAt,
      (measurePreserving_orbit northPole).quasiMeasurePreserving.ae sub,
      (measurePreserving_orbit (neighborCircle 0)).quasiMeasurePreserving.ae sub] with U hd ha hb
    exact hd.mono ha hb
  · filter_upwards [directionalPalette_excludes (T := T) avoidingTrace_isTraceAt,
      (measurePreserving_fst (μ := surface) (ν := surface)).quasiMeasurePreserving.ae sub]
      with p he hsub i hi
    exact he i (hsub hi)

/-- Explicit ten-color reduction along the persistent-triangle route. It is
enough to exclude five measurable spherical colors and five-color the finite
disjointness graph at each candidate core (using any persistent subcomplex). -/
theorem ten_of_core_targets
    (noFive : ¬ SphereColorable 5)
    (solve : ∀ (C : ColorClasses 9) (x : Space) (A : TriangleFamily),
      TriangleCore A → (∀ t ∈ A, PersistentAt C t x) →
      ∃ (L : State → Prop) (f : State → Fin 5), L ∅ ∧ (∀ s, L s → PersistentAt C s x) ∧
        ∀ a b, (Minimal (fun s => ¬L s) a ∧ a.card ≤ 3) →
        (Minimal (fun s => ¬L s) b ∧ b.card ≤ 3) → Disjoint a b → f a ≠ f b) :
    10 ≤ unitDistanceGraph.chromaticNumber := by
  change (9 : ℕ∞) + 1 ≤ _
  apply (ENat.add_one_le_iff (ENat.natCast_ne_top 9)).2
  apply lt_of_not_ge
  intro hχ
  obtain ⟨c,hc⟩ := unitDistanceGraph_colorable_iff.mp
    (SimpleGraph.chromaticNumber_le_iff_colorable.mp hχ)
  obtain ⟨C⟩ := cores_of_arbitrary_coloring c hc
  obtain ⟨x,A,ha,hp⟩ := persistent_triangle_core_of_nine C
  obtain ⟨L,f,h0,hL,hf⟩ := solve C x A ha hp
  obtain ⟨a,b,ha,hb,hd,he⟩ := nonface_target_needs_six noFive C x L hL h0 f
  exact hf a b ha hb hd he

end Lemmata.ThreeSpaceColorBounds.Persistence
