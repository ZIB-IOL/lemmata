module

public import Lemmata.ThreeSpaceNine.Finite.EightCoreCases
public import Lemmata.ThreeSpaceNine.NonfaceTargets

@[expose] public section

namespace Lemmata.ThreeSpaceNine.Finite

-- Check bounded universal quantifiers by traversing the listed faces. The ambient
-- type of all subsets of eight vertices has 256 elements.
attribute [local instance high] Finset.decidableDforallFinset

open ThreeSpaceColoring Set MeasureTheory

abbrev State := Finset (Fin 8)

/-- The subcomplex consisting of the triangles of a template and all their faces. -/
def templateFaces (m : ℕ) : Finset State :=
  insert ∅ ((triangleFamily m).biUnion fun t => t.powerset)

/-- Test the immediate deletions of each missing face of size at most three. -/
def smallNonfacesBy (isFace : State → Bool) : Finset State :=
  (Finset.range 4).biUnion fun k =>
    (Finset.univ.powersetCard k).filter fun s =>
      !isFace s ∧ ∀ i ∈ s, isFace (s.erase i)

def smallNonfaces (m : ℕ) : Finset State := smallNonfacesBy (fun s => decide (s ∈ templateFaces m))

theorem mem_smallNonfaces_of_minimal {m : ℕ} {s : State}
    (h : Minimal (fun t => t ∉ templateFaces m) s) (hc : s.card ≤ 3) : s ∈ smallNonfaces m := by
  apply Finset.mem_biUnion.mpr
  refine ⟨s.card, Finset.mem_range.mpr (by omega), Finset.mem_filter.mpr
    ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩, by simpa using h.1, fun i hi => ?_⟩⟩
  apply decide_eq_true
  by_contra hn
  exact (Finset.erase_ssubset hi).ne ((minimal_iff.mp h).2 hn (Finset.erase_subset _ _)).symm

/-- A mask of the eight spatial labels. -/
def labels (bits : ℕ) : State := Finset.univ.filter fun i => bits.testBit i.val

/-- Five target states in cyclic order for disjointness. The two tip states
are disjoint from all five and from each other. -/
def pentagon : Fin 5 → State := ![labels 7, labels 40, labels 20, labels 11, labels 48]

def tips : Fin 2 → State := ![labels 64, labels 128]

def pentagonStates : Finset State := Finset.univ.image pentagon
def tipStates : Finset State := Finset.univ.image tips

/-- A sphere map into the seven explicit states of the exceptional template. -/
def PentagonTarget : Prop :=
  ∃ c : UnitSphere → State, Measurable c ∧
    (∀ᵐ u ∂surface, c u ∈ pentagonStates ∪ tipStates) ∧
    ∀ᵐ U ∂frameLaw, Disjoint (c (rotate U northPole)) (c (rotate U (neighborCircle 0)))

/-- If the faces of a template persist, every subface of its triangles persists. -/
theorem persistent_template_faces {C : ColorClasses 8} {x : Space} {m : ℕ}
    (hp : ∀ t ∈ triangleFamily m, PersistentAt C t x)
    {s : State} (hs : s ∈ templateFaces m) : PersistentAt C s x := by
  rcases Finset.mem_insert.mp hs with rfl | hs
  · exact persistent_empty C x
  · obtain ⟨t, ht, hst⟩ := Finset.mem_biUnion.mp hs
    exact (hp t ht).mono (Finset.mem_powerset.mp hst)

/-- Families of pairwise-intersecting states furnish the four colors in a
finite disjointness obstruction. Empty parts are allowed. -/
theorem impossible_intersecting_parts {C : ColorClasses 8} {x : Space} {m : ℕ}
    (hp : ∀ t ∈ triangleFamily m, PersistentAt C t x)
    (parts : Fin 4 → Finset State) (hcov : ∀ s ∈ smallNonfaces m, ∃ i, s ∈ parts i)
    (hpart : ∀ i, ∀ a ∈ parts i, ∀ b ∈ parts i, ¬Disjoint a b) : False := by
  classical
  let L (s : State) := s ∈ templateFaces m
  have h0 : L ∅ := Finset.mem_insert_self _ _
  let f (s : State) : Fin 4 := if h : ∃ i, s ∈ parts i then h.choose else 0
  have hmem {s} (hs : s ∈ smallNonfaces m) : s ∈ parts (f s) := by
    have h := hcov s hs
    simpa only [f, dite_eq_left h] using h.choose_spec
  obtain ⟨a,b,ha,hb,hd,he⟩ := nonface_target_not_four_colorable C x L (fun _ => persistent_template_faces hp) h0 f
  have h₁ := hmem (mem_smallNonfaces_of_minimal ha.1 ha.2)
  have h₂ := hmem (mem_smallNonfaces_of_minimal hb.1 hb.2)
  rw [← he] at h₂
  exact hpart _ _ h₁ _ h₂ hd

/-- A template with five nonempty nonfaces which cover the spatial labels
gives the no-rainbow partition when its selected states are exactly these groups. -/
theorem no_rainbow_of_template {C : ColorClasses 8} {x : Space} {m : ℕ}
    (hp : ∀ t ∈ triangleFamily m, PersistentAt C t x)
    (g : Fin 5 → State) (hne : ∀ i, (g i).Nonempty) (hcov : ∀ i, ∃ j, i ∈ g j)
    (hall : ∀ s ∈ smallNonfaces m, ∃ j, s = g j) :
    ∃ B : SpherePalette 5, NoRainbowCircle B.carrier := by
  obtain ⟨c, hc, hs, he, ha⟩ := exists_minimal_nonface_selection C x (fun s => s ∈ templateFaces m)
    (fun _ => persistent_template_faces hp) (Finset.mem_insert_self _ _)
  apply sphere_partition_of_five_groups C x c hc he ha g hne hcov
  exact hs.mono fun u hu => hall _ (mem_smallNonfaces_of_minimal hu.1 hu.2.2)

-- Bit i of a packed family records membership of the element with code i.
private def pack {α : Type*} (code : α → ℕ) (s : Finset α) : ℕ :=
  s.fold (· ||| ·) 0 (fun a => 2 ^ code a)

private theorem testBit_pack {α : Type*} (code : α → ℕ) (s : Finset α) (i : ℕ) :
    (pack code s).testBit i ↔ ∃ a ∈ s, code a = i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pack]
  | insert a s ha ih =>
    simp [pack, Finset.fold_insert ha, Nat.testBit_two_pow, ← ih]

private def stateCode (s : State) : ℕ := pack Fin.val s

private theorem stateCode_injective : Function.Injective stateCode := by
  intro s t h
  ext i
  have bit (u : State) : (stateCode u).testBit i.val ↔ i ∈ u := by
    simp [stateCode, testBit_pack, Fin.val_inj]
  rw [← bit s, ← bit t, h]

private def smallNonfacesIn (faces : ℕ) := smallNonfacesBy (fun s => faces.testBit (stateCode s))

private theorem smallNonfaces_of_code {m faces : ℕ} (h : pack stateCode (templateFaces m) = faces) :
    smallNonfaces m = smallNonfacesIn faces := by
  subst faces
  have mem (s : State) : (pack stateCode (templateFaces m)).testBit (stateCode s) ↔ s ∈ templateFaces m := by
    simp [testBit_pack, stateCode_injective.eq_iff]
  apply congrArg smallNonfacesBy
  funext s
  exact Bool.eq_iff_iff.mpr (by simp [mem])

-- Each hexadecimal table is checked against the actual faces of its template.
-- Rewriting once lets subsequent membership tests read a single bit.
private theorem book_nonfaces : smallNonfaces 7 = smallNonfacesIn 0xf0fff :=
  smallNonfaces_of_code (by decide +kernel)

private theorem fork_nonfaces : smallNonfaces 76 = smallNonfacesIn 0xf000f333f :=
  smallNonfaces_of_code (by decide +kernel)

private theorem tetra_nonfaces : smallNonfaces 2097219 = smallNonfacesIn 0x7fff :=
  smallNonfaces_of_code (by decide +kernel)

private theorem bipyramid_nonfaces : smallNonfaces 6291654 = smallNonfacesIn 0x7f7f7f :=
  smallNonfaces_of_code (by decide +kernel)

private theorem octahedron_nonfaces : smallNonfaces 70506252370181 = smallNonfacesIn 0x1031133050f55ff :=
  smallNonfaces_of_code (by decide +kernel)

private def tetraParts : Fin 4 → Finset State := ![{labels 16},{labels 32},{labels 64},{labels 128}]
private def bookParts : Fin 4 → Finset State := ![{labels 12,labels 20,labels 24},{labels 32},{labels 64},{labels 128}]
private def bipyramidGroups : Fin 5 → State := ![labels 7, labels 24, labels 32, labels 64, labels 128]
private def octahedronGroups : Fin 5 → State := ![labels 9, labels 20, labels 34, labels 64, labels 128]

/-- Images of the nine minimal nonfaces of the three triangles 014, 015, 023.
The first seven map into the pentagon. The two unused labels give the tips. -/
private def forkMap (s : State) : State :=
  if s = labels 6 then labels 7 else if s = labels 10 then labels 11
  else if s = labels 24 then labels 40 else if s = labels 36 then labels 20 else s

private theorem fork_states :
    smallNonfaces 76 = {labels 6, labels 10, labels 20, labels 24, labels 36,
      labels 40, labels 48, labels 64, labels 128} := by rw [fork_nonfaces]; decide +kernel

private theorem fork_target {C : ColorClasses 8} {x : Space}
    (hp : ∀ t ∈ triangleFamily 76, PersistentAt C t x) : PentagonTarget := by
  obtain ⟨c, hc, hs, he, _⟩ := exists_minimal_nonface_selection C x (fun s => s ∈ templateFaces 76)
    (fun _ => persistent_template_faces hp) (Finset.mem_insert_self _ _)
  have hstates := hs.mono fun _ hu => mem_smallNonfaces_of_minimal hu.1 hu.2.2
  have hm : ∀ s ∈ smallNonfaces 76, forkMap s ∈ pentagonStates ∪ tipStates := by
    rw [fork_states]; decide +kernel
  have hed : ∀ s ∈ smallNonfaces 76, ∀ t ∈ smallNonfaces 76,
      Disjoint s t → Disjoint (forkMap s) (forkMap t) := by
    rw [fork_states]; decide +kernel
  refine ⟨forkMap ∘ c, (measurable_of_finite forkMap).comp hc, hstates.mono (fun _ => hm _), ?_⟩
  filter_upwards [he, (measurePreserving_orbit northPole).quasiMeasurePreserving.ae hstates,
    (measurePreserving_orbit (neighborCircle 0)).quasiMeasurePreserving.ae hstates] with U h hu hv
  exact hed _ hu _ hv h

/-- Each of the five templates forces either the no-rainbow partition or
a measurable sphere map to a pentagon joined to an edge. -/
theorem template_alternatives {C : ColorClasses 8} {x : Space} {m : ℕ}
    (hm : m ∈ coreTemplates) (hp : ∀ t ∈ triangleFamily m, PersistentAt C t x) :
    (∃ B : SpherePalette 5, NoRainbowCircle B.carrier) ∨ PentagonTarget := by
  simp only [coreTemplates, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact False.elim (impossible_intersecting_parts hp bookParts
      (by rw [book_nonfaces]; decide +kernel) (by decide +kernel))
  · exact Or.inr (fork_target hp)
  · exact False.elim (impossible_intersecting_parts hp tetraParts
      (by rw [tetra_nonfaces]; decide +kernel) (by decide +kernel))
  · exact Or.inl (no_rainbow_of_template hp bipyramidGroups (by decide +kernel) (by decide +kernel)
      (by rw [bipyramid_nonfaces]; decide +kernel))
  · exact Or.inl (no_rainbow_of_template hp octahedronGroups (by decide +kernel) (by decide +kernel)
      (by rw [octahedron_nonfaces]; decide +kernel))

end Lemmata.ThreeSpaceNine.Finite
