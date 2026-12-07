module

public import Lemmata.ThreeSpaceColorBounds.Persistence
public import Lemmata.ThreeSpaceNine.ContractionFill

/-!
# Persistent triangle cores on nine labels

The free-edge peeling argument is adapted from Nico Pelleriti's TrianglePeeling.
A persistent four-face already supplies the four triangles of a tetrahedron.
-/
@[expose] public section
namespace Lemmata.ThreeSpaceColorBounds.Persistence
open Lemmata.ThreeSpaceColoring Lemmata.ThreeSpaceNine Set
open scoped Classical

abbrev Vertex := Fin 9
abbrev State := Finset Vertex
abbrev TriangleFamily := Finset State

/-- The family is nonempty and every edge of a triangle occurs in a second triangle. -/
def TriangleCore (A : TriangleFamily) : Prop :=
  (∀ t ∈ A, t.card = 3) ∧ A.Nonempty ∧
  ∀ i j k : Vertex, i ≠ j → i ≠ k → j ≠ k → {i,j,k} ∈ A →
    ∃ d ∉ ({i,j,k} : State), {i,j,d} ∈ A

/-- All vertices and edges are allowed. The triangles are exactly those in A. -/
def triangleSpace (A : TriangleFamily) : Set (Vertex → ℝ) :=
  faceSpace fun s => s.card ≤ 3 ∧ (s.card = 3 → s ∈ A)

private abbrev twoSkeleton := faceSpace (fun s : State => s.card ≤ 3)

private theorem no_triangles_contract : ContractsInto (triangleSpace ∅) twoSkeleton := by
  let b (i : Vertex) : ℝ := if i=0 then 1 else 0
  let H : C(ℝ × (Vertex → ℝ), Vertex → ℝ) :=
    ⟨fun u => (1-u.1) • b + u.1 • u.2, by fun_prop⟩
  refine ⟨b, H, fun p => by simp [H], fun p => by simp [H], ?_⟩
  intro t ht p hp
  have hb (i) : 0 ≤ b i := by dsimp [b]; split <;> norm_num
  have hmass : ∑ i, b i = 1 := by simp [b]
  have htwo : (positiveLabels p).card ≤ 2 := by
    have hu := hp.2.2.1
    have hn := hp.2.2.2
    by_contra! h
    exact Finset.notMem_empty _ (hn (by omega))
  have he (i) : H (t,p) i = (1-t)*b i + t*p i := rfl
  refine ⟨fun i => (he i).symm ▸ add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (hb i))
    (mul_nonneg ht.1 (hp.1 i)), ?_, ?_⟩
  · simp only [he, Finset.sum_add_distrib, ← Finset.mul_sum, hmass, hp.2.1]
    ring
  · have hs : positiveLabels (H (t,p)) ⊆ insert 0 (positiveLabels p) := by
      intro i hi
      by_cases hz : i = 0
      · simp [hz]
      · apply Finset.mem_insert_of_mem
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _, ?_⟩
        have hhi := (Finset.mem_filter.mp hi).2
        rw [he] at hhi
        simp only [b, ite_eq_right hz, mul_zero, zero_add] at hhi
        exact pos_of_mul_pos_right hhi ht.1
    exact (Finset.card_le_card hs).trans ((Finset.card_insert_le ..).trans (by omega))

/-- If the free edge has endpoints i and j, remove equal mass from them
and add it to the third vertex of the triangle. -/
private def shift (i j k : Vertex) (d : ℝ) (p : Vertex → ℝ) (l : Vertex) : ℝ :=
  p l - (if l=i then d else 0) - (if l=j then d else 0) + (if l=k then 2*d else 0)

private theorem shift_mass (i j k : Vertex) (d : ℝ) (p : Vertex → ℝ) :
    ∑ l, shift i j k d p l = ∑ l, p l := by
  simp only [shift, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

private theorem shift_properties {A : TriangleFamily} {i j k : Vertex}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hfree : ∀ d ∉ ({i,j,k} : State), {i,j,d} ∉ A) {p : Vertex → ℝ}
    (hp : p ∈ triangleSpace A) {d : ℝ} (hd : 0 ≤ d) (hle : d ≤ min (p i) (p j)) :
    shift i j k d p ∈ twoSkeleton ∧ (d = min (p i) (p j) →
      shift i j k d p ∈ triangleSpace (A.erase {i,j,k})) := by
  let s := positiveLabels p
  let t : State := {i,j,k}
  have hnon (l) : 0 ≤ shift i j k d p l := by
    by_cases hli : l=i
    · subst l; simp [shift, hij, hik, hle.trans (min_le_left ..)]
    by_cases hlj : l=j
    · subst l; simp [shift, hli, hjk, hle.trans (min_le_right ..)]
    by_cases hlk : l=k
    · subst l; simp [shift, hli, hlj]; linarith [hp.1 k]
    · simpa [shift, hli, hlj, hlk] using hp.1 l
  have hsum : ∑ l, shift i j k d p l = 1 := (shift_mass ..).trans hp.2.1
  have hcard : t.card = 3 := by simp [t,hij,hik,hjk]
  have hkill (he : d = min (p i) (p j)) :
      i ∉ positiveLabels (shift i j k d p) ∨ j ∉ positiveLabels (shift i j k d p) := by
    rcases le_total (p i) (p j) with hh | hh
    · left; simp [positiveLabels, shift, he, min_eq_left hh, hij, hik]
    · right; simp [positiveLabels, shift, he, min_eq_right hh, hij.symm, hjk]
  have hne (he : d = min (p i) (p j)) : positiveLabels (shift i j k d p) ≠ t := by
    intro ht
    rcases hkill he with h | h <;> rw [ht] at h <;> simp [t] at h
  by_cases hd0 : d = 0
  · have hid : shift i j k d p = p := by ext l; simp [shift, hd0]
    rw [hid] at hne ⊢
    exact ⟨⟨hp.1, hp.2.1, hp.2.2.1⟩, fun he => ⟨hp.1, hp.2.1, hp.2.2.1, fun hc =>
      Finset.mem_erase.mpr ⟨hne he, hp.2.2.2 hc⟩⟩⟩
  have hdpos : 0 < d := lt_of_le_of_ne hd (Ne.symm hd0)
  have hi : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdpos.trans_le (hle.trans (min_le_left ..))⟩
  have hj : j ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdpos.trans_le (hle.trans (min_le_right ..))⟩
  have hst : s ⊆ t := by
    intro l hl
    by_contra hn
    have hli : l ≠ i := fun h => hn (h ▸ Finset.mem_insert_self _ _)
    have hlj : l ≠ j := fun h => hn (h ▸ (by simp [t]))
    have htr : ({i,j,l} : State).card = 3 := by simp [hij,hli.symm,hlj.symm]
    have hsub : ({i,j,l} : State) ⊆ s := by
      intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl <;> assumption
    have heq : ({i,j,l} : State) = s := Finset.eq_of_subset_of_card_le hsub (htr ▸ hp.2.2.1)
    have hc : s.card = 3 := heq ▸ htr
    exact hfree l hn (heq.symm ▸ (show s ∈ A from hp.2.2.2 hc))
  have hsub : positiveLabels (shift i j k d p) ⊆ t := by
    intro l hl
    by_contra hn
    have hh := (Finset.mem_filter.mp hl).2
    have h₀ : l ≠ i ∧ l ≠ j ∧ l ≠ k := by simpa [t,not_or] using hn
    have hpl : 0 < p l := by simpa [shift,h₀.1,h₀.2.1,h₀.2.2] using hh
    exact hn (hst (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hpl⟩))
  have hlecard := (Finset.card_le_card hsub).trans_eq hcard
  refine ⟨⟨hnon, hsum, hlecard⟩, fun he => ⟨hnon, hsum, hlecard, fun hc => ?_⟩⟩
  exact False.elim (hne he (Finset.eq_of_subset_of_card_le hsub (hc ▸ hcard.le)))

private theorem fill_of_free_edge {A : TriangleFamily} {i j k : Vertex}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hfree : ∀ d ∉ ({i,j,k} : State), {i,j,d} ∉ A)
    (h : ContractsInto (triangleSpace (A.erase {i,j,k})) twoSkeleton) :
    ContractsInto (triangleSpace A) twoSkeleton := by
  let g : C(ℝ × (Vertex → ℝ), Vertex → ℝ) := ⟨fun u =>
    shift i j k ((1-u.1)*min (u.2 i) (u.2 j)) u.2, by
      apply continuous_pi
      intro l
      dsimp [shift]
      split <;> split <;> split <;> fun_prop⟩
  apply h.of_deformation g
  · intro p hp
    have hmin := le_min (hp.1 i) (hp.1 j)
    simpa [g] using (shift_properties hij hik hjk hfree hp hmin le_rfl).2 rfl
  · intro p; ext l; simp [g,shift]
  · intro t ht p hp
    have hmin := le_min (hp.1 i) (hp.1 j)
    exact (shift_properties hij hik hjk hfree hp (mul_nonneg (sub_nonneg.mpr ht.2) hmin)
      (mul_le_of_le_one_left hmin (by linarith [ht.1]))).1

private theorem core_or_contraction (A : TriangleFamily) (ht : ∀ t ∈ A, t.card = 3) :
    (∃ B ⊆ A, TriangleCore B) ∨ ContractsInto (triangleSpace A) twoSkeleton := by
  by_cases he : A = ∅
  · exact Or.inr (he ▸ no_triangles_contract)
  by_cases hc : TriangleCore A
  · exact Or.inl ⟨A, Finset.Subset.rfl, hc⟩
  have hfree : ¬ ∀ i j k : Vertex, i ≠ j → i ≠ k → j ≠ k → {i,j,k} ∈ A →
      ∃ d ∉ ({i,j,k} : State), {i,j,d} ∈ A :=
    fun h => hc ⟨ht, Finset.nonempty_iff_ne_empty.mpr he,h⟩
  push Not at hfree
  obtain ⟨i,j,k,hij,hik,hjk,htr,hfree⟩ := hfree
  rcases core_or_contraction (A.erase {i,j,k}) (fun t h => ht t (Finset.mem_of_mem_erase h)) with
    ⟨B,hB,hcore⟩ | h
  · exact Or.inl ⟨B, hB.trans (Finset.erase_subset _ _), hcore⟩
  · exact Or.inr (fill_of_free_edge hij hik hjk hfree h)
termination_by A.card
decreasing_by exact Finset.card_lt_card (Finset.erase_ssubset htr)

/-- A nine-color partition with persistent faces of size at most three forces a nonempty family of persistent
triangles with at least two incident triangles on every edge. -/
theorem core_of_rank_three (C : ColorClasses 9)
    (rank : ∀ {a s}, PersistentAt C s a → s.card ≤ 3) :
    ∃ (x : Space) (A : TriangleFamily), TriangleCore A ∧ ∀ t ∈ A, PersistentAt C t x := by
  obtain ⟨x, hx⟩ := obstruction_of_rank_three C rank
  let A : TriangleFamily := Finset.univ.filter (fun t => t.card = 3 ∧ PersistentAt C t x)
  rcases core_or_contraction A (fun t ht => (Finset.mem_filter.mp ht).2.1) with ⟨B,hB,hc⟩ | h
  · exact ⟨x, B, hc, fun t ht => (Finset.mem_filter.mp (hB ht)).2.2⟩
  · exfalso
    apply hx
    obtain ⟨b,H,h₀,h₁,hH⟩ := h
    apply ContractsInto.fills
    refine ⟨b,H,h₀,h₁,fun t ht p hp => hH t ht p ?_⟩
    exact ⟨hp.1,hp.2.1,rank hp.2.2,fun hc =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc, hp.2.2⟩⟩


/-- The four triangles of a persistent four-face form a core. -/
theorem core_of_four {C : ColorClasses 9} {x : Space} {s : State}
    (hs : s.card = 4) (hp : PersistentAt C s x) :
    ∃ A : TriangleFamily, TriangleCore A ∧ ∀ t ∈ A, PersistentAt C t x := by
  classical
  let A := s.powersetCard 3
  have pers : ∀ t ∈ A, PersistentAt C t x := fun t ht =>
    hp.mono (Finset.mem_powersetCard.mp ht).1
  refine ⟨A, ⟨fun _ ht => (Finset.mem_powersetCard.mp ht).2, ?_, ?_⟩, pers⟩
  · obtain ⟨t,ht,htc⟩ := Finset.exists_subset_card_eq (show 3 ≤ s.card by omega)
    exact ⟨t, Finset.mem_powersetCard.mpr ⟨ht,htc⟩⟩
  · intro i j k hij hik hjk ht
    have hsub := (Finset.mem_powersetCard.mp ht).1
    have hc := (Finset.mem_powersetCard.mp ht).2
    have hstrict : ({i,j,k} : State) ⊂ s :=
      Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun he => by rw [he, hs] at hc; omega⟩
    obtain ⟨d,hds,hd⟩ := Finset.exists_of_ssubset hstrict
    have hdi : d ≠ i := fun e => hd (by simp [e])
    have hdj : d ≠ j := fun e => hd (by simp [e])
    refine ⟨d,hd,Finset.mem_powersetCard.mpr ⟨?_, by simp [hij,hdi.symm,hdj.symm]⟩⟩
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl
    · exact hsub (by simp)
    · exact hsub (by simp)
    · exact hds

/-- Every nine-class partition has a persistent triangle core, with no assumption
on the chromatic number of the sphere. -/
theorem persistent_triangle_core_of_nine (C : ColorClasses 9) :
    ∃ (x : Space) (A : TriangleFamily), TriangleCore A ∧ ∀ t ∈ A, PersistentAt C t x := by
  classical
  by_cases rank : ∀ (x : Space) (s : State), PersistentAt C s x → s.card ≤ 3
  · exact core_of_rank_three C (fun {x s} => rank x s)
  · push Not at rank
    obtain ⟨x,s,hp,hcard⟩ := rank
    obtain ⟨t,ht,hfour⟩ := Finset.exists_subset_card_eq (show 4 ≤ s.card by omega)
    obtain ⟨A,hcore,ha⟩ := core_of_four hfour (hp.mono ht)
    exact ⟨x,A,hcore,ha⟩

/-- One spatial center and one core work simultaneously for the whole family.
Each triangle has a spherical trace there on its six complementary colors. -/
theorem trace_core_of_nine (c : Space → Fin 9) (hc : Proper c) :
    ∃ (C : ColorClasses 9) (x : Space) (A : TriangleFamily), TriangleCore A ∧
      ∀ t ∈ A, PersistentAt C t x ∧ ∃ T : SphereTrace 9,
        IsTraceAt C x T ∧ ∀ i ∈ t, T.mass i = 0 := by
  obtain ⟨C⟩ := cores_of_arbitrary_coloring c hc
  obtain ⟨x,A,ha,hp⟩ := persistent_triangle_core_of_nine C
  exact ⟨C,x,A,ha,fun t ht => ⟨hp t ht, (hp t ht).exists_avoiding_trace⟩⟩

end Lemmata.ThreeSpaceColorBounds.Persistence
