module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Logic.Equiv.Fintype

@[expose] public section

namespace Lemmata.ThreeSpaceNine.Finite

abbrev Vertex := Fin 8
abbrev TriangleFamily := Finset (Finset Vertex)

/-- Every edge of every triangle of the family is in another triangle of the family. -/
def TriangleCore (A : TriangleFamily) : Prop :=
  (∀ t ∈ A, t.card = 3) ∧ A.Nonempty ∧
  ∀ i j k : Vertex, i ≠ j → i ≠ k → j ≠ k → {i,j,k} ∈ A →
    ∃ d ∉ ({i,j,k} : Finset Vertex), {i,j,d} ∈ A

/-- The triples in lexicographic order, starting with 012 at bit zero. -/
def triangleTable : List (Finset Vertex) :=
  [{0,1,2},{0,1,3},{0,1,4},{0,1,5},{0,1,6},{0,1,7},{0,2,3},
    {0,2,4},{0,2,5},{0,2,6},{0,2,7},{0,3,4},{0,3,5},{0,3,6},
    {0,3,7},{0,4,5},{0,4,6},{0,4,7},{0,5,6},{0,5,7},{0,6,7},
    {1,2,3},{1,2,4},{1,2,5},{1,2,6},{1,2,7},{1,3,4},{1,3,5},
    {1,3,6},{1,3,7},{1,4,5},{1,4,6},{1,4,7},{1,5,6},{1,5,7},
    {1,6,7},{2,3,4},{2,3,5},{2,3,6},{2,3,7},{2,4,5},{2,4,6},
    {2,4,7},{2,5,6},{2,5,7},{2,6,7},{3,4,5},{3,4,6},{3,4,7},
    {3,5,6},{3,5,7},{3,6,7},{4,5,6},{4,5,7},{4,6,7},{5,6,7}]

def triangles (j : Fin 56) : Finset Vertex := triangleTable[j.val]'j.isLt

/-- Read the table and mask together, stopping at the highest set bit. -/
def decodeTriangleMask (m : ℕ) : List (Finset Vertex) → TriangleFamily
  | [] => ∅
  | t :: ts =>
    if m = 0 then ∅ else
      let tail := decodeTriangleMask (m / 2) ts
      if m.testBit 0 then insert t tail else tail

/-- Decode a mask of the fifty-six triples. -/
def triangleFamily (m : ℕ) : TriangleFamily := decodeTriangleMask m triangleTable

private theorem mem_decodeTriangleMask (ts : List (Finset Vertex)) (m : ℕ) (t : Finset Vertex) :
    t ∈ decodeTriangleMask m ts ↔ ∃ j : Fin ts.length, m.testBit j.val ∧ ts[j.val] = t := by
  induction ts generalizing m with
  | nil => simp [decodeTriangleMask]
  | cons a ts ih =>
    by_cases hm : m = 0
    · simp [hm, decodeTriangleMask]
    rw [decodeTriangleMask, ite_eq_right hm]
    change _ ↔ ∃ j : Fin (ts.length+1), _
    rw [Fin.exists_fin_succ]
    simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, Nat.testBit_succ,
      List.getElem_cons_succ]
    split <;> rename_i h
    · simp only [h, true_and, Finset.mem_insert, ih]
      exact or_congr eq_comm Iff.rfl
    · simp [h, ih]

/-- The decoder selects exactly the set bits in the lexicographic table. -/
theorem triangleFamily_eq_filter (m : ℕ) : triangleFamily m =
    (Finset.univ.filter (fun j : Fin 56 => m.testBit j.val)).image triangles := by
  ext t
  simp only [triangleFamily, mem_decodeTriangleMask, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and, triangles]
  rfl

/-- Containment up to a common relabeling of the eight positions. -/
def ContainsFamily (A S : TriangleFamily) : Prop :=
  ∃ e : Equiv.Perm Vertex, ∀ t ∈ S, t.image e ∈ A

theorem TriangleCore.contains_one {A : TriangleFamily} (hc : TriangleCore A) :
    ContainsFamily A (triangleFamily 1) := by
  obtain ⟨t, ht⟩ := hc.2.1
  let s : Finset Vertex := {0,1,2}
  obtain ⟨e, he⟩ := Equiv.Perm.exists_map_finset_eq s t (by rw [hc.1 t ht]; decide)
  refine ⟨e, ?_⟩
  have hroot : triangleFamily 1 = {s} := by decide +kernel
  intro u hu
  rw [hroot, Finset.mem_singleton] at hu
  subst u
  rw [Finset.map_eq_image] at he
  rwa [show s.image e = t from he]

/-- The five templates needed on eight positions. Their triangles are obtained by
reading the corresponding bits in the displayed lexicographic list. -/
def coreTemplates : List ℕ := [7, 76, 2097219, 6291654, 70506252370181]

def ContainsCoreTemplate (A : TriangleFamily) : Prop :=
  ∃ m ∈ coreTemplates, ContainsFamily A (triangleFamily m)

/-- A reference to a previously classified mask, with a permutation of its labels. -/
structure Renaming where
  mask : ℕ
  perm : Fin 8 → Fin 8

-- Traverse the triangles of the known mask when testing containment.
attribute [local instance high] Finset.decidableDforallFinset in
/-- Check that the renamed known template is contained in the given family. -/
def Renaming.valid (w : Renaming) (known : List ℕ) (S : TriangleFamily) : Bool :=
  decide (w.mask ∈ known) && decide ((Finset.univ.image w.perm).card = 8) &&
    decide (∀ t ∈ triangleFamily w.mask, t.image w.perm ∈ S)

private theorem Renaming.sound {w : Renaming} {known : List ℕ} {S A : TriangleFamily}
    (h : w.valid known S) (hs : ContainsFamily A S)
    (ih : ∀ m ∈ known, ContainsFamily A (triangleFamily m) → ContainsCoreTemplate A) :
    ContainsCoreTemplate A := by
  simp only [Renaming.valid, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨e, he⟩ := hs
  have hc : (Finset.univ.image w.perm).card = (Finset.univ : Finset Vertex).card := by
    simpa only [Finset.card_univ, Fintype.card_fin] using h.1.2
  have hi : Function.Injective w.perm := fun _ _ =>
    Finset.card_image_iff.mp hc (Finset.mem_univ _) (Finset.mem_univ _)
  let p := Equiv.ofBijective w.perm ⟨hi, Finite.injective_iff_surjective.mp hi⟩
  apply ih _ h.1.1
  refine ⟨p.trans e, fun t ht => ?_⟩
  have hm := he (t.image w.perm) (h.2 t ht)
  change t.image (e ∘ w.perm) ∈ A
  simpa only [Finset.image_image] using hm

/-- A row either contains a known template or forces a second triangle on a
specified edge. The alternatives cover each possible new third vertex. -/
inductive CoreRule where
  | contains (w : Renaming)
  | edge (i j k : Vertex) (options : List (Vertex × Renaming))

def CoreRule.valid (known : List ℕ) (m : ℕ) : CoreRule → Bool
  | .contains w => w.valid known (triangleFamily m)
  | .edge i j k options =>
    decide (i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ ({i,j,k} : Finset Vertex) ∈ triangleFamily m) &&
      decide (∀ d : Vertex, d ∉ ({i,j,k} : Finset Vertex) →
        options.any (fun o => decide (o.1 = d) && o.2.valid known (insert {i,j,d} (triangleFamily m))) = true)

private theorem CoreRule.sound {A : TriangleFamily} (hc : TriangleCore A) (known : List ℕ) (m : ℕ)
    (rule : CoreRule) (hr : rule.valid known m) (hs : ContainsFamily A (triangleFamily m))
    (ih : ∀ t ∈ known, ContainsFamily A (triangleFamily t) → ContainsCoreTemplate A) :
    ContainsCoreTemplate A := by
  cases rule with
  | contains w => exact Renaming.sound hr hs ih
  | edge i j k options =>
    simp only [CoreRule.valid, Bool.and_eq_true, decide_eq_true_eq] at hr
    obtain ⟨e, he⟩ := hs
    have htr := he _ hr.1.2.2.2
    simp only [Finset.image_insert, Finset.image_singleton] at htr
    obtain ⟨z, hz, hnew⟩ := hc.2.2 (e i) (e j) (e k)
      (e.injective.ne hr.1.1) (e.injective.ne hr.1.2.1) (e.injective.ne hr.1.2.2.1) htr
    let d := e.symm z
    have hdz : e d = z := e.apply_symm_apply _
    have hd : d ∉ ({i,j,k} : Finset Vertex) := by
      intro hd
      apply hz
      rw [← hdz]
      simpa only [Finset.mem_insert, Finset.mem_singleton, e.injective.eq_iff] using hd
    obtain ⟨o, _, hov⟩ := List.any_eq_true.mp (hr.2 d hd)
    simp only [Bool.and_eq_true] at hov
    apply Renaming.sound (w := o.2) hov.2 _ ih
    refine ⟨e, fun t ht => ?_⟩
    rcases Finset.mem_insert.mp ht with rfl | ht
    · simpa only [Finset.image_insert, Finset.image_singleton, hdz] using hnew
    · exact he _ ht

/-- A certificate is checked in order. Each successful row is added to the
list of known masks, so a row may depend only on earlier rows. -/
def checkCoreRows (known : List ℕ) : List (ℕ × CoreRule) → Bool
  | [] => decide (1 ∈ known)
  | (m,rule) :: rows => rule.valid known m && checkCoreRows (m :: known) rows

theorem checkCoreRows_sound (rows : List (ℕ × CoreRule)) (h : checkCoreRows coreTemplates rows)
    {A : TriangleFamily} (hc : TriangleCore A) : ContainsCoreTemplate A := by
  have go (known : List ℕ) (rs : List (ℕ × CoreRule)) (hvalid : checkCoreRows known rs)
      (ih : ∀ t ∈ known, ContainsFamily A (triangleFamily t) → ContainsCoreTemplate A) :
      ContainsCoreTemplate A := by
    induction rs generalizing known with
    | nil => exact ih 1 (of_decide_eq_true hvalid) hc.contains_one
    | cons row rest hrec =>
      obtain ⟨m,rule⟩ := row
      simp only [checkCoreRows, Bool.and_eq_true] at hvalid
      obtain ⟨hr, hrest⟩ := hvalid
      apply hrec _ hrest
      intro t ht hs
      rcases List.mem_cons.mp ht with rfl | ht
      · exact rule.sound hc known _ hr hs ih
      · exact ih _ ht hs
  exact go _ _ h (fun t ht hs => ⟨t,ht,hs⟩)

end Lemmata.ThreeSpaceNine.Finite
