module

public import Lemmata.PerfectComm.Iterated.Book

/-! A family of disjoint pieces can be packed into a bounded list.
Every old piece remains entirely in one member of the new list. -/
@[expose] public section
noncomputable section
namespace Lemmata.PerfectComm.Iterated
open Finset Classical Weighted
variable {α : Type} {G : SimpleGraph α} {w : α → ℝ}
  {V X : Finset α} {L : Finset (Finset α)} {q : ℝ} {m : ℕ}

lemma flat_sub (all : ∀ T ∈ L, T ⊆ V) : L.biUnion id ⊆ V := by
  intro x hx
  obtain ⟨T,tl,xt⟩ := mem_biUnion.mp hx
  exact all T tl xt

lemma flat_mass (nn : NN w) (L : Finset (Finset α)) :
    Weighted.mass w (L.biUnion id) ≤ Weighted.mass (Weighted.mass w) L := by
  induction L using Finset.induction_on with
  | empty => simp [Weighted.mass]
  | @insert S L ns ih =>
    rw [biUnion_insert,show Weighted.mass (Weighted.mass w) (insert S L) =
        Weighted.mass w S + Weighted.mass (Weighted.mass w) L by exact sum_insert ns]
    exact (nn.join _ _).trans (add_le_add le_rfl ih)

def Bundles (P : Finset α → Prop) (L : Finset (Finset α)) (m : ℕ) : Prop :=
  ∃ B : Finset (Finset α), B.card ≤ m ∧ (∀ U ∈ B, P U) ∧ ∀ X ∈ L, ∃ U ∈ B, X ⊆ U

private lemma pick_bin (nn : NN w) (pq : 0 < q)
    (all : ∀ S ∈ L, Piece G w V q S) (large : q ≤ Weighted.mass (Weighted.mass w) L) :
    ∃ C ⊆ L, q ≤ Weighted.mass (Weighted.mass w) C ∧ Piece G w V q (C.biUnion id) := by
  by_cases small : ∀ S ∈ L, Weighted.mass w S ≤ q
  · have nn' : NN (Weighted.mass w) := nn.pos
    obtain ⟨C,cl,cm,cu⟩ := nn'.trim pq large small
    refine ⟨C,cl,cm,flat_sub (fun S hs => (all S (cl hs)).1),Or.inr (.inl ?_)⟩
    linarith only [flat_mass nn C,cu]
  · push Not at small
    obtain ⟨S,sl,sm⟩ := small
    refine ⟨{S},singleton_subset_iff.mpr sl,?_,?_⟩
    · rw [show Weighted.mass (Weighted.mass w) {S} = Weighted.mass w S from sum_singleton ..]
      exact sm.le
    · simpa using all S sl

theorem bundle (nn : NN w) (pq : 0 < q) (all : ∀ S ∈ L, Piece G w V q S)
    (cap : Weighted.mass (Weighted.mass w) L ≤ m*q) :
    Bundles (Piece G w V q) L (m+1) := by
  induction m generalizing L with
  | zero =>
    let T := L.biUnion id
    have sub : T ⊆ V := flat_sub (fun S hs => (all S hs).1)
    have sm : Weighted.mass w T ≤ 2*q := by
      push_cast at cap
      exact (flat_mass nn L).trans (by linarith)
    have ok : Piece G w V q T := ⟨sub,.inr (.inl sm)⟩
    refine ⟨{T},by simp,by simpa using ok,?_⟩
    exact fun S hs => ⟨T,mem_singleton_self _,fun x hx => mem_biUnion.mpr ⟨S,hs,hx⟩⟩
  | succ m ih =>
    by_cases enough : q ≤ Weighted.mass (Weighted.mass w) L
    · obtain ⟨C,cl,cm,ok⟩ := pick_bin nn pq all enough
      have cut : Weighted.mass (Weighted.mass w) (L \ C) +
        Weighted.mass (Weighted.mass w) C = Weighted.mass (Weighted.mass w) L := sum_sdiff cl
      push_cast at cap
      obtain ⟨B,bm,good,hit⟩ := ih (L:=L \ C)
        (fun S hs => all S (mem_sdiff.mp hs).1) (by linarith)
      refine ⟨insert (C.biUnion id) B,(card_insert_le ..).trans (by omega),?_,?_⟩
      · intro S hs
        rcases mem_insert.mp hs with rfl | sb
        · exact ok
        · exact good S sb
      · intro S hs
        by_cases sc : S ∈ C
        · exact ⟨_,mem_insert_self ..,fun x hx => mem_biUnion.mpr ⟨S,sc,hx⟩⟩
        obtain ⟨Z,zb,sz⟩ := hit S (mem_sdiff.mpr ⟨hs,sc⟩)
        exact ⟨Z,mem_insert_of_mem zb,sz⟩
    · let T := L.biUnion id
      have sub : T ⊆ V := flat_sub (fun S hs => (all S hs).1)
      have sm : Weighted.mass w T ≤ 2*q := (flat_mass nn L).trans (by linarith)
      have ok : Piece G w V q T := ⟨sub,.inr (.inl sm)⟩
      refine ⟨{T},by simp,by simpa using ok,?_⟩
      exact fun S hs => ⟨T,mem_singleton_self _,fun x hx => mem_biUnion.mpr ⟨S,hs,hx⟩⟩

lemma disjoint_budget (nn : NN w) (cap : Weighted.mass w V ≤ m*q)
    (sub : ∀ S ∈ L, S ⊆ V)
    (dis : ∀ X ∈ L, ∀ Y ∈ L, X ≠ Y → Disjoint X Y) :
    Weighted.mass (Weighted.mass w) L ≤ m*q := by
  have d : (L : Set (Finset α)).PairwiseDisjoint id := fun _ hx _ hy ne => dis _ hx _ hy ne
  have eq : Weighted.mass w (L.biUnion id) = Weighted.mass (Weighted.mass w) L :=
    sum_biUnion d
  rw [← eq]
  exact (nn.mono (flat_sub sub)).trans cap

end Lemmata.PerfectComm.Iterated
