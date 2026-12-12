module

public import Lemmata.PerfectComm.Iterated.Parity

/-! Finite public lists of sets, with a cover guarantee for every clique.
Unions of two lists' outputs cost the product of their lengths. -/
@[expose] public section
noncomputable section
namespace Lemmata.PerfectComm.Iterated
open Finset Classical Weighted
variable {α : Type} {G : SimpleGraph α} {w : α → ℝ} {V X Y S T : Finset α}
  {p q : ℝ} {m n k l r : ℕ} {P Q R : Finset α → Prop}

def Book (G : SimpleGraph α) (P : Finset α → Prop) (V : Finset α) (n : ℕ) :=
  ∃ L : Finset (Finset α), L.card ≤ n ∧ (∀ U ∈ L, P U) ∧
    ∀ K : Finset α, G.IsClique (K : Set α) → ∃ U ∈ L, K ∩ V ⊆ U

lemma Book.fixed (hs : P S) (vs : V ⊆ S) : Book G P V 1 :=
  ⟨{S},by simp,by simpa using hs,
    fun K _ => ⟨S,mem_singleton_self _,inter_subset_right.trans vs⟩⟩

lemma Book.mono (h : Book G P V n) (sub : X ⊆ V) (cap : n ≤ m)
    (next : ∀ U, P U → Q U) : Book G Q X m := by
  obtain ⟨L,sz,ok,hit⟩ := h
  refine ⟨L,sz.trans cap,fun U hu => next U (ok U hu),?_⟩
  intro K hk
  obtain ⟨U,hu,sub'⟩ := hit K hk
  exact ⟨U,hu,(inter_subset_inter le_rfl sub).trans sub'⟩

lemma Book.restrict (h : Book G P V n) (sub : X ⊆ V) (cap : n ≤ m) :
    Book G P X m := h.mono sub cap (fun _ => id)

lemma Book.join (a : Book G P X m) (b : Book G Q Y n)
    (mix : ∀ S T, P S → Q T → R (S ∪ T)) : Book G R (X ∪ Y) (m*n) := by
  obtain ⟨L,ll,lp,lc⟩ := a
  obtain ⟨M,ml,mp,mc⟩ := b
  refine ⟨(L ×ˢ M).image (fun z => z.1 ∪ z.2),?_,?_,?_⟩
  · exact card_image_le.trans (by rw [card_product]; exact Nat.mul_le_mul ll ml)
  · intro Z hz
    obtain ⟨⟨S,T⟩,h,rfl⟩ := mem_image.mp hz
    exact mix S T (lp S (mem_product.mp h).1) (mp T (mem_product.mp h).2)
  · intro K hk
    obtain ⟨S,sl,xs⟩ := lc K hk
    obtain ⟨T,tm,yt⟩ := mc K hk
    refine ⟨S ∪ T,mem_image.mpr ⟨(S,T),mem_product.mpr ⟨sl,tm⟩,rfl⟩,?_⟩
    rw [inter_union_distrib_left]
    exact union_subset_union xs yt

lemma card_flat [DecidableEq α] {ι : Type} {F : ι → Finset α} {L : Finset ι}
    (h : ∀ i ∈ L, (F i).card ≤ n) : (L.biUnion F).card ≤ L.card * n := by
  apply card_biUnion_le.trans
  simpa only [sum_const,smul_eq_mul] using sum_le_sum h

/-- Pick one of a finite family of subproblems and use its book. -/
lemma Book.select {ι : Type} (L : Finset ι) (F : ι → Finset α)
    (cost : L.card ≤ m) (sub : ∀ i ∈ L, Book G P (F i) n)
    (which : ∀ K : Finset α, G.IsClique (K : Set α) → ∃ i ∈ L, K ∩ V ⊆ F i) :
    Book G P V (m*n) := by
  unfold Book at sub
  choose! B bl good cover using sub
  refine ⟨L.biUnion B,(card_flat bl).trans (Nat.mul_le_mul_right n cost),?_,?_⟩
  · intro X h
    obtain ⟨i,il,xi⟩ := mem_biUnion.mp h
    exact good i il X xi
  · intro K hk
    obtain ⟨i,il,cap⟩ := which K hk
    obtain ⟨X,xi,hx⟩ := cover i il K hk
    exact ⟨X,mem_biUnion.mpr ⟨i,il,xi⟩,(subset_inter inter_subset_left cap).trans hx⟩

lemma Book.bind (h : Book G P V m) (go : ∀ S, P S → Book G Q S n) :
    Book G Q V (m*n) := by
  obtain ⟨L,ll,lp,lc⟩ := h
  exact Book.select L id ll (fun i hi => go i (lp i hi)) lc

def Piece (G : SimpleGraph α) (w : α → ℝ) (V : Finset α) (q : ℝ) (S : Finset α) :=
  S ⊆ V ∧ (S.card ≤ 1 ∨ Weighted.mass w S ≤ 2*q ∨ ∃ v ∈ V, S ⊆ nbr G V v)

def Pack (P : Finset α → Prop) (k : ℕ) (S : Finset α) :=
  ∃ L : Finset (Finset α), L.card ≤ k ∧ (∀ T ∈ L, P T) ∧ S = L.biUnion id

lemma Pack.single (p : P S) : Pack P 1 S :=
  ⟨{S},by simp,by simpa using p,by simp⟩

lemma Pack.empty (P : Finset α → Prop) (k : ℕ) : Pack P k ∅ :=
  ⟨∅,by simp,by simp,by simp⟩

lemma Pack.add (a : Pack P k X) (b : Pack P l Y) : Pack P (k+l) (X ∪ Y) := by
  obtain ⟨L,ll,lp,rfl⟩ := a
  obtain ⟨M,ml,mp,rfl⟩ := b
  refine ⟨L ∪ M,(card_union_le ..).trans (Nat.add_le_add ll ml),?_,?_⟩
  · intro U hu
    exact (mem_union.mp hu).elim (lp U) (mp U)
  · rw [union_biUnion]

lemma Book.merge (a : Book G (Pack P k) X m) (b : Book G (Pack P l) Y n) :
    Book G (Pack P (k+l)) (X ∪ Y) (m*n) := a.join b (fun _ _ => Pack.add)

lemma Book.widen (a : Book G (Pack P k) X m) (kl : k ≤ l) (mn : m ≤ n) :
    Book G (Pack P l) X n := by
  apply a.mono le_rfl mn
  rintro S ⟨L,sl,h⟩
  exact ⟨L,sl.trans kl,h⟩

lemma Book.expand (a : Book G (Pack P k) X m) (hn : 1 ≤ n)
    (go : ∀ S, P S → Book G (Pack Q l) S n) :
    Book G (Pack Q (k*l)) X (m*n^k) := by
  apply a.bind
  rintro S ⟨L,len,all,rfl⟩
  suffices h : Book G (Pack Q (L.card*l)) (L.biUnion id) (n^L.card) from
    h.widen (Nat.mul_le_mul_right l len) (Nat.pow_le_pow_right hn len)
  clear len
  induction L using Finset.induction_on with
  | empty =>
    simp only [card_empty,zero_mul,pow_zero,biUnion_empty]
    exact Book.fixed (Pack.empty Q _) le_rfl
  | @insert S L ns ih =>
    have old := ih (fun i hi => all i (mem_insert_of_mem hi))
    have first := go S (all S (mem_insert_self ..))
    rw [biUnion_insert,card_insert_of_notMem ns,pow_succ',Nat.succ_mul,add_comm]
    exact first.merge old

end Lemmata.PerfectComm.Iterated
