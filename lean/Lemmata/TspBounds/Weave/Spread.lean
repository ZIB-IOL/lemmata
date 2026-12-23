module

public import Lemmata.TspBounds.Weave.Paired

@[expose] public section

namespace Lemmata.TspBounds
open Lemmata.BoundedIndependence

/-! Bound the support of a row test by starting at the first free
contact of colour 2 and walking across successive layer pairs.
Counting lemmas are adapted from Weighted.Spread. -/
noncomputable section
namespace Weave
open Finset TspCount FixedHost.Rank
variable {l n : ℕ}

def width (S : Finset (Row l n)) (t : Level l) :=
  ∑ i, if (t,i) ∈ S then 1 else 0

def load (w : Wiring l n) (S : Finset (Row l n)) (c : Color) (a : Addr l) :=
  ∑ i, if markedBit w S (c,i) a then 1 else 0

lemma load_eq (w : Wiring l n) (S : Finset (Row l n)) (c : Color) (t : Level l) :
    load w S c (.inl t) = width S t := by
  simp only [load,markedBit,Sum.elim_inl,decide_eq_true_eq]
  exact Equiv.sum_comp (w c t) (fun i => if (t,i) ∈ S then 1 else 0)

lemma width_sum (S : Finset (Row l n)) : (∑ t, width S t) = S.card := by
  have hh : (∑ r : Row l n, if r ∈ S then 1 else 0) = S.card := by simp
  rw [Fintype.sum_prod_type] at hh
  exact hh

lemma errors {K : Type} [DecidableEq K] (B : Finset K)
    (f : Fin n → K) (hi : Function.Injective f) :
    (∑ i, if f i ∈ B then 1 else 0) ≤ B.card := by
  let T := univ.filter (fun i => f i ∈ B)
  have he : T.image f ⊆ B := by
    intro k hk
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
    exact (mem_filter.mp hi).2
  rw [sum_boole]
  exact (card_image_of_injective T hi).symm.le.trans (card_le_card he)

variable {A : Finset (Switch l n)} {S : Finset (Row l n)} {w : Wiring l n}

lemma EqualSigns.step (h : EqualSigns w A S) (c : Color) (a b : Addr l)
    (he : (alloc c a).1 = (alloc c b).1) :
    load w S c a ≤ load w S c b + A.card := by
  let f (i : Fin n) : Switch l n := ((c,i),(alloc c a).1)
  have hi : Function.Injective f := by intro i k; simp [f]
  refine le_trans ?_ (Nat.add_le_add_left (errors A f hi) _)
  rw [load,load,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  by_cases hk : f i ∈ A
  · rw [ite_eq_left hk]; split <;> omega
  · rw [h.pair (c,i) a b he hk]; omega

lemma EqualSigns.block (h : EqualSigns w A S) (j : Fin l) (q : Bool) :
    width S (j,q) ≤ width S (j,false) + A.card := by
  rw [← load_eq w S 0,← load_eq w S 0]
  exact h.step _ _ _ rfl

lemma EqualSigns.start (h : EqualSigns w A S) (j : Fin l) (hj : j.val = 0) :
    width S (j,false) ≤ A.card := by
  have ht := h.step 2 (.inl (j,false)) (.inr false) (Fin.ext hj)
  rw [load_eq] at ht
  simpa [load,markedBit] using ht

lemma EqualSigns.across (h : EqualSigns w A S) (i j : Fin l) (hj : j.val = i.val + 1) :
    width S (j,false) ≤ width S (i,true) + A.card := by
  rw [← load_eq w S 2,← load_eq w S 2]
  exact h.step _ _ _ (Fin.ext hj)

def loss (l : ℕ) := 4*l*l

lemma EqualSigns.size (h : EqualSigns w A S) : S.card ≤ loss l * A.card := by
  let m := A.card
  have bound (j : Fin l) : width S (j,false) ≤ (2*j.val+1)*m := by
    obtain ⟨j,hj⟩ := j
    induction j with
    | zero => simpa [m] using h.start ⟨0,hj⟩ rfl
    | succ j ih =>
      let i : Fin l := ⟨j,by omega⟩
      have ha := h.across i ⟨j+1,hj⟩ rfl
      have hb := h.block i true
      calc
        _ ≤ width S (i,false) + m + m := ha.trans (Nat.add_le_add_right hb _)
        _ ≤ (2*j+1)*m + m + m := Nat.add_le_add_right (Nat.add_le_add_right (ih i.isLt) _) _
        _ = _ := by simp; ring
  have ht (t : Level l) : width S t ≤ 2*l*A.card := by
    obtain ⟨j,q⟩ := t
    calc
      _ ≤ (2*j.val+1)*m + m := (h.block j q).trans (Nat.add_le_add_right (bound j) _)
      _ = (2*j.val+2)*m := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  rw [← width_sum]
  exact (sum_le_sum (s := univ) (fun t _ => ht t)).trans_eq (by
    rw [sum_const,card_univ,level_card,smul_eq_mul,loss]; ring)

end Weave
