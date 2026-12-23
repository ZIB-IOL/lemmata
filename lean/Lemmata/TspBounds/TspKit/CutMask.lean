module

public import Lemmata.TspBounds.TspKit.CutBinomial

@[expose] public section

namespace Lemmata.TspBounds
open Lemmata.BoundedIndependence

/-! A small edge boundary is recorded by the singleton contacts.
All other marked contacts are unions of complete edges. -/
noncomputable section
namespace TspKit.Cut
open Finset TspCount FixedHost.Rank
variable {J : Type} [Fintype J] [DecidableEq J] {d s : ℕ}

abbrev Mask (J : Type) := Cube (J × Bool)
def full (x : Mask J) (j : J) := x (j,false) && x (j,true)
def singles (x : Mask J) (j : J × Bool) := x j && !x (j.1,!j.2)
def split (x : Mask J) (j : J) := x (j,false) ^^ x (j,true)

omit [Fintype J] [DecidableEq J] in
lemma recover (x : Mask J) (j : J × Bool) :
    (full x j.1 || singles x j) = x j := by
  rcases j with ⟨j,b⟩
  cases b <;> cases h : x (j,false) <;> cases e : x (j,true) <;> simp [singles,full,h,e]

omit [Fintype J] [DecidableEq J] in
lemma unique : Function.Injective (fun x : Mask J => (full x,singles x)) := by
  intro x y he
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
  funext j
  rw [← recover x j,← recover y j,h₁,h₂]

omit [DecidableEq J] in
lemma single_size (x : Mask J) : ones (singles x) = ones (split x) := by
  rw [ones,ones,card_filter,card_filter,Fintype.sum_prod_type]
  refine sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_bool]
  cases h : x (j,false) <;> cases e : x (j,true) <;> simp [singles,split,h,e]

omit [DecidableEq J] in
lemma mass (x : Mask J) : 2*ones (full x) + ones (split x) = ones x := by
  simp only [ones,card_filter,mul_sum,← sum_add_distrib]
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_bool]
  cases h : x (j,false) <;> cases e : x (j,true) <;> simp [full,split,h,e]

def light (J : Type) [Fintype J] [DecidableEq J] (d : ℕ) :=
  univ.filter fun x : Cube J => ones x ≤ d

lemma light_card (hd : d ≤ Fintype.card J/2) :
    #(light J d) ≤ (d+1)*(Fintype.card J).choose d := by
  have he := sum_card_fiberwise_eq_card_filter (univ : Finset (Cube J)) (range (d+1)) ones
  simp only [mem_range,Nat.lt_succ_iff] at he
  rw [light,← he]
  exact (sum_le_sum (fun i hi => (choose_count (I := J) i).trans_le
    (choose_up (Nat.lt_succ_iff.mp (mem_range.mp hi)) hd))).trans_eq (by simp)

def bad (J : Type) [Fintype J] [DecidableEq J] (s d : ℕ) :=
  univ.filter fun x : Mask J => ones x = 3*s ∧ ones (split x) ≤ d

lemma bad_card (hs : 3*s ≤ Fintype.card J) (hd : d ≤ Fintype.card J) :
    #(bad J s d) ≤ (3*s/2+1)*(Fintype.card J).choose (3*s/2) *
      ((d+1)*(2*Fintype.card J).choose d) := by
  have ht := light_card (J := J × Bool) (d := d) (by
    rw [Fintype.card_prod,Fintype.card_bool]; omega)
  rw [Fintype.card_prod,Fintype.card_bool,mul_comm (Fintype.card J)] at ht
  refine le_trans ?_ (Nat.mul_le_mul (light_card (J := J) (by omega : 3*s/2 ≤ Fintype.card J/2)) ht)
  rw [← card_product]
  refine card_le_card_of_injOn _ ?_ unique.injOn
  intro x hx
  obtain ⟨ha,hb⟩ := (mem_filter.mp hx).2
  have := mass x
  exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,show ones (full x) ≤ 3*s/2 by omega⟩,
    mem_filter.mpr ⟨mem_univ _,(single_size x).trans_le hb⟩⟩

end TspKit.Cut
