module

public import Lemmata.TspBounds.TspKit.PrismFlip

@[expose] public section

namespace Lemmata.TspBounds

/-! Restore all eight short-reading/twist states from four canonical
states and one translated sign bit per edge. -/
noncomputable section
namespace Prism.Tensor
open Real Finset TspCount LocalTest
open scoped BigOperators
open Typical (Bits spin)
open Weave (Color)
set_option maxHeartbeats 1300000
abbrev Word := Signals

def bit (q j : Bool) : Bits := if q then (j,!j) else (false,false)
def first (q j : Bool) : Bool := if q then false else j
def reading (q j : Word) : Short := fun i => bit (q i) (j i)
def center (q j : Word) : Signals := fun i => first (q i) (j i)
def turns (k t : Signals) : Signals := fun i => k i ^^ t i
def restore (k : Word) (s : Short) : Short := fun i => if k i then mirror (s i) else s i
def action (k : Word) : Signs :=
  fun i => Typical.parity (fun c => Sum.elim (fun a : Fin 6 × Bool => k a.1)
    (fun _ => false) (seat.symm (i,c)))

def forward (q j k : Word) := (turns k (center q j),restore k (reading q j))
def backward (t : Signals) (s : Short) : Word × Word × Word :=
  (fun i => (s i).1 ^^ (s i).2,
   fun i => if (s i).1 ^^ (s i).2 then (s i).1 else t i ^^ (s i).1,
   fun i => if (s i).1 ^^ (s i).2 then t i else (s i).1)

def box : Bool × Bool × Bool ≃ Bool × Bits where
  toFun := fun ⟨q,j,k⟩ => (k ^^ first q j,if k then mirror (bit q j) else bit q j)
  invFun := fun ⟨t,s⟩ => (s.1 ^^ s.2,if s.1 ^^ s.2 then s.1 else t ^^ s.1,
    if s.1 ^^ s.2 then t else s.1)
  left_inv := by rintro ⟨q,j,k⟩; cases q <;> cases j <;> cases k <;> rfl
  right_inv := by rintro ⟨t,a,b⟩; cases t <;> cases a <;> cases b <;> rfl

def coding : Word × Word × Word ≃ Signals × Short where
  toFun v := forward v.1 v.2.1 v.2.2
  invFun v := backward v.1 v.2
  left_inv := by
    rintro ⟨q,j,k⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> funext i
    · exact congrArg Prod.fst (box.left_inv (q i,j i,k i))
    · exact congrArg (fun z => z.2.1) (box.left_inv (q i,j i,k i))
    exact congrArg (fun z => z.2.2) (box.left_inv (q i,j i,k i))
  right_inv := by
    rintro ⟨t,s⟩
    apply Prod.ext <;> funext i
    · exact congrArg Prod.fst (box.right_inv (t i,s i))
    exact congrArg Prod.snd (box.right_inv (t i,s i))

lemma turns_stamp (k t : Signals) (w : Face) :
    stamp (turns k t) w = shift (action k) (stamp t w) := by
  have hh (z) : signbit (turns k t) w z =
      (Sum.elim (fun a : Fin 6 × Bool => k a.1) (fun _ => false) z ^^ signbit t w z) := by
    rcases z with ⟨a,b⟩|c
    · exact Bool.xor_assoc _ _ _
    exact (Bool.false_xor _).symm
  funext i
  simp only [stamp,shift,action,Typical.parity,hh]
  exact distribute_xor _ _ _ _ _ _

lemma turns_weight (k t : Signals) (s : Short) (w : Face) (p : Short) :
    weightAt (turns k t) (restore k s) w p = weightAt t s w p := by
  refine prod_congr rfl fun i _ => ?_
  unfold turns restore
  cases k i
  · rw [Bool.false_xor,ite_eq_right (by decide : ¬ false = true)]
  rw [ite_eq_left rfl,weight_mirror]

lemma turns_best (k t : Signals) (s : Short) (w : Face) :
    best (turns k t) (restore k s) w = best t s w := by
  have hh : candidate (turns k t) (restore k s) w = candidate t s w := by
    funext p
    simp only [candidate,turns_weight]
  rw [best,best,hh]

lemma translated (k t : Signals) (s : Short) (d : Signs) (p : Mask) :
    base (turns k t) (restore k s) d p = base t s (shift (action k) d) p := by
  have hh (u) : shift (action k) u = d ↔ u = shift (action k) d := by
    rw [← (changeSign (action k)).injective.eq_iff]
    change shift (action k) (shift (action k) u) = shift (action k) d ↔ _
    rw [shift_shift]
  simp only [base,turns_stamp,turns_best,hh]

end Prism.Tensor
