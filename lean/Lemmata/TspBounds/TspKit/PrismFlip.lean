module

public import Lemmata.TspBounds.TspKit.PrismEntry

@[expose] public section

namespace Lemmata.TspBounds

/-! Flipping the twist and exchanging the two equal aligned readings
preserves the toll of every individual physical choice. This also
preserves the minimum when there are ties or both rows are empty. -/
noncomputable section
namespace Prism.Tensor
open TspKit Real Finset TspCount LocalTest
open scoped BigOperators
open Typical (Bits spin)
open Weave (Color)
set_option maxHeartbeats 1300000
def twist (i : Fin 6) : Equiv.Perm Signals :=
  Function.Involutive.toPerm (fun t : Signals => fun j => decide (i = j) ^^ t j)
    (by intro t;funext j;simp)
def mirror (s : Bits) : Bits := (!s.2,!s.1)
def flip (i : Fin 6) : Equiv.Perm Short :=
  Function.Involutive.toPerm (fun s : Short => fun j => if i = j then mirror (s j) else s j)
    (by intro s;funext j;by_cases h : i = j <;> simp [h,mirror])

def deltaPin (i : Fin 6) : Pin → Bool := Sum.elim (fun a => decide (i = a.1)) (fun _ => false)
def delta (i : Fin 6) : Signs := fun j => Typical.parity (fun c => deltaPin i (seat.symm (j,c)))

lemma twist_signbit (i : Fin 6) (t : Signals) (w : Face) (j : Pin) :
    signbit (twist i t) w j = (deltaPin i j ^^ signbit t w j) := by
  rcases j with ⟨a,b⟩|c
  · exact Bool.xor_assoc _ _ _
  exact (Bool.false_xor _).symm

lemma distribute_xor (a b c d e f : Bool) :
    (a ^^ b ^^ (c ^^ d) ^^ (e ^^ f)) = (a ^^ c ^^ e ^^ (b ^^ d ^^ f)) := by
  revert a b c d e f
  decide +kernel

lemma twist_stamp (i : Fin 6) (t : Signals) (w : Face) :
    stamp (twist i t) w = shift (delta i) (stamp t w) := by
  funext j
  simp only [stamp,shift,delta,Typical.parity,twist_signbit]
  exact distribute_xor _ _ _ _ _ _

lemma weight_mirror (t : Bool) (s p : Bits) (e : Bool) :
    weight (inner e) (true ^^ t) (read (mirror s) p) = weight (inner e) t (read s p) := by
  have hh : ∀ t : Bool, ∀ s p : Bits, ∀ e : Bool,
      (TspWeighted.valid (read (mirror s) p) ↔ TspWeighted.valid (read s p)) ∧
      toll (inner e) (true ^^ t) (read (mirror s) p) = toll (inner e) t (read s p) := by
    decide +kernel
  simp only [weight,(hh t s p e).1,(hh t s p e).2]

lemma weight_flip (i : Fin 6) (t : Signals) (s : Short) (w : Face) (p : Short) :
    weightAt (twist i t) (flip i s) w p = weightAt t s w p := by
  refine prod_congr rfl fun j _ => ?_
  change weight _ (decide (i = j) ^^ t j) (read (if i = j then mirror (s j) else s j) (p j)) = _
  by_cases h : i = j
  · simp only [h,decide_true,ite_true,weight_mirror]
  simp [h]

lemma best_flip (i : Fin 6) (t : Signals) (s : Short) (w : Face) :
    best (twist i t) (flip i s) w = best t s w := by
  simp only [best,show candidate (twist i t) (flip i s) w = candidate t s w by
    funext p; simp only [candidate,weight_flip]]

lemma base_flip (i : Fin 6) (t : Signals) (s : Short) (d : Signs) (p : Mask) :
    base (twist i t) (flip i s) (shift (delta i) d) p = base t s d p := by
  have he (a b : Signs) : shift (delta i) a = shift (delta i) b ↔ a = b :=
    (changeSign (delta i)).injective.eq_iff
  simp only [base,twist_stamp,he,best_flip]

end Prism.Tensor
