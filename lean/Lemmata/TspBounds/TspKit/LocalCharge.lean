module

public import Lemmata.TspBounds.TspKit.Table

@[expose] public section

namespace Lemmata.TspBounds

/-! A typed exterior supplies the two short contacts of the first arm
and either a second short pair or two check contacts on the other arm. -/
noncomputable section
namespace TspKit
open Finset TspCount TspCount.Road
open TspWeighted (Reading odd valid)
open Weave (End Segment counts total odd_mod odd_split view)
variable {J E F : Type} [DecidableEq J] [Fintype E] [Fintype F] {k : ℕ}

structure Typed (G : Road (Pin J) E) (H : Road (Pin J) F) (D : J → Device) : Prop where
  left : ∀ p i b, H.deg p ((i,false),b) = 0
  right : ∀ m p i b, if (D i).shortV then H.deg p ((i,true),b) = 0
                     else G.deg m ((i,true),b) = 0

def reading (G : Road (Pin J) E) (H : Road (Pin J) F) (m : E → ℕ) (p : F → ℕ)
    (i : J) : Reading :=
  let z (a b : Bool) := G.deg m ((i,a),b) + H.deg p ((i,a),b)
  view (z false false) (z false true) (z true false) (z true true)

def localFee (half : ℕ) (D : J → Device) (G : Road (Pin J) E) (H : Road (Pin J) F)
    (a : Segment k J → ℕ) (r : End J → ℕ) (m : E → ℕ) (p : F → ℕ) (i : J) :=
  fees k half (D i) (a ((i,false),0)) (a ((i,true),0)) (total r i)
    (total (credit G H m p) (i,false)) (total (credit G H m p) (i,true))

variable {G : Road (Pin J) E} {H : Road (Pin J) F} {t : J → Bool} {D : J → Device}
  {a : Segment k J → ℕ} {r : End J → ℕ} {m : E → ℕ} {p : F → ℕ}

lemma Typed.first_eq (ht : Typed G H D) (i : J) :
    first (reading G H m p i) = total (credit G H m p) (i,false) := by
  simp [reading,view,first,total,credit,ht.left,odd_mod]

lemma Typed.last_le (ht : Typed G H D) (i : J) :
    last (D i) (reading G H m p i) = total (credit G H m p) (i,true) ∨
    last (D i) (reading G H m p i)+4 ≤ total (credit G H m p) (i,true) := by
  have hx := ht.right m p i false
  have hy := ht.right m p i true
  cases hd : (D i).shortV
  · simp [hd] at hx hy
    simp only [last,hd,Bool.false_eq_true,ite_false,reading,view,total,credit,hx,hy,odd_mod]
    omega
  · simp [hd] at hx hy
    simp [last,hd,reading,view,total,credit,hx,hy,odd_mod]

variable [Fintype J]

lemma read_mask (h : (net k G H t).Spanning (counts a r m p)) (i : J) :
    reading G H m p i = mask (t i) (odd (a ((i,false),0))) (odd (a ((i,true),0)))
      (odd (r (i,false))) (odd (r (i,true))) := by
  have he (v b : Bool) : odd (G.deg m ((i,v),b) + H.deg p ((i,v),b)) =
      (odd (a ((i,v),0)) ^^ odd (r (railEnd t ((i,v),b)))) := by
    have hh := h.even (endpoint k ((i,v),b))
    rw [degree,← add_assoc] at hh
    exact (odd_split hh).trans (by rw [parity h])
  unfold reading view mask
  simp only [he,railEnd]
  cases t i <;> rfl

theorem local_charge {half : ℕ} {bound : J → Reading → ℕ}
    (ht : Typed G H D) (hc : ∀ i, Table k half (D i) (t i) (bound i))
    (h : (net k G H t).Spanning (counts a r m p)) (i : J) :
    valid (reading G H m p i) ∧ bound i (reading G H m p i) ≤ localFee half D G H a r m p i :=
  finite_price (hc i) (read_mask h i) (ht.first_eq i) (ht.last_le i)

end TspKit
