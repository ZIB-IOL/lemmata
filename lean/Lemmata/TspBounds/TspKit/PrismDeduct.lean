module

public import Lemmata.TspBounds.TspKit.PrismSquares

@[expose] public section

namespace Lemmata.TspBounds

/-! A finite list of subtractions. If one packed comparison succeeds
after the subtractions, the two real quantities are ordered. -/
noncomputable section
namespace Prism.Tensor.Cube
open TspKit Finset Radix
open scoped BigOperators
set_option maxHeartbeats 1300000
abbrev Witness := List Square

def bill (L : Witness) := (L.map Square.fee).sum
def right (L : Witness) := (L.map Square.inner).sum
def left (L : Witness) := (L.map Square.outer).sum
def addLow (L : Witness) (y) := (L.map (fun s => s.low y)).sum
def addHigh (L : Witness) (y) := (L.map (fun s => s.high y)).sum

lemma rep_low (L : Witness) (y) : Enc y (bill L) (right L) (addLow L y) := by
  induction L with
  | nil => exact Rep.nil _
  | cons s L ih =>
    simp only [bill,right,addLow,List.map_cons,List.sum_cons]
    exact (s.lower y).add ih

lemma rep_high (L : Witness) (y) : Enc y (bill L) (left L) (addHigh L y) := by
  induction L with
  | nil => exact Rep.nil _
  | cons s L ih =>
    simp only [bill,left,addHigh,List.map_cons,List.sum_cons]
    exact (s.upper y).add ih

lemma good {L : Witness} (h : ∀ s ∈ L, s.Check) {y} (hy : ∀ i, allowed (y i)) :
    addLow L y ≤ addHigh L y := by
  induction L with
  | nil => exact le_rfl
  | cons s L ih =>
    simp only [addLow,addHigh,List.map_cons,List.sum_cons]
    rw [List.forall_mem_cons] at h
    exact add_le_add (Square.good h.1 hy) (ih h.2)

def test (L : Witness) (m x z : ℕ) : Bool :=
  L.all (fun s => decide s.Check) && Nat.ble (m+bill L) (2^guard) &&
    Radix.test sentry (z+right L) (x+left L)

theorem deduct {y} (hy : ∀ i, allowed (y i)) {a b : ℝ} {m x z : ℕ}
    (h : Enc y m x a) (g : Enc y m z b) (L : Witness) (ht : test L m x z = true) : a ≤ b := by
  simp only [test,Bool.and_eq_true,Nat.ble_eq,List.all_eq_true,decide_eq_true_eq,sentry_eq] at ht
  have he := rep_le hy (Rep.add h (rep_high L y)) (Rep.add g (rep_low L y)) ht.1.2 ht.1.2 ht.2
  exact le_of_add_le_add_right (he.trans (add_le_add le_rfl (good ht.1.1 hy)))

end Prism.Tensor.Cube
