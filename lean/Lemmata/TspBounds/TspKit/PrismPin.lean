module

public import Lemmata.TspBounds.TspKit.PrismTransfer

@[expose] public section

namespace Lemmata.TspBounds

/-! The fifteen pins of the five rows. Internal positions are 01,
03, 14, 23, 24 and 34 in that order. The three boundary contacts
occur in rows 0, 1 and 2. -/
noncomputable section
namespace Prism
open TspKit Finset TspCount
open Typical (Row Slot Switch Contact Wiring Arc join switch_card)
open Weave (Color Name)
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
variable {l n : ℕ}

abbrev Pin := (Fin 6 × Bool) ⊕ Color
abbrev Role := Fin 6 ⊕ Color

def pinRow : Pin → Fin 5 × Color
  | .inl (a,false) => ![(0,1),(0,2),(1,2),(2,1),(2,2),(3,2)] a
  | .inl (a,true)  => ![(1,1),(3,0),(4,0),(3,1),(4,1),(4,2)] a
  | .inr c => (c.castLE (by decide),0)

def rowPin (p : Fin 5 × Color) : Pin :=
  ![![Sum.inr 0, .inl (0,false), .inl (1,false)],
    ![Sum.inr 1, .inl (0,true), .inl (2,false)],
    ![Sum.inr 2, .inl (3,false), .inl (4,false)],
    ![.inl (1,true), .inl (3,true), .inl (5,false)],
    ![.inl (2,true), .inl (4,true), .inl (5,true)]] p.1 p.2

def seat : Pin ≃ Fin 5 × Color where
  toFun := pinRow
  invFun := rowPin
  left_inv := by change ∀ x, rowPin (pinRow x) = x; decide +kernel
  right_inv := by change ∀ x, pinRow (rowPin x) = x; decide +kernel

def leg (a : Fin 6) (b : Bool) : Fin 5 := (seat (.inl (a,b))).1
def outlet (c : Color) : Fin 5 := (seat (.inr c)).1
def role : Pin → Role := Sum.elim (fun p => .inl p.1) Sum.inr
def active (u : Fin 5 → Bool) : Role → Bool :=
  Sum.elim (fun a => u (leg a false) ^^ u (leg a true)) (fun c => u (outlet c))

lemma three : ∀ u : Fin 5 → Bool, (∃ i, u i) →
    3 ≤ #(univ.filter fun p => active u p) := by
  decide +kernel

lemma cross : ∀ u : Fin 5 → Bool, (∃ i, u i) → (∃ i, ¬ u i) →
    ∃ a : Fin 6, active u (.inl a) := by
  decide +kernel

lemma roles : Fintype.card Role = 9 := by simp [Role,Color]

abbrev Local (l n : ℕ) := Row l n × Fin 6
abbrev Shuffle (l n : ℕ) := Local l n ≃ Switch (4*l) n
abbrev Draw (l n : ℕ) := Shuffle l n × Wiring l n

instance (l n : ℕ) : Nonempty (Shuffle l n) :=
  ⟨Fintype.equivOfCardEq (by rw [switch_card]; simp [Local,Row]; ring)⟩

def row (l n : ℕ) : (Row l n × Fin 5) ≃ Row (5*l) n :=
  Fintype.equivOfCardEq (by simp [Row]; ring)

def pin (l n : ℕ) : Row l n × Pin ≃ Slot (5*l) n :=
  ((Equiv.prodCongr (Equiv.refl _) seat).trans (Equiv.prodAssoc _ _ _).symm).trans
    (Equiv.prodCongr (row l n) (Equiv.refl _))

def arc (l : ℕ) : Arc (4*l) ⊕ Arc l ≃ Arc (5*l) :=
  Fintype.equivOfCardEq (by simp [Arc]; ring)

def merge (l n : ℕ) : Switch (4*l) n ⊕ Switch l n ≃ Switch (5*l) n :=
  (Equiv.prodSumDistrib _ _ _).symm.trans (Equiv.prodCongr (Equiv.refl _) (arc l))

def tags (l n : ℕ) : Profile (5*l) n :=
  fun i => Sum.elim (fun _ => true) (fun _ => false) ((merge l n).symm i)

@[simp] lemma tag_in (i : Switch (4*l) n) :
    tags l n (merge l n (.inl i)) = true := by simp [tags]
@[simp] lemma tag_out (i : Switch l n) :
    tags l n (merge l n (.inr i)) = false := by simp [tags]

theorem balance (l n : ℕ) : Balanced (tags l n) := by
  rw [Balanced,← Equiv.sum_comp (merge l n),Fintype.sum_sum_type]
  simp [mass]
  ring

end Prism
