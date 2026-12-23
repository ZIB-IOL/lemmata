module

public import Lemmata.TspBounds.TspKit.TypicalConvex
public import Lemmata.TspBounds.TspKit.Replacement

@[expose] public section

namespace Lemmata.TspBounds
open Lemmata.BoundedIndependence

/-! All check contacts are shuffled together. No colors, repeated
columns or packet identifications constrain this bijection. -/
noncomputable section
namespace Typical
open Real Finset TspCount
open scoped BigOperators
open FixedHost.Rank (Cube)
open Weave (Color Name name_card)
variable {k n : ℕ}

abbrev Row (k n : ℕ) := Fin (4*k*n)
abbrev Slot (k n : ℕ) := Row k n × Color
abbrev Switch (k n : ℕ) := Name n × Arc k
abbrev Contact (k n : ℕ) := Name n × Seat k
abbrev Wiring (k n : ℕ) := Slot k n ≃ Contact k n
abbrev Twists (k n : ℕ) := Cube (Switch k n)
abbrev Route (k n : ℕ) := Name n → Inner k
abbrev Shorts (k n : ℕ) := Name n → Short k
abbrev Longs (k n : ℕ) := Name n → Long k
abbrev Inputs (k n : ℕ) := Name n → Twist k

def blocks (k n : ℕ) : Twists k n ≃ Inputs k n := Equiv.curry _ _ _
def names (w : Wiring k n) (j : Slot k n) := (w j).1
def endOf (w : Wiring k n) (j : Slot k n) := (w j).2.2
def source (w : Wiring k n) (j : Slot k n) : Switch k n := ((w j).1,(w j).2.1)

lemma switch_card (k n : ℕ) : Fintype.card (Switch k n) = 6*k*n := by
  rw [Fintype.card_prod,name_card,Fintype.card_fin]; ring
lemma contact_card (k n : ℕ) : Fintype.card (Contact k n) = 12*k*n := by
  rw [Fintype.card_prod,name_card,seats]; ring
lemma slot_card (k n : ℕ) : Fintype.card (Slot k n) = 12*k*n := by simp [Slot,Row,Color]; ring
lemma glyph_card (k : ℕ) : Fintype.card (Glyph k) = (4*k+1)^2*4 := by
  simp [Glyph,Tag,Count]; ring

instance (k n : ℕ) : Nonempty (Wiring k n) :=
  ⟨Fintype.equivOfCardEq ((slot_card k n).trans (contact_card k n).symm)⟩

def paint (r : Inputs k n) (p : Longs k n) (j : Contact k n) : Glyph k :=
  glyph (r j.1) (p j.1) j.2
def tax (r : Inputs k n) (p : Longs k n) :=
  lam^3+3/2*(𝔼 i, levy (r i) (p i))

def trial (r : Inputs k n) (p : Longs k n) :=
  𝔼 x : Color → Contact k n, rowPay (paint r p ∘ x)

lemma trial_up [NeZero n] (hk : 0 < k) (r : Inputs k n) (p : Longs k n) :
    trial r p ≤ exp (tax r p) / 2 := by
  let e := Equiv.arrowProdEquivProdArrow Color (fun _ => Name n) (fun _ => Seat k)
  let f (z : (Color → Name n) × (Color → Seat k)) :=
    rowPay fun i => glyph (r (z.1 i)) (p (z.1 i)) (z.2 i)
  have he : trial r p = 𝔼 z, f z := Fintype.expect_equiv e _ _ fun _ => rfl
  rw [he,mean_pair]
  refine le_trans (expect_le_expect (fun x _ => row_bound hk (r ∘ x) (p ∘ x))) ?_
  rw [← expect_div,expect_add_distrib,Fintype.expect_const]
  have hb (i) : |bias (remnant (r i) (p i))| ≤ 1 := by
    rw [← fraction_count hk]
    exact fraction_bound _
  have hp := penalty_up (fun i => bias (p i)) (fun i => bias (remnant (r i) (p i))) hb
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  exact (add_le_add_right hp 1).trans (by rw [add_comm]; exact add_one_le_exp (tax r p))

end Typical
