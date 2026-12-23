module

public import Lemmata.TspBounds.TspKit.TypicalLayout

@[expose] public section

namespace Lemmata.TspBounds
open Lemmata.BoundedIndependence

/-! A legitimate short/check record contributes its complete weight
and the actual tilt of its labels, with no counting loss. -/
noncomputable section
namespace Typical
open Real Finset TspCount TspKit.Shuffle
open scoped BigOperators
open FixedHost.Rank (Cube)
open TspWeighted (Reading valid)
open Weave (Color Name name_card)
variable {k n : ℕ}

abbrev Joint (k n : ℕ) := Name n × Fin k
abbrev Node (k n : ℕ) := Switch k n ⊕ Joint k n

def labels (y : Twists k n) (p : Longs k n) : Hints k n :=
  fun i => tag (blocks k n y i) (p i)

def pass (w : Wiring k n) (p : Longs k n) : Prop :=
  ∀ i, parity (fun c => word (p (names w (i,c))) (w (i,c)).2) = false

def decode (σ : Route k n) (x : Shorts k n) (p : Longs k n) : Node k n → Reading
  | .inl (v,j) => record (x v false j) (x v true j) (p v j)
  | .inr (v,i) => panel (move (σ v) (x v)) i

def payment (y : Twists k n) (j : Node k n) : Reading → ℕ :=
  j.elim (fun a => toll (y a)) (fun _ => joint)
def score (y : Twists k n) (r : Node k n → Reading) :=
  ∑ j, payment y j (r j)

lemma parity_add (x z : Cube Color) :
    (parity x ^^ parity z) = parity (fun i => x i ^^ z i) := by
  unfold parity
  exact (by decide : ∀ a b c d e f : Bool,
    (a ^^ b ^^ c ^^ (d ^^ e ^^ f)) = (a ^^ d ^^ (b ^^ e) ^^ (c ^^ f))) _ _ _ _ _ _

lemma predicted (w : Wiring k n) (y : Twists k n) (p : Longs k n) (i : Row k n) :
    (parity (fun c => (paint (blocks k n y) p (w (i,c))).2.1) ^^
      parity (fun c => (paint (blocks k n y) p (w (i,c))).2.2)) = affine w y i := by
  rw [parity_add,affine]
  congr 1
  funext c
  simp only [paint,glyph,word_remnant]
  change (_ ^^ (_ ^^ y (source w (i,c)) ^^ endOf w (i,c))) = _
  exact (by decide : ∀ a b c : Bool, (a ^^ (a ^^ b ^^ c)) = (b ^^ c)) _ _ _

lemma paid_rows (w : Wiring k n) (y : Twists k n) (p : Longs k n) (hp : pass w p) :
    rows w (blocks k n y) p = exp (-(test w y (labels y p))) := by
  rw [rows,productRows,test,← sum_neg_distrib,Real.exp_sum]
  refine prod_congr rfl fun i _ => ?_
  unfold rowPay signRow
  simp only [Function.comp_apply,predicted]
  exact ite_eq_left (hp i)

lemma paid_weight (σ : Route k n) (y : Twists k n) (x : Shorts k n) (p : Longs k n)
    (hv : ∀ j, valid (decode σ x p j)) :
    productWeight σ (blocks k n y) x p =
    exp (-((score y (decode σ x p):ℝ)/1000)) := by
  have ha (v j) : valid (record (x v false j) (x v true j) (p v j)) := hv (.inl (v,j))
  have hb (v j) : valid (panel (move (σ v) (x v)) j) := hv (.inr (v,j))
  rw [score,Nat.cast_sum,Finset.sum_div,← sum_neg_distrib,Real.exp_sum,
    Fintype.prod_sum_type,Fintype.prod_prod_type (α₁ := Name n),Fintype.prod_prod_type (α₁ := Name n),← prod_mul_distrib]
  simp only [productWeight,weight,batch,bank,body,cap,ha,hb,ite_true]
  rfl

theorem included {w : Wiring k n} {σ : Route k n} {y : Twists k n}
    (ht : standard w y) (hz : threshold k n * Z w σ y < 1)
    {x : Shorts k n} {p : Longs k n} (hp : pass w p) (hv : ∀ j, valid (decode σ x p j)) :
    6000*(k:ℝ)*n*tau < (score y (decode σ x p):ℝ) := by
  have he : productWeight σ (blocks k n y) x p * rows w (blocks k n y) p ≤ Z w σ y := by
    refine le_trans (single_le_sum (f := fun q =>
      productWeight σ (blocks k n y) x q * rows w (blocks k n y) q)
      (fun q _ => term_nn _ _ _ _ _) (mem_univ p)) ?_
    exact single_le_sum (f := fun z => ∑ q, productWeight σ (blocks k n y) z q *
      rows w (blocks k n y) q) (fun _ _ => sum_nonneg fun _ _ => term_nn _ _ _ _ _) (mem_univ x)
  rw [paid_rows w y p hp,paid_weight σ y x p hv] at he
  have hi := (mul_le_mul_of_nonneg_left he (threshold_pos _ _).le).trans_lt hz
  rw [threshold,← exp_add,← exp_add,exp_lt_one_iff] at hi
  linarith only [hi,ht (labels y p)]

end Typical
