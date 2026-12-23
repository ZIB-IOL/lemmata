module

public import Lemmata.TspBounds.TspKit.TypicalSupply
public import Lemmata.TspBounds.Weighted.Conditional

@[expose] public section

namespace Lemmata.TspBounds
open Lemmata.BoundedIndependence

/-! The row incidence characters are exactly the characters on the
boundary switches. The affine check values include the endpoint bits. -/
noncomputable section
namespace Typical
open Finset TspCount TspKit
open FixedHost.Rank (Cube chi sign sign_add chi_empty chi_sq cube_uniform)
open Weave (Color Name name_card)
variable {k n d t K : ℕ}

def linear (w : Wiring k n) (y : Twists k n) (i : Row k n) :=
  parity fun c => y (source w (i,c))
def affine (w : Wiring k n) (y : Twists k n) (i : Row k n) :=
  parity fun c => y (source w (i,c)) ^^ endOf w (i,c)
def boundary (w : Wiring k n) (S : Finset (Row k n)) :=
  univ.filter fun j => border w S j

lemma incidence (w : Wiring k n) (S : Finset (Row k n)) (y : Twists k n) :
    chi S (linear w y) = ∏ j ∈ Packet.slots Color S, sign (y (source w j)) := by
  rw [chi,Packet.slots,prod_product]
  exact prod_congr rfl fun _ _ => parity_spin _

lemma edge_factor (a b y : Bool) :
    (if b then sign y else 1) * (if a then sign y else 1) =
    if a ^^ b then sign y else 1 := by
  cases a <;> cases b <;> cases y <;> norm_num [sign]

lemma slot_order (w : Wiring k n) (S : Finset (Row k n)) (y : Twists k n) :
    chi S (linear w y) = ∏ i : Slot k n, if marks S i then sign (y (source w i)) else 1 := by
  rw [incidence,← prod_filter]
  congr 1
  ext i; simp [marks,Packet.slots]

lemma on_boundary (w : Wiring k n) (S : Finset (Row k n)) (y : Twists k n) :
    chi S (linear w y) = chi (boundary w S) y := by
  rw [slot_order,← Equiv.prod_comp ((join k n).trans w.symm),Fintype.prod_prod_type,chi,
    boundary,prod_filter]
  refine prod_congr rfl fun j _ => ?_
  have he (a) : source w (((join k n).trans w.symm) (j,a)) = j := by
    simp [source,join]
  rw [Fintype.prod_bool,he,he]
  exact edge_factor _ _ _

lemma total_linear (w : Wiring k n) (y : Twists k n) : chi univ (linear w y) = 1 := by
  rw [on_boundary]
  have hb : boundary w univ = ∅ := by ext; simp [boundary,border,Cut.split,mask_at]
  rw [hb,chi_empty]

lemma total_affine (w : Wiring k n) (y : Twists k n) : chi univ (affine w y) = 1 := by
  have he : chi univ (affine w y) =
      ∏ j : Slot k n, sign (y (source w j) ^^ endOf w j) := by
    rw [chi,Fintype.prod_prod_type]
    exact prod_congr rfl fun _ _ => parity_spin _
  rw [he,← Equiv.prod_comp ((join k n).trans w.symm),Fintype.prod_prod_type]
  have hh (j : Switch k n) :
      (∏ c : Bool, sign (y (source w (((join k n).trans w.symm) (j,c))) ^^
        endOf w (((join k n).trans w.symm) (j,c)))) = -1 := by
    rw [Fintype.prod_bool]
    cases ha : y j <;> simp [source,endOf,join,ha,sign]
  simp only [hh,prod_const,card_univ,switch_card]
  exact Even.neg_one_pow (show Even (6*k*n) from ⟨3*k*n,by ring⟩)

lemma affine_shift (w : Wiring k n) :
    TspWeighted.ShiftLaw (affine w) (linear w) := by
  intro y δ; funext i
  simp only [affine,linear,parity,TspWeighted.plus]
  generalize y (source w (i,0)) = a
  exact (by decide +kernel : ∀ a b c d e f g h j : Bool,
    (a ^^ b ^^ c ^^ (d ^^ e ^^ f) ^^ (g ^^ h ^^ j)) =
      (a ^^ c ^^ (d ^^ f) ^^ (g ^^ j) ^^ (b ^^ e ^^ h))) _ _ _ _ _ _ _ _ _

end Typical
