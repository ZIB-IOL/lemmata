module

public import Lemmata.TspBounds.TspKit.PrismCharacters
public import Lemmata.TspBounds.TspKit.PrismWalshValue

@[expose] public section

namespace Lemmata.TspBounds

/-! Pairing an internal twist or an exterior sign against a row set
reads the parity of that set at the corresponding contact. -/
noncomputable section
namespace Prism.Strata.Walsh
open Finset Tensor
open scoped BigOperators
open Typical (spin spin_mul)
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

def odd (s d : Signs) :=
  (s 0 && d 0) ^^ (s 1 && d 1) ^^ (s 2 && d 2) ^^ (s 3 && d 3) ^^ (s 4 && d 4)
def crossParity (s : Signs) (k : Word) :=
  (cross 0 s && k 0) ^^ (cross 1 s && k 1) ^^ (cross 2 s && k 2) ^^
    (cross 3 s && k 3) ^^ (cross 4 s && k 4) ^^ (cross 5 s && k 5)
def rimParity (s : Signs) (m : Mask) :=
  (external 0 s && m 0) ^^ (external 1 s && m 1) ^^ (external 2 s && m 2)

lemma odd_action (s : Signs) (k : Word) :
    odd s (action k) = crossParity s k := by
  have he : ∀ i : Five, ∀ j : Six, odd (five i) (action (six j)) =
      crossParity (five i) (six j) := by decide +kernel
  obtain ⟨i,rfl⟩ := five.surjective s
  obtain ⟨j,rfl⟩ := six.surjective k
  exact he i j

lemma odd_offset (s : Signs) (m : Mask) :
    odd s (offset m) = rimParity s m := by
  simp [odd,offset,rimParity,external,outlet,seat,pinRow]

lemma odd_delta (s : Signs) (i : Fin 6) : odd s (delta i) = cross i s := by
  have he : ∀ j : Five, ∀ a : Fin 6, odd (five j) (delta a) = cross a (five j) :=
    by decide +kernel
  obtain ⟨j,rfl⟩ := five.surjective s
  exact he j i

lemma cross_end (i : Fin 6) (j : Bool) : cross i (endpoint i j) = true := by
  revert i j
  decide +kernel

lemma cross_zero (i) : cross i zero = false := rfl
lemma bit_eq (s d) : oneBit s d = spin (s && d) := by cases s <;> rfl
lemma spin_eq (s d) : character s d = spin (odd s d) := by
  simp only [character,Fin.prod_univ_succ,Fin.prod_univ_zero,mul_one,odd,spin_mul,bit_eq,mul_assoc]
  rfl

lemma character_action (s : Signs) (k : Word) :
    character s (action k) = ∏ j, oneBit (cross j s) (k j) := by
  rw [spin_eq,odd_action,Tensor.prod6]
  simp only [crossParity,spin_mul,bit_eq]

lemma character_offset (s : Signs) (m : Mask) :
    character s (offset m) = ∏ j, oneBit (external j s) (m j) := by
  rw [spin_eq,odd_offset,Fin.prod_univ_three]
  simp only [rimParity,spin_mul,bit_eq]

lemma character_delta (s : Signs) (i : Fin 6) :
    character s (delta i) = spin (cross i s) := by rw [spin_eq,odd_delta]

end Prism.Strata.Walsh
