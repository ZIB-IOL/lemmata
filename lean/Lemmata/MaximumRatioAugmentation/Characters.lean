module

public import Lemmata.MaximumRatioAugmentation.Binary
public import Mathlib.Data.ZMod.Basic

@[expose] public section

/-! The Boolean character pairing from ParityCode, applied here to the new affine-prime code. -/
namespace Lemmata.MaximumRatioAugmentation.Walsh
open Finset


def signBit (b : Bool) : ℤ := if b then -1 else 1
def zero (d : ℕ) : Vertex d := fun _ => false
def xor {d : ℕ} (v w : Vertex d) : Vertex d := fun i => Bool.xor (v i) (w i)
def unit {d : ℕ} (i : Fin d) : Vertex d := fun j => decide (j=i)
def character {d : ℕ} (v z : Vertex d) : ℤ := ∏ i, signBit ((v i) && (z i))
def code {d : ℕ} (v z : Vertex d) : Bool := decide (character v z = -1)
def delta (a b : Bool) : ℤ := if a=b then 0 else 1

@[simp] lemma signBit_sq (b : Bool) : signBit b ^ 2 = 1 := by cases b <;> decide
@[simp] lemma xor_self {d : ℕ} (v : Vertex d) : xor v v = zero d := by ext i; simp [xor,zero]
@[simp] lemma xor_eq_zero_iff {d : ℕ} (v w : Vertex d) : xor v w = zero d ↔ v=w := by
  constructor
  · intro h
    ext i
    have hi := congrFun h i
    cases hv : v i <;> cases hw : w i <;> simp_all [xor,zero]
  · rintro rfl
    exact xor_self _

lemma character_mul {d : ℕ} (v w z : Vertex d) :
    character (xor v w) z = character v z * character w z := by
  rw [character, character, character, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  dsimp [xor]
  cases v i <;> cases w i <;> cases z i <;> decide

lemma character_comm {d : ℕ} (v z : Vertex d) : character v z = character z v := by
  simp [character, Bool.and_comm]

lemma character_square {d : ℕ} (v z : Vertex d) : character v z ^ 2 = 1 := by
  simp [character, ← prod_pow]

lemma character_cases {d : ℕ} (v z : Vertex d) :
    character v z = 1 ∨ character v z = -1 := by
  have hh : (character v z-1)*(character v z+1)=0 := by nlinarith [character_square v z]
  rcases mul_eq_zero.mp hh with h | h
  · left; linarith
  · right; linarith

@[simp] lemma signBit_code {d : ℕ} (v z : Vertex d) : signBit (code v z) = character v z := by
  rcases character_cases v z with h | h <;> simp [code, signBit, h]

lemma character_unit {d : ℕ} (v : Vertex d) (i : Fin d) :
    character v (unit i) = signBit (v i) := by
  unfold character
  rw [prod_eq_single i]
  · simp [unit]
  · intro j _ hji
    simp [unit, hji, signBit]
  · simp

lemma flip_involutive {d : ℕ} (i : Fin d) : Function.Involutive (fun z : Vertex d => xor z (unit i)) := by
  intro z
  ext j
  change Bool.xor (Bool.xor (z j) (unit i j)) (unit i j) = z j
  cases z j <;> cases unit i j <;> rfl

lemma character_flip {d : ℕ} (v z : Vertex d) (i : Fin d) (hi : v i = true) :
    character v (xor z (unit i)) = -character v z := by
  rw [character_comm, character_mul, ← character_comm v z,
    character_comm (unit i) v, character_unit, hi]
  simp [signBit]

lemma character_sum_zero {d : ℕ} (v : Vertex d) (hv : v ≠ zero d) :
    (∑ z : Vertex d, character v z) = 0 := by
  classical
  have hex : ∃ i, v i = true := by
    by_contra hh
    apply hv
    ext i
    cases hi : v i
    · rfl
    · exact False.elim (hh ⟨i,hi⟩)
  obtain ⟨i,hi⟩ := hex
  have hh := Fintype.sum_bijective (fun z : Vertex d => xor z (unit i))
    (flip_involutive i).bijective (fun z => character v (xor z (unit i)))
    (character v) (fun _ => rfl)
  simp only [character_flip v _ i hi, sum_neg_distrib] at hh
  linarith


end Lemmata.MaximumRatioAugmentation.Walsh
