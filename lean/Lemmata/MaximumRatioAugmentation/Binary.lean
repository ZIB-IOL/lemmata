module

public import Lemmata.MaximumRatioAugmentation.Model

@[expose] public section

/-! Binary counting lemmas ported from the historical Cancellation and BinaryEncoding modules. -/
namespace Lemmata.MaximumRatioAugmentation
open Finset



def ones {m : ℕ} (x : Vertex m) : ℤ := ∑ i, bit (x i)
def removed {m : ℕ} (x y : Vertex m) : ℤ := ∑ i, bit (x i) * (1-bit (y i))

 theorem removed_nonneg {m : ℕ} (x y : Vertex m) : 0 ≤ removed x y := by
  apply sum_nonneg
  intro i _
  cases x i <;> cases y i <;> simp [bit]

 theorem hamming_count_identity {m : ℕ} (x y : Vertex m) :
    (hamming x y : ℤ) = ones y - ones x + 2 * removed x y := by
  unfold hamming ones removed
  push_cast
  rw [← sum_sub_distrib, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  cases x i <;> cases y i <;> simp [bit]

 theorem removed_pos_of_objective_drop {m : ℕ} (w : Fin m → ℤ)
    (hw : ∀ i, 0 ≤ w i) (x y : Vertex m)
    (hdrop : objective w y < objective w x) :
    1 ≤ removed x y := by
  by_contra h
  have hn := removed_nonneg x y
  have hz : removed x y = 0 := by omega
  have hbits : ∀ i, bit (x i) ≤ bit (y i) := by
    intro i
    have hi : bit (x i) * (1-bit (y i)) ≤ removed x y := by
      unfold removed
      apply Finset.single_le_sum (f := fun j : Fin m => bit (x j) * (1-bit (y j)))
      · intro j _
        cases x j <;> cases y j <;> simp [bit]
      · exact mem_univ i
    rw [hz] at hi
    cases hx : x i <;> cases hy : y i <;> simp [bit, hx, hy] at hi ⊢
  have hobj : objective w x ≤ objective w y := by
    apply sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_left (hbits i) (hw i)
  omega




def binary (b q : ℕ) : Vertex b := fun i => q.testBit i.val

lemma bit_testBit_zero (q : ℕ) : bit (q.testBit 0) = (q % 2 : ℕ) := by
  rcases Nat.mod_two_eq_zero_or_one q with h | h <;> simp [Nat.testBit_zero, bit, h]

lemma binary_objective (b q : ℕ) (hq : q < 2 ^ b) :
    objective (fun i : Fin b => (2 : ℤ) ^ i.val) (binary b q) = q := by
  induction b generalizing q with
  | zero =>
    have : q = 0 := by simpa using hq
    simp [objective, this]
  | succ b ih =>
    have hd : q / 2 < 2 ^ b := by rw [pow_succ] at hq; omega
    have hrec : objective (fun i : Fin (b+1) => (2 : ℤ) ^ i.val) (binary (b+1) q) =
        bit (q.testBit 0) + 2 * objective (fun i : Fin b => (2 : ℤ) ^ i.val) (binary b (q/2)) := by
      simp only [objective, binary, Fin.sum_univ_succ, Fin.val_zero, pow_zero,
        one_mul, Fin.val_succ, Nat.testBit_succ, pow_succ, Finset.mul_sum]
      congr 1
      apply sum_congr rfl
      intro i _
      ring
    rw [hrec, bit_testBit_zero, ih _ hd]
    exact_mod_cast Nat.mod_add_div q 2

lemma binary_removed_succ (b q r : ℕ) :
    removed (binary (b+1) q) (binary (b+1) r) =
      bit (q.testBit 0) * (1-bit (r.testBit 0)) +
        removed (binary b (q/2)) (binary b (r/2)) := by
  simp [removed, binary, Fin.sum_univ_succ, Nat.testBit_succ]

@[simp] lemma removed_self {b : ℕ} (x : Vertex b) : removed x x = 0 := by
  unfold removed
  apply sum_eq_zero
  intro i _
  cases x i <;> simp [bit]

/-- A genuine decrement removes exactly one one-bit, however many zero-bits
become ones. The zero and insufficient-width cases are explicitly excluded. -/
theorem binary_decrement_removes_one (b q : ℕ) (hq0 : 0 < q) (hq : q < 2 ^ b) :
    removed (binary b q) (binary b (q-1)) = 1 := by
  induction b generalizing q with
  | zero => simp at hq; omega
  | succ b ih =>
    rw [binary_removed_succ, bit_testBit_zero, bit_testBit_zero]
    have hd : q / 2 < 2 ^ b := by rw [pow_succ] at hq; omega
    rcases Nat.mod_two_eq_zero_or_one q with he | ho
    · have hp : (q-1) % 2 = 1 := by omega
      have hdiv : (q-1)/2 = q/2-1 := by omega
      have hpos : 0 < q/2 := by omega
      rw [he, hp, hdiv, ih _ hpos hd]
      norm_num
    · have hp : (q-1) % 2 = 0 := by omega
      have hdiv : (q-1)/2 = q/2 := by omega
      rw [ho, hp, hdiv, removed_self]
      norm_num


/-- Subtracting two leaves the low bit alone and decrements the high part once. -/
theorem binary_sub_two (b z : ℕ) (hz : 2 ≤ z) (hw : z < 2^b) :
    removed (binary b z) (binary b (z-2)) = 1 := by
  cases b with
  | zero => simp at hw; omega
  | succ b =>
    have hp : (z-2)%2 = z%2 := by omega
    have hd : (z-2)/2=z/2-1 := by omega
    have hb : z/2 < 2^b := by rw [pow_succ] at hw; omega
    rw [binary_removed_succ, bit_testBit_zero, bit_testBit_zero, hp, hd, binary_decrement_removes_one b _ (by omega) hb]
    rcases Nat.mod_two_eq_zero_or_one z with he|he <;> simp [he]

end Lemmata.MaximumRatioAugmentation
