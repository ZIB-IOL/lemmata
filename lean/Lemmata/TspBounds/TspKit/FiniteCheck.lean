module

public import Lemmata.TspBounds.TspKit.DigitWord

@[expose] public section

namespace Lemmata.TspBounds

/-! Small natural-number loops with independent range-splitting
lemmas. Computation stays in the kernel. -/
namespace TspKit.FiniteCheck
open Finset
open scoped BigOperators
set_option maxHeartbeats 800000
variable {n : ℕ}

def every : ℕ → (ℕ → Bool) → Bool
  | 0,_ => true
  | k+1,f => f k && every k f
def add : ℕ → (ℕ → ℕ) → ℕ
  | 0,_ => 0
  | k+1,f => Nat.add (add k f) (f k)
def between (lo hi : ℕ) (f : ℕ → Bool) := every (hi-lo) fun i => f (Nat.add lo i)

theorem atNat {f : ℕ → Bool} (h : every n f = true) (i : ℕ) (hi : i < n) :
    f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [every,Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|ht
    · exact h.1
    exact ih h.2 ht

theorem atFin {f : ℕ → Bool} (h : every n f = true) (i : Fin n) : f i.val = true :=
  atNat h _ i.isLt

lemma add_eq (f) : add n f = ∑ i : Fin n, f i.val := by
  induction n with
  | zero => simp [add]
  | succ n ih =>
    rw [add,ih,Fin.sum_univ_castSucc]
    rfl

def Holds (lo hi : ℕ) (f : ℕ → Bool) := ∀ i, lo ≤ i → i < hi → f i = true
variable {a b c : ℕ} {f : ℕ → Bool}
theorem slice (h : between a b f = true) : Holds a b f := by
  intro i hi hj
  have hh := atNat (f := fun k => f (a+k)) h (i-a) (by omega)
  rwa [Nat.add_sub_of_le hi] at hh
theorem join (g : Holds a b f) (h : Holds b c f) : Holds a c f := by
  intro i ha hc
  by_cases hh : i < b
  · exact g i ha hh
  exact h i (by omega) hc
theorem finish (h : Holds 0 n f) (i : Fin n) : f i.val = true := h _ (Nat.zero_le _) i.isLt

end TspKit.FiniteCheck
