module

public import Lemmata.PolyhedralPPAD.Complexity.PDRepair

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Integral sign tests of the primal–dual colouring

For integer rows `Ai`, `bi`, an integer `B` and a grid vector `v ∈ ℕ^{n+m}`, `N · F(v/N)` is the
integer vector `pdNum` (`pdNum_eq`):
primal `i`: `[src i = j] v_j − B ∑_k Ai_{k i} v_{n+k}`; dual `k`: `B (∑_i Ai_{k i} v_i − N bi_k)`.
No divisibility of `N` is needed. Hence the colouring rule is an integer comparison
(`sbad_iff`): `v_i = 0 ∨ (v_i < N ∧ 0 < pdNum v i)` — the specification of the sign circuit.
-/

open Finset

namespace Lemmata.PolyhedralPPAD
namespace PDSign

open PDColour Repair PDRepair

variable {n m : ℕ}

/-- The source value `(M v_x)_i` on integer grid vectors. -/
def srcVal (M : Matching (Fin n)) (vx : Fin n → ℤ) (i : Fin n) : ℤ :=
  match M.src i with
  | none => 0
  | some j => vx j

/-- **The integer sign forms** `N · F(v/N)`. -/
def pdNum (M : Matching (Fin n)) (Ai : Fin m → Fin n → ℤ) (bi : Fin m → ℤ) (B : ℤ) (N : ℕ)
    (v : Fin (n + m) → ℕ) : Fin (n + m) → ℤ :=
  Fin.append
    (fun i => srcVal M (fun j => v (Fin.castAdd m j)) i -
      B * ∑ k, Ai k i * v (Fin.natAdd n k))
    (fun k => B * (∑ i, Ai k i * v (Fin.castAdd m i) - N * bi k))

lemma apply_sc (M : Matching (Fin n)) (N : ℕ) (vx : Fin n → ℤ) (i : Fin n) :
    (N : ℝ) * M.apply (fun j => (vx j : ℝ) / N) i = srcVal M vx i ∨ N = 0 := by
  rcases Nat.eq_zero_or_pos N with h | h
  · exact Or.inr h
  left
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast h.ne'
  unfold Matching.apply srcVal
  rcases M.src i with _ | j
  · simp
  · simp only; field_simp

/-- **`N · F(v/N)` is the integer form `pdNum`.** -/
theorem pdNum_eq (M : Matching (Fin n)) (Ai : Fin m → Fin n → ℤ) (bi : Fin m → ℤ) (B : ℤ)
    {N : ℕ} (hN : 0 < N) (v : Fin (n + m) → ℕ) (c : Fin (n + m)) :
    (N : ℝ) * pdF M.apply (rA Ai) (rb bi) B (sc N v) c = pdNum M Ai bi B N v c := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  refine Fin.addCases (fun i => ?_) (fun k => ?_) c
  · rw [pdF_castAdd]
    simp only [pdNum, Fin.append_left]
    have h := (apply_sc M N (fun j => (v (Fin.castAdd m j) : ℤ)) i).resolve_right hN.ne'
    have hx : xP (sc N v) = fun j => (((v (Fin.castAdd m j) : ℤ)) : ℝ) / N := by
      funext j; simp [xP, sc]
    rw [hx, mul_sub, h]
    simp only [transRows, yD, sc, rA]
    push_cast
    rw [mul_left_comm, Finset.mul_sum]
    congr 2
    refine Finset.sum_congr rfl fun k _ => ?_
    field_simp
  · rw [pdF_natAdd]
    simp only [pdNum, Fin.append_right, rows, dot, xP, sc, rA, rb]
    push_cast
    rw [mul_left_comm, mul_sub, Finset.mul_sum]
    congr 2
    · refine Finset.sum_congr rfl fun i _ => ?_
      field_simp

/-- **The colouring rule as an integer comparison.** -/
theorem sbad_iff (M : Matching (Fin n)) (Ai : Fin m → Fin n → ℤ) (bi : Fin m → ℤ) (B : ℤ)
    {N : ℕ} (hN : 0 < N) (v : Fin (n + m) → ℕ) (c : Fin (n + m)) :
    SBad (pdF M.apply (rA Ai) (rb bi) B) N v c ↔
      v c = 0 ∨ (v c < N ∧ 0 < pdNum M Ai bi B N v c) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  unfold SBad
  have : (0 : ℝ) < pdF M.apply (rA Ai) (rb bi) B (sc N v) c ↔ 0 < pdNum M Ai bi B N v c := by
    rw [← mul_pos_iff_of_pos_left hN', pdNum_eq M Ai bi B hN]; exact_mod_cast Iff.rfl
  rw [this]

end PDSign
end Lemmata.PolyhedralPPAD
