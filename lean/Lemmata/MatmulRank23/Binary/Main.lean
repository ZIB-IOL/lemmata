module

public import Lemmata.MatmulRank23.Binary.TripodOnly
public import Lemmata.MatmulRank23.Binary.TwentyThree

public section

namespace Lemmata.MatmulRank23.Binary

open Lemmata.TensorRank

private theorem lower_bound_23 : 23 ≤ Tensor.rank (matmulTensor 3) := by
  by_contra! h
  obtain ⟨_,_,_,_,_,ht⟩ := rank_iff_tripod.mp (by omega)
  exact ht.impossible

/-!
# Laderman's 23 products over the binary field

The three arrays are U, V and W from the article, packed by columns.
Bit t of the mask at (i,j) gives the coefficient for product t+1 in
Laderman's numbering (Bull. Amer. Math. Soc. 82 (1976), 127–128).
All three arrays use matrix coordinates. The third slot of matmulTensor
indexes C by (column, row), so we swap this pair when reading W.
-/

namespace Witness

private abbrev Index := Fin 3 × Fin 3
private abbrev Masks := Fin 3 → Fin 3 → ℕ

private def inputA : Masks := ![![747,262657,113153],![1048603,164381,754176],![2098112,20289,4216833]]
private def inputB : Masks := ![![1404,2097182,1050048],![263172,7183,100036],![191492,547840,4423684]]
private def outputC : Masks := ![![270368,26681,172896],![106542,524346,1286144],![15584,2127872,4194784]]

private def bit (m t : ℕ) : F₂ := if m.testBit t then 1 else 0
private def factor (M : Masks) (t : Fin 23) (i : Index) := bit (M i.1 i.2) t.val

private def parity (m : ℕ) : ℕ → F₂
  | 0 => 0
  | t+1 => parity m t + bit m t

private theorem bit_and (m n t : ℕ) : bit (m &&& n) t = bit m t * bit n t := by
  unfold bit
  rw [Nat.testBit_and]
  cases m.testBit t <;> cases n.testBit t <;> simp

private theorem parity_eq (m n : ℕ) : parity m n = ∑ t : Fin n, bit m t.val := by
  induction n with
  | zero => simp [parity]
  | succ n ih => rw [parity,ih,Fin.sum_univ_castSucc]; rfl

set_option maxHeartbeats 2000000 in
private theorem coefficients : ∀ i j k : Index,
    parity (inputA i.1 i.2 &&& inputB j.1 j.2 &&& outputC k.2 k.1) 23 =
      if i.2 = j.1 ∧ j.2 = k.1 ∧ k.2 = i.1 then 1 else 0 := by
  decide +kernel

private theorem identity :
    Decomposes 3 23 (factor inputA) (factor inputB) (fun t k => factor outputC t (k.2, k.1)) := by
  intro i j k
  simpa only [parity_eq,bit_and,factor] using coefficients i j k

end Witness

-- DOCS_BEGIN_MAIN
/-- The rank of 3 × 3 matrix multiplication over the binary field is 23. -/
theorem rank_eq : Tensor.rank (matmulTensor 3) = 23 :=
  le_antisymm ((Tensor.rank_le_iff _ _).mpr
    ((rankLE_iff_decomposes 3 23).mpr ⟨_,_,_,Witness.identity⟩)) lower_bound_23
-- DOCS_END_MAIN

end Lemmata.MatmulRank23.Binary
