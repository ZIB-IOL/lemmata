module

public import Lemmata.MatmulRank23.Ternary.Statement

/-!
# Laderman's 23 products over the ternary field

Each entry of Uᵀ, Vᵀ or Wᵀ in the article belongs to {0, 1, −1}.
For each matrix coordinate the two masks mark the products with
coefficient +1 and −1 respectively, bit t standing for product t+1
in Laderman's order (Bull. Amer. Math. Soc. 82 (1976), 126–128).
The third tensor index reads the output in transposed order.
-/

public section

namespace Lemmata.MatmulRank23.Ternary

open Lemmata.TensorRank

namespace Witness

private abbrev Index := Fin 3 × Fin 3
private abbrev Masks := Fin 3 → Fin 3 → ℕ × ℕ

private def inputA : Masks :=
  ![![(547, 200), (262657, 0), (78337, 34816)],
    ![(1048600, 3), (163868, 513), (688128, 66048)],
    ![(2097600, 512), (19776, 513), (4212736, 4097)]]

private def inputB : Masks :=
  ![![(104, 1300), (2097172, 10), (1049984, 64)],
    ![(263172, 0), (6155, 1028), (98880, 1156)],
    ![(43008, 148484), (541696, 6144), (4325380, 98304)]]

private def outputC : Masks :=
  ![![(270368, 0), (26681, 0), (172896, 0)],
    ![(106542, 0), (524346, 0), (1286144, 0)],
    ![(15584, 0), (2127872, 0), (4194784, 0)]]

private def entry (m : ℕ × ℕ) (t : ℕ) : F₃ :=
  if m.1.testBit t then 1 else if m.2.testBit t then -1 else 0

private def factor (M : Masks) (t : Fin 23) (i : Index) := entry (M i.1 i.2) t.val

private def total (a b c : ℕ × ℕ) : ℕ → F₃
  | 0 => 0
  | t+1 => total a b c t + entry a t * entry b t * entry c t

private theorem total_eq (a b c : ℕ × ℕ) (n : ℕ) :
    total a b c n = ∑ t : Fin n, entry a t.val * entry b t.val * entry c t.val := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total, ih, Fin.sum_univ_castSucc]; rfl

set_option maxHeartbeats 8000000 in
private theorem coefficients : ∀ i j k : Index,
    total (inputA i.1 i.2) (inputB j.1 j.2) (outputC k.2 k.1) 23 =
      if i.2 = j.1 ∧ j.2 = k.1 ∧ k.2 = i.1 then 1 else 0 := by
  decide +kernel

private theorem identity :
    Decomposes 3 23 (factor inputA) (factor inputB) (fun t k => factor outputC t (k.2, k.1)) := by
  intro i j k
  simpa only [total_eq, factor] using coefficients i j k

end Witness

theorem rank_le_23 : Tensor.rank (matmulTensor 3) ≤ 23 :=
  (Tensor.rank_le_iff _ _).mpr ((rankLE_iff_decomposes 3 23).mpr ⟨_, _, _, Witness.identity⟩)

end Lemmata.MatmulRank23.Ternary
