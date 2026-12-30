module
-- Adapted from the binary statement for ZMod 3.

/- Adapted from the workspace BinaryMatmulRank42 project (Apache-2.0)
for order three, with the auxiliary results restricted to this argument. -/

public import Lemmata.TensorRank.Def.Rank
public import Mathlib.Data.ZMod.Basic

@[expose] public section

namespace Lemmata.MatmulRank23.Ternary

open Lemmata.TensorRank

abbrev F₃ := ZMod 3

/-- The slots contain the coordinates of the two inputs and of the transposed output.
The tensor is the coefficient array of the trilinear form `trace (A * B * C)`. -/
def matmulTensor (n : ℕ) : Tensor F₃ (Fin 3) (fun _ => Fin n × Fin n) :=
  fun x =>
    if (x 0).2 = (x 1).1 ∧ (x 1).2 = (x 2).1 ∧ (x 2).2 = (x 0).1 then 1 else 0

/-- A decomposition in the three matrix-coordinate slots, with all scalar factors
absorbed in the first slot. -/
def Decomposes (n r : ℕ)
    (a b c : Fin r → (Fin n × Fin n) → F₃) : Prop :=
  ∀ i j k : Fin n × Fin n,
    (∑ s, a s i * b s j * c s k) =
      if i.2 = j.1 ∧ j.2 = k.1 ∧ k.2 = i.1 then 1 else 0

/-- The tensor rank in the conclusion is the minimum number of pure terms. -/
def RankLowerBound23 : Prop := 23 ≤ Tensor.rank (matmulTensor 3)

theorem rankLE_iff_decomposes (n r : ℕ) :
    Tensor.RankLE (matmulTensor n) r ↔
      ∃ a b c, Decomposes n r a b c := by
  constructor
  · rintro ⟨d, v, h⟩
    refine ⟨fun s i => d s * v s 0 i, fun s => v s 1, fun s => v s 2, ?_⟩
    intro i j k
    have hh := (congrFun h (![i, j, k] : Fin 3 → Fin n × Fin n)).symm
    by_cases he : i.2 = j.1 ∧ j.2 = k.1 ∧ k.2 = i.1
    all_goals simpa [matmulTensor, Fin.prod_univ_succ, mul_assoc, he] using hh
  · rintro ⟨a, b, c, h⟩
    refine ⟨fun _ => 1, fun s => ![a s, b s, c s], ?_⟩
    funext x
    simpa [matmulTensor, Fin.prod_univ_succ, mul_assoc] using (h (x 0) (x 1) (x 2)).symm

theorem rankLowerBound23_iff_no_short_decomposition :
    RankLowerBound23 ↔
      ∀ r ≤ 22, ∀ a b c, ¬ Decomposes 3 r a b c := by
  unfold RankLowerBound23
  constructor
  · intro h r hr a b c hd
    have hu := (Tensor.rank_le_iff _ _).mpr ((rankLE_iff_decomposes 3 r).mpr ⟨a, b, c, hd⟩)
    omega
  · intro h
    by_contra! hlt
    obtain ⟨a, b, c, hd⟩ := (rankLE_iff_decomposes 3 22).mp
      ((Tensor.rank_le_iff _ _).mp (by omega))
    exact h 22 le_rfl a b c hd

end Lemmata.MatmulRank23.Ternary
