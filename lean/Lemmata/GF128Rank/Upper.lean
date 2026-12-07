module

public import Lemmata.GF128Rank.Slices
public import Mathlib.Data.Fin.VecNotation

public section

namespace Lemmata.GF128Rank

private def upperMasks : Fin 21 → ℕ × ℕ × ℕ :=
  ![(1, 1, 14), (9, 9, 36), (23, 23, 50), (28, 28, 28),
    (34, 34, 92), (43, 43, 124), (44, 44, 56), (57, 57, 37),
    (58, 58, 21), (64, 64, 95), (66, 66, 79), (71, 71, 75),
    (76, 76, 47), (83, 83, 117), (91, 91, 8), (92, 92, 86),
    (95, 95, 15), (109, 109, 12), (115, 115, 11), (116, 116, 73),
    (127, 127, 126)]

private def maskCoordinate (mask : ℕ) (i : Fin 7) : F₂ :=
  if mask.testBit i.val then 1 else 0

private def leftForm (s : Fin 21) := maskCoordinate (upperMasks s).1
private def rightForm (s : Fin 21) := maskCoordinate (upperMasks s).2.1
private def outputVector (s : Fin 21) := maskCoordinate (upperMasks s).2.2

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem upperMasks_checked :
    ∀ i j k : Fin 7, tensor i j k =
      ∑ s, leftForm s i * rightForm s j * outputVector s k := by
  decide +kernel

/-- The twenty-one terms of the explicit bit-mask algorithm give a decomposition
of the fixed field multiplication tensor. -/
theorem tensorRankLE21 : TensorRankLE 21 :=
  ⟨leftForm, rightForm, outputVector, upperMasks_checked⟩

theorem tensorRank_le_twentyOne : tensorRank ≤ 21 :=
  (tensorRank_le_iff 21).mpr tensorRankLE21

end Lemmata.GF128Rank
