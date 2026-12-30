module

public import Lemmata.MatmulRank23.Binary.Main
public import Lemmata.MatmulRank23.Ternary.Main

@[expose] public section

namespace Lemmata.MatmulRank23

open Lemmata.TensorRank

/-- The tensor of n × n matrix multiplication over F.
The output index lists the column before the row. -/
def matmulTensor (F : Type) [Zero F] [One F] (n : ℕ) :
    Tensor F (Fin 3) (fun _ => Fin n × Fin n) :=
  fun x =>
    if (x 0).2 = (x 1).1 ∧ (x 1).2 = (x 2).1 ∧ (x 2).2 = (x 0).1 then 1 else 0

-- DOCS_BEGIN_MAIN
/-- The rank of 3 × 3 matrix multiplication over the binary field is 23. -/
theorem binary_rank_eq : Tensor.rank (matmulTensor (ZMod 2) 3) = 23 :=
  Binary.rank_eq

/-- The rank of 3 × 3 matrix multiplication over the ternary field is 23. -/
theorem ternary_rank_eq : Tensor.rank (matmulTensor (ZMod 3) 3) = 23 :=
  Ternary.rank_eq
-- DOCS_END_MAIN

end Lemmata.MatmulRank23
