module

public import Lemmata.MatmulRank23.Ternary.Conclusion
public import Lemmata.MatmulRank23.Ternary.Laderman

public section

namespace Lemmata.MatmulRank23.Ternary

open Lemmata.TensorRank

-- DOCS_BEGIN_MAIN
/-- The rank of 3 × 3 matrix multiplication over the ternary field is 23. -/
theorem rank_eq : Tensor.rank (matmulTensor 3) = 23 :=
  le_antisymm rank_le_23 rank_ge_23
-- DOCS_END_MAIN

end Lemmata.MatmulRank23.Ternary
