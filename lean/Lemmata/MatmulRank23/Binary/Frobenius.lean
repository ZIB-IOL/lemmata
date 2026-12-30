module

public import Lemmata.MatmulRank23.Binary.ScalarRank
public import Lemmata.MatmulRank23.Binary.Squaring
public import Mathlib.Algebra.CharP.Frobenius

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Module Matrix

variable {k L I A B : Type} [Field k] [Field L]

theorem rows_product (m : A → I → k) (n : B → I → k) :
    rows m * rows n = rows (fun p : A × B => m p.1 * n p.2) := by
  rw [rows, rows, Submodule.span_mul_span, ← Set.image2_mul, Set.image2_range]
  rfl

variable [Fintype I] [Fintype A]

theorem rows_rank (m : A → I → k) :
    finrank k (rows m) = (Matrix.of m).rank := (Matrix.rank_eq_finrank_span_row _).symm

theorem rows_change (f : k →+* L) (m : A → I → k) :
    finrank L (rows (fun i j => f (m i j))) = finrank k (rows m) := by
  rw [rows_rank, rows_rank]
  exact rank_map f (Matrix.of m)

variable [CharP k 2]

theorem squared_rank (m : A → I → k) :
    finrank k (rows (squared m)) = finrank k (rows m) := by
  have he : squared m = fun i j => frobenius k 2 (m i j) := by
    funext i j
    rw [frobenius_def, pow_two]
    rfl
  rw [he,rows_change]

theorem squared_J [Fintype B] (m : A → I → k) {n : B → I → k}
    (hn : ∀ i, n i * n i = n i) :
    finrank k (perp (rows n) / rows (squared m) : Code k I) =
      finrank k (perp (rows n) / rows m : Code k I) := by
  have he : rows (squared m) * rows n =
      rows (squared (fun p : A × B => m p.1 * n p.2)) := by
    rw [rows_product]
    congr 1
    funext p
    simp only [squared, mul_mul_mul_comm (m p.1) (n p.2), hn]
  rw [← perp_mul, ← perp_mul, he, rows_product]
  have h1 := perp_dim (rows (squared (fun p : A × B => m p.1 * n p.2)))
  have h2 := perp_dim (rows (fun p : A × B => m p.1 * n p.2))
  rw [squared_rank] at h1
  omega

end Lemmata.MatmulRank23.Binary.Code
