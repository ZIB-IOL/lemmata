module

public import Lemmata.MatmulRank23.Binary.Words

@[expose] public section

namespace Lemmata.MatmulRank23.Binary

open Matrix
open scoped Kronecker

abbrev Test := Mat 3
abbrev Space := Submodule F₂ Test
abbrev Vec := Fin 3 → F₂
noncomputable abbrev dim (S : Space) := Module.finrank F₂ S
noncomputable abbrev rk (x : Test) := (testMatrix x).rank

def axes (d : Bool) : Coord ≃ Coord := if d then Equiv.refl _ else Equiv.prodComm _ _

def view (d : Bool) (x : Test) : Matrix (Fin 3) (Fin 3) F₂ :=
  fun i j => x (axes d (i,j))

theorem view_rank (d : Bool) (x : Test) : (view d x).rank = rk x := by
  cases d
  · exact rank_transpose (testMatrix x)
  · rfl

theorem view_ne (d : Bool) {x : Test} (hx : x ≠ 0) : view d x ≠ 0 := by
  intro he
  apply hx
  funext p
  obtain ⟨⟨i,j⟩, rfl⟩ := (axes d).surjective p
  exact congrFun (congrFun he i) j

theorem rk_pos {x : Test} (hx : x ≠ 0) : 0 < rk x := by
  by_contra! h
  have he : (testMatrix x).rank = 0 := Nat.eq_zero_of_le_zero h
  rw [rank_eq_finrank_span_cols, Submodule.finrank_eq_zero] at he
  apply hx
  funext p
  have hh := Submodule.subset_span (R := F₂)
    (Set.mem_range_self (f := (testMatrix x).col) p.2)
  rw [he] at hh
  exact congrFun (show (testMatrix x).col p.2 = 0 from hh) p.1

theorem kernel_dim {ι : Type} (M : Matrix ι Coord F₂) :
    dim (LinearMap.ker M.mulVecLin) + M.rank = 9 := by
  rw [Nat.add_comm]
  exact M.mulVecLin.finrank_range_add_finrank_ker.trans (by
    rw [Module.finrank_pi, Fintype.card_prod, Fintype.card_fin])

/-- Tests in the next slot whose product with x vanishes, with d selecting
the order of traversal of the three slots. -/
def block (d : Bool) (x : Test) : Space :=
  LinearMap.ker (((view d x ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) F₂)).submatrix
    (Equiv.refl _) (axes d)).mulVecLin)

theorem block_dim (d : Bool) (x : Test) : dim (block d x) + 3 * rk x = 9 := by
  unfold block
  have he := kernel_dim ((view d x ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) F₂)).submatrix
    (Equiv.refl _) (axes d))
  rw [rank_submatrix, rank_kronecker_one, view_rank, Nat.mul_comm] at he
  exact he

theorem mem_block (d : Bool) (x y : Test) :
    y ∈ block d x ↔ view d x * view d y = 0 := by
  let M := (view d x ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) F₂)).submatrix
    (Equiv.refl _) (axes d)
  have he (i j : Fin 3) : (M *ᵥ y) (i,j) = (view d x * view d y) i j := by
    rw [mulVec, dotProduct, ← Equiv.sum_comp (axes d).symm, Fintype.sum_prod_type, mul_apply]
    apply Finset.sum_congr rfl
    intro k _
    cases d <;> simp [M, axes, kroneckerMap, one_apply, view]
  change M *ᵥ y = 0 ↔ _
  constructor
  · intro h
    ext i j
    rw [← he, h]
    rfl
  · intro h
    funext ⟨i,j⟩
    rw [he, h]
    rfl

theorem block_swap (d : Bool) (x y : Test) :
    y ∈ block d x ↔ x ∈ block (!d) y := by
  rw [mem_block, mem_block]
  cases d
  · change (testMatrix x)ᵀ * (testMatrix y)ᵀ = 0 ↔ testMatrix y * testMatrix x = 0
    rw [← transpose_mul, transpose_eq_zero]
  · change testMatrix x * testMatrix y = 0 ↔ (testMatrix y)ᵀ * (testMatrix x)ᵀ = 0
    rw [← transpose_mul, transpose_eq_zero]

end Lemmata.MatmulRank23.Binary
