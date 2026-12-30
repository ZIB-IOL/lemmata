module

public import Lemmata.MatmulRank23.Binary.TwoCost

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Module LinearMap

variable {k I : Type} [Field k]

abbrev Triples (k I : Type) := Fin 3 × I → k

def triple (N : Code k I) : (Fin 3 → N) →ₗ[k] Triples k I where
  toFun x p := (x p.1).val p.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def diagonalRows (m : Fin 3 → I → k) : (I → k) →ₗ[k] Triples k I where
  toFun c p := m p.1 p.2 * c p.2
  map_add' x y := by ext; simp [mul_add]
  map_smul' t x := by ext; simp [mul_left_comm]

theorem diagonal_injective {m : Fin 3 → I → k} (h : Covers m) :
    Function.Injective (diagonalRows m) := by
  intro x y he
  funext j
  obtain ⟨i,hi⟩ := h j
  exact mul_left_cancel₀ hi (congrFun he (i,j))

theorem diagonal_inf (m : Fin 3 → I → k) (N : Code k I) :
    LinearMap.range (diagonalRows m) ⊓ LinearMap.range (triple N) ≤
      (N / rows m : Code k I).map (diagonalRows m) := by
  rintro _ ⟨⟨c,rfl⟩,⟨x,hx⟩⟩
  refine ⟨c,mem_rows_div.mpr ?_,rfl⟩
  intro i
  have he : m i * c = (x i).val := funext fun j => (congrFun hx (i,j)).symm
  rw [he]
  exact (x i).property

def alternating (m : Fin 3 → I → k) (H : Code k I) :
    (Fin 3 → H) →ₗ[k] Triples k I where
  toFun x p := ![m 1 * (x 2).val - m 2 * (x 1).val, m 2 * (x 0).val - m 0 * (x 2).val,
    m 0 * (x 1).val - m 1 * (x 0).val] p.1 p.2
  map_add' x y := by
    funext ⟨i,j⟩
    fin_cases i <;> simp <;> ring
  map_smul' t x := by
    funext ⟨i,j⟩
    fin_cases i <;> simp <;> ring

theorem alternating_ker {m : Fin 3 → I → k} (hm : Covers m) (H : Code k I) :
    LinearMap.ker (alternating m H) ≤ LinearMap.range (liftRows m H) := by
  intro x hx
  have he (i : Fin 3) : ![m 1 * (x 2).val - m 2 * (x 1).val,
      m 2 * (x 0).val - m 0 * (x 2).val, m 0 * (x 1).val - m 1 * (x 0).val] i = 0 :=
    funext fun j => congrFun (show alternating m H x = 0 from hx) (i,j)
  have h12 : m 1 * (x 2).val = m 2 * (x 1).val := sub_eq_zero.mp (he 0)
  have h20 : m 2 * (x 0).val = m 0 * (x 2).val := sub_eq_zero.mp (he 1)
  have h01 : m 0 * (x 1).val = m 1 * (x 0).val := sub_eq_zero.mp (he 2)
  apply parallel hm
  intro i j
  fin_cases i <;> fin_cases j <;> first | rfl | exact h12 | exact h20 | exact h01 | exact h12.symm | exact h20.symm | exact h01.symm

variable [Fintype I]

theorem alternating_radical (m : Fin 3 → I → k) (H : Code k I) :
    LinearMap.range (diagonalRows m) ≤ perp (LinearMap.range (alternating m H)) := by
  rintro _ ⟨c,rfl⟩
  rw [mem_perp]
  rintro _ ⟨x,rfl⟩
  rw [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro j _
  simp [alternating, diagonalRows]
  ring

theorem alternating_orth {m : Fin 3 → I → k} {N H : Code k I}
    (hh : H ≤ perp N / rows m) :
    LinearMap.range (triple N) ≤ perp (LinearMap.range (alternating m H)) := by
  rintro _ ⟨x,rfl⟩
  rw [mem_perp]
  rintro _ ⟨y,rfl⟩
  have he (i j l : Fin 3) : (m i * (y j).val) ⬝ᵥ (x l).val = 0 := by
    rw [dotProduct_comm]
    exact mem_div.mp (hh (y j).property) _ (row_mem m i) _ (x l).property
  rw [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three]
  change ((m 1 * (y 2).val - m 2 * (y 1).val) ⬝ᵥ (x 0).val) +
    ((m 2 * (y 0).val - m 0 * (y 2).val) ⬝ᵥ (x 1).val) +
    ((m 0 * (y 1).val - m 1 * (y 0).val) ⬝ᵥ (x 2).val) = 0
  rw [sub_dotProduct,sub_dotProduct,sub_dotProduct]
  simp only [he, sub_zero, add_zero]

end Lemmata.MatmulRank23.Binary.Code
