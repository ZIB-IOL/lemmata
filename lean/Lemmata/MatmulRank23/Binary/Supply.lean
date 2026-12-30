module

public import Lemmata.MatmulRank23.Binary.DualFrame

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I : Type} [Fintype I]

/-- On exterior positions, a missing column must be supplied
independently in each of two directions. -/
def Supply (d : Fin 2 → I → F₂) (b : PlaneRows F₂ I)
    (n : Axis × Axis → I → F₂) (l : Vec) : Prop :=
  ∀ r t j k, (d r * b t j) ⬝ᵥ column n l k =
    if r = t ∧ j = k then 1 else 0

namespace Supply

variable {d : Fin 2 → I → F₂} {b : PlaneRows F₂ I} {n : Axis × Axis → I → F₂} {l : Vec}
    (h : Supply d b n l)
include h

theorem dual (r t : Fin 2) (j : Axis) (v : Vec) :
    (d r * b t j) ⬝ᵥ rectangle n l v = if r = t then v j else 0 := by
  by_cases hr : r = t <;> simp [rectangle,dotProduct_sum,dotProduct_smul,h _ _ _ _,hr]

theorem dim : finrank F₂ (rows d) = 2 := by
  let f := fun t => b t 0 * column n l 0
  have he (t r) : f t ⬝ᵥ d r = if t = r then 1 else 0 := by
    have hh : f t ⬝ᵥ d r = (d r * b t 0) ⬝ᵥ column n l 0 := by
      simp [f,dotProduct,mul_comm,mul_assoc]
    rw [hh,h _ _ _ _]
    simp [eq_comm]
  rw [dual_dim he,Fintype.card_fin]

theorem support {s : Finset I} (hs : ∀ r j, j ∉ s → d r j = 0) :
    6 ≤ s.card := by
  let f := fun u : ShortIndex => restrict F₂ s (d u.1 * column n l u.2)
  let g := fun u : ShortIndex => restrict F₂ s (b u.1 u.2)
  have he (u v) : f u ⬝ᵥ g v = if u = v then 1 else 0 := by
    change (restrict F₂ s (d u.1) * restrict F₂ s (column n l u.2)) ⬝ᵥ restrict F₂ s (b v.1 v.2) = _
    rw [restricted_triple (hs u.1)]
    have hh := h u.1 v.1 v.2 u.2
    simpa [dotProduct,mul_comm,mul_left_comm,mul_assoc,Prod.ext_iff,eq_comm] using hh
  have hl := (rows g).finrank_le
  rw [dual_dim he,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,finrank_pi,Fintype.card_coe] at hl
  exact hl

/-- A nonzero word of the plane code sees the entire missing column. -/
theorem separates {w : I → F₂} (hw : w ∈ rows d) (hne : w ≠ 0) {v v' : Vec}
    (he : ∀ j, w j ≠ 0 → rectangle n l v j = rectangle n l v' j) : v = v' := by
  obtain ⟨c,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F₂).mp hw
  obtain ⟨t,ht⟩ : ∃ t, c t ≠ 0 := by
    by_contra! h
    exact hne (by simp [h])
  funext j
  have hh : ((∑ r, c r • d r) * b t j) ⬝ᵥ rectangle n l v =
      ((∑ r, c r • d r) * b t j) ⬝ᵥ rectangle n l v' := by
    apply sum_congr rfl
    intro k _
    by_cases hk : (∑ r, c r • d r) k = 0
    · simp only [Pi.mul_apply,hk,zero_mul]
    · rw [he k hk]
  simp only [sum_mul,sum_dotProduct,smul_mul_assoc,smul_dotProduct,h.dual,smul_eq_mul,mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true] at hh
  simp [(bits _).resolve_left ht] at hh
  exact hh

end Supply
end Lemmata.MatmulRank23.Binary.Code
