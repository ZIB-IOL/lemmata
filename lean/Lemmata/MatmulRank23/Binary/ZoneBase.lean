module

public import Lemmata.MatmulRank23.Binary.ZeroCells

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I : Type} [Fintype I] [DecidableEq I] {a b : PlaneRows F₂ I}
    {n : Axis × Axis → I → F₂} {q : Axis → I → F₂} {x : Label}
    {l : Vec} {p : Axis} {y : Pair} {s : Finset I}
    (h : Slice a b n q)
include h

variable (ha : DyadAxis x l p y)
include ha

theorem Slice.side_dual :
    let o := (zone a x)ᶜ
    ∃ r : Fin 2, ∀ i j, (remSide a x p y * onSet (b r) o i) ⬝ᵥ onSet (column n l) o j =
      if i = j then 1 else 0 := by
  intro o
  have he (r : Fin 2) (i j) :
      (remSide a x p y * onSet (b r) o i) ⬝ᵥ onSet (column n l) o j =
        if i = j then (if r = 0 then y 1 else y 0) else 0 := by
    have hh (i) (hi : i ∉ o) : side a p y i = 0 :=
      ((ha.zone i).mp (not_not.mp (mt mem_compl.mpr hi))).2
    rw [remSide,onSet,onSet,Function.comp_apply,Function.comp_apply,restricted_triple hh]
    by_cases hij : i = j <;> simp [column,dotProduct_sum,dotProduct_smul,h.side_pair,ha.pivot,hij]
  obtain ⟨r,hr⟩ := Function.ne_iff.mp ha.nonzero
  have hh : y r = 1 := (bits _).resolve_left hr
  fin_cases r
  · exact ⟨1,fun i j => (he 1 i j).trans (by simp [show y 0 = 1 from hh])⟩
  · exact ⟨0,fun i j => (he 0 i j).trans (by simp [show y 1 = 1 from hh])⟩

theorem Slice.column_base :
    let o := (zone a x)ᶜ
    rows (onSet (column n l) o) =
      baseCode (remGrid a x l p) (planeOn b o) (onSet n o) := by
  intro o
  apply Submodule.eq_of_le_of_finrank_le
  · apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    constructor
    · rw [rows_onSet]
      exact ⟨_,Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (row_mem n (i,j))),rfl⟩
    · apply LinearMap.mem_ker.mpr
      funext i k
      change (restrict F₂ o (crossRow a l p 0 i) * restrict F₂ o (b 0 k)) ⬝ᵥ
        restrict F₂ o (column n l j) = 0
      rw [restricted_triple ((ha.narrow a).cross 0 i)]
      by_cases hj : k = j <;> simp [crossRow,add_mul,add_dotProduct,smul_dotProduct,h.column_pair,
        ha.pivot,hj,CharTwo.add_self_eq_zero]
  · obtain ⟨r,hr⟩ := h.side_dual ha
    rw [dual_dim (l := fun i => remSide a x p y * onSet (b r) o i) hr,Fintype.card_fin]
    have hh := (h.square (ha.narrow a)).base_dim
    have hn : finrank F₂ (rows (onSet n o)) = 9 := by rw [rows_onSet]; exact h.zone_dim _
    change finrank F₂ (baseCode (remGrid a x l p) (planeOn b o) (onSet n o)) + 6 = finrank F₂ (rows (onSet n o)) at hh
    rw [hn] at hh
    exact Nat.le_of_add_le_add_right hh.le

end Lemmata.MatmulRank23.Binary.Code
