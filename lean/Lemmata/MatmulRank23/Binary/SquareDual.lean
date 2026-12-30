module

public import Lemmata.MatmulRank23.Binary.SquareCost

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I : Type} [Fintype I] {a b : PlaneRows F₂ I}
    {n : Axis × Axis → I → F₂} {q : Axis → I → F₂} {s : Finset I}
    {l : Vec} {p : Axis} (h : Slice a b n q) (hl : Narrow a s l p)

def probes (a b : PlaneRows F₂ I) (l : Vec) (p : Axis) (s : Finset I) (v : ShortIndex) :=
  restrict F₂ s (crossRow a l p 0 v.1 * b 0 v.2)

include h hl

theorem Slice.square_dual (v w : ShortIndex) :
    probes a b l p s v ⬝ᵥ restrict F₂ s (n (dropIndex p w)) =
      if v = w then 1 else 0 := by
  change (restrict F₂ s (crossRow a l p 0 v.1) * restrict F₂ s (b 0 v.2)) ⬝ᵥ _ = _
  rw [restricted_triple (hl.cross 0 v.1)]
  have he := (Fin.succAbove_ne p w.1).symm
  simp [crossRow,add_mul,add_dotProduct,smul_dotProduct,h.pairing,dropIndex,he,Prod.ext_iff]

theorem Slice.square_width :
    6 ≤ width (rows n) s ∧ (width (rows n) s ≤ 6 → ∀ j k, k ∈ s → column n l j k = 0) := by
  let f := fun w => restrict F₂ s (n (dropIndex p w))
  have hd : finrank F₂ (rows f) = 6 := by
    have hh := dual_dim (n := f) (h.square_dual hl)
    rw [hh,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  have hm : rows f ≤ puncture (rows n) s := by
    apply Submodule.span_le.mpr
    rintro _ ⟨w,rfl⟩
    exact ⟨_,row_mem n _,rfl⟩
  refine ⟨hd.ge.trans (Submodule.finrank_mono hm),?_⟩
  intro hn j k hk
  have he := Submodule.eq_of_le_of_finrank_le hm (hn.trans hd.ge)
  have hc : restrict F₂ s (column n l j) ∈ rows f := by
    rw [he]
    exact ⟨_,Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (row_mem n (i,j))),rfl⟩
  have hh : restrict F₂ s (column n l j) = 0 := by
    apply dual_zero (h.square_dual hl) hc
    intro v
    change (restrict F₂ s (crossRow a l p 0 v.1) * restrict F₂ s (b 0 v.2)) ⬝ᵥ _ = _
    rw [restricted_triple (hl.cross 0 v.1)]
    by_cases hj : v.2 = j <;> simp [crossRow,add_mul,add_dotProduct,smul_dotProduct,h.column_pair,
      hl.pivot,hj,CharTwo.add_self_eq_zero]
  exact congrFun hh ⟨k,hk⟩

end Lemmata.MatmulRank23.Binary.Code
