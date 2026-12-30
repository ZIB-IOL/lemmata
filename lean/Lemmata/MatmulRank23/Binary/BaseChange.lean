module

public import Lemmata.MatmulRank23.Binary.HankelId

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I A : Type} [Fintype I]

noncomputable def over (D : Code F₂ I) := rows (fun x : D => extend x.val)

theorem over_dim (D : Code F₂ I) : finrank Ext (over D) = finrank F₂ D := by
  classical
  let _ := Fintype.ofFinite D
  let d : D → I → F₂ := Subtype.val
  have he : rows d = D := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (fun x hx => row_mem d ⟨x,hx⟩)
    rintro _ ⟨x,rfl⟩
    exact x.property
  exact (extend_dim d).trans (congrArg (fun C : Code F₂ I => finrank F₂ C) he)

omit [Fintype I] in
theorem over_le {D : Code F₂ I} {m : A → I → F₂} (h : D ≤ rows m) :
    over D ≤ rows (extend ∘ m) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨x,rfl⟩
  exact extend_mem (h x.property)

omit [Fintype I] in
theorem over_rows (m : A → I → F₂) : over (rows m) = rows (extend ∘ m) := by
  apply le_antisymm (over_le le_rfl)
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact row_mem (fun x : rows m => extend x.val) ⟨_,row_mem m i⟩

omit [Fintype I] in
theorem over_zero {D : Code F₂ I} {i : I} (h : ∀ x ∈ D, x i = 0) : ∀ x ∈ over D, x i = 0 := by
  suffices hh : over D ≤ LinearMap.ker (LinearMap.proj i) from fun x hx => hh hx
  apply Submodule.span_le.mpr
  rintro _ ⟨x,rfl⟩
  change extend x.val i = 0
  simp [extend,h _ x.property]

omit [Fintype I] in
theorem puncture_over (D : Code F₂ I) (s : Finset I) :
    puncture (over D) s = over (puncture D s) := by
  rw [over,puncture_rows]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    exact row_mem (fun y : puncture D s => extend y.val) ⟨_,⟨_,x.property,rfl⟩⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨_,x,hx,rfl⟩,rfl⟩
    exact row_mem _ (⟨x,hx⟩ : D)

omit [Fintype I] in
theorem over_width (D : Code F₂ I) (s : Finset I) : width (over D) s = width D s := by
  rw [width,puncture_over,over_dim]

end Lemmata.MatmulRank23.Binary.Code
