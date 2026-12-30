module

public import Lemmata.MatmulRank23.Binary.GridPuncture

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I : Type} [Fintype I] [DecidableEq I] {C : Code F₂ I} {s : Finset I}

theorem contains_kernel (h : finrank F₂ C + s.card = width C s + Fintype.card I) :
    LinearMap.ker (restrict F₂ s) ≤ C := by
  have he : width (⊤ : Code F₂ I) s = s.card := by
    have hh : puncture (⊤ : Code F₂ I) s = ⊤ := by
      apply Submodule.eq_top_iff'.mpr
      intro w
      exact ⟨fun i => if hi : i ∈ s then w ⟨i,hi⟩ else 0,Submodule.mem_top,by ext; simp [restrict]⟩
    rw [width,hh,finrank_top,finrank_pi,Fintype.card_coe]
  have hh := map_dim (⊤ : Code F₂ I) (restrict F₂ s)
  rw [top_inf_eq,finrank_top,finrank_pi,show finrank F₂ (puncture (⊤ : Code F₂ I) s) = _ from he] at hh
  have hd : width C s + finrank F₂ (shorten C s) = finrank F₂ C := map_dim C _
  have hs : shorten C s = LinearMap.ker (restrict F₂ s) :=
    Submodule.eq_of_le_of_finrank_le inf_le_right (by omega)
  rw [← hs]
  exact inf_le_left

omit [DecidableEq I] in
theorem restriction_exact (h : width C s = finrank F₂ C) {w : I → F₂}
    (hw : w ∈ C) (hz : ∀ i ∈ s, w i = 0) : w = 0 := by
  have hd : width C s + finrank F₂ (shorten C s) = finrank F₂ C := map_dim C _
  have he := Submodule.finrank_eq_zero.mp (show finrank F₂ (shorten C s) = 0 by omega)
  have hh : w ∈ shorten C s := mem_shorten.mpr ⟨hw,hz⟩
  rwa [he,Submodule.mem_bot] at hh

omit [DecidableEq I] in
theorem restrict_cancel (h : width C s = finrank F₂ C) {w v : I → F₂}
    (hw : w ∈ C) (hv : v ∈ C) (he : restrict F₂ s w = restrict F₂ s v) : w = v :=
  sub_eq_zero.mp (restriction_exact h (C.sub_mem hw hv) fun i hi =>
    sub_eq_zero.mpr (congrFun he ⟨i,hi⟩))

end Lemmata.MatmulRank23.Binary.Code
