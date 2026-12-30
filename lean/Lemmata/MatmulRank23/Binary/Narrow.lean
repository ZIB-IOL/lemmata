module

public import Lemmata.MatmulRank23.Binary.Absent

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I : Type} [Fintype I] [DecidableEq I] {a b : PlaneRows F₂ I}
    {n : Axis × Axis → I → F₂} {q : Axis → I → F₂} {s : Finset I}

structure Narrow (a : PlaneRows F₂ I) (s : Finset I) (l : Vec) (p : Axis) : Prop where
  pivot : l p = 1
  aligned : ∀ r i k, k ∉ s → a r i k = l i * a r p k

theorem Slice.narrow (h : Slice a b n q) (hs : width (plane a) sᶜ ≤ 2)
    (hn : width (rows n) s < 9) :
    ∃ (l : Vec) (p : Axis), Narrow a s l p ∧ width (plane a) sᶜ = 2 := by
  obtain ⟨c,hc,hz⟩ := absent hn
  obtain ⟨⟨p,j⟩,hp⟩ := Function.ne_iff.mp hc
  let l := fun i => c (i,j)
  have he : l p = 1 := (bits _).resolve_left hp
  let M := fun r => restrict F₂ sᶜ (a r p)
  let f := fun t => restrict F₂ sᶜ (b t j * combine n c)
  have hd (t r) : f t ⬝ᵥ M r = if t = r then 1 else 0 := by
    change c (p,j) = 1 at he
    simp [f,M,h.dual_outside hz,he,eq_comm]
  have hm : rows M ≤ puncture (plane a) sᶜ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨r,rfl⟩
    exact ⟨_,row_mem (flat a) (r,p),rfl⟩
  have hh : finrank F₂ (rows M) = 2 := by rw [dual_dim hd,Fintype.card_fin]
  have eq := Submodule.eq_of_le_of_finrank_le hm (hs.trans hh.ge)
  refine ⟨l,p,⟨he,?_⟩,by rw [width,← eq,hh]⟩
  intro r i k hk
  have hv : restrict F₂ sᶜ (a r i) ∈ rows M := by
    rw [eq]
    exact ⟨_,row_mem (flat a) (r,i),rfl⟩
  have hy : restrict F₂ sᶜ (a r i) = l i • M r := by
    apply sub_eq_zero.mp
    apply dual_zero hd (Submodule.sub_mem _ hv (Submodule.smul_mem _ _ (row_mem M r)))
    intro t
    rw [dotProduct_sub,dotProduct_smul,hd]
    unfold f
    rw [h.dual_outside hz]
    simp [l,eq_comm]
  exact congrFun hy ⟨k,mem_compl.mpr hk⟩

end Lemmata.MatmulRank23.Binary.Code
