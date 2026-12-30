module

public import Lemmata.MatmulRank23.Binary.Exterior

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I : Type} [Fintype I] [DecidableEq I] {a b : PlaneRows F₂ I}
    {n : Axis × Axis → I → F₂} {q z : Axis → I → F₂} {o : Finset I}

omit [DecidableEq I] in
theorem Slice.supply (h : Slice a b n q) {l : Vec} {p : Axis} (hp : l p = 1)
    (hc : ∀ j k, k ∉ o → column n l j k = 0) :
    Supply (fun r => restrict F₂ o (a r p)) (fun r => onSet (b r) o) (onSet n o) l := by
  intro r t j k
  have he : column (onSet n o) l k = restrict F₂ o (column n l k) := by
    simp [column,onSet,map_sum]
  rw [he]
  change restrict F₂ o (a r p * b t j) ⬝ᵥ restrict F₂ o (column n l k) = _
  rw [restricted_dot,sum_subset (subset_univ o) (by intro i _ hi; simp [hc _ _ hi])]
  change (a r p * b t j) ⬝ᵥ column n l k = _
  rw [h.column_pair,hp]

theorem Exterior.eleven (e : Exterior q o) (h : Slice a b n q) (hp : Pivot z q n)
    (hw : 2 ≤ width (plane a) o) (hi : Fintype.card I = 22) (ho : o.card ≤ 11) :
    ∃ x, 6 ≤ (group (onSet q o) x).card := by
  have he := (e.cost h hp).1.trans (e.cost h hp).2
  have hl : width (plane a) o ≤ 2 := by omega
  have hc : oᶜ.card + o.card = 22 := (card_compl_add_card o).trans hi
  have hw : width (plane a) o = 2 := le_antisymm hl hw
  obtain ⟨_,_,_,l,p,hm,hz⟩ := h.small_four (s := oᶜ) (by rwa [compl_compl]) (by omega)
  have hs := h.supply hm.pivot (o := o) (fun j k hk => hz j k (mem_compl.mpr hk))
  obtain ⟨hd,_,hn⟩ := e.tight h hp (by omega)
  have hh : rows (fun r => restrict F₂ o (a r p)) = puncture (plane a) o := by
    apply Submodule.eq_of_le_of_finrank_eq
    · apply Submodule.span_le.mpr
      rintro _ ⟨r,rfl⟩
      exact ⟨_,row_mem (flat a) (r,p),rfl⟩
    · exact hs.dim.trans hw.symm
  rw [← hh] at hd
  exact hs.large_group (hp.restrict_to e.off) hd hn e.cover

end Lemmata.MatmulRank23.Binary.Code
