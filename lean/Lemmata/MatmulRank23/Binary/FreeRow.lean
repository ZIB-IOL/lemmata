module

public import Lemmata.MatmulRank23.Binary.PairedSpace
public import Lemmata.MatmulRank23.Binary.Slice

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code.Hankel

open Module Finset

variable {I A : Type} [Fintype I]
    {a : Axis → I → F₂} {f : Fin 2 → I → F₂} {b : PlaneRows F₂ I}
    {n : Axis × Axis → I → F₂} {q : A → I → F₂} (h : Hankel a f b n (rows q))
    {s : Finset I} (hs : ∀ r j, j ∉ s → f r j = 0)

include h hs

theorem free_width :
    width (plane b ⊔ rows q) s = 6 + width (rows q) s := by
  let L := fun p : ShortIndex => restrict F₂ s (f p.1 * n (2,p.2))
  have hd (p u : ShortIndex) :
      L p ⬝ᵥ onSet (flat b) s u = if p = u then 1 else 0 := by
    change (restrict F₂ s (f p.1) * restrict F₂ s (n (2,p.2))) ⬝ᵥ restrict F₂ s (b u.1 u.2) = _
    rw [restricted_triple (hs p.1)]
    simpa [dotProduct,mul_right_comm,Prod.ext_iff,eq_comm] using h.last p.1 u.1 u.2 (2,p.2)
  have he (p : ShortIndex) (x) (hx : x ∈ puncture (rows q) s) : L p ⬝ᵥ x = 0 := by
    obtain ⟨x,hx,rfl⟩ := hx
    change (restrict F₂ s (f p.1) * restrict F₂ s (n (2,p.2))) ⬝ᵥ restrict F₂ s x = _
    rw [restricted_triple (hs p.1)]
    simpa [dotProduct,mul_right_comm] using h.alast p.1 x hx (2,p.2)
  have hh := dual_extra hd he
  rw [rows_onSet,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at hh
  rw [width,puncture,Submodule.map_sup]
  exact hh

theorem free_orth :
    rows (onSet f s) * puncture (rows (topRows n)) s ≤ perp (puncture (plane b ⊔ rows q) s) := by
  rw [← rows_onSet,rows_product]
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨r,⟨t,j⟩⟩,rfl⟩ _ ⟨x,hx,rfl⟩
  change restrict F₂ s x ⬝ᵥ (restrict F₂ s (f r) * restrict F₂ s (n (idx t,j))) = 0
  rw [dotProduct_comm,restricted_triple (hs r)]
  obtain ⟨z,hz,w,hw,rfl⟩ := Submodule.mem_sup.mp hx
  rw [dotProduct_add]
  have hw' : (f r * n (idx t,j)) ⬝ᵥ w = 0 := by
    simpa [dotProduct,mul_right_comm] using h.alast r w hw (idx t,j)
  rw [hw',add_zero]
  apply dot_zero_rows (m := flat b) _ hz
  intro u
  have ht : (2 : Axis) ≠ idx t := (show ∀ u, (2 : Axis) ≠ idx u by decide) t
  simpa [flat,dotProduct,mul_right_comm,ht] using h.last r u.1 u.2 (idx t,j)

end Lemmata.MatmulRank23.Binary.Code.Hankel
