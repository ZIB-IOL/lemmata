module

public import Lemmata.MatmulRank23.Binary.BaseChange

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {k I : Type} [Field k] [Fintype I] [DecidableEq I]

theorem supported_bound {D W : Code k I} {m : I → k} {s : Finset I}
    (hd : ∀ i ∉ s, ∀ x ∈ D, x i = 0) (hm : ∀ i ∈ s, m i ≠ 0)
    (ho : ∀ x ∈ D, ∀ w ∈ W, (m*w) ⬝ᵥ x = 0) :
    finrank k D + width W s ≤ s.card := by
  let L := (LinearMap.mulLeft k (restrict k s m)).domRestrict (puncture W s)
  have hi : Function.Injective L := by
    intro x y he
    exact Subtype.ext (funext fun j => mul_left_cancel₀ (hm _ j.property) (congrFun he j))
  have hl : LinearMap.range L ≤ perp (puncture D s) := by
    rintro _ ⟨⟨_,w,hw,rfl⟩,rfl⟩ _ ⟨x,hx,rfl⟩
    change restrict k s x ⬝ᵥ restrict k s (m*w) = 0
    rw [restricted_dot,sum_subset (subset_univ s) (by intro i _ h; simp [hd i h x hx])]
    exact (dotProduct_comm _ _).trans (ho x hx w hw)
  have hh := Submodule.finrank_mono hl
  rw [LinearMap.finrank_range_of_inj hi] at hh
  have he : width D s = finrank k D := by
    apply width_exact
    intro x hx hz
    funext j
    by_cases hj : j ∈ s
    · exact hz _ hj
    · exact hd _ hj x hx
  have hp := perp_dim (puncture D s)
  rw [Fintype.card_coe] at hp
  unfold width at *
  omega

variable {A : Type} {a : Axis → I → F₂} {f : Fin 2 → I → F₂}
    {b : PlaneRows F₂ I} {n : Axis × Axis → I → F₂} {q : A → I → F₂}

noncomputable abbrev second (b : PlaneRows F₂ I) (q : A → I → F₂) (t : Ext) :=
  rows (vanishing (fun r => extend ∘ b r) t) ⊔ rows (extend ∘ q)

theorem Hankel.upper (h : Hankel a f b n (rows q)) (t : Ext) {s : Finset I}
    (hs : ∀ i ∈ s, sampleRows a f t 0 i ≠ 0) :
    finrank F₂ (shorten (rows (topRows n)) sᶜ) + width (second b q t) s ≤ s.card := by
  rw [← over_dim]
  apply supported_bound _ hs
  · intro x hx y hy
    have hl : shorten (rows (topRows n)) sᶜ ≤ rows n := by
      refine inf_le_left.trans (Submodule.span_le.mpr ?_)
      rintro _ ⟨p,rfl⟩
      exact row_mem n _
    exact (h.over_field.section_at t).tangent.orth (over_le hl hx) _
      (Submodule.mul_mem_mul (row_mem _ 0) hy)
  · intro i hi
    exact over_zero fun x hx => (mem_shorten.mp hx).2 i (mem_compl.mpr hi)

end Lemmata.MatmulRank23.Binary.Code
