module

public import Lemmata.MatmulRank23.Binary.Enlarge

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code.Binary

open Finset Module

variable {I A : Type} [Fintype I] [Fintype A]
    {a b : PlaneRows F₂ I} {n : Axis × Axis → I → F₂}
    {q : A → I → F₂} (h : Binary a b n q)

include h

omit [Fintype A] in
theorem orthogonal (r i) (x : I → F₂) (hx : x ∈ rows n) :
    a r i * x ∈ perp (rows q) := by
  intro y hy
  change y ⬝ᵥ _ = 0
  rw [dotProduct_comm]
  apply dot_zero_rows _ hy
  intro j
  have he : (a r i * x) ⬝ᵥ q j = (a r i * q j) ⬝ᵥ x := by simp [dotProduct,mul_right_comm]
  rw [he]
  exact dot_zero_rows (h.rel _ _ _) hx

theorem hyperplane [DecidableEq I] {x : Label} (hx : x ≠ 0) :
    let s := (fiber a x)ᶜ
    14 + width (rows q) s ≤ s.card := by
  intro s
  obtain ⟨r,i,hi⟩ : ∃ r i, x r i = 1 := by
    by_contra! h'
    exact hx (funext fun r => funext fun i => (bits _).resolve_right (h' r i))
  let m := fun z : Fin 2 × Axis => a z.1 z.2 - x z.1 z.2 • a r i
  have hm (z j) (hj : j ∉ s) : m z j = 0 := by
    have he : label a j = x := by simpa [s] using hj
    have hr : a r i j = 1 := (congrFun (congrFun he r) i).trans hi
    have hh : a z.1 z.2 j = x z.1 z.2 := congrFun (congrFun he _) _
    simp [m,hh,hr]
  have hc (j) (hj : j ∈ s) : ∃ z, m z j ≠ 0 := by
    by_contra! hh
    have he (t l) : a t l j = x t l * a r i j := sub_eq_zero.mp (hh (t,l))
    rcases bits (a r i j) with hr|hr
    · obtain ⟨t,l,hl⟩ := h.seen j
      exact hl (by rw [he,hr,mul_zero])
    · apply mem_compl.mp hj
      apply mem_fiber.mpr
      funext t l
      exact (he t l).trans (by rw [hr,mul_one])
  have ho (z) (w : I → F₂) (hw : w ∈ rows n) : m z * w ∈ perp (rows q) := by
    simp only [m,sub_mul,smul_mul_assoc]
    exact Submodule.sub_mem _ (h.orthogonal _ _ w hw)
      (Submodule.smul_mem _ _ (h.orthogonal _ _ w hw))
  obtain ⟨t,ht⟩ := regular_exists
  obtain ⟨p,hp⟩ := sample_ne ht hx
  have hs : region a (visible x t p) ⊆ s := by
    intro j hj
    apply mem_compl.mpr
    intro he
    have hv := mem_region.mp hj
    rw [mem_fiber.mp he] at hv
    exact invisible x t p hv
  have := enlarge hs hm hc ho
  have := h.visible_cost ht x p hp
  have : width (rows n) s = 9 := h.outside hx
  omega

end Lemmata.MatmulRank23.Binary.Code.Binary
