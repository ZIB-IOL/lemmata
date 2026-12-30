module

public import Lemmata.MatmulRank23.Binary.FiberBound

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code.Binary

open Finset Module

variable {I A : Type} [Fintype I] [Fintype A]
    {a b : PlaneRows F₂ I} {n : Axis × Axis → I → F₂}
    {q : A → I → F₂}

/-- At the extremal length, the support of the relation space sees
at most its own dimension of independent first labels. -/
theorem active (h : Binary a b n q) (he : Fintype.card I = 15 + finrank F₂ (rows q)) :
    ∃ s : Finset I, (∀ j ∉ s, ∀ i, q i j = 0) ∧ width (rows n) s ≤ finrank F₂ (rows q) := by
  classical
  let S := univ.filter (fun x => 0 < width (rows q) (fiber a x))
  refine ⟨region a S,?_,?_⟩
  · intro j hj i
    have hz : width (rows q) (fiber a (label a j)) = 0 := by
      by_contra! hh
      exact hj (mem_region.mpr (mem_filter.mpr ⟨mem_univ _,Nat.pos_of_ne_zero hh⟩))
    have hb := Submodule.finrank_eq_zero.mp hz
    have hm : restrict F₂ (fiber a (label a j)) (q i) ∈ puncture (rows q) (fiber a (label a j)) :=
      ⟨q i,row_mem _ _,rfl⟩
    rw [hb, Submodule.mem_bot] at hm
    exact congrFun hm ⟨j,mem_fiber.mpr rfl⟩
  · obtain ⟨hq,hn⟩ := h.region_width he S
    refine hn.trans (le_trans ?_ (width_le (rows q) (region a S)))
    rw [hq]
    exact sum_le_sum (fun x hx => (h.fiber_bound he x).trans (mem_filter.mp hx).2)

end Lemmata.MatmulRank23.Binary.Code.Binary
