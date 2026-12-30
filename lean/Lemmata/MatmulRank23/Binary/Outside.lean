module

public import Lemmata.MatmulRank23.Binary.Parameter

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code.Binary

open Finset Module

variable {I A : Type} [Fintype I] {a b : PlaneRows F₂ I} {n : Axis × Axis → I → F₂}
    {q : A → I → F₂} (h : Binary a b n q)

include h

theorem dual (s : Fin 2) (p u : Axis × Axis) :
    (a s p.1 * b s p.2) ⬝ᵥ n u = if p = u then 1 else 0 := by simp [h.pairing]

theorem first_dim : finrank F₂ (rows n) = 9 := by
  rw [dual_dim (l := fun p : Axis × Axis => a 0 p.1 * b 0 p.2) (h.dual 0),
    Fintype.card_prod,Fintype.card_fin]

theorem outside [DecidableEq I] {x : Label} (hx : x ≠ 0) :
    width (rows n) (fiber a x)ᶜ = 9 := by
  rw [← h.first_dim]
  apply width_exact
  intro w hw hz
  obtain ⟨r,i,hi⟩ : ∃ r i, x r i = 1 := by
    by_contra! h'
    exact hx (funext fun r => funext fun i => (bits _).resolve_right (h' r i))
  obtain ⟨s,hs⟩ := exists_ne r
  have hc (t l j) : (a t l * b s j) ⬝ᵥ w = x t l * (b s j ⬝ᵥ w) := by
    rw [dotProduct,dotProduct,Finset.mul_sum]
    apply sum_congr rfl
    intro k _
    by_cases hk : k ∈ fiber a x
    · have he : a t l k = x t l := congrFun (congrFun (mem_fiber.mp hk) t) l
      rw [Pi.mul_apply,he,mul_assoc]
    · simp [hz k (mem_compl.mpr hk)]
  apply dual_zero (l := fun p : Axis × Axis => a s p.1 * b s p.2) (h.dual s) hw
  intro p
  have hh : (a r i * b s p.2) ⬝ᵥ w = 0 := dot_zero_rows (by
    intro u
    simp [h.pairing,hs.symm]) hw
  rw [hc,hi,one_mul] at hh
  rw [hc,hh,mul_zero]

end Lemmata.MatmulRank23.Binary.Code.Binary
