module

public import Lemmata.MatmulRank23.Binary.Active

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Finset Module

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Three times three independent pairings at the lost coordinate. -/
def Pivot (z q : Axis → I → F₂) (n : Axis × Axis → I → F₂) : Prop :=
  ∀ i j p, (z i * q j) ⬝ᵥ n p = if (i,j) = p then 1 else 0

def onSet {A : Type} (x : A → I → F₂) (s : Finset I) := restrict F₂ s ∘ x

omit [Fintype I] [DecidableEq I] in
theorem rows_onSet {A : Type} (x : A → I → F₂) (s : Finset I) :
    rows (onSet x s) = puncture (rows x) s := (puncture_rows _ _).symm

namespace Pivot

variable {z q : Axis → I → F₂} {n : Axis × Axis → I → F₂} (h : Pivot z q n)

include h

theorem varying (s : Finset I) : 9 ≤ sᶜ.card + 3 * width (rows q) s := by
  let L := fun p : Axis × Axis => z p.1 * q p.2
  have hd : finrank F₂ (rows L) = 9 := by
    have hh (p u : Axis × Axis) : n p ⬝ᵥ L u = if p = u then 1 else 0 := by
      rw [dotProduct_comm]
      simp [L,h _ _ p,eq_comm]
    rw [dual_dim hh, Fintype.card_prod, Fintype.card_fin]
  have hw := width_union (rows L) sᶜ s
  rw [show sᶜ ∪ s = univ by ext; simp; tauto, width_univ, hd] at hw
  refine hw.trans (Nat.add_le_add (width_le_card _ _) ?_)
  rw [width,← rows_onSet,width,← rows_onSet]
  have hh := Submodule.finrank_map_le (assemble (onSet z s)) (copies Axis (rows (onSet q s)))
  rw [image_assemble,copies_dim, Fintype.card_fin, rows_product] at hh
  exact hh

theorem full_on {s : Finset I} (hs : ∀ j ∉ s, ∀ i, q i j = 0) : width (rows n) s = 9 := by
  let L := fun p : Axis × Axis => z p.1 * q p.2
  have hh (p u) : L p ⬝ᵥ n u = if p = u then 1 else 0 := h p.1 p.2 u
  rw [width_exact,dual_dim hh,Fintype.card_prod,Fintype.card_fin]
  intro x hx hz
  apply dual_zero hh hx
  intro p
  apply sum_eq_zero
  intro j _
  by_cases hj : j ∈ s
  · simp [hz j hj]
  · simp [L,hs j hj]

end Pivot
end Lemmata.MatmulRank23.Binary.Code
