module

public import Lemmata.MatmulRank23.Binary.NoLoss
public import Lemmata.MatmulRank23.Binary.Tally

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

structure ArrayCounts (m : Cell → ℕ) (k : ℕ) : Prop where
  size : (∑ x ∈ univ.erase 0, m x) = 11 + k
  local_bound : ∀ i j, ∑ x ∈ through i j, m x ≤ 2

def unitCount (m : Cell → ℕ) : ℕ := ∑ x ∈ invertibles, m x

def rowCount (m : Cell → ℕ) (i : Axis) : ℕ :=
  ∑ x ∈ univ.filter (fun x => x ≠ 0 ∧ kind x = rowKind i), m x

section
variable {m : Cell → ℕ} {k : ℕ} (h : ArrayCounts m k)

include h in
theorem ArrayCounts.row (i : Axis) : rowCount m i + unitCount m ≤ 6 := by
  have hh : ∑ j, ∑ x ∈ through i j, m x ≤ ∑ _j : Axis, 2 :=
    sum_le_sum fun j _ => h.local_bound i j
  rw [sum_through,show (∑ _j : Axis, 2 : ℕ) = 6 by simp [Axis]] at hh
  refine le_trans (le_of_eq ?_) hh
  rw [rowCount,unitCount,invertibles,sum_filter,sum_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  have hn : rowKind i ≠ .unit := by exact (show ∀ j, rowKind j ≠ .unit by decide) i
  rw [multiplicity_eq]
  by_cases hx : x = 0
  · simp [hx,kind]
  by_cases hu : kind x = .unit
  · simp [hx,hu,Ne.symm hn]
  by_cases hi : kind x = rowKind i <;> simp [hx,hu,hi,hn]

include h in
theorem ArrayCounts.units : 2 * unitCount m + k ≤ 7 := by
  have hh : ∑ i, ∑ j, ∑ x ∈ through i j, m x ≤ ∑ _i : Axis, ∑ _j : Axis, 2 :=
    sum_le_sum fun i _ => sum_le_sum fun j _ => h.local_bound i j
  rw [total_through,h.size,show (∑ _i : Axis, ∑ _j : Axis, 2 : ℕ) = 18 by simp [Axis]] at hh
  unfold unitCount
  omega

end

noncomputable def reduced {I : Type} [Fintype I] (g : Grid I) (C : Code F₂ I) (x : Cell) :=
  charge C (patch g x)

variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq I] {g : Grid I}
    {b : PlaneRows F₂ I} {n : A → I → F₂} {q : Axis → I → F₂}
    {u : ShortIndex → A} {e : I → F₂} {k : ℕ} (h : ArrayData g b n q u e k)
include h


theorem ArrayData.counts : ArrayCounts (reduced g (baseCode g b n)) k := by
  constructor
  · unfold reduced
    rw [← charge_cells _ h.split,show cells g (univ.erase 0) = gridSet g by ext; simp [gridSet]]
    have he := h.toSquare.gridSet.base_dim
    rw [← h.toSquare.puncture_base,rows_onSet] at he
    have := h.exact_width
    have := h.exactQ
    have := h.extra
    unfold charge width at *
    omega
  · intro i j
    apply h.tangent (by simp) (jet_at i j)
    intro l
    simp [test_apply]

end Lemmata.MatmulRank23.Binary.Code
