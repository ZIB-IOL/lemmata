module

public import Lemmata.MatmulRank23.Binary.PlaneCode

@[expose] public section

namespace Lemmata.MatmulRank23.Binary

open Code Finset Module

variable {a b c : Labels} {d : Bool} {u v : Vec} {p : Axis} {s : Positions}

theorem Code.Slice.twelve {I : Type} [Fintype I] [DecidableEq I] {a b : PlaneRows F₂ I}
    {n : Axis × Axis → I → F₂} {q : Axis → I → F₂} {s : Finset I}
    (h : Slice a b n q) (hs : width (plane a) sᶜ ≤ 2) (hc : Covered (plane a) s)
    (ht : s.card ≤ 12) (hq : 0 < width (rows q) s) :
    s.card = 12 ∧ ∃ l : Vec, l ≠ 0 ∧ ∀ j k, k ∈ s → column n l j k = 0 := by
  have hh := h.four_cost hs hc
  obtain ⟨l,p,hl,_⟩ := h.narrow hs (by omega)
  have he := h.local_cost hc (h.square_find hl)
  obtain ⟨hu,hw⟩ := h.square_width hl
  have hn : l ≠ 0 := fun h => one_ne_zero (hl.pivot.symm.trans (congrFun h p))
  exact ⟨by omega,l,hn,hw (by omega)⟩

theorem PhysicalBound.lost_positive {m : ℕ} (h : PhysicalBound b m) (d : Bool)
    (hu : u ≠ 0) (hs : m < s.card) : 0 < width (rows (lost d b u)) s := by
  by_contra! hz
  have hh := line_width d b hu s
  have hr : Ruling (rulingSpace d u) := ⟨d,u,hu,rfl⟩
  have hd := hr.dimension
  have he : rulingSpace d u ⊓ K b s = rulingSpace d u := by
    apply Submodule.eq_of_le_of_finrank_le inf_le_left
    change dim _ ≤ dim _
    unfold rulingSpace at *
    omega
  have hl : rulingSpace d u ≤ K b s := inf_eq_left.mp he
  have := (card_le_card ((subset_silent _ _).trans (silent_anti hl))).trans (h _ hr)
  omega

theorem column_lost (d : Bool) (c : Labels) (l : Vec) (j : Axis) :
    column (table d c) l j = lost (!d) c l j := by
  cases d <;> rfl

theorem PhysicalBound.column_bound {m : ℕ} (h : PhysicalBound c m)
    (hu : u ≠ 0) (hh : ∀ j k, k ∈ s → column (table d c) u j k = 0) : s.card ≤ m := by
  by_contra! hs
  have hp := h.lost_positive (!d) hu hs
  have hz : onSet (lost (!d) c u) s = 0 := by
    funext j k
    rw [onSet,Function.comp_apply,← column_lost]
    exact hh j k k.property
  rw [width,← rows_onSet,hz] at hp
  have he : rows (0 : Axis → s → F₂) = ⊥ := by simp [rows]
  rw [he,finrank_bot] at hp
  omega

end Lemmata.MatmulRank23.Binary
