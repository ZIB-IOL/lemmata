module

public import Lemmata.MatmulRank23.Binary.FullSplit

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I A B : Type} [Fintype I] [Fintype A] [Fintype B] [DecidableEq I]
    {g : Grid I} {b : PlaneRows F₂ I} {n : A → I → F₂} {q : B → I → F₂}
    {u : ShortIndex → A} {e : I → F₂} (h : Lifted g b n q u e)


omit [Fintype A] [Fintype B] in
theorem SplitBy.preserves {C : Code F₂ I} (hs : SplitBy g C) (r i) : Preserves C (g r i) := by
  intro w hw
  let s := univ.filter (fun j => g r i j = 1)
  have hh : g r i * w = mask s w := by
    funext j
    rcases bits (g r i j) with hj|hj <;> simp [mask,s,hj]
  rw [hh]
  exact mask_union (cell g) (fun x => x r i = 1) w (fun x _ => hs x w hw)

include h

theorem Lifted.split_base (s : Finset I) (hs : ∀ i ∈ s, ∃ l, q l i ≠ 0) {r : ℕ}
    (hc : ∀ (j : I) (t : Finset I),
      (∀ i ∈ t, cell g i = cell g j ∧ e i = e j) → t.card ≤ r)
    (hl : finrank F₂ (rows q) * r < s.card) : SplitBy g (baseCode g b n) := by
  rcases h.split with hq|hb
  · let m : Option (Fin 2 × Fin 2) → I → F₂ := fun a => a.elim e (Function.uncurry g)
    have hm (i) : Preserves (rows q) (m i) := by
      cases i with
      | none => exact h.side_preserves hq
      | some p => exact hq.preserves p.1 p.2
    exfalso
    apply hl.not_ge
    apply stable_support hm
    · intro i hi
      obtain ⟨l,hl⟩ := hs i hi
      exact ⟨q l,row_mem _ _,hl⟩
    · intro j
      apply hc j
      intro i hi
      simp only [mem_filter,mem_univ,true_and] at hi
      exact ⟨funext (fun r => funext (fun l => hi (some (r,l)))),hi none⟩
  · exact hb

end Lemmata.MatmulRank23.Binary.Code
