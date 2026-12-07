module

public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Data.List.GetD

@[expose] public section

namespace Lemmata.GF128Rank

/-- A list permutation can reindex positions even when some values are equal. -/
theorem listPerm_reindex {α : Type*} {xs ys : List α} (h : xs.Perm ys) :
    ∃ p : Fin xs.length ≃ Fin ys.length, ∀ i, xs.get i = ys.get (p i) := by
  induction h with
  | nil => exact ⟨Equiv.refl _, fun i => Fin.elim0 i⟩
  | @cons a xs ys _ ih =>
    obtain ⟨p, hp⟩ := ih
    let q := (finSuccEquiv xs.length).trans ((Equiv.optionCongr p).trans (finSuccEquiv ys.length).symm)
    refine ⟨q, ?_⟩
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · have hq : q 0 = 0 := by simp [q, finSuccEquiv_zero, finSuccEquiv_symm_none]
      simp [hq]
    · have hq : q j.succ = (p j).succ := by simp [q, finSuccEquiv_succ, finSuccEquiv_symm_some]
      rw [hq]
      exact hp j
  | swap a b xs =>
    let p : Equiv.Perm (Fin (xs.length + 2)) := Equiv.swap 0 1
    refine ⟨p, ?_⟩
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [p]
    · refine Fin.cases ?_ (fun k => ?_) j
      · have hh : (0 : Fin (xs.length + 1)).succ = (1 : Fin (xs.length + 2)) := by ext; simp
        simp [p, hh]
      · have h0 : k.succ.succ ≠ (0 : Fin (xs.length + 2)) := by
          intro h
          have hh := congrArg Fin.val h
          simp at hh
        have h1 : k.succ.succ ≠ (1 : Fin (xs.length + 2)) := by
          intro h
          have hh := congrArg Fin.val h
          simp at hh
        rw [show p k.succ.succ = k.succ.succ from Equiv.swap_apply_of_ne_of_ne h0 h1]
        rfl
  | trans _ _ ih ih' =>
    obtain ⟨p, hp⟩ := ih
    obtain ⟨q, hq⟩ := ih'
    exact ⟨p.trans q, fun i => (hp i).trans (hq (p i))⟩

end Lemmata.GF128Rank
