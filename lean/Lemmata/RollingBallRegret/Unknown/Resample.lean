module

public import Lemmata.RollingBallRegret.Unknown.Deletion
public import Mathlib.Tactic

/-! Counting by one-coordinate resampling. The bad set can already
include a conditioning event. No independence after conditioning is
required by the argument. -/

@[expose] public section
noncomputable section
namespace Lemmata.RollingBallRegret.Unknown.Tree
open Finset Classical LowerUnits Minimax Function
variable {α β : Type} [Fintype α] [Fintype β]

theorem resample_count [DecidableEq α] [DecidableEq β] (bad : Finset (α → β)) (a : α) (M : ℕ)
    (bound : ∀ f : α → β, (univ.filter fun v => update f a v ∈ bad).card ≤ M) :
    bad.card * Fintype.card β ≤ M * Fintype.card (α → β) := by
  let f : (α → β) × β → (α → β) := fun p => update p.1 a p.2
  rw [← card_univ, ← card_product, ← card_univ]
  apply card_le_mul_card_image_of_maps_to (f := f) (fun _ _ => mem_univ _) M
  intro g _
  apply le_trans _ (bound g)
  apply card_le_card_of_injOn (fun p => p.1 a)
  · rintro ⟨h, b⟩ hh
    obtain ⟨hm, he⟩ := mem_filter.mp hh
    change update h a b = g at he
    rw [← he]
    exact mem_filter.mpr ⟨mem_univ _, by simpa using (mem_product.mp hm).1⟩
  · intro p hp q hq he
    have ep := (mem_filter.mp hp).2
    have eq := (mem_filter.mp hq).2
    have eh : update p.1 a p.2 = update q.1 a q.2 := ep.trans eq.symm
    have hb := congrFun eh a
    simp only [update_self] at hb
    have er := congrArg (fun h => update h a (p.1 a)) eh
    simp only [update_idem, update_eq_self] at er
    change p.1 a = q.1 a at he
    rw [he, update_eq_self] at er
    exact Prod.ext er hb

variable {n T m : ℕ} {C η : ℝ} {U : LowerUnits T m C}

namespace Frame
variable (F : Frame U n η) (P : Strategy (Space n) m)

def outcome (g : Guess (slots T m)) (c : Call T m) :=
  F.win ((F.game g).env.query P c.1 c.2)

/-- The selected name is unchanged by resampling any later row. -/
theorem resample (g : Guess (slots T m)) (c : Call T m) (r : Fin (slots T m))
    (h : slot c < r.val + 1) (v : Fin ((slots T m) ^ 4)) :
    F.outcome P (update g r v) c = F.outcome P g c := by
  apply congrArg F.win
  apply Signals.before_signal F.disk (F.signals (update g r v)) (F.signals g) P c.2 rfl
  intro j hj
  obtain ⟨hl, hh⟩ := mem_Icc.mp hj
  have he := row_val U (j := j) (mem_Icc.mpr ⟨hl,
    hh.trans (Nat.mul_le_mul_left _ c.1.isLt.le)⟩)
  have hn : row U j ≠ r := by
    intro heq
    rw [heq] at he
    unfold slot at h
    omega
  simp [signals, update_of_ne hn]

def used (r : Fin (slots T m)) (x : Node (slots T m)) : Finset (Fin ((slots T m) ^ 4)) :=
  insert (x.guess r) (univ.filter fun v => Sum.inl (r, v) ∈ x.grid)

theorem used_size (r : Fin (slots T m)) (x : Name U) : (used r x.val).card ≤ 4097 * (slots T m) := by
  have hg := grid_size x.property
  apply (card_insert_le ..).trans
  apply (Nat.add_le_add_right (show (univ.filter fun v => Sum.inl (r, v) ∈ x.val.grid).card ≤
    x.val.grid.toFinset.card from ?_) 1).trans
  · have := slots_pos U.ht U.hm; omega
  exact card_le_card_of_injOn (fun v => Sum.inl (r, v))
    (fun v hv => Multiset.mem_toFinset.mpr (mem_filter.mp hv).2)
    fun _ _ _ _ he => (Prod.mk.inj (Sum.inl.inj he)).2

end Frame
end Lemmata.RollingBallRegret.Unknown.Tree
