module

public import Lemmata.RollingBallRegret.Unknown.Scores
public import Mathlib.Tactic

/-! No winning record can introduce a second name on the hiding event.
The competitors are legal for the full, fixed tree, including when a
skipped parent is still used as a coordinate. -/

@[expose] public section
noncomputable section
namespace Lemmata.RollingBallRegret.Unknown.Tree.Frame
open Finset Classical Real LowerUnits Minimax Node
open scoped RealInnerProductSpace
variable {n T m : ℕ} {C η : ℝ} {U : LowerUnits T m C} {F : Frame U n η}
  {x y b : Node (slots T m)} {v : Space n} {s : Finset (Node (slots T m))}

structure Marked (U : LowerUnits T m C) (s : Finset (Node (slots T m))) : Prop where
  closed : Closed s
  legal : ∀ b ∈ s, b.Legal U

/-- Local edits still work for an approximate winner if their gain
dominates both the three hidden prices and the score error. -/
structure ApproxBest (F : Frame U n η) (v : Space n) (x : Node (slots T m)) (δ : ℝ) : Prop where
  legal : x.Legal U
  unit : ‖v‖ = 1
  upward : 1 / 2 < ⟪v,F.e⟫
  optimal : ∀ y, y.Legal U → ⟪v,F.point y⟫ ≤ ⟪v,F.point x⟫ + δ
  nonneg : 0 ≤ δ
  margin : 2 * U.A * (3 * η + δ) < τ T m ^ 2

namespace ApproxBest
variable {δ : ℝ} (h : F.ApproxBest v x δ)

include h in
theorem gain (hh : y.height T m + τ T m ^ 2 ≤ x.height T m) :
    3 * η + δ < ((12 - y.height T m / U.A) - (12 - x.height T m / U.A)) * ⟪v,F.e⟫ := by
  have hs : 2 * (3 * η + δ) < (x.height T m - y.height T m) / U.A :=
    (lt_div_iff₀ U.A_pos).mpr (by linarith only [h.margin, hh])
  have he := mul_le_mul_of_nonneg_left h.upward.le
    (show 0 ≤ (x.height T m - y.height T m) / U.A by
      linarith [F.accuracy.nonneg,h.nonneg])
  rw [sub_div] at hs he
  linarith

variable (hide : F.Hidden v s) (hs : Marked U s) (hn : s.card ≤ (slots T m))
include h hide hs hn

theorem parent_marked (hp : x.parent = some y) : y ∈ s := by
  by_contra hy
  have hx : x ∉ s := fun hx => hy (hs.closed _ hx (of_ref (parent_ref hp)))
  obtain ⟨c, hc⟩ := fresh y.parent x.guess x.grid hn
  have hl := h.legal.skip_ok hp c
  have hg := h.gain (skip_height T m hp c).le
  have hb := h.optimal _ hl
  rw [F.score, F.score, hp, show trail (some y) = y.path from rfl, F.penalty_step v y,
    show (skip x y c).parent = y.parent from rfl,
    show (skip x y c).guess = x.guess from rfl,
    show (skip x y c).grid = x.grid from make_grid] at hb
  linarith only [hb, hg, (abs_le.mp (hide.price_bound hl hc)).2,
    (abs_le.mp (hide.price_bound h.legal hx)).1,
    (abs_le.mp (hide.price_bound (h.legal.up hp) hy)).1]

theorem tag_marked (hb : Sum.inr b ∈ x.grid) : b ∈ s := by
  by_contra ho
  have hx : x ∉ s := fun hx => ho (hs.closed _ hx (of_ref (mem_refs.mpr (.inr hb))))
  have he : ∀ y, x.parent = some y → b ∉ y.deps :=
    fun _ hp hy => ho (hs.closed _ (h.parent_marked hide hs hn hp) hy)
  obtain ⟨c, hc⟩ := fresh x.parent x.guess (Grid.drop x.grid (.inr b)) hn
  obtain ⟨hl, hh⟩ := h.legal.erase_ok hb he c
  have hv := h.optimal _ hl
  have hz : Grid.value (τ T m) x.grid (.inr b) * ⟪v, F.axis (.inr b)⟫ ≤ η := by
    have hu := (abs_le.mp (hide b (h.legal.dep (of_ref (mem_refs.mpr (.inr hb)))) ho)).2
    exact (mul_le_mul_of_nonneg_left hu (Grid.nonneg (step_pos U).le _ _)).trans
      (mul_le_of_le_one_left F.accuracy.nonneg (h.legal.grid_le _))
  rw [F.score, F.score,
    show (eraseTag x b c).parent = x.parent from rfl,
    show (eraseTag x b c).guess = x.guess from rfl,
    show (eraseTag x b c).grid = Grid.drop x.grid (.inr b) from make_grid,
    ← F.correction_drop hb, inner_add_right, real_inner_smul_right] at hv
  linarith only [hv, hz, h.gain hh, (abs_le.mp (hide.price_bound hl hc)).2,
    (abs_le.mp (hide.price_bound h.legal hx)).1]

theorem refs_marked : x.refs ⊆ s := by
  intro b hb
  exact (mem_refs.mp hb).elim (h.parent_marked hide hs hn) (h.tag_marked hide hs hn)

theorem one_birth : s ∪ x.deps = insert x s ∧ Marked U (insert x s) := by
  have hh := deps_subset hs.closed (h.refs_marked hide hs hn)
  refine ⟨Subset.antisymm (union_subset (subset_insert ..) hh)
    (insert_subset (mem_union_right _ x.self_mem) subset_union_left), ?_, ?_⟩
  · intro b hb
    rcases mem_insert.mp hb with rfl | hb
    · exact hh
    exact Subset.trans (hs.closed _ hb) (subset_insert ..)
  · intro b hb
    rcases mem_insert.mp hb with rfl | hb
    · exact h.legal
    exact hs.legal _ hb

end ApproxBest

namespace Best
variable (h : F.Best v x)

include h in
theorem approx : F.ApproxBest v x 0 :=
  ⟨h.legal, h.unit, h.upward, fun y hy => by simpa using h.optimal y hy, le_rfl,
    by linarith only [F.accuracy.strict]⟩

variable (hide : F.Hidden v s) (hs : Marked U s) (hn : s.card ≤ slots T m)
include h hide hs hn

theorem parent_marked (hp : x.parent = some y) : y ∈ s := h.approx.parent_marked hide hs hn hp

theorem tag_marked (hb : Sum.inr b ∈ x.grid) : b ∈ s := h.approx.tag_marked hide hs hn hb

theorem refs_marked : x.refs ⊆ s := h.approx.refs_marked hide hs hn

theorem one_birth : s ∪ x.deps = insert x s ∧ Marked U (insert x s) :=
  h.approx.one_birth hide hs hn

end Best
end Lemmata.RollingBallRegret.Unknown.Tree.Frame
