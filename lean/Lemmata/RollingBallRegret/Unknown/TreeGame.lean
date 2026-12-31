module

public import Lemmata.RollingBallRegret.Unknown.PathWindow
public import Lemmata.RollingBallRegret.Unknown.GoodPath
public import Mathlib.Tactic

/-! Conditional only on the two hiding events for the run, the fixed
displayed game supplies every witness required by Experiment.Good. -/

@[expose] public section
noncomputable section
namespace Lemmata.RollingBallRegret.Unknown.Tree.Ledger
open Finset Classical LowerUnits Windows Minimax Node Real
open scoped RealInnerProductSpace
variable {n T m : ℕ} {C η : ℝ} {U : LowerUnits T m C} (R : Ledger U n η)
  {x : Node (slots T m)} {t k : ℕ} (ord : R.Ordered) (unseen : R.Unseen)
include ord unseen

theorem motion (ht : t ∈ endpoints T m) (hx : x ∈ R.marks (2 * m * t + 1))
    {Y : Space n} (h : R.F.Step x Y) : R.record.Motion t (x.height T m) Y := by
  intro i hi
  have hl := (R.marked _).legal _ hx
  refine ⟨R.suffix t i x, R.H, R.Δ, fun _ h => (R.suffix_bounds hl h).1,
    fun _ h => (R.suffix_bounds hl h).2, ?_, ?_⟩
  · rw [R.suffix_sum ord hx]
    exact (R.tail_bounds hl _ _).2
  obtain ⟨hp, hz⟩ := suffix_energy ord unseen ht hi hx
  have pg := pairing (R.factor_energy ht hi) hp
  have zg := pairing (R.factor_energy ht hi) hz
  have slack : (∑ a ∈ R.coords t i, R.factor t i a) * (4 * τ T m) ≤ σ T m / 8 := by
    exact (mul_le_mul_of_nonneg_right (R.factor_sum ht hi)
      (mul_nonneg (by norm_num) (step_pos U).le)).trans_eq (by unfold τ; ring)
  rw [R.suffix_sum ord hx, show R.record.ω t i = R.ω t i from rfl]
  linarith only [R.weighted ht i h, pg, zg, slack]

end Lemmata.RollingBallRegret.Unknown.Tree.Ledger

namespace Lemmata.RollingBallRegret.Unknown.Tree.Run
open Finset Classical LowerUnits Windows Minimax Node Real
open scoped RealInnerProductSpace
variable {n T m : ℕ} {C η : ℝ} {U : LowerUnits T m C} (R : Run U n η)
  {t k : ℕ} (safe : R.Safe) (unseen : R.Unseen)
include safe unseen

theorem reply (ht : t ∈ endpoints T m) (hk : k ≤ 2 * m * t) :
    R.ledger.record.Reply t ((R.F.disk.oracle U.pos.le).answer (R.query k)) := by
  cases he : R.hit k with
  | none =>
    obtain ⟨x, v, ha, hv, hd⟩ := R.F.fallback he
    exact ⟨x, v, ha, hv, .inl ⟨hd.1, hd.2.le.trans zero_le_one⟩⟩
  | some i =>
    obtain ⟨ha, hb⟩ := R.F.selected he
    have hx : i.val ∈ R.marks (2 * m * t + 1) := R.ledger.monotone (Nat.succ_le_succ hk) (R.ledger.after_hit he)
    exact ⟨R.F.point i.val, -unitDirection (R.query k), ha, hb.unit.le,
      .inr ⟨i.val.height T m, height_pos (U := U) _, (by
        change ⟪R.F.e, R.F.point i.val⟫ ≤ _
        rw [R.F.vertical]
        linarith [div_nonneg (height_pos (U := U) i.val).le U.A_pos.le]),
        R.ledger.motion safe.ordered unseen ht hx (R.F.core_step hb.legal),
        fun low => R.ledger.motion safe.ordered unseen ht hx (safe.rounded he low)⟩⟩

theorem good : (R.F.game R.g).Good R.P := by
  refine ⟨_, R.F.comparator R.g, R.ledger.record, ?_⟩
  intro t ht j
  have ht' := (mem_Icc.mp (mem_filter.mp ht).1).2
  let c : Call T m := (⟨j.1, j.1.isLt.trans_le ht'⟩, j.2)
  have he := R.reply safe unseen ht (slot_end (i := c) (t := t) j.1.isLt)
  rw [R.actual] at he
  unfold prefixReply
  rw [Oblivious.reply]
  exact R.ledger.record.score ht he

theorem regret (hull : (R.F.game R.g).InHull R.P) (hmt : m < T) (hj : 10000000 ≤ U.J) :
    U.payoff / 2000000 ≤ ((R.F.game R.g).env.game m).regret R.P :=
  (R.good safe unseen).regret hull hmt hj

end Lemmata.RollingBallRegret.Unknown.Tree.Run
