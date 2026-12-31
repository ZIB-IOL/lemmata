module

public import Lemmata.RollingBallRegret.Unknown.MovingLedger
public import Mathlib.Tactic

/-! A common linear bound on the averaged oracle. Each active node
uses its own path, with the same prices at every integration parameter. -/

@[expose] public section
noncomputable section
namespace Lemmata.RollingBallRegret.Unknown.Tree
open Finset Classical LowerUnits Windows Private MeasureTheory
open scoped RealInnerProductSpace
variable {n T m : ℕ} {C : ℝ} {U : LowerUnits T m C}

namespace Frame
variable (F : Frame U n (tolerance T m)) {α : Type} [HeightSource U α] (w : Name U → α) (i : Name U)

theorem moving_height (hC : 10000000 ^ 2 ≤ C) {u : ℝ} (hu : |u| ≤ 1) :
    ⟪F.e, (F.moving w).node u i⟫ ≤ 12 - 3 / 4 * (i.val.height T m / U.A) := by
  have ht : τ T m ^ 2 ≤ i.val.height T m := by
    rw [Node.height, Node.depth, Nat.cast_add, Nat.cast_one]
    linarith only [Grid.energy_nonneg (τ T m) i.val.grid, σ_pos U.ht U.hm,
      show 0 ≤ (Node.trail i.val.parent).card * τ T m ^ 2 by positivity]
  have hm : 4 * ρ T m ≤ (i.val.height T m / U.A) / 4 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4), le_div_iff₀ U.A_pos]
    unfold ρ
    linarith only [ht, tolerance_margin U hC, mul_nonneg U.A_pos.le F.accuracy.nonneg]
  rw [F.shifted]
  linarith only [hm, (offset_bounds w i).2,
    (abs_le.mp (tilt i hu)).2, (rho_bounds U).1]

/-- Vertical shifts do not change any coefficient tested by a window. -/
theorem moving_step (u : ℝ) {v : Space n} (h : F.Step i.val (F.point i.val + v)) :
    F.Step i.val ((F.moving w).node u i + v) := by
  intro a ha
  have he := h a ha
  simpa only [MovingNodes.node, moving, display, inner_add_right, real_inner_smul_right,
    real_inner_comm F.e (F.axis a), F.flat, mul_zero, add_zero] using he

end Frame

namespace MovingRun
variable {α : Type} [Private.HeightSource U α] (R : MovingRun U n α) {t : ℕ} {c : Call T m} {i : Name U}

/-- The experiment changed body and oracle only. Its tag space and
window losses are definitionally the same. -/
def record : (R.F.movingGame R.w R.g).Record :=
  let r := R.ledger.record
  ⟨r.B, r.H, r.W, r.calls, r.pos, r.count, r.mem, r.norm⟩

variable (hC : 10000000 ^ 2 ≤ C) (good : R.Good)
include hC good

theorem node_reply (ht : t ∈ endpoints T m) (hk : slot c ≤ 2 * m * t)
    (hi : R.active c i) {u : ℝ} (hu : |u| ≤ 1) :
    R.ledger.record.Reply t ((R.F.moving R.w).node u i - U.a • unitDirection (R.query c)) := by
  have hx := R.recorded hC good hi (Nat.lt_succ_of_le hk)
  have motion {Y : Space n} (hs : R.F.Step i.val Y) := R.ledger.motion (R.ordered hC good) (R.unseen good.2.2) ht hx hs
  have hb := R.F.active_best R.w hC (norm_unitDirection hi.1) hi.2
  rw [sub_eq_add_neg, ← smul_neg]
  refine ⟨_, _, rfl, hb.unit.le, .inr ⟨_, Node.height_pos (U := U) i.val,
    R.F.moving_height R.w i hC hu, motion ?_, fun low => motion ?_⟩⟩
  · have hs := R.F.moving_step R.w i u (v := 0) (by rw [add_zero]; exact R.F.core_step hb.legal)
    rwa [add_zero] at hs
  exact R.F.moving_step R.w i u (hb.grid_step (R.hidden good.1 c) (R.marked _)
    (R.room hC good c) low)

theorem price (ht : t ∈ endpoints T m) (hk : slot c ≤ 2 * m * t) :
    R.record.Priced ht ((R.F.movingGame R.w R.g).oracle.answer (R.query c)) := by
  by_cases hz : R.query c = 0
  · rw [hz, Oracle.at_zero]
    exact R.record.score ht (R.record.zero t)
  let M := R.F.moving R.w
  let q := unitDirection (R.query c)
  have hn : ‖q‖ = 1 := norm_unitDirection hz
  have hq : q ≠ 0 := norm_ne_zero_iff.mp (by rw [hn]; norm_num)
  have unique : UniqueMin (R.F.movingGame R.w R.g).body := (R.F.moving_exact R.w R.g).2
  rw [unique.normalize _ (R.query c)]
  apply M.price (nodup U) U.pos.le hq
  filter_upwards [M.active_ae (order U) q, MovingNodes.within] with u ha hu
  rw [show unitDirection q = q by rw [unitDirection, hn, inv_one, one_smul]]
  apply R.ledger.record.score ht
  cases hw : M.win (order U) q u with
  | some i =>
    rw [M.winner_point hw]
    exact R.node_reply hC good ht hk ⟨hz,ha i hw⟩ hu
  | none =>
    have he : M.pick (order U) q u = Ellipsoid.point M.e q := by
      unfold MovingNodes.win at hw
      rw [MovingNodes.pick, Ordered.winner_eq, hw]
      rfl
    rw [he, sub_eq_add_neg, ← smul_neg]
    refine ⟨_, _, rfl, by rw [norm_neg, hn], .inl ⟨Ellipsoid.bound M.unit
      (Ellipsoid.unit_le _), ?_⟩⟩
    change ⟪M.e, Ellipsoid.point M.e q⟫ ≤ 1
    rw [Ellipsoid.point, Ellipsoid.axis M.unit]
    exact (real_inner_le_norm ..).trans (by rw [M.unit, one_mul]; exact Ellipsoid.unit_le _)

set_option maxHeartbeats 600000 in
theorem priced_prefix : ∀ t, ∀ ht : t ∈ endpoints T m, ∀ j,
    R.record.Priced ht (prefixReply (((R.F.movingGame R.w R.g).env.game m).trace R.P) t j) := by
  intro t ht j
  have ht' := (mem_Icc.mp (mem_filter.mp ht).1).2
  let c : Call T m := (⟨j.1, j.1.isLt.trans_le ht'⟩, j.2)
  unfold prefixReply
  rw [Oblivious.reply]
  exact R.price hC good ht (slot_end (i := c) (t := t) j.1.isLt)

theorem priced : (R.F.movingGame R.w R.g).Good R.P :=
  ⟨_, R.F.moving_comparator R.w R.g, R.record, R.priced_prefix hC good⟩

theorem benchmark_gap (hull : (R.F.movingGame R.w R.g).InHull R.P)
    (hmt : m < T) (hj : 10000000 ≤ U.J) :
    U.payoff / 2000000 ≤ (R.F.movingGame R.w R.g).env.gap R.P (R.F.benchmark R.g) :=
  R.record.gap (R.F.moving_comparator R.w R.g) (R.priced_prefix hC good) hull hmt hj

theorem regret (hull : (R.F.movingGame R.w R.g).InHull R.P)
    (hmt : m < T) (hj : 10000000 ≤ U.J) :
    U.payoff / 2000000 ≤ ((R.F.movingGame R.w R.g).env.game m).regret R.P :=
  (R.priced hC good).regret hull hmt hj

end MovingRun
end Lemmata.RollingBallRegret.Unknown.Tree
end
