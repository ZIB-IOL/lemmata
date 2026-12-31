module

public import Lemmata.RollingBallRegret.Unknown.Motion
public import Mathlib.Tactic

/-! Summing the endpoint lower bounds with one comparator. On a bad
instance the loss of the same certified strategy is bounded by diameter. -/

@[expose] public section
namespace Lemmata.RollingBallRegret.Unknown.Experiment
open Finset LowerUnits
variable {n T m : ℕ} {C : ℝ} {U : LowerUnits T m C} {X : Experiment U n}
  {P : Strategy (Space n) m}

/-- Certification is required only on the current instance at this step. -/
def InHull (X : Experiment U n) (P : Strategy (Space n) m) : Prop :=
  ∀ j < T, ((X.env.game m).run P j).play ∈
    hull 0 (prefixReply ((X.env.game m).trace P) (j + 1))

theorem gap_endpoints (X : Experiment U n) (P : Strategy (Space n) m) (u : Space n) :
    X.env.gap P u = ∑ t ∈ endpoints T m,
      ((X.test t).value ((X.env.game m).run P (t - 1)).play - (X.test t).value u) := by
  rw [endpoints, sum_filter, ← Ico_succ_right_eq_Icc, sum_Ico_eq_sum_range]
  simp only [Order.succ_eq_add_one, Nat.add_sub_cancel]
  unfold Oblivious.gap
  apply sum_congr (by simp)
  intro j hj
  rw [Nat.add_comm 1 j, Nat.add_sub_cancel]
  have hi := mem_range.mp hj
  by_cases h : 2 ^ last T m ≤ 2 * m * (j + 1) <;>
    simp [env, endpoints, hi, h, Loss.linear, WindowLoss.loss]

private theorem accumulated (U : LowerUnits T m C) (hJ : 10000000 ≤ U.J)
    {w : ℝ} (hw : T * U.J / 800 ≤ w) :
    U.payoff / 2000000 ≤ 7 / 8 * U.α * σ T m * w -
      (endpoints T m).card * (4 * σ T m / U.A) := by
  have hc : ((endpoints T m).card : ℝ) ≤ T := by
    have h := card_filter_le (Icc 1 T) (fun t => 2 ^ last T m ≤ 2 * m * t)
    rw [Nat.card_Icc, Nat.add_sub_cancel] at h
    exact_mod_cast h
  have ha := U.A_pos
  have hs := σ_pos U.ht U.hm
  have ht := Nat.cast_nonneg (α := ℝ) T
  have hh := mul_le_mul_of_nonneg_left hJ ht
  unfold payoff α
  field_simp
  linarith only [hc, hw, hh, ht]

theorem Record.gap {u : Space n} (R : X.Record) (hu : X.Comparator u)
    (hR : ∀ t, ∀ ht : t ∈ endpoints T m, ∀ j,
      R.Priced ht (prefixReply ((X.env.game m).trace P) t j))
    (hx : X.InHull P) (hmt : m < T) (hJ : 10000000 ≤ U.J) :
    U.payoff / 2000000 ≤ X.env.gap P u := by
  rw [gap_endpoints]
  have hw := U.weight_lower hmt (by linarith) R.calls R.pos R.count
  apply (accumulated U hJ hw).trans
  rw [mul_sum, ← nsmul_eq_mul, ← sum_const, ← sum_sub_distrib]
  apply sum_le_sum
  intro t ht
  have hr := mem_Icc.mp (mem_filter.mp ht).1
  have hm := hx (t - 1) (by omega)
  rw [Nat.sub_add_cancel hr.1] at hm
  exact R.endpoint_gap ht hu (hR t ht) hm

theorem Good.regret (good : X.Good P) (hx : X.InHull P)
    (hmt : m < T) (hJ : 10000000 ≤ U.J) :
    U.payoff / 2000000 ≤ (X.env.game m).regret P := by
  obtain ⟨u, hu, R, hR⟩ := good
  exact (R.gap hu hR hx hmt hJ).trans (X.env.gap_le P hu.mem)

theorem InHull.floor (hx : X.InHull P) :
    -(T * (2 * (48 + 2 * U.a))) ≤ (X.env.game m).regret P := by
  apply le_trans _ (X.env.gap_le P X.body.anchor_mem)
  apply (abs_le.mp (X.env.gap_bound P _ X.body.anchor_mem)).1
  intro t ht
  have hc := (X.env.game m).consistent P (t + 1)
  exact hull_subset X.env.oracle ((consistent_iff P _ _ X.env.oracle).mp hc) (hx t ht)

end Lemmata.RollingBallRegret.Unknown.Experiment
