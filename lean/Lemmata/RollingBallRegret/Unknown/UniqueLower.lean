module

public import Lemmata.RollingBallRegret.Unknown.MovingPrice
public import Lemmata.RollingBallRegret.Unknown.UniqueScale
public import Mathlib.Tactic

/-! The finite moving law forces the logarithmic loss even when the
learner only certifies against bodies with unique minimizers. -/

@[expose] public section
namespace Lemmata.RollingBallRegret.Unknown.Unique
open Lemmata.RollingBallRegret.Unknown.Tree LowerUnits Real
variable {T m : ℕ} {C : ℝ}

/-- The exceptional set is chosen separately for each deterministic
policy. The finite product law and all its selectors precede the policy. -/
theorem normalized (U : LowerUnits T m C) (hC : 10000000 ^ 2 ≤ C)
    (hj : 10000000 ≤ U.J) (hmt : m < T) :
    LowerAt T m (48 + 2 * U.a) 2 U.a (3 * slots T m ^ 5) (1 / 4000000 * U.payoff) := by
  obtain ⟨I, fi, ne, F, w, g, geom, law⟩ := moving_law U hC
  let X := fun j => (F j).movingGame (w j) (g j)
  have few : Experiment.FewFailures X 4099 := by
    intro P
    obtain ⟨bad, mass, ok⟩ := law P
    exact ⟨bad, mass, fun j hj => (MovingRun.mk (F j) (w j) (g j) P).priced hC (ok j hj)⟩
  have hm : 10000000000 * (4099 : ℕ) ≤ fourthRoot T (2 * m) := by
    apply le_trans _ (hC.trans U.large)
    norm_num
  have hp := pow_pos (slots_pos U.ht U.hm) 5
  rw [one_div, inv_mul_eq_div]
  refine ⟨Layout.dim (slots T m), by rw [Layout.dimension]; omega,
    by rw [Layout.dimension]; omega, I, fi, ne, fun j => (X j).env, ?_⟩
  exact hard_of_hull U.pos (fun j => ⟨(geom j).1, (geom j).2.1⟩)
    (Experiment.average X hmt hj hm few)

/-- A finite law of exact promised instances in polynomial dimension. -/
def DistributionalLower : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ K : ℕ, ∀ T m : ℕ, 0 < T → 0 < m →
    ∀ D L r : ℝ, 0 < L → 0 < r → 2 * r ≤ D →
      LowerAt T m D L r (K * (m * T) ^ 5) (c * rate D L T m r)

theorem lower : DistributionalLower := by
  let C := max ((10000000 : ℝ) ^ 2) (exp 10000000)
  have hC : 10000000 ^ 2 ≤ C := le_max_left ..
  have hj : 10000000 ≤ log C :=
    (log_exp _).symm.le.trans (log_le_log (exp_pos _) (le_max_right ..))
  apply family.reduce (C := C) (c := 1 / 4000000) (N₀ := 0) (K := 3)
    (by linarith) (by norm_num)
  intro T m hmt _ U
  exact normalized U hC (by linarith [U.J_lower]) hmt

/-- The second term vanishes at the ball. There is one law for every
choice of parameters, independently of the learner and its seed. -/
theorem lower_explicit :
    ∃ c : ℝ, 0 < c ∧ ∃ K : ℕ, ∀ T m : ℕ, 0 < T → 0 < m →
      ∀ D L r : ℝ, 0 < L → 0 < r → 2 * r ≤ D →
        LowerAt T m D L r (K * (m * T) ^ 5) (c * (L * (D * √T +
          (D - 2 * r) ^ 2 / r * √((T : ℝ) / m) *
          log (1 + r / (D - 2 * r) * ((m : ℝ) * T) ^ (1 / 4 : ℝ))))) := by
  obtain ⟨c, hc, K, law⟩ := lower
  refine ⟨c, hc, K, ?_⟩
  intro T m ht hm D L r hL hr hd
  rw [← rate_eq ht hm hr hd]
  exact law T m ht hm D L r hL hr hd

end Lemmata.RollingBallRegret.Unknown.Unique
