module

public import Lemmata.RollingBallRegret.Unknown.UniqueLower
public import Lemmata.RollingBallRegret.Unknown.Calls
public import Mathlib.Tactic

/-! Adaptive minimax guarantees for the unique-minimizer promise. -/

@[expose] public section
namespace Lemmata.RollingBallRegret.Unknown.Unique
open MeasureTheory Minimax
variable {n T m : ℕ} {D L r b : ℝ}

/-- The simultaneous upper strategy still uses just the hull. Its regret
bound in fact holds also on bodies with tied support faces. -/
theorem upper (a : Space n) (hD : 0 < D) (hL : 0 < L) (ht : 0 < T) (hm : 0 < m) :
    ∃ P : Strategy (Space n) m, Certified P a D ∧
      ∀ r : ℝ, 0 < r → 2 * r ≤ D →
        P.Guarantees a D L r T (64000000000 * Unknown.rate D L T m r) := by
  obtain ⟨P, cert, bound⟩ := Unknown.upper a hD hL ht hm
  exact ⟨P, fun r hr C _ => cert r hr C, bound⟩

def Achievable (T m : ℕ) (D L r b : ℝ) : Prop :=
  ∀ n : ℕ, 0 < n → ∃ (S : Type) (ms : MeasurableSpace S) (μ : @Measure S ms),
    IsProbabilityMeasure μ ∧ ∃ A : @RandomStrategy S ms n m, AdaptiveCertifiedAE μ A T D L ∧
      ∀ e : AdaptiveInstance n m T D L r, UniqueMin e.body →
        UpperExpectationLE μ (fun s => e.regret (A.policy s)) b

noncomputable def minimaxValue (T m : ℕ) (D L r : ℝ) :=
  sInf {b : ℝ | Achievable T m D L r b}

theorem achievable_upper (ht : 0 < T) (hm : 0 < m) (hL : 0 < L)
    (hr : 0 < r) (hd : 2 * r ≤ D) :
    Achievable T m D L r (64000000000 * Unknown.rate D L T m r) := by
  intro n hn
  obtain ⟨S, ms, μ, prob, A, cert, bound⟩ := Unknown.achievable_upper ht hm hL hr hd n hn
  refine ⟨S, ms, μ, prob, A, ?_, fun e _ => bound e⟩
  intro a ha e _ t ht
  filter_upwards [cert a ha e t ht] with s hs b hb B _ F hF
  exact hs b hb B F hF

theorem LowerAt.le_achievable {d : ℕ} {a : ℝ} (law : LowerAt T m D L r d a)
    (hr : 0 < r) (ach : Achievable T m D L r b) : a ≤ b := by
  obtain ⟨n, hn, _, I, fi, ne, E, hard⟩ := law
  obtain ⟨S, ms, μ, prob, A, cert, bound⟩ := ach n hn
  obtain ⟨i, hi⟩ := hard.fixed cert.oblivious
  have he := (hard.1 i).2
  have hint := (E i).integrable_of_feasible (cert.oblivious.feasible hr (E i) he)
  exact hi.trans ((upperExpectationLE_iff hint).mp (bound ((E i).game m) he))

theorem minimax_bounds (ht : 0 < T) (hm : 0 < m) (hL : 0 < L)
    (hr : 0 < r) (hd : 2 * r ≤ D) :
    baseline D L T / (2 * Real.sqrt 3) ≤ minimaxValue T m D L r ∧
    minimaxValue T m D L r ≤ 64000000000 * Unknown.rate D L T m r := by
  have up := achievable_upper ht hm hL hr hd
  have lo := baseline_lower m ht hL.le hr hd
  exact ⟨le_csInf ⟨_, up⟩ (fun _ h => lo.le_achievable hr h),
    csInf_le ⟨_, fun _ h => lo.le_achievable hr h⟩ up⟩

/-- In the many-call regime this already matches the full rate. -/
theorem many_calls (ht : 0 < T) (hm : T ≤ m) (hL : 0 < L)
    (hr : 0 < r) (hd : 2 * r ≤ D) :
    Unknown.rate D L T m r / 8 ≤ minimaxValue T m D L r ∧
    minimaxValue T m D L r ≤ 64000000000 * Unknown.rate D L T m r := by
  obtain ⟨lo, up⟩ := minimax_bounds ht (ht.trans_le hm) hL hr hd
  refine ⟨le_trans ?_ lo, up⟩
  have hz : fourthRoot T m ≤ 1 * Real.sqrt m := by
    simpa [fourthRoot, mul_comm] using (root_bounds ht hm).2.2
  have h := rate_of_root_le ht (ht.trans_le hm) hL.le hr hd hz
  have hD : 0 ≤ D := by linarith
  have hb : 0 ≤ baseline D L T := by unfold baseline; positivity
  have : Real.sqrt 3 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  exact le_trans (b := baseline D L T / 4) (by linarith)
    (div_le_div_of_nonneg_left hb (by positivity) (by linarith))

/-- Dimension-free adaptive minimax rate. Certification and regret are
both restricted to the unique-minimizer class, and the upper strategy
is simultaneous over the unknown positive radius. -/
theorem two_sided_minimax :
    ∃ c : ℝ, 0 < c ∧ ∀ T m : ℕ, 0 < T → 0 < m → ∀ D L r : ℝ,
      0 < L → 0 < r → 2 * r ≤ D →
      c * Unknown.rate D L T m r ≤ minimaxValue T m D L r ∧
      minimaxValue T m D L r ≤ 64000000000 * Unknown.rate D L T m r := by
  obtain ⟨c, hc, _, law⟩ := lower
  refine ⟨c, hc, ?_⟩
  intro T m ht hm D L r hL hr hd
  have up := achievable_upper ht hm hL hr hd
  have lo := law T m ht hm D L r hL hr hd
  exact ⟨le_csInf ⟨_, up⟩ (fun _ h => lo.le_achievable hr h),
    csInf_le ⟨_, fun _ h => lo.le_achievable hr h⟩ up⟩

open Real
variable {ρ : ℝ}

theorem fixed_ratio (hρ : 0 < ρ) (hd : 2 * ρ < 1) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ T m : ℕ, 0 < T → 0 < m →
      ∀ D L : ℝ, 0 < D → 0 < L →
        c * (baseline D L T * (1 + log (2 * T) / √m)) ≤ minimaxValue T m D L (ρ * D) ∧
        minimaxValue T m D L (ρ * D) ≤ C * (baseline D L T * (1 + log (2 * T) / √m)) :=
  RateBounds.fixed_ratio two_sided_minimax hρ hd

/-- Uniform in D, L and all positive horizons, without a monotonicity
assumption on the call schedule. -/
theorem sqrt_regret_iff (hρ : 0 < ρ) (hd : 2 * ρ < 1)
    (calls : ℕ → ℕ) (hm : ∀ T, 0 < T → 0 < calls T) :
    (∃ K : ℝ, 0 < K ∧ ∀ T : ℕ, 0 < T → ∀ D L : ℝ, 0 < D → 0 < L →
      minimaxValue T (calls T) D L (ρ * D) ≤ K * baseline D L T) ↔
    (∃ B : ℝ, 0 < B ∧ ∀ T : ℕ, 0 < T → log (2 * T) ^ 2 ≤ B * calls T) :=
  RateBounds.sqrt_regret_iff two_sided_minimax hρ hd calls hm

end Lemmata.RollingBallRegret.Unknown.Unique
