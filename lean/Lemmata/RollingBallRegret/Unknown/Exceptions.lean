module

public import Lemmata.RollingBallRegret.Unknown.GoodPath
public import Lemmata.RollingBallRegret.Unknown.LowerReduction
public import Mathlib.Tactic

/-! A failure fraction M/N suffices. The seed can affect which instances
fail. The law and all constants are fixed independently of the learner. -/

@[expose] public section
namespace Lemmata.RollingBallRegret.Unknown
open Real Finset LowerUnits
variable {n T m M : ℕ} {C : ℝ} {U : LowerUnits T m C}

namespace LowerUnits
variable (U : LowerUnits T m C)

theorem slots_root (T m : ℕ) : (slots T m : ℝ) = fourthRoot T (2 * m) ^ 4 := by
  rw [slots, Nat.cast_mul, root_fourth]

include U in
theorem root_ge : 1 ≤ fourthRoot T (2 * m) := by linarith [U.floor, U.large]

theorem diameter_cost :
    2 * (48 + 2 * U.a) * U.A ≤ 1200 * fourthRoot T (2 * m) := by
  let z := fourthRoot T (2 * m)
  have hz : 1 ≤ z := U.root_ge
  have hp := zero_lt_one.trans_le hz
  have hl := log_le_sub_one_of_pos (sqrt_pos.mpr hp)
  rw [log_sqrt hp.le] at hl
  have hs := one_le_sqrt.mpr hz
  have hA : U.A ≤ 9 * √z := by
    apply U.A_le.trans
    rw [slots_root, log_mul (by norm_num) (by positivity), log_pow]
    change log 2 + (↑(4 : ℕ) : ℝ) * log z ≤ _
    norm_num
    linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have ha : U.a ≤ U.A := le_max_left ..
  have hd : 2 * (48 + 2 * U.a) ≤ 132 * √z := by linarith
  apply (mul_le_mul hd hA U.A_pos.le (by positivity)).trans
  change _ ≤ 1200 * z
  nlinarith only [sq_sqrt hp.le, hp]

theorem exceptional_cost (h : 10000000000 * (M : ℝ) ≤ fourthRoot T (2 * m)) :
    M * (T * (2 * (48 + 2 * U.a))) ≤ slots T m * (U.payoff / 8000000) := by
  have hz := zero_lt_one.trans_le U.root_ge
  have ha := U.A_pos
  have ht := U.ht
  rw [payoff, σ_eq, slots_root]
  field_simp
  have hh := mul_le_mul_of_nonneg_left U.diameter_cost (Nat.cast_nonneg (α := ℝ) M)
  have hb := mul_le_mul_of_nonneg_right h hz.le
  have hj := mul_le_mul_of_nonneg_left U.one_le_J (sq_nonneg (fourthRoot T (2 * m)))
  linarith only [hh, hb, hj, sq_nonneg (fourthRoot T (2 * m))]

end LowerUnits

namespace Experiment
variable {I : Type} [Fintype I] (X : I → Experiment U n)

/-- An exceptional set for each deterministic strategy suffices. It may
include failures of either hiding event. -/
def FewFailures (M : ℕ) : Prop :=
  ∀ P : Strategy (Space n) m, ∃ bad : Finset I,
    bad.card * slots T m ≤ Fintype.card I * M ∧ ∀ i ∉ bad, (X i).Good P

theorem average (hmt : m < T) (hj : 10000000 ≤ U.J)
    (hM : 10000000000 * (M : ℝ) ≤ fourthRoot T (2 * m)) (few : FewFailures X M)
    (P : Strategy (Space n) m) (hulls : ∀ i, (X i).InHull P) :
    (Fintype.card I : ℝ) * (U.payoff / 4000000) ≤ ∑ i, ((X i).env.game m).regret P := by
  classical
  obtain ⟨bad, hc, good⟩ := few P
  let N := (slots T m : ℝ)
  let B := (bad.card : ℝ)
  let Q := (Fintype.card I : ℝ)
  let loss := T * (2 * (48 + 2 * U.a))
  have hn : 0 < N := by unfold N; exact_mod_cast slots_pos U.ht U.hm
  have hb : 0 ≤ B := by unfold B; positivity
  have hq : 0 ≤ Q := by unfold Q; positivity
  have count : B * N ≤ Q * M := by unfold B N Q; exact_mod_cast hc
  have hm : 4 * (M : ℝ) ≤ N := by
    have hz : fourthRoot T (2 * m) ≤ N := by
      unfold N
      rw [slots_root]
      exact le_self_pow₀ U.root_ge (by decide)
    linarith [Nat.cast_nonneg (α := ℝ) M]
  have cost : B * loss ≤ Q * (U.payoff / 8000000) := by
    have hl : 0 ≤ loss := by unfold loss; have := U.pos; positivity
    apply le_of_mul_le_mul_left _ hn
    have err : M * loss ≤ N * (U.payoff / 8000000) := U.exceptional_cost hM
    linarith only [mul_le_mul_of_nonneg_right count hl, mul_le_mul_of_nonneg_left err hq]
  have small : 4 * B ≤ Q := by
    apply le_of_mul_le_mul_right _ hn
    linarith only [count, mul_le_mul_of_nonneg_left hm hq]
  let f (i : I) := ((X i).env.game m).regret P
  have badsum : B * (-loss) ≤ ∑ i ∈ bad, f i := by
    rw [show B = (bad.card : ℝ) from rfl, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun i _ => InHull.floor (hulls i)
  have goodsum : (Q - B) * (U.payoff / 2000000) ≤ ∑ i ∈ badᶜ, f i := by
    have he : Q - B = ((badᶜ.card : ℕ) : ℝ) := by
      rw [card_compl, Nat.cast_sub (card_le_univ bad)]
    rw [he, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun i hi => (good i (mem_compl.mp hi)).regret (hulls i) hmt hj
  change Q * _ ≤ ∑ i, f i
  rw [← sum_add_sum_compl bad]
  linarith only [badsum, goodsum, cost, mul_le_mul_of_nonneg_right small U.payoff_pos.le]

theorem hard (hmt : m < T) (hj : 10000000 ≤ U.J)
    (hM : 10000000000 * (M : ℝ) ≤ fourthRoot T (2 * m)) (few : FewFailures X M) :
    Hard (fun i => (X i).env) m (U.payoff / 4000000) := by
  apply hard_of_hull U.pos (fun i => (X i).exact_env)
  exact average X hmt hj hM few

end Experiment

/-- Geometric and probabilistic input still needed from the tagged tree.
Its conclusions involve individual paths, counts and motion, with no
regret or expectation hypothesis. -/
def TaggedConstruction : Prop :=
  ∃ C : ℝ, 3 ≤ C ∧ 10000000 ≤ 1 + 2 * log C ∧ ∃ N₀ K M : ℕ,
    ∀ T m : ℕ, m < T → N₀ ≤ slots T m → ∀ U : LowerUnits T m C,
      ∃ n : ℕ, 0 < n ∧ n ≤ K * (slots T m) ^ 5 ∧
        ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (X : I → Experiment U n),
          Experiment.FewFailures X M

theorem tagged_of_construction (h : TaggedConstruction) : TaggedLower := by
  obtain ⟨C, hc, hj, N₀, K, M, tree⟩ := h
  refine ⟨C, hc, 1 / 4000000, by norm_num, max N₀ ((10000000000 * M) ^ 4), K, ?_⟩
  intro T m hmt hN U
  obtain ⟨n, hn, hd, I, fi, ne, X, few⟩ := tree T m hmt (max_le_iff.mp hN).1 U
  have hm : 10000000000 * (M : ℝ) ≤ fourthRoot T (2 * m) := by
    apply le_of_pow_le_pow_left₀ (n := 4) (by decide) (zero_le_one.trans U.root_ge)
    rw [← slots_root]
    exact_mod_cast (max_le_iff.mp hN).2
  rw [one_div, inv_mul_eq_div]
  exact ⟨n, hn, hd, I, fi, ne, _, Experiment.hard X hmt (hj.trans U.J_lower) hm few⟩

theorem lower_of_construction (h : TaggedConstruction) : DistributionalLower :=
  lower_of_tagged (tagged_of_construction h)

end Lemmata.RollingBallRegret.Unknown
