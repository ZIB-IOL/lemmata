module

public import Lemmata.SpanningTreeXcLowerBound.Statement
public import Lemmata.SpanningTreeXcLowerBound.Bridge
public import Lemmata.SpanningTreeXcLowerBound.Cap.FullLower
public import Lemmata.SpanningTreeXcLowerBound.SelfScaled
public import Mathlib.NumberTheory.Harmonic.Bounds

@[expose] public section

/-!
# A superquadratic lower bound for the spanning tree polytope

Proofs of the claims in `Statement.lean`. The rank bound is the uniform rectangle cap for the
product witness of planted double brooms (`Cap/`, ported from the stand-alone formalization of the
streamlined proof), and the extension complexity bound follows through `Bridge.lean` and the core
entry.
-/

namespace Lemmata.SpanningTreeXcLowerBound

open Lemmata.ExtendedFormulations Lemmata.SpanningTreeMinSplit

/-- `n² log n ≤ 32 · C(n,2) · (⌊log₂ n / 4⌋ - 3)` for `n ≥ 2^64`. -/
private theorem asymp_weight {n : ℕ} (hn : 2 ^ 64 ≤ n) :
    (n : ℝ) ^ 2 * Real.log n ≤ 32 * ((n.choose 2 : ℝ) * ((Nat.log 2 n / 4 - 3 : ℕ) : ℝ)) := by
  let L := Nat.log 2 n; let k := L / 4 - 3
  have hL : 64 ≤ L := Nat.le_log_of_pow_le (by decide : 1 < 2) hn
  have hk : L + 1 ≤ 8 * k := by dsimp [k]; omega
  have hp := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  have hp' : (n : ℝ) ≤ (2 : ℝ) ^ (L + 1) := by exact_mod_cast hp.le
  have hn0 : 0 < n := lt_of_lt_of_le (by norm_num) hn
  have hlog := Real.log_le_log (by exact_mod_cast hn0) hp'
  rw [Real.log_pow] at hlog
  have hlog' : Real.log n ≤ 8 * (k : ℝ) := by
    have H := mul_le_mul_of_nonneg_left
      (le_of_lt (lt_trans Real.log_two_lt_d9 (by norm_num : (0.6931471808 : ℝ) < 1)))
      (show (0 : ℝ) ≤ (L + 1 : ℕ) by positivity)
    have hh : ((L + 1 : ℕ) : ℝ) ≤ 8 * k := by exact_mod_cast hk
    linarith
  have h4 : 4 ≤ n := le_trans (by norm_num) hn
  have cn : n * (n - 1) ≤ 2 * n.choose 2 + 1 := by rw [Nat.choose_two_right]; omega
  have cn' : (n : ℝ) * (n - 1) ≤ 2 * (n.choose 2 : ℝ) + 1 := by
    have H : ((n * (n - 1) : ℕ) : ℝ) ≤ (2 * n.choose 2 + 1 : ℕ) := by exact_mod_cast cn
    simpa [Nat.cast_sub (by omega : 1 ≤ n)] using H
  have big : (4 : ℝ) ≤ n := by exact_mod_cast h4
  have sq : (n : ℝ) ^ 2 ≤ 4 * (n.choose 2 : ℝ) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr big) (show 0 ≤ (n : ℝ) by positivity)]
  have H := mul_le_mul sq hlog' (Real.log_nonneg (by linarith)) (by positivity)
  change _ ≤ 32 * ((n.choose 2 : ℝ) * (k : ℝ)); linarith

/-- For `n ≥ 2^64` the explicit bound is at least `n² log n / 3200`, rounded up. -/
private theorem ceil_le_explicit {n : ℕ} (hn : 2 ^ 64 ≤ n) :
    ⌈(1 / 3200 : ℝ) * (n : ℝ) ^ 2 * Real.log n⌉₊ ≤ explicitBound n := by
  have H := asymp_weight hn
  have hL : 64 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide : 1 < 2) hn
  have h3 : 3 ≤ n := le_trans (by norm_num) hn
  have hc : 3 ≤ n.choose 2 := by
    have := Nat.choose_le_choose 2 h3
    simpa using this
  have hk : 13 ≤ Nat.log 2 n / 4 - 3 := by omega
  have hbig : 32 ≤ n.choose 2 * (Nat.log 2 n / 4 - 3) :=
    le_trans (by norm_num) (Nat.mul_le_mul hc hk)
  have hdiv : n.choose 2 * (Nat.log 2 n / 4 - 3)
      ≤ 25 * (n.choose 2 * (Nat.log 2 n / 4 - 3) / 25) + 24 := by omega
  have hdivR : ((n.choose 2 * (Nat.log 2 n / 4 - 3) : ℕ) : ℝ)
      ≤ 25 * ((n.choose 2 * (Nat.log 2 n / 4 - 3) / 25 : ℕ) : ℝ) + 24 := by exact_mod_cast hdiv
  have hbigR : (32 : ℝ) ≤ ((n.choose 2 * (Nat.log 2 n / 4 - 3) : ℕ) : ℝ) := by exact_mod_cast hbig
  have hW : ((n.choose 2 * (Nat.log 2 n / 4 - 3) : ℕ) : ℝ)
      = (n.choose 2 : ℝ) * ((Nat.log 2 n / 4 - 3 : ℕ) : ℝ) := by push_cast; ring
  apply Nat.ceil_le.mpr
  unfold explicitBound
  linarith

/-- A sum of an indicator is a `mass`. -/
private theorem indicator_sum_eq_mass {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (P : Ω → Prop) :
    ∑ x, {x | P x}.indicator w x = mass w P := by
  unfold mass
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : P x
  · simp only [h, ↓reduceIte]; exact Set.indicator_of_mem (s := {x | P x}) h w
  · simp only [h, ↓reduceIte]; exact Set.indicator_of_notMem (s := {x | P x}) h w

-- DOCS_BEGIN_MAIN
/-- Every positive rectangle of the subtour slack matrix captures less than `25` of the weighted
family of planted double brooms (total weight `C(n,2) · (⌊log₂ n / 4⌋ - 3)`), for `n ≥ 2^20`. -/
theorem rectangle_cap {n : ℕ} (hn : 2 ^ 20 ≤ n) (A : Set (Subtour n)) (B : Set (Tree n))
    (pos : ∀ i ∈ A, ∀ j ∈ B, 0 < subtourSlack j i.val) :
    mass Cap.sampleWeight
      (fun z : ↥(Cap.levels n) × Cap.Draw n => Cap.row z.2 ∈ A ∧ Cap.col z.2 ∈ B) < 25 :=
  (Cap.sample_cap_le_budget A B pos).trans_lt (Cap.uniform_cap hn A)

/-- The nonnegative rank of the full spanning tree slack matrix, explicitly. -/
theorem rank_lower_bound_explicit : RankLowerBoundExplicit := fun _ hn => Cap.full_rank_lower hn

/-- Every extended formulation of the spanning tree polytope of `K_n`, `n ≥ 2^20`, has at least
`⌊ C(n,2) · (⌊log₂ n / 4⌋ - 3) / 25 ⌋` inequalities. -/
theorem xc_lower_bound_explicit : XcLowerBoundExplicit := fun n hn =>
  (rank_lower_bound_explicit n hn).trans (rank_le_xc n (le_trans (by norm_num) hn))

/-- The nonnegative rank of the full spanning tree slack matrix is `Ω(n² log n)`. -/
theorem rank_lower_bound : RankLowerBound := by
  refine ⟨1 / 3200, by norm_num, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (2 ^ 64)] with n hn
  have h := ceil_le_explicit hn
  exact le_trans (by exact_mod_cast h) (rank_lower_bound_explicit n (le_trans (by norm_num) hn))

/-- Every extended formulation of the spanning tree polytope of `K_n` has `Ω(n² log n)`
inequalities. -/
theorem xc_lower_bound : XcLowerBound := by
  obtain ⟨c, hc, h⟩ := rank_lower_bound
  refine ⟨c, hc, ?_⟩
  filter_upwards [h, Filter.eventually_ge_atTop 3] with n hn h3
  exact hn.trans (rank_le_xc n h3)

/-- The self-scaled bound of the subtour slack matrix is at least
`C(n,2) · (⌊log₂ n / 4⌋ - 3) / 25` for `n ≥ 2^20`: the weighted bound of the core, applied to the
planted double brooms and the uniform cap. -/
theorem selfScaled_lower_explicit : SelfScaledLowerExplicit := by
  intro n hn
  have h3 : 3 ≤ n := le_trans (by norm_num) hn
  have key := selfScaled_weighted_bound (subtourMatrix n)
    (fun z : ↥(Cap.levels n) × Cap.Draw n => Cap.row z.2) (fun z => Cap.col z.2) Cap.sampleWeight 25
    (fun z => mul_nonneg (by positivity)
      (Cap.trueWeight_nonneg (Cap.level_bounds z.1.property).1 (Cap.level_bounds z.1.property).2 _))
    (fun z => by simp only [subtourMatrix, Cap.unit_entry]; norm_num)
    (fun A B pos => (indicator_sum_eq_mass _ _).trans_le
      (rectangle_cap hn A B (fun i hi j hj => pos i hi j hj)).le)
  rw [Cap.sample_total h3] at key
  have h25 : ENNReal.ofReal 25 ≠ 0 := by simp
  calc ENNReal.ofReal (((n.choose 2 * (Nat.log 2 n / 4 - 3) : ℕ) : ℝ) / 25)
      = ENNReal.ofReal ((n.choose 2 * (Nat.log 2 n / 4 - 3) : ℕ) : ℝ) / ENNReal.ofReal 25 :=
        ENNReal.ofReal_div_of_pos (by norm_num)
    _ ≤ ENNReal.ofReal 25 * selfScaledBound (subtourMatrix n) / ENNReal.ofReal 25 :=
        ENNReal.div_le_div_right key _
    _ = selfScaledBound (subtourMatrix n) := by
        rw [mul_comm, ENNReal.mul_div_cancel_right h25 ENNReal.ofReal_ne_top]

/-- The self-scaled bound of the subtour slack matrix is at most `n (n - 1) H_{n-2}`: an explicit
dominated decomposition into rectangles of rows through a root and a vertex avoiding a mask. -/
theorem selfScaled_upper_explicit : SelfScaledUpperExplicit := fun n hn => selfScaled_upper_aux n hn

/-- The self-scaled bound of the subtour slack matrix is `Θ(n² log n)`. -/
theorem selfScaled_theta : SelfScaledTheta := by
  refine ⟨1 / 3200, 2, by norm_num, by norm_num, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (2 ^ 64)] with n hn
  have h20 : 2 ^ 20 ≤ n := le_trans (by norm_num) hn
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast le_trans (by norm_num : 3 ≤ 2 ^ 64) hn
  constructor
  · refine le_trans (ENNReal.ofReal_le_ofReal ?_) (selfScaled_lower_explicit n h20)
    have h1 := Nat.le_ceil ((1 / 3200 : ℝ) * (n : ℝ) ^ 2 * Real.log n)
    have h2 : ((⌈(1 / 3200 : ℝ) * (n : ℝ) ^ 2 * Real.log n⌉₊ : ℕ) : ℝ) ≤ (explicitBound n : ℝ) := by
      exact_mod_cast ceil_le_explicit hn
    have h3 : (explicitBound n : ℝ) ≤ ((n.choose 2 * (Nat.log 2 n / 4 - 3) : ℕ) : ℝ) / 25 := by
      unfold explicitBound; exact Nat.cast_div_le
    linarith
  · refine le_trans (selfScaled_upper_explicit n (le_trans (by norm_num) hn)) (ENNReal.ofReal_le_ofReal ?_)
    have hH : (harmonic (n - 2) : ℝ) ≤ 1 + Real.log ((n - 2 : ℕ) : ℝ) := harmonic_le_one_add_log (n - 2)
    have hpos : (0 : ℝ) < ((n - 2 : ℕ) : ℝ) := by
      have : 1 ≤ n - 2 := by omega
      exact_mod_cast this
    have hle : ((n - 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 2
    have hlog2 : Real.log ((n - 2 : ℕ) : ℝ) ≤ Real.log n := Real.log_le_log hpos hle
    have hlog1 : 1 ≤ Real.log n := by
      have := Real.add_one_le_exp 1
      rw [Real.le_log_iff_exp_le (by linarith)]
      linarith [Real.exp_one_lt_d9]
    have hHn : (harmonic (n - 2) : ℝ) ≤ 2 * Real.log n := by linarith
    have hH0 : (0 : ℝ) ≤ harmonic (n - 2) := by
      exact_mod_cast (by unfold harmonic; positivity : (0 : ℚ) ≤ harmonic (n - 2))
    have hnn : (n : ℝ) * ((n : ℝ) - 1) ≤ (n : ℝ) ^ 2 := by nlinarith
    calc (n : ℝ) * ((n : ℝ) - 1) * (harmonic (n - 2) : ℝ)
        ≤ (n : ℝ) ^ 2 * (harmonic (n - 2) : ℝ) := by
          exact mul_le_mul_of_nonneg_right hnn hH0
      _ ≤ (n : ℝ) ^ 2 * (2 * Real.log n) := by
          exact mul_le_mul_of_nonneg_left hHn (by positivity)
      _ = 2 * (n : ℝ) ^ 2 * Real.log n := by ring
-- DOCS_END_MAIN

end Lemmata.SpanningTreeXcLowerBound
