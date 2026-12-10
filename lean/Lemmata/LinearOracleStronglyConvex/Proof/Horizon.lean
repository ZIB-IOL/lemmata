module

public import Lemmata.LinearOracleStronglyConvex.Proof.HorizonDefs
public import Mathlib.Data.Nat.Log
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.Tactic

/-!
# `prop:horizon`: one distribution for all horizons

Paper: Appendix `app:horizon`, `prop:horizon` and `eq:horizon`.

The hard distributions `𝒟 T` of `thm:lower` and their per-horizon lower bound enter
as the explicit hypothesis `hlower` of `horizon_lower_bound`. That bound is the theorem
`lower_bound`, and `horizon_family` (module `HorizonFamily`) discharges the hypothesis
with it, so `prop:horizon` holds for the actual family. What is proved here is the
mixing step of `prop:horizon`:

* `horizon_weight_sum`: the weights `p j = 6/(π²(j+1)²)` sum to one (Basel);
* `horizon_mixture_prob`: the dyadic mixture `P = ∑ p_j 𝒟_{2^j}` is a probability
  measure if every component is;
* `horizon_mixture_support`: `P` is carried by any set carrying every component
  (in the paper: the instances that attain the prescribed constants exactly);
* `horizon_lower_bound`: every method using at most `T ≥ 1` calls has expected
  error at least `3c₀/(8π²(2+log₂T)²) · L · min{D²/(T+1)², (1-αD/2)³/(α²(T+1)⁴)}`
  under `P`, i.e. `eq:horizon`.

Methods are abstract: `uses T m` says that `m` makes at most `T` calls (monotone
in `T`), and `err m x ∈ [0,∞]` is its expected error, over its own seed, on the
instance `x`. The paper's `E_{P,U}` is the `P`-integral of `err` (Tonelli).
-/

@[expose] public section
open MeasureTheory

namespace Lemmata.LinearOracleStronglyConvex.Proof
universe u v

lemma horizon_weight_nonneg (j : ℕ) : 0 ≤ horizonWeight j := by
  unfold horizonWeight; positivity

/-- Basel: the weights sum to one. -/
theorem horizon_weight_sum : HasSum horizonWeight 1 := by
  have h0 : HasSum (fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ) ^ 2) (Real.pi ^ 2 / 6) := by
    have := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
    simpa using this
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have h1 := h0.mul_left (6 / Real.pi ^ 2)
  have he : 6 / Real.pi ^ 2 * (Real.pi ^ 2 / 6) = 1 := by field_simp
  rw [he] at h1
  convert h1 using 1
  funext j
  unfold horizonWeight
  push_cast
  field_simp

theorem horizon_mixture_prob {I : Type u} [MeasurableSpace I] (𝒟 : ℕ → Measure I)
    [∀ T, IsProbabilityMeasure (𝒟 T)] : IsProbabilityMeasure (horizonMixture 𝒟) := by
  constructor
  unfold horizonMixture
  rw [Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg horizon_weight_nonneg horizon_weight_sum.summable,
    horizon_weight_sum.tsum_eq, ENNReal.ofReal_one]

/-- Every instance in the support of `P` lies in a set `A` carrying all components
(for `prop:horizon`: the instances attaining the prescribed constants exactly). -/
theorem horizon_mixture_support {I : Type u} [MeasurableSpace I] (𝒟 : ℕ → Measure I)
    (A : Set I) (hA : ∀ T, 𝒟 T Aᶜ = 0) : horizonMixture 𝒟 Aᶜ = 0 := by
  unfold horizonMixture
  rw [Measure.sum_apply_of_countable]
  simp [hA]

/-- `⌈log₂ T⌉` gives a dyadic horizon `N = 2^j` with `T ≤ N < 2T`. -/
lemma dyadic_bracket {T : ℕ} (hT : 1 ≤ T) :
    T ≤ 2 ^ Nat.clog 2 T ∧ 2 ^ Nat.clog 2 T < 2 * T := by
  refine ⟨Nat.le_pow_clog (by norm_num) T, ?_⟩
  rcases Nat.lt_or_ge 1 T with h | h
  · have hlt := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) h
    have hpos : 0 < Nat.clog 2 T := Nat.clog_pos (by norm_num) (by omega)
    have hs : (Nat.clog 2 T).pred + 1 = Nat.clog 2 T := Nat.succ_pred_eq_of_pos hpos
    have : 2 ^ Nat.clog 2 T = 2 * 2 ^ (Nat.clog 2 T).pred := by
      rw [← pow_succ', hs]
    omega
  · have : T = 1 := by omega
    subst this; simp

/-- Arithmetic core of the proof of `prop:horizon`. -/
lemma horizon_arith {c₀ L α D : ℝ} (hc₀ : 0 ≤ c₀) (hL : 0 ≤ L) (hαD : α * D ≤ 2)
    {T : ℕ} (hT : 1 ≤ T) :
    3 * c₀ / (8 * Real.pi ^ 2 * (2 + Real.logb 2 T) ^ 2) * L *
        min (D ^ 2 / ((T : ℝ) + 1) ^ 2) ((1 - α * D / 2) ^ 3 / (α ^ 2 * ((T : ℝ) + 1) ^ 4))
      ≤ horizonWeight (Nat.clog 2 T) * lowerRate c₀ L α D (2 ^ Nat.clog 2 T) := by
  set j := Nat.clog 2 T with hj
  obtain ⟨hTN, hN2T⟩ := dyadic_bracket hT
  set N : ℕ := 2 ^ j with hN
  have hTr : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hTpos : (0 : ℝ) < T := by linarith
  -- (j+1) ≤ 2 + log₂ T, from 2^j < 2T
  have hlog : (j : ℝ) + 1 ≤ 2 + Real.logb 2 T := by
    have h2 : ((2 : ℝ) ^ j) < 2 * T := by exact_mod_cast hN2T
    have hl : Real.logb 2 ((2 : ℝ) ^ j) < Real.logb 2 (2 * T) :=
      Real.logb_lt_logb (by norm_num) (by positivity) h2
    have e1 : Real.logb 2 ((2 : ℝ) ^ j) = j := by
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
    have e2 : Real.logb 2 (2 * (T : ℝ)) = 1 + Real.logb 2 T := by
      rw [Real.logb_mul (by norm_num) hTpos.ne', Real.logb_self_eq_one (by norm_num)]
    linarith
  have hlogpos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  -- weight comparison
  have hw : 6 / (Real.pi ^ 2 * (2 + Real.logb 2 T) ^ 2) ≤ horizonWeight j := by
    unfold horizonWeight
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlogpos.le hlog 2) (by positivity)
  -- rate comparison: N + 1 ≤ 2 (T + 1)
  have hN1 : (N : ℝ) + 1 ≤ 2 * ((T : ℝ) + 1) := by
    have : (N : ℝ) < 2 * T := by exact_mod_cast hN2T
    linarith
  have hNpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hT1pos : (0 : ℝ) < (T : ℝ) + 1 := by positivity
  set m := min (D ^ 2 / ((T : ℝ) + 1) ^ 2) ((1 - α * D / 2) ^ 3 / (α ^ 2 * ((T : ℝ) + 1) ^ 4))
    with hm
  have hc : 0 ≤ (1 - α * D / 2) ^ 3 := pow_nonneg (by linarith) 3
  have hmin : m / 16 ≤
      min (D ^ 2 / ((N : ℝ) + 1) ^ 2) ((1 - α * D / 2) ^ 3 / (α ^ 2 * ((N : ℝ) + 1) ^ 4)) := by
    have h2 : ((N : ℝ) + 1) ^ 2 ≤ 16 * ((T : ℝ) + 1) ^ 2 := by nlinarith
    have h4 : ((N : ℝ) + 1) ^ 4 ≤ 16 * ((T : ℝ) + 1) ^ 4 := by
      have := pow_le_pow_left₀ hNpos.le hN1 4
      nlinarith [this]
    rw [hm]
    rw [show ∀ a b : ℝ, min a b / 16 = min (a / 16) (b / 16) from fun a b => by
      rw [min_div_div_right (by norm_num)]]
    apply min_le_min
    · rw [div_div]
      apply div_le_div_of_nonneg_left (sq_nonneg D) (by positivity)
      linarith
    · rw [div_div]
      rcases eq_or_ne α 0 with h | h
      · subst h; simp
      · have ha2 : 0 < α ^ 2 := lt_of_le_of_ne (sq_nonneg α) (Ne.symm (pow_ne_zero 2 h))
        apply div_le_div_of_nonneg_left hc (mul_pos ha2 (by positivity))
        nlinarith [mul_le_mul_of_nonneg_left h4 ha2.le]
  have hm0 : 0 ≤ m := by rw [hm]; exact le_min (by positivity) (div_nonneg hc (by positivity))
  unfold lowerRate
  calc 3 * c₀ / (8 * Real.pi ^ 2 * (2 + Real.logb 2 T) ^ 2) * L * m
      = (6 / (Real.pi ^ 2 * (2 + Real.logb 2 T) ^ 2)) * (c₀ * L * (m / 16)) := by
        have : (2 + Real.logb 2 T) ≠ 0 := by linarith
        field_simp
        ring
    _ ≤ horizonWeight j * (c₀ * L * min (D ^ 2 / ((N : ℝ) + 1) ^ 2)
          ((1 - α * D / 2) ^ 3 / (α ^ 2 * ((N : ℝ) + 1) ^ 4))) := by
        apply mul_le_mul hw _ (by positivity) (horizon_weight_nonneg j)
        exact mul_le_mul_of_nonneg_left hmin (mul_nonneg hc₀ hL)

/-- **`prop:horizon`**, conditional on `thm:lower` as the explicit hypothesis
`hlower` (for every horizon `T'` and every method using at most `T'` calls, the
expected error under `𝒟 T'` is at least `lowerRate c₀ L α D T'`). -/
theorem horizon_lower_bound {I : Type u} {M : Type v} [MeasurableSpace I] (𝒟 : ℕ → Measure I)
    (uses : ℕ → M → Prop) (huses : ∀ {T T' : ℕ} {m : M}, T ≤ T' → uses T m → uses T' m)
    (err : M → I → ENNReal) {c₀ L α D : ℝ} (hc₀ : 0 ≤ c₀) (hL : 0 ≤ L) (hαD : α * D < 2)
    (hlower : ∀ (T : ℕ) (m : M), uses T m →
      ENNReal.ofReal (lowerRate c₀ L α D T) ≤ ∫⁻ x, err m x ∂𝒟 T)
    {T : ℕ} (hT : 1 ≤ T) {m : M} (hm : uses T m) :
    ENNReal.ofReal (3 * c₀ / (8 * Real.pi ^ 2 * (2 + Real.logb 2 T) ^ 2) * L *
        min (D ^ 2 / ((T : ℝ) + 1) ^ 2) ((1 - α * D / 2) ^ 3 / (α ^ 2 * ((T : ℝ) + 1) ^ 4)))
      ≤ ∫⁻ x, err m x ∂horizonMixture 𝒟 := by
  set j := Nat.clog 2 T
  have hTN := (dyadic_bracket hT).1
  unfold horizonMixture
  rw [lintegral_sum_measure]
  calc ENNReal.ofReal _ ≤ ENNReal.ofReal (horizonWeight j * lowerRate c₀ L α D (2 ^ j)) :=
        ENNReal.ofReal_le_ofReal (horizon_arith hc₀ hL hαD.le hT)
    _ = ENNReal.ofReal (horizonWeight j) * ENNReal.ofReal (lowerRate c₀ L α D (2 ^ j)) :=
        ENNReal.ofReal_mul (horizon_weight_nonneg j)
    _ ≤ ENNReal.ofReal (horizonWeight j) * ∫⁻ x, err m x ∂𝒟 (2 ^ j) := by
        gcongr
        exact hlower _ m (huses hTN hm)
    _ = ∫⁻ x, err m x ∂(ENNReal.ofReal (horizonWeight j) • 𝒟 (2 ^ j)) := by
        rw [lintegral_smul_measure, smul_eq_mul]
    _ ≤ ∑' i, ∫⁻ x, err m x ∂(ENNReal.ofReal (horizonWeight i) • 𝒟 (2 ^ i)) :=
        ENNReal.le_tsum (f := fun i => ∫⁻ x, err m x ∂(ENNReal.ofReal (horizonWeight i) • 𝒟 (2 ^ i))) j

end Lemmata.LinearOracleStronglyConvex.Proof
