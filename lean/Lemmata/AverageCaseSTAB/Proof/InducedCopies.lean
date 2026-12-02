module

public import Lemmata.AverageCaseSTAB.Proof.Existence
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

/-!
# The second moment lemma for the binomial random graph

The bound of the previous file for the measure of Mathlib, the form with the constant
`c₀ = exp (2 W (1/√2)) / 2` of the paper, and the size of this constant.
-/

namespace Lemmata.AverageCaseSTAB

open Finset

variable {V W : Type*} [Fintype V] [Fintype W]

/-- The ratio `g` is nonnegative. -/
theorem existenceRatio_nonneg (m v : ℕ) (d : ℝ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ existenceRatio m v d p :=
  div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hp0 _))
    (Real.rpow_nonneg (sub_nonneg.mpr hp1) _)) (Nat.cast_nonneg _)

/-- A smaller denominator gives a larger ratio. -/
theorem existenceRatio_anti {m m' : ℕ} (v : ℕ) (d : ℝ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hm : 0 < m) (hmm : m ≤ m') : existenceRatio m' v d p ≤ existenceRatio m v d p :=
  div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hp0 _))
    (Real.rpow_nonneg (sub_nonneg.mpr hp1) _)) (by exact_mod_cast hm) (by exact_mod_cast hmm)

namespace Proof

/-- **Lemma 4.3, with the exponential.** The probability that the binomial random graph on `n`
vertices has no induced copy of `H` is at most `g² e ^ g / 2`. -/
theorem second_moment (H : SimpleGraph W) (d : ℝ) (p : unitInterval) (hH : AvgDegreeLE H d)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (hn : 0 < Fintype.card V) :
    (SimpleGraph.binomialRandom V p).real {G | IsEmpty (H ↪g G)} ≤
      existenceRatio (Fintype.card V) (Fintype.card W) d p ^ 2 *
        Real.exp (existenceRatio (Fintype.card V) (Fintype.card W) d p) / 2 := by
  classical
  have hg0 := existenceRatio_nonneg (Fintype.card V) (Fintype.card W) d hp0.le hp1.le
  rcases le_or_gt (Fintype.card W) (Fintype.card V) with hvn | hvn
  · refine (binomialRandom_real_le p _).trans ?_
    have h := (prob_no_copy_le hp0 hp1 H hH hvn hn).trans (sum_tail_le hg0 _)
    refine le_of_eq_of_le (Finset.sum_congr (Finset.filter_congr fun G _ => ?_)
      fun _ _ => rfl) h
    rw [Set.mem_ofPred_eq, ← not_nonempty_iff, nonempty_embedding_iff, not_exists]
  · -- more vertices than the random graph has: the bound is at least one
    have hW : 0 < Fintype.card W := lt_of_le_of_lt (Nat.zero_le _) hvn
    obtain ⟨x⟩ := Fintype.card_pos_iff.mp hW
    have hd : 0 ≤ d := by
      have h := hH {x}
      have h0 : (0 : ℝ) ≤ 2 * ((H.induce (({x} : Finset W) : Set W)).edgeSet.ncard : ℝ) := by
        positivity
      simpa using h0.trans h
    have hq0 : 0 < 1 - (p : ℝ) := sub_pos.mpr hp1
    have hv0 : (0 : ℝ) ≤ Fintype.card W := Nat.cast_nonneg _
    have h1 : 1 ≤ (p : ℝ) ^ (-(d / 2)) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hp0 hp1.le (by linarith)
    have h2 : 1 ≤ (1 - (p : ℝ)) ^ (-((Fintype.card W : ℝ) / 2)) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hq0 (by linarith) (by linarith)
    have hg1 : 1 ≤ existenceRatio (Fintype.card V) (Fintype.card W) d p := by
      unfold existenceRatio
      rw [le_div_iff₀ (by exact_mod_cast hn), one_mul]
      have h3 : (Fintype.card V : ℝ) ≤ (Fintype.card W : ℝ) ^ 2 := by
        have : Fintype.card V ≤ Fintype.card W ^ 2 := by nlinarith
        exact_mod_cast this
      calc (Fintype.card V : ℝ) ≤ (Fintype.card W : ℝ) ^ 2 := h3
        _ = (Fintype.card W : ℝ) ^ 2 * 1 * 1 := by ring
        _ ≤ (Fintype.card W : ℝ) ^ 2 * (p : ℝ) ^ (-(d / 2)) *
              (1 - (p : ℝ)) ^ (-((Fintype.card W : ℝ) / 2)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h1 (sq_nonneg _)) h2 zero_le_one
              (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hp0.le _))
    have he : 2 ≤ Real.exp (existenceRatio (Fintype.card V) (Fintype.card W) d p) := by
      have := Real.add_one_le_exp (existenceRatio (Fintype.card V) (Fintype.card W) d p)
      linarith
    have hsq : 1 ≤ existenceRatio (Fintype.card V) (Fintype.card W) d p ^ 2 :=
      one_le_pow₀ hg1
    calc (SimpleGraph.binomialRandom V p).real {G | IsEmpty (H ↪g G)} ≤ 1 :=
          MeasureTheory.measureReal_le_one
      _ ≤ existenceRatio (Fintype.card V) (Fintype.card W) d p ^ 2 *
            Real.exp (existenceRatio (Fintype.card V) (Fintype.card W) d p) / 2 := by
          nlinarith [mul_nonneg (sub_nonneg.mpr hsq) (sub_nonneg.mpr he)]

/-- **Lemma 4.3.** For `v < n`, the probability that the binomial random graph on `n` vertices
has no induced copy of `H` is at most `c₀ g²`, where `g` has the denominator `n - v` and
`c₀ = exp (2 w) / 2` for the positive number `w` with `w exp w = 1/√2`. -/
theorem second_moment_lambert (H : SimpleGraph W) (d : ℝ) (p : unitInterval)
    (hH : AvgDegreeLE H d) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (hvn : Fintype.card W < Fintype.card V) (w : ℝ) (hw0 : 0 < w)
    (hw : w * Real.exp w = 1 / Real.sqrt 2) :
    (SimpleGraph.binomialRandom V p).real {G | IsEmpty (H ↪g G)} ≤
      Real.exp (2 * w) / 2 *
        existenceRatio (Fintype.card V - Fintype.card W) (Fintype.card W) d p ^ 2 := by
  have hn : 0 < Fintype.card V := lt_of_le_of_lt (Nat.zero_le _) hvn
  have h := second_moment (V := V) H d p hH hp0 hp1 hn
  have hg0 := existenceRatio_nonneg (Fintype.card V) (Fintype.card W) d hp0.le hp1.le
  have hgg := existenceRatio_anti (Fintype.card W) d hp0.le hp1.le
    (Nat.sub_pos_of_lt hvn) (Nat.sub_le (Fintype.card V) (Fintype.card W))
  have hc : w ^ 2 * Real.exp (2 * w) = 1 / 2 := by
    have e : Real.exp (2 * w) = Real.exp w ^ 2 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [e, ← mul_pow, hw, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hexp0 : 0 < Real.exp (2 * w) := Real.exp_pos _
  rcases le_or_gt
    (existenceRatio (Fintype.card V - Fintype.card W) (Fintype.card W) d p) (2 * w) with
    hle | hgt
  · have h1 : Real.exp (existenceRatio (Fintype.card V) (Fintype.card W) d p) ≤
        Real.exp (2 * w) := Real.exp_le_exp.mpr (hgg.trans hle)
    have h2 : existenceRatio (Fintype.card V) (Fintype.card W) d p ^ 2 ≤
        existenceRatio (Fintype.card V - Fintype.card W) (Fintype.card W) d p ^ 2 :=
      pow_le_pow_left₀ hg0 hgg 2
    calc (SimpleGraph.binomialRandom V p).real {G | IsEmpty (H ↪g G)}
        ≤ existenceRatio (Fintype.card V) (Fintype.card W) d p ^ 2 *
            Real.exp (existenceRatio (Fintype.card V) (Fintype.card W) d p) / 2 := h
      _ ≤ existenceRatio (Fintype.card V - Fintype.card W) (Fintype.card W) d p ^ 2 *
            Real.exp (2 * w) / 2 :=
          div_le_div_of_nonneg_right (mul_le_mul h2 h1 (Real.exp_pos _).le
            (sq_nonneg _)) (by norm_num)
      _ = Real.exp (2 * w) / 2 *
            existenceRatio (Fintype.card V - Fintype.card W) (Fintype.card W) d p ^ 2 := by
          ring
  · have h2 : (2 * w) ^ 2 ≤
        existenceRatio (Fintype.card V - Fintype.card W) (Fintype.card W) d p ^ 2 :=
      pow_le_pow_left₀ (by positivity) hgt.le 2
    calc (SimpleGraph.binomialRandom V p).real {G | IsEmpty (H ↪g G)} ≤ 1 :=
          MeasureTheory.measureReal_le_one
      _ = Real.exp (2 * w) / 2 * (2 * w) ^ 2 := by linear_combination (-2 : ℝ) * hc
      _ ≤ Real.exp (2 * w) / 2 *
            existenceRatio (Fintype.card V - Fintype.card W) (Fintype.card W) d p ^ 2 :=
          mul_le_mul_of_nonneg_left h2 (by positivity)

/-- **The constant of Lemma 4.3.** There is exactly one positive number `w` with
`w exp w = 1/√2`, and `exp (2 w) / 2` is below `5/4`. -/
theorem lambert_constant :
    (∃! w : ℝ, 0 < w ∧ w * Real.exp w = 1 / Real.sqrt 2) ∧
      ∀ w : ℝ, 0 < w → w * Real.exp w = 1 / Real.sqrt 2 → Real.exp (2 * w) / 2 < 5 / 4 := by
  have hmono : ∀ a b : ℝ, 0 < a → a < b → a * Real.exp a < b * Real.exp b := fun a b ha hab =>
    mul_lt_mul'' hab (Real.exp_lt_exp.mpr hab) ha.le (Real.exp_pos _).le
  have hcont : ContinuousOn (fun x : ℝ => x * Real.exp x) (Set.Icc 0 (91 / 200)) :=
    (continuous_id.mul Real.continuous_exp).continuousOn
  have hs2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs : (1414 : ℝ) / 1000 ≤ Real.sqrt 2 := by
    rw [show (1414 : ℝ) / 1000 = Real.sqrt ((1414 / 1000) ^ 2) from
      (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hinv : 1 / Real.sqrt 2 ≤ 1000 / 1414 := by
    rw [div_le_div_iff₀ hs2 (by norm_num)]
    linarith
  have hupper : 1 / Real.sqrt 2 ≤ 91 / 200 * Real.exp (91 / 200) := by
    have h1 := Real.quadratic_le_exp_of_nonneg (x := 91 / 200) (by norm_num)
    nlinarith
  have hlower : (0 : ℝ) * Real.exp 0 ≤ 1 / Real.sqrt 2 := by
    rw [zero_mul]
    positivity
  have hrhs : (0 : ℝ) < 1 / Real.sqrt 2 := by positivity
  refine ⟨?_, fun w hw0 hw => ?_⟩
  · obtain ⟨w, ⟨hw0, -⟩, hw⟩ := intermediate_value_Icc (by norm_num) hcont ⟨hlower, hupper⟩
    have hw' : w * Real.exp w = 1 / Real.sqrt 2 := hw
    have hpos : 0 < w := by
      rcases hw0.eq_or_lt with h | h
      · rw [← h, zero_mul] at hw'
        linarith
      · exact h
    refine ⟨w, ⟨hpos, hw'⟩, fun y hy => ?_⟩
    rcases lt_trichotomy y w with h | h | h
    · have := hmono y w hy.1 h
      linarith [hy.2]
    · exact h
    · have := hmono w y hpos h
      linarith [hy.2]
  · have hle : w ≤ 91 / 200 := by
      by_contra hgt
      have := hmono (91 / 200) w (by norm_num) (not_le.mp hgt)
      linarith
    have h1 : Real.exp (2 * w) ≤ Real.exp (91 / 100) := Real.exp_le_exp.mpr (by linarith)
    have h2 : Real.exp 1 = Real.exp (91 / 100) * Real.exp (9 / 100) := by
      rw [← Real.exp_add]
      norm_num
    have h3 := Real.add_one_le_exp (9 / 100)
    have h4 := Real.exp_one_lt_d9
    have h5 : Real.exp (91 / 100) * (109 / 100) ≤ Real.exp (91 / 100) * Real.exp (9 / 100) :=
      mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
    linarith

end Proof

end Lemmata.AverageCaseSTAB
