module

public import Lemmata.RollingBallRegret.Unknown.Advance
public import Mathlib.Tactic

/-! The dyadic charge sum and the conversion from the last job's
potential to distance from the virtual target. -/

@[expose] public section
namespace Lemmata.RollingBallRegret.Unknown.Refresh
open Finset
open scoped RealInnerProductSpace
variable {n N : ℕ} {a M j k l ρ Q : ℝ} {w z x : Space n}

/-- A bounded potential for both tails of the dyadic sum. -/
noncomputable def tailPotential (j : ℝ) : ℝ :=
  if 1 ≤ j then 1 / j else 4 - 2 * j

theorem tail_bounds (hj : 0 < j) : 0 ≤ tailPotential j ∧ tailPotential j ≤ 4 := by
  unfold tailPotential
  split
  · exact ⟨by positivity, (div_le_iff₀ hj).mpr (by linarith)⟩
  · constructor <;> linarith

theorem tail_step (hj : 0 < j) :
    j / max 1 j ^ 2 ≤ tailPotential (j / 2) - tailPotential j := by
  unfold tailPotential
  by_cases h : 1 ≤ j
  · rw [max_eq_right h, ite_eq_left h]
    split
    · field_simp
      linarith
    · field_simp
      nlinarith
  · rw [max_eq_left (le_of_not_ge h), ite_eq_right h, ite_eq_right (by linarith : ¬1 ≤ j / 2)]
    norm_num
    linarith

/-- Uniform in the number of levels, even with arbitrarily many fractional
levels. Index `N` is the next, unused scale. -/
theorem dyadic_sum {J : ℕ → ℝ} (hj : ∀ i ≤ N, 0 < J i)
    (hh : ∀ i < N, J (i + 1) = J i / 2) :
    ∑ i ∈ range N, J i / max 1 (J i) ^ 2 ≤ 4 := by
  calc
    _ ≤ ∑ i ∈ range N, (tailPotential (J (i + 1)) - tailPotential (J i)) := by
      refine sum_le_sum fun i hi => ?_
      rw [hh i (mem_range.mp hi)]
      exact tail_step (hj _ (mem_range.mp hi).le)
    _ = tailPotential (J N) - tailPotential (J 0) := sum_range_sub (fun i => tailPotential (J i)) N
    _ ≤ 4 := by linarith [(tail_bounds (hj N le_rfl)).2, (tail_bounds (hj 0 (Nat.zero_le _))).1]

theorem coefficient_le (ha : 0 < a) (hk : 64 * max 1 j ≤ k) (hl : l = 64 / (a * k)) :
    l ≤ 1 / (a * max 1 j) := by
  have hm : 0 < max 1 j := lt_max_of_lt_left one_pos
  have hk0 : 0 < k := by linarith
  rw [hl, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [mul_le_mul_of_nonneg_left hk ha.le]

theorem dyadic_charge {J k l : ℕ → ℝ} (ha : 0 < a) (hM : 0 < M)
    (hj : ∀ i ≤ N, 0 < J i) (hh : ∀ i < N, J (i + 1) = J i / 2)
    (hk : ∀ i < N, 64 * max 1 (J i) ≤ k i) (hl : ∀ i < N, l i = 64 / (a * k i)) :
    2 * a * ∑ i ∈ range N, J i / M * l i ^ 2 ≤ 8 / (a * M) := by
  have hsum : ∑ i ∈ range N, J i / M * l i ^ 2 ≤
      ∑ i ∈ range N, (J i / max 1 (J i) ^ 2) / (a ^ 2 * M) := by
    refine sum_le_sum fun i hi => ?_
    have h := mem_range.mp hi
    have hji := hj i h.le
    have hki : 0 < k i := by
      linarith [hk i h, le_max_left (1 : ℝ) (J i)]
    have hli : 0 < l i := by rw [hl i h]; positivity
    apply (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hli.le (coefficient_le ha (hk i h) (hl i h)) 2)
      (show 0 ≤ J i / M by positivity)).trans
    have hm : 0 < max 1 (J i) := lt_max_of_lt_left one_pos
    field_simp
    linarith
  rw [← sum_div] at hsum
  apply (mul_le_mul_of_nonneg_left (hsum.trans
    (div_le_div_of_nonneg_right (dyadic_sum hj hh) (by positivity)))
    (show 0 ≤ 2 * a by positivity)).trans
  field_simp
  linarith

/-- The last freeze moves the list by at most half the last active mass
times the virtual radius. The delayed ball component is within `ρ` of `w`. -/
theorem play_distance {ŵ Y play : Space n} {E : ℝ}
    (ha : 0 < a) (hρ : 0 < ρ) (hw : ‖w‖ ≤ 1) (hŵ : ‖ŵ‖ ≤ 1) (hlag : ‖w - ŵ‖ ≤ ρ)
    (hx : cost z x ρ ≤ Q) (hE : ‖x + (a * (1 - ρ / 4)) • ŵ - Y‖ ≤ E)
    (hfreeze : ‖Y - play‖ ≤ a * ρ / 2) :
    ‖z + a • w - play‖ ≤ E - offset a ρ w z x + 3 * a * ρ + Q / a := by
  let q := x + (a * (1 - ρ / 4)) • ŵ
  have hq : ‖z + a • w - q‖ ≤ ‖x - z‖ + a * ρ + (a * ρ / 4) := by
    have he : z + a • w - q = (z - x + a • (w - ŵ)) + (a * ρ / 4) • ŵ := by
      unfold q
      module
    rw [he]
    apply (norm_add_le ..).trans
    apply add_le_add
    · apply (norm_add_le ..).trans
      rw [norm_sub_rev z x, norm_smul, Real.norm_eq_abs, abs_of_nonneg ha.le]
      gcongr
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (by positivity) hŵ
  have ht := norm_sub_le_norm_sub_add_norm_sub (z + a • w) q play
  have hy : ‖q - play‖ ≤ E + a * ρ / 2 :=
    (norm_sub_le_norm_sub_add_norm_sub q Y play).trans (add_le_add hE hfreeze)
  have hi := (real_inner_le_norm w (x - z)).trans (mul_le_of_le_one_left (norm_nonneg _) hw)
  have hxx : 2 * ‖x - z‖ ≤ a * ρ + Q / a := by
    apply le_of_mul_le_mul_left _ (show 0 < a * ρ by positivity)
    rw [mul_add, show a * ρ * (Q / a) = Q * ρ by field_simp]
    nlinarith only [(div_le_iff₀ hρ).mp hx, sq_nonneg (a * ρ - ‖x - z‖)]
  unfold offset
  linarith only [ht, hy, hi, hq, hxx]

/-- Distance to one served virtual play. Level `i` runs at scale `J i`,
starting at endpoint `i` and ending at endpoint `i+1`. The inputs are the
pair recurrence, dyadic scales, endpoint initialization and final freeze.
No schedule or list implementation is assumed to exist here. -/
theorem track_distance {ρ J k l b : ℕ → ℝ} {Z : ℕ → Space n} {E : ℕ → ℕ → ℝ}
    {pairs : ℕ → ℕ} {Y play G H : Space n} {B : ℝ}
    (hN : 0 < N) (ha : 0 < a) (hM : 0 < M) (hB : 0 < B)
    (hρ : ∀ i ≤ N, 0 < ρ i) (hhalf : ∀ i < N, ρ i = 2 * ρ (i + 1))
    (hscale : ∀ i < N, ρ (i + 1) = J i / M)
    (htop : J 0 = M) (hbot : a ^ 2 * ρ N ≤ 2 / M)
    (hj : ∀ i ≤ N, 0 < J i) (hh : ∀ i < N, J (i + 1) = J i / 2)
    (hk : ∀ i < N, 64 * max 1 (J i) ≤ k i) (hl : ∀ i < N, l i = 64 / (a * k i))
    (hZ : Z 0 = z) (hinit : E 0 0 ≤ a / 2 + l 0 / 2)
    (hnext : ∀ i < N, E (i + 1) 0 = E i (pairs i))
    (hmass : ∀ i < N, (pairs i : ℝ) * (2 * b i) = ρ (i + 1))
    (step : ∀ i < N, ∀ t < pairs i, E i (t + 1) ≤ max (a * ρ (i + 1) / 8)
      (E i t + 2 * b i * (⟪ball B G,drift (Z i) (Z (i + 1)) (ρ (i + 1))⟫ - a / 4 +
        (4 * ‖drift (Z i) (Z (i + 1)) (ρ (i + 1))‖ ^ 2 / a + 2 * a * l i ^ 2))))
    (hlag : 512 * ‖H - G‖ ≤ ρ N * B)
    (hE : ‖blockTarget a (ρ N) B (Z N) H - Y‖ ≤ E N 0)
    (hfreeze : ‖Y - play‖ ≤ a * ρ N / 2) :
    ‖z + a • ball B G - play‖ ≤ 15 / (a * M) +
      29 * (∑ i ∈ range N, cost z (Z (i + 1)) (ρ (i + 1))) / a := by
  let Q := ∑ i ∈ range N, cost z (Z (i + 1)) (ρ (i + 1))
  have hlast : cost z (Z N) (ρ N) ≤ Q := by
    have h := single_le_sum (f := fun i => cost z (Z (i + 1)) (ρ (i + 1)))
      (s := range N) (fun i hi => div_nonneg (sq_nonneg _) (hρ _ (mem_range.mp hi)).le)
      (mem_range.mpr (by omega : N - 1 < N))
    rwa [Nat.sub_add_cancel hN] at h
  have hstart : E 0 0 ≤ offset a (ρ 0) (ball B G) z (Z 0) + 1 / (a * M) := by
    have h₀ : ρ 0 = 2 := by rw [hhalf 0 hN, hscale 0 hN, htop, div_self hM.ne', mul_one]
    have h := coefficient_le ha (hk 0 hN) (hl 0 hN)
    rw [htop] at h
    have ht : 1 / (a * max 1 M) ≤ 1 / (a * M) := by gcongr; exact le_max_right ..
    simp only [offset, h₀, hZ, sub_self, inner_zero_right]
    linarith [show 0 ≤ 1 / (a * M) by positivity]
  have htrack := track ha (norm_ball hB G) hρ hhalf hZ (by positivity)
    hstart hnext hmass step
  have hc : 2 * a * ∑ i ∈ range N, ρ (i + 1) * l i ^ 2 ≤ 8 / (a * M) := by
    rw [show (∑ i ∈ range N, ρ (i + 1) * l i ^ 2) =
      ∑ i ∈ range N, J i / M * l i ^ 2 from
        sum_congr rfl fun i hi => by rw [hscale i (mem_range.mp hi)]]
    exact dyadic_charge ha hM hj hh hk hl
  have hb : a * ρ N ≤ 2 / (a * M) := by
    rw [le_div_iff₀ (by positivity)]
    rw [le_div_iff₀ hM] at hbot
    linarith
  have hd := play_distance ha (hρ N le_rfl) (norm_ball hB G) (norm_ball hB H)
    (ball_lag hB (hρ N le_rfl).le hlag) hlast hE hfreeze
  unfold Q at hd
  simp only [div_eq_mul_inv] at htrack hc hb hd ⊢
  linarith only [htrack, hc, hb, hd]

end Lemmata.RollingBallRegret.Unknown.Refresh
