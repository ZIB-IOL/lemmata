module

public import Lemmata.RollingBallRegret.Unknown.Sweep
public import Mathlib.Tactic

/-! Follow the jobs for one play, indexing their endpoints by depth.
Endpoint zero is the virtual parent with weight two and average `z`. -/

@[expose] public section
namespace Lemmata.RollingBallRegret.Unknown.Refresh
open Finset
open scoped RealInnerProductSpace
variable {n N : ℕ} {a ρ Q : ℝ} {w z x y : Space n}

noncomputable def cost (z x : Space n) (ρ : ℝ) := ‖x - z‖ ^ 2 / ρ

noncomputable def offset (a ρ : ℝ) (w z x : Space n) :=
  a * ρ / 4 + ⟪w,x - z⟫

noncomputable def drift (x y : Space n) (ρ : ℝ) := ρ⁻¹ • (y - x)

/-- A bound on the offset applicable to either endpoint of a sweep. -/
theorem offset_lower (ha : 0 < a) (hρ : 0 < ρ) (hw : ‖w‖ ≤ 1)
    (hx : cost z x ρ ≤ Q) :
    a * ρ / 8 - 4 * Q / a ≤ offset a ρ w z x := by
  have hsq := (div_le_iff₀ hρ).mp hx
  have hi := (abs_real_inner_le_norm w (x - z)).trans (mul_le_of_le_one_left (norm_nonneg _) hw)
  unfold offset
  have h : ‖x - z‖ ≤ a * ρ / 8 + 4 * Q / a := by
    apply le_of_mul_le_mul_left _ (show 0 < a * ρ by positivity)
    rw [mul_add, ← mul_div_assoc, show a * ρ * (4 * Q / a) = 4 * Q * ρ by field_simp]
    nlinarith only [hsq, sq_nonneg (a * ρ - 4 * ‖x - z‖), sq_nonneg ‖x - z‖]
  linarith [(abs_le.mp hi).1]

/-- Insert the play's virtual core `z` between successive block averages. -/
theorem drift_cost (hρ : 0 < ρ) (z x y : Space n) :
    ρ * ‖drift x y ρ‖ ^ 2 ≤ 2 * cost z y ρ + 4 * cost z x (2 * ρ) := by
  have h : ‖y - x‖ ^ 2 ≤ 2 * ‖y - z‖ ^ 2 + 2 * ‖x - z‖ ^ 2 := by
    have ht := norm_sub_le_norm_sub_add_norm_sub y z x
    rw [norm_sub_rev z x] at ht
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) ht 2, sq_nonneg (‖y - z‖ - ‖x - z‖)]
  rw [drift, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  unfold cost
  field_simp
  linarith

/-- Translate the pair recurrence into an estimate in the two endpoint
offsets. The mass of all pairs is `ρ` and the increment can have either sign. -/
theorem tracked_level {E : ℕ → ℝ} {b l : ℝ} (ha : 0 < a) (hρ : 0 < ρ)
    (hw : ‖w‖ ≤ 1) (hx : cost z x (2 * ρ) ≤ Q) (hy : cost z y ρ ≤ Q)
    (hmass : (N : ℝ) * (2 * b) = ρ)
    (step : ∀ i < N, E (i + 1) ≤ max (a * ρ / 8)
      (E i + 2 * b * (⟪w,drift x y ρ⟫ - a / 4 +
        (4 * ‖drift x y ρ‖ ^ 2 / a + 2 * a * l ^ 2)))) :
    E N - offset a ρ w z y ≤ max (E 0 - offset a (2 * ρ) w z x) (4 * Q / a) +
      (8 * cost z y ρ / a + 16 * cost z x (2 * ρ) / a + 2 * a * (ρ * l ^ 2)) := by
  let B := ρ * (4 * ‖drift x y ρ‖ ^ 2 / a + 2 * a * l ^ 2)
  have he : N * (2 * b * (⟪w,drift x y ρ⟫ - a / 4 +
        (4 * ‖drift x y ρ‖ ^ 2 / a + 2 * a * l ^ 2))) =
      offset a ρ w z y - offset a (2 * ρ) w z x + B := by
    rw [← mul_assoc, hmass]
    unfold offset B
    rw [mul_add ρ, drift, real_inner_smul_right, inner_sub_right, inner_sub_right, inner_sub_right]
    field_simp
    ring
  have h₀ : a * ρ / 8 - 4 * Q / a ≤ offset a (2 * ρ) w z x := by
    have := offset_lower ha (by positivity) hw hx
    nlinarith only [this, mul_pos ha hρ]
  have h₁ := offset_lower ha hρ hw hy
  apply (level step he (by unfold B; positivity) h₀ h₁).trans
  apply add_le_add_right
  unfold B
  have h := div_le_div_of_nonneg_right (drift_cost hρ z x y) ha.le
  simp only [div_eq_mul_inv] at h ⊢
  linarith only [h]

/-- Sum the signed level estimates. The common floor appears only once,
not once per level. -/
theorem telescope {N : ℕ} {F : ℝ} {E B : ℕ → ℝ}
    (hB : ∀ i < N, 0 ≤ B i)
    (step : ∀ i < N, E (i + 1) ≤ max (E i) F + B i) :
    E N ≤ max (E 0) F + ∑ i ∈ range N, B i := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, ← add_assoc]
    apply (step N (by omega)).trans
    apply add_le_add_left
    apply max_le (ih (fun i hi => hB i (by omega)) (fun i hi => step i (by omega)))
    exact (le_max_right ..).trans (le_add_of_nonneg_right
      (sum_nonneg fun i hi => hB i ((mem_range.mp hi).trans (Nat.lt_succ_self _))))

/-- Shift the charge for the parent endpoint back by one index. -/
theorem sum_costs {C : ℕ → ℝ} (h0 : C 0 = 0) (hn : ∀ i ≤ N, 0 ≤ C i) :
    ∑ i ∈ range N, C i ≤ ∑ i ∈ range N, C (i + 1) := by
  have he := sum_range_sub C N
  rw [sum_sub_distrib, h0, sub_zero] at he
  linarith [hn N le_rfl]

/-- The sum over all levels, with the charge for the virtual parent
accounted for by `initial`. The hypotheses use only per-pair recurrences. -/
theorem track {ρ l b : ℕ → ℝ} {Z : ℕ → Space n} {E : ℕ → ℕ → ℝ}
    {pairs : ℕ → ℕ} {initial : ℝ} (ha : 0 < a) (hw : ‖w‖ ≤ 1)
    (hρ : ∀ i ≤ N, 0 < ρ i) (hhalf : ∀ i < N, ρ i = 2 * ρ (i + 1))
    (hZ : Z 0 = z) (hi : 0 ≤ initial)
    (hinit : E 0 0 ≤ offset a (ρ 0) w z (Z 0) + initial)
    (hnext : ∀ i < N, E (i + 1) 0 = E i (pairs i))
    (hmass : ∀ i < N, (pairs i : ℝ) * (2 * b i) = ρ (i + 1))
    (step : ∀ i < N, ∀ j < pairs i, E i (j + 1) ≤ max (a * ρ (i + 1) / 8)
      (E i j + 2 * b i * (⟪w,drift (Z i) (Z (i + 1)) (ρ (i + 1))⟫ - a / 4 +
        (4 * ‖drift (Z i) (Z (i + 1)) (ρ (i + 1))‖ ^ 2 / a + 2 * a * l i ^ 2)))) :
    E N 0 - offset a (ρ N) w z (Z N) ≤ initial +
      28 * (∑ i ∈ range N, cost z (Z (i + 1)) (ρ (i + 1))) / a +
      2 * a * ∑ i ∈ range N, ρ (i + 1) * l i ^ 2 := by
  let C := fun i => cost z (Z i) (ρ i)
  let Q := ∑ i ∈ range N, C (i + 1)
  let B := fun i => 8 * C (i + 1) / a + 16 * C i / a + 2 * a * (ρ (i + 1) * l i ^ 2)
  let F := fun i => E i 0 - offset a (ρ i) w z (Z i)
  have h0 : C 0 = 0 := by simp [C, cost, hZ]
  have hc (i : ℕ) (h : i ≤ N) : 0 ≤ C i := div_nonneg (sq_nonneg _) (hρ i h).le
  have hQ : 0 ≤ Q := sum_nonneg fun i h => hc (i + 1) (mem_range.mp h)
  have hle (i : ℕ) (h : i ≤ N) : C i ≤ Q := by
    cases i with
    | zero => exact h0.le.trans hQ
    | succ i =>
      exact single_le_sum (f := fun j => C (j + 1))
        (fun j hj => hc _ (mem_range.mp hj)) (mem_range.mpr h)
  have hb (i : ℕ) (h : i < N) : 0 ≤ B i := by
    have := hc i h.le
    have := hc (i + 1) h
    have := hρ (i + 1) h
    unfold B
    positivity
  have hstep (i : ℕ) (h : i < N) : F (i + 1) ≤ max (F i) (4 * Q / a) + B i := by
    have hx := hle i h.le
    unfold F B
    unfold C at hx ⊢
    rw [hhalf i h] at hx
    rw [hnext i h, hhalf i h]
    exact tracked_level ha (hρ _ h) hw hx (hle _ h) (hmass i h) (step i h)
  have hsum := telescope hb hstep
  have hmax : max (F 0) (4 * Q / a) ≤ initial + 4 * Q / a := by
    apply max_le
    · unfold F
      linarith [show 0 ≤ 4 * Q / a by positivity]
    · linarith
  have hshift := div_le_div_of_nonneg_right (sum_costs h0 hc) ha.le
  unfold B at hsum
  rw [sum_add_distrib, sum_add_distrib, ← sum_div, ← sum_div, ← mul_sum, ← mul_sum,
    ← mul_sum] at hsum
  change F N ≤ initial + 28 * Q / a + _
  unfold Q at hsum hmax ⊢
  simp only [div_eq_mul_inv] at hsum hmax hshift ⊢
  linarith only [hsum, hmax, hshift]

end Lemmata.RollingBallRegret.Unknown.Refresh
