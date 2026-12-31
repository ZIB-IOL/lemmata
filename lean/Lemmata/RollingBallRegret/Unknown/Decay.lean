module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic

/-! The same two-sided power function controls the price of each birth
and the uncharged part of each path. Its dyadic sum is at most eleven. -/

@[expose] public section
namespace Lemmata.RollingBallRegret.Unknown.Windows
open Real Finset
variable {x y h k ω : ℝ}

noncomputable def ψ (x : ℝ) := min (√(√x)) (√x)⁻¹

theorem ψ_pos (hx : 0 < x) : 0 < ψ x := by unfold ψ; positivity

theorem ψ_low (hx : 0 < x) (h : x ≤ 1) : ψ x = √(√x) := by
  apply min_eq_left
  exact (sqrt_le_one.mpr (sqrt_le_one.mpr h)).trans
    (one_le_inv₀ (by positivity) |>.mpr (sqrt_le_one.mpr h))

theorem ψ_high (h : 1 ≤ x) : ψ x = (√x)⁻¹ := by
  have hs := one_le_sqrt.mpr h
  exact min_eq_right ((inv_le_one_of_one_le₀ hs).trans (one_le_sqrt.mpr hs))

private noncomputable def potential (x : ℝ) :=
  if x ≤ 1 then 6 * √(√x) else 11 - 4 * (√x)⁻¹

private theorem bounds (x : ℝ) : 0 ≤ potential x ∧ potential x ≤ 11 := by
  unfold potential
  split_ifs with h
  · exact ⟨by positivity, by linarith [sqrt_le_one.mpr (sqrt_le_one.mpr h)]⟩
  have hs := one_le_sqrt.mpr (le_of_not_ge h)
  exact ⟨by linarith [inv_le_one_of_one_le₀ hs], by linarith [show 0 ≤ (√x)⁻¹ by positivity]⟩

private theorem step (hx : 0 < x) : ψ x ≤ potential (2 * x) - potential x := by
  by_cases h : x ≤ 1
  · rw [ψ_low hx h, potential, potential, ite_eq_left h]
    split_ifs with h'
    · have h2 : (7 / 6 : ℝ) ≤ √(√2) :=
        (le_sqrt (by norm_num) (by positivity)).mpr
          ((le_sqrt (by positivity) (by norm_num)).mpr (by norm_num))
      rw [sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), sqrt_mul (by positivity)]
      linarith [mul_le_mul_of_nonneg_right h2 (sqrt_nonneg (√x))]
    have hs := one_le_sqrt.mpr (le_of_not_ge h')
    linarith [inv_le_one_of_one_le₀ hs, sqrt_le_one.mpr (sqrt_le_one.mpr h)]
  have h2 : ¬2 * x ≤ 1 := by linarith
  rw [ψ_high (le_of_not_ge h), potential, potential, ite_eq_right h, ite_eq_right h2,
    sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), mul_inv_rev]
  have hi : (√2)⁻¹ ≤ 3 / 4 := by
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    linarith [(le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num : (4 / 3 : ℝ) ^ 2 ≤ 2)]
  linarith [mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ (√x)⁻¹)]

/-- Any finite subset of dyadic lengths, with no dependence on the
number of levels or on the height. -/
theorem dyadic_sum (s : Finset ℕ) (hh : 0 < h) :
    ∑ i ∈ s, ψ (2 ^ i * h) ≤ 11 := by
  obtain ⟨n, hn⟩ := s.exists_nat_subset_range
  let f (i : ℕ) := potential (2 ^ i * h)
  calc
    _ ≤ ∑ i ∈ range n, ψ (2 ^ i * h) :=
      sum_le_sum_of_subset_of_nonneg hn fun _ _ _ => (ψ_pos (by positivity)).le
    _ ≤ ∑ i ∈ range n, (f (i + 1) - f i) := by
      apply sum_le_sum
      intro i _
      simpa only [f, pow_succ', mul_assoc] using (step (by positivity : 0 < 2 ^ i * h))
    _ ≤ 11 := by
      rw [sum_range_sub]
      exact (sub_le_self _ (bounds _).1).trans (bounds _).2

private theorem ratio_eq (hx : 0 < x) :
    ψ x / x = min (1 / (√(√x) * √x)) (1 / (√x * x)) := by
  rw [ψ, ← min_div_div_right hx.le]
  congr 1
  · field_simp
    rw [sq_sqrt (by positivity), mul_self_sqrt hx.le]
  · field_simp

theorem ratio_anti (hx : 0 < x) (h : x ≤ y) : ψ y / y ≤ ψ x / x := by
  rw [ratio_eq (hx.trans_le h), ratio_eq hx]
  gcongr

noncomputable def γ (ω x : ℝ) := √(ω * ψ x / x)

theorem gamma_anti (hω : 0 ≤ ω) (hx : 0 < x) (h : x ≤ y) : γ ω y ≤ γ ω x := by
  unfold γ
  rw [mul_div_assoc, mul_div_assoc]
  exact sqrt_le_sqrt (mul_le_mul_of_nonneg_left (ratio_anti hx h) hω)

/-- The cubic is sharp at γ = 4. -/
theorem cubic (g : ℝ) (hg : 0 ≤ g) : g ^ 2 * (6 - g) ≤ 32 := by
  nlinarith only [mul_nonneg (sq_nonneg (g - 4)) (show 0 ≤ g + 2 by linarith)]

theorem remainder (hω : ω ∈ Set.Icc (0 : ℝ) 1) (hx : 0 < x) :
    ω * (6 - γ ω x) ≤ 32 * √x * ψ x := by
  rcases le_total x 1 with h | h
  · have hp := ψ_pos hx
    have hc := cubic (γ ω x) (sqrt_nonneg _)
    have hw := hω.1
    rw [γ, sq_sqrt (by positivity)] at hc
    apply le_of_mul_le_mul_right _ hp
    have he : √x * ψ x ^ 2 = x := by rw [ψ_low hx h, sq_sqrt (by positivity), mul_self_sqrt hx.le]
    field_simp at hc
    unfold γ
    linarith only [hc, he]
  have he : √x * ψ x = 1 := by rw [ψ_high h, mul_inv_cancel₀ (by positivity)]
  have hg : 0 ≤ γ ω x := sqrt_nonneg _
  linarith only [he, hω.2, mul_nonneg hω.1 hg]

end Lemmata.RollingBallRegret.Unknown.Windows
