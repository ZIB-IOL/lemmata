module

public import Lemmata.RollingBallRegret.Unknown.LowerUnits
public import Lemmata.RollingBallRegret.Unknown.WindowCount
public import Mathlib.Tactic

/-! Dyadic lengths and qualifying endpoints. All endpoint sets here
use the one-based group numbers 1 through T. -/

@[expose] public section
namespace Lemmata.RollingBallRegret.Unknown.LowerUnits
open Real Finset Windows
variable {T m : ℕ} {C : ℝ} (U : LowerUnits T m C)

noncomputable def first := ⌈log (16 / U.d ^ 2) / log 2⌉₊
noncomputable def last (T m : ℕ) := ⌊log (√(slots T m)) / log 2⌋₊
noncomputable def levels := Ico U.first (last T m + 1)
noncomputable def endpoints (T m : ℕ) :=
  (Icc 1 T).filter fun t => 2 ^ last T m ≤ 2 * m * t

theorem slots_pos (ht : 0 < T) (hm : 0 < m) : 0 < slots T m := by unfold slots; positivity

theorem last_le (ht : 0 < T) (hm : 0 < m) : (2 : ℝ) ^ last T m ≤ √(slots T m) := by
  have hn : (1 : ℝ) ≤ slots T m := by exact_mod_cast slots_pos ht hm
  have hs := one_le_sqrt.mpr hn
  have h2 := log_pos (by norm_num : (1 : ℝ) < 2)
  apply (log_le_log_iff (by positivity) (zero_lt_one.trans_le hs)).mp
  rw [log_pow, ← le_div_iff₀ h2]
  exact Nat.floor_le (div_nonneg (log_nonneg hs) h2.le)

theorem first_ge : 16 / U.d ^ 2 ≤ 2 ^ U.first := by
  have hd := U.d_pos
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_pow, ← div_le_iff₀ (log_pos (by norm_num : (1 : ℝ) < 2))]
  exact Nat.le_ceil _

theorem window_fits {i t : ℕ} (hi : i ∈ U.levels) (ht : t ∈ endpoints T m) :
    2 ^ i ≤ 2 * m * t :=
  (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_lt_succ (mem_Ico.mp hi).2)).trans
    (mem_filter.mp ht).2

theorem levels_card (hj : 8 ≤ U.J) : U.J ≤ 4 * (U.levels.card : ℝ) := by
  have hd := U.d_pos
  have hd1 : U.d ≤ 1 := min_le_right ..
  have hd2 : 1 ≤ 16 / U.d ^ 2 := (le_div_iff₀ (by positivity)).mpr
    (by nlinarith [pow_le_pow_left₀ hd.le hd1 2])
  have hn := slots_pos U.ht U.hm
  have hs : 0 < √(slots T m) := by positivity
  have h2 := log_pos (by norm_num : (1 : ℝ) < 2)
  have hlo : (U.first : ℝ) * log 2 < log (16 / U.d ^ 2) + log 2 := by
    have hc := Nat.ceil_lt_add_one (div_nonneg (log_nonneg hd2) h2.le)
    rw [← sub_lt_iff_lt_add, lt_div_iff₀ h2] at hc
    unfold first
    linarith
  have hhi : log (√(slots T m)) < ((last T m : ℝ) + 1) * log 2 :=
    (div_lt_iff₀ h2).mp (Nat.lt_floor_add_one _)
  have he : U.J = 1 + log (U.d ^ 2) + log (√(slots T m)) := by
    rw [J, σ, one_div, div_inv_eq_mul, log_mul (by positivity) hs.ne']
    ring
  rw [log_div (by norm_num) (by positivity),
    show (16 : ℝ) = 2 ^ 4 by norm_num, log_pow] at hlo
  norm_num at hlo he
  have hcard : (last T m : ℝ) + 1 ≤ U.first + (U.levels.card : ℝ) := by
    unfold levels
    rw [Nat.card_Ico]
    exact_mod_cast (show last T m + 1 ≤ U.first + (last T m + 1 - U.first) by omega)
  have hl : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hh := mul_le_mul_of_nonneg_right hcard h2.le
  linarith only [hj, he, hlo, hhi, hh, hl,
    mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) U.levels.card)]

theorem norm_sum : ∑ i ∈ U.levels, 1 / √((2 : ℝ) ^ i) ≤ U.d := by
  have hd := U.d_pos
  have hlo : 4 / √((2 : ℝ) ^ U.first) ≤ U.d := by
    have h := U.first_ge
    rw [div_le_iff₀ (by positivity)] at h ⊢
    apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
    rw [mul_pow, sq_sqrt (by positivity)]
    linarith
  let f (i : ℕ) := -(4 / √((2 : ℝ) ^ i))
  have step (i : ℕ) : 1 / √((2 : ℝ) ^ i) ≤ f (i + 1) - f i := by
    have h2 := (le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num : (4 / 3 : ℝ) ^ 2 ≤ 2)
    unfold f
    rw [pow_succ, sqrt_mul (by positivity)]
    field_simp
    linarith
  unfold levels
  rcases le_or_gt U.first (last T m + 1) with h | h
  · apply (sum_le_sum (fun i _ => step i)).trans
    rw [sum_Ico_sub f h]
    unfold f
    linarith [show 0 ≤ 4 / √((2 : ℝ) ^ (last T m + 1)) by positivity]
  · rw [Ico_eq_empty_of_le h.le, sum_empty]
    exact hd.le

theorem endpoints_card (hm : 0 < m) (hmt : m < T) :
    T ≤ 2 * (endpoints T m).card := by
  have ht := hm.trans hmt
  have hn : 2 ≤ m * T := (by omega : 2 ≤ T).trans (Nat.le_mul_of_pos_left _ hm)
  have high : 2 ^ last T m ≤ m * T := by
    have h : √(slots T m) ≤ ((m * T : ℕ) : ℝ) := by
      apply sqrt_le_iff.mpr
      refine ⟨by positivity, ?_⟩
      exact_mod_cast (show slots T m ≤ (m * T) ^ 2 by
        unfold slots
        rw [mul_assoc, sq]
        exact Nat.mul_le_mul_right _ hn)
    exact_mod_cast (last_le ht hm).trans h
  have hs : Ioc (T / 2) T ⊆ endpoints T m := by
    intro t h
    obtain ⟨hl, hu⟩ := mem_Ioc.mp h
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, hu⟩, high.trans ?_⟩
    rw [mul_comm 2 m, mul_assoc]
    exact Nat.mul_le_mul_left m (by omega)
  have hc := card_le_card hs
  rw [Nat.card_Ioc] at hc
  omega

theorem weight_lower (hmt : m < T) (hj : 8 ≤ U.J) {B : Finset ℕ} {H : ℕ → ℝ}
    (hb : ∀ b ∈ B, CallSlot m b) (hH : ∀ b ∈ B, 0 < H b) (hc : B.card ≤ m * T) :
    T * U.J / 800 ≤
      ∑ t ∈ endpoints T m, ∑ i ∈ U.levels, weight (cost m U.J B H t i) := by
  apply total_weight U.hm (by linarith) hb hH hc
  have ht : (T : ℝ) ≤ 2 * (endpoints T m).card := by exact_mod_cast endpoints_card U.hm hmt
  linarith only [mul_le_mul ht (U.levels_card hj) (by linarith) (by positivity)]

end Lemmata.RollingBallRegret.Unknown.LowerUnits
