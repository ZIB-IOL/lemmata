module

public import Lemmata.RollingBallRegret.Unknown.Calendar
public import Lemmata.RollingBallRegret.Unknown.Grid
public import Mathlib.Tactic

/-! The block lengths and utilization proof. Round up the demand in ticks,
so the real top length in rounds is twice the selected power of two. -/

@[expose] public section
namespace Lemmata.RollingBallRegret.Unknown
open Real Finset Grid
variable {T m : ℕ} {U : Units T m} {G : Grid U}

structure Plan (G : Grid U) where
  p : ℕ
  covers : G.volume ≤ 2 ^ p * m
  tight : p = 0 ∨ (2 : ℝ) ^ p * m < 2 * G.volume

theorem plan_exists (G : Grid U) : Nonempty (Plan G) := by
  have hm : 0 < (m : ℝ) := by exact_mod_cast U.hm
  obtain ⟨p,h,h'⟩ := round_up (G.volume / m)
  rw [← mul_div_assoc, lt_div_iff₀ hm] at h'
  exact ⟨⟨p, (div_le_iff₀ hm).mp h, h'⟩⟩

namespace Plan
variable (P : Plan G)

noncomputable def H := (2 : ℝ) ^ P.p
theorem H_pos : 0 < P.H := by unfold H; positivity

theorem H_le : P.H ≤ 229376 * √((T : ℝ) / m) := by
  have hm : 0 < (m : ℝ) := by exact_mod_cast U.hm
  rcases P.tight with h | h
  · rw [H, h, pow_zero]
    have hr : 1 ≤ √((T : ℝ) / m) := Real.one_le_sqrt.mpr
      ((one_le_div hm).mpr (by exact_mod_cast U.cap))
    linarith
  apply le_of_mul_le_mul_right _ hm
  rw [Real.sqrt_div (by positivity)]
  have he : 229376 * (√T / √m) * m = 229376 * (√m * √T) := by
    have hs : 0 < √m := by positivity
    field_simp
    rw [Real.sq_sqrt hm.le]
  rw [he]
  exact h.le.trans (by linarith only [G.volume_le])

/-- Real tick count, with both branches of the one-tick cutoff. -/
theorem ticks_eq (i : ℕ) :
    (↑(2 ^ (P.p - i) : ℕ) : ℝ) = max 1 (P.H / 2 ^ i) := by
  push_cast
  exact dyadic_max _ _

def calendar : Calendar (G.d + 1) m where
  ticks i := 2 ^ (P.p - i.val)
  top := 2 ^ P.p
  calls i := G.calls i
  cap := U.hm
  pos _ := by positivity
  divides _ := Nat.pow_dvd_pow _ (Nat.sub_le ..)
  top_pos := by positivity
  chain _ _ h := Nat.pow_dvd_pow _ (Nat.sub_le_sub_left h _)
  load := by
    have hH := P.H_pos
    calc
      _ ≤ ∑ i : Fin (G.d + 1), ((G.calls i : ℝ) * 2 ^ i.val) / (2 * P.H) := by
        refine sum_le_sum fun i _ => ?_
        rw [Nat.cast_mul, P.ticks_eq, Nat.cast_ofNat]
        apply le_trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _)
          (show 0 < 2 * (P.H / 2 ^ i.val) by positivity)
          (mul_le_mul_of_nonneg_left (le_max_right ..) (by norm_num)))
        exact le_of_eq (by field_simp)
      _ ≤ _ := by
        rw [← sum_div, div_le_iff₀ (by positivity)]
        change G.volume ≤ _
        rw [show (m : ℝ) / 2 * (2 * P.H) = P.H * m by ring]
        exact P.covers

theorem block_length (i : Fin (G.d + 1)) :
    (P.calendar.L i : ℝ) = max 2 (P.calendar.N * mass i) := by
  unfold Calendar.L Calendar.N calendar
  dsimp only
  rw [Nat.cast_mul, Nat.cast_mul, P.ticks_eq, Nat.cast_ofNat, mul_max_of_nonneg _ _ (by norm_num)]
  push_cast
  rw [mul_one, mass, H]
  congr 1
  ring

theorem warmup : (↑(3 * P.calendar.N) : ℝ) ≤ 1376256 * √((T : ℝ) / m) := by
  unfold Calendar.N calendar
  dsimp only
  push_cast
  have h := P.H_le
  unfold H at h
  linarith

theorem inverse_mass (G : Grid U) :
    (2 : ℝ) ^ G.d ≤ 4 * √T ∧ 2 ^ G.d ≤ 4 * U.J * √((T : ℝ) / m) := by
  have hj := U.J_pos
  have hm : 0 < √m := Real.sqrt_pos.mpr (by exact_mod_cast U.hm)
  have he : (2 : ℝ) ^ G.d * U.J ≤ 4 * (U.a ^ 2 * √m) * √T := by
    have h₁ := mul_le_mul_of_nonneg_right G.bottom hj.le
    have h₂ := mul_le_mul_of_nonneg_left G.upper (sq_nonneg U.a)
    linarith only [h₁,h₂]
  constructor
  · apply le_of_mul_le_mul_right _ hj
    have h := mul_le_mul_of_nonneg_right U.quadratic (Real.sqrt_nonneg (T : ℝ))
    change U.a ^ 2 * √m * √T ≤ U.J * √T at h
    linarith
  · rw [Real.sqrt_div (by positivity), ← mul_div_assoc, le_div_iff₀ hm]
    apply le_of_mul_le_mul_right _ hj
    have h : (U.a * √m) ^ 2 ≤ U.J ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg U.pos.le hm.le) U.linear 2
    linarith only [mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg (T : ℝ)),
      mul_le_mul_of_nonneg_right he hm.le]

theorem lag_term (i : Fin (G.d + 1)) :
    P.calendar.L i / mass i ≤ 2 * (P.H + 2 ^ i.val) := by
  rw [block_length]
  have hn : (P.calendar.N : ℝ) = 2 * P.H := by simp [Calendar.N, calendar, H]
  rw [hn, div_le_iff₀ (mass_pos _)]
  have h := P.H_pos
  unfold mass
  apply max_le <;> field_simp <;> linarith [show (0 : ℝ) < 2 ^ i.val by positivity]

theorem lag_max (i : Fin (G.d + 1)) :
    P.calendar.L i / mass i ≤ 500000 * √T := by
  have h : √((T : ℝ) / m) ≤ √T := Real.sqrt_le_sqrt
    (div_le_self (by positivity) (by exact_mod_cast U.hm))
  have hi : (2 : ℝ) ^ i.val ≤ 4 * √T :=
    (pow_le_pow_right₀ (by norm_num) (Nat.le_of_lt_succ i.isLt)).trans (inverse_mass (G := G)).1
  linarith [P.lag_term i,P.H_le, Real.sqrt_nonneg (T : ℝ)]

theorem lag_sum :
    ∑ i : Fin (G.d + 1), P.calendar.L i / mass i ≤
      3000000 * U.J * √((T : ℝ) / m) := by
  apply (sum_le_sum (s := univ) (fun i _ => P.lag_term i)).trans
  rw [← mul_sum, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h := mul_le_mul G.levels P.H_le P.H_pos.le
    (mul_nonneg (by norm_num) U.J_pos.le)
  linarith only [h, geom G.d, (inverse_mass (G := G)).2,
    mul_nonneg U.J_pos.le (Real.sqrt_nonneg ((T : ℝ) / m))]

end Plan
end Lemmata.RollingBallRegret.Unknown
