module

public import Lemmata.RollingBallRegret.Unknown.Units
public import Mathlib.Tactic

/-! Dyadic scales, including levels below one. Only the top scale needs
a natural exponent. The bottom is selected by rounding the *ratio* down. -/

@[expose] public section
namespace Lemmata.RollingBallRegret.Unknown
open Real Finset
variable {T m : ℕ} {U : Units T m}

/-- Smallest nonnegative exponent covering a given amount. -/
theorem round_up (x : ℝ) :
    ∃ e : ℕ, x ≤ 2 ^ e ∧ (e = 0 ∨ (2 : ℝ) ^ e < 2 * x) := by
  obtain ⟨k, _, hk⟩ := exists_nat_pow_near (le_max_left 1 x) (by norm_num : (1 : ℝ) < 2)
  have he : ∃ n : ℕ, x ≤ 2 ^ n := ⟨k + 1, (le_max_right ..).trans hk.le⟩
  refine ⟨Nat.find he, Nat.find_spec he, ?_⟩
  rcases Nat.eq_zero_or_pos (Nat.find he) with h | h
  · exact Or.inl h
  right
  have hlt := lt_of_not_ge (Nat.find_min he (Nat.sub_lt h one_pos))
  rw [← Nat.sub_add_cancel h, pow_succ, mul_comm]
  exact mul_lt_mul_of_pos_left hlt (by norm_num)

structure Grid (U : Units T m) where
  e : ℕ
  d : ℕ
  lower : 2 * (√m * √T) ≤ 2 ^ e * U.J
  upper : 2 ^ e * U.J ≤ 4 * (√m * √T)
  bottom : (2 : ℝ) ^ d ≤ U.a ^ 2 * 2 ^ e
  last : U.a ^ 2 * 2 ^ e < (2 : ℝ) ^ (d + 1)

theorem grid_exists (U : Units T m) : Nonempty (Grid U) := by
  have hj := U.J_pos
  have ha := U.pos
  have hz := fourthRoot_pos U.ht U.hm
  have hjx : U.J ≤ 2 * (U.a * fourthRoot T m) := (logSize_bounds U.floor_le).2
  have hjz : U.J ≤ 2 * (√m * √T) := by
    rw [← root_sq]
    nlinarith [U.upper]
  obtain ⟨e,hl,hu⟩ := round_up (2 * (√m * √T) / U.J)
  rw [div_le_iff₀ hj] at hl
  have hupper : 2 ^ e * U.J ≤ 4 * (√m * √T) := by
    rcases hu with rfl | hu
    · norm_num; linarith
    · rw [← mul_div_assoc, lt_div_iff₀ hj] at hu
      linarith
  have hb : 1 ≤ U.a ^ 2 * 2 ^ e := by
    apply le_of_mul_le_mul_right _ hj
    rw [one_mul, mul_assoc]
    apply le_trans _ (mul_le_mul_of_nonneg_left hl (sq_nonneg _))
    rw [← root_sq]
    nlinarith only [hjx, U.floor_le, sq_nonneg (U.a * fourthRoot T m - 1)]
  obtain ⟨d,hlo,hhi⟩ := exists_nat_pow_near hb (by norm_num : (1 : ℝ) < 2)
  exact ⟨⟨e,d,hl,hupper,hlo,hhi⟩⟩

namespace Grid
variable (G : Grid U)

noncomputable def M := (2 : ℝ) ^ G.e
noncomputable def scale (i : ℕ) := G.M / 2 ^ i
def pairs (i : ℕ) := 2048 * 2 ^ (G.e - i)
def calls (i : ℕ) := 2 * G.pairs i

/-- Level i has mass 2⁻ⁱ. Endpoint zero precedes the top level. -/
noncomputable def mass (i : ℕ) := 1 / (2 : ℝ) ^ i
noncomputable def endpoint (i : ℕ) := 2 * mass i
noncomputable def weight (i : ℕ) := mass i / G.calls i
noncomputable def coeff (i : ℕ) := 64 / (U.a * G.calls i)

theorem M_pos : 0 < G.M := by unfold M; positivity
theorem scale_pos (i : ℕ) : 0 < G.scale i := div_pos G.M_pos (by positivity)
theorem mass_pos (i : ℕ) : 0 < mass i := by unfold mass; positivity
theorem mass_le (i : ℕ) : mass i ≤ 1 :=
  (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))
theorem half (i : ℕ) : G.scale (i + 1) = G.scale i / 2 := by
  rw [scale, scale, pow_succ]
  field_simp

theorem mass_scale (i : ℕ) : mass i = G.scale i / G.M := by
  have := G.M_pos
  unfold mass scale
  field_simp

theorem endpoint_half (i : ℕ) : endpoint i = 2 * endpoint (i + 1) := by
  unfold endpoint mass
  rw [pow_succ]
  field_simp

theorem endpoint_mass (i : ℕ) : endpoint (i + 1) = mass i := by
  rw [← mul_right_inj' (show (2 : ℝ) ≠ 0 by norm_num), ← endpoint_half]
  rfl

theorem final_mass : U.a ^ 2 * endpoint (G.d + 1) ≤ 2 / G.M := by
  rw [endpoint_mass, le_div_iff₀ G.M_pos, mass]
  have h := G.last
  rw [pow_succ _ G.d] at h
  unfold M
  field_simp
  linarith

theorem dyadic_max (e i : ℕ) :
    (2 : ℝ) ^ (e - i) = max 1 (2 ^ e / 2 ^ i : ℝ) := by
  rcases le_total i e with h | h
  · rw [pow_sub₀ _ (by norm_num) h, max_eq_right, div_eq_mul_inv]
    rw [one_le_div (by positivity)]
    exact pow_le_pow_right₀ (by norm_num) h
  · rw [Nat.sub_eq_zero_of_le h, pow_zero, max_eq_left]
    rw [div_le_one (by positivity)]
    exact pow_le_pow_right₀ (by norm_num) h

theorem demand (i : ℕ) : (G.calls i : ℝ) = 4096 * max 1 (G.scale i) := by
  unfold calls pairs scale M
  push_cast
  rw [dyadic_max]
  ring

theorem calls_pos (i : ℕ) : 0 < G.calls i := by unfold calls pairs; positivity

theorem sweep_bounds (i : ℕ) (hi : i ≤ G.d) :
    4096 ≤ (G.calls i : ℝ) ∧ 4096 ≤ U.a ^ 2 * G.calls i := by
  rw [G.demand]
  have h : 1 ≤ U.a ^ 2 * G.scale i := by
    rw [scale, ← mul_div_assoc, one_le_div (by positivity)]
    exact (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hi).trans G.bottom
  constructor
  · linarith [le_max_left (1 : ℝ) (G.scale i)]
  · linarith [mul_le_mul_of_nonneg_left (le_max_right (1 : ℝ) (G.scale i)) (sq_nonneg U.a)]

theorem pair_mass (i : ℕ) : (G.pairs i : ℝ) * (2 * G.weight i) = mass i := by
  have h : (G.calls i : ℝ) ≠ 0 := by exact_mod_cast (G.calls_pos i).ne'
  rw [weight, ← mul_assoc, mul_comm _ (2 : ℝ)]
  have he : (2 : ℝ) * G.pairs i = G.calls i := by simp [calls]
  rw [he, mul_div_cancel₀ _ h]

theorem split (i : ℕ) :
    G.calls i = G.calls (i + 1) ∨ G.calls i = 2 * G.calls (i + 1) := by
  unfold calls pairs
  by_cases h : G.e ≤ i
  · left
    rw [Nat.sub_eq_zero_of_le h, Nat.sub_eq_zero_of_le (by omega : G.e ≤ i + 1)]
  · right
    rw [show G.e - i = G.e - (i + 1) + 1 by omega, pow_succ]
    ring

/-- Each inherited charge is between half and all of the current coefficient. -/
theorem coeff_bounds (i : ℕ) :
    G.coeff (i+1) / 2 ≤ G.coeff i ∧ G.coeff i ≤ G.coeff (i+1) := by
  have := U.pos
  have hp : (0 : ℝ) < G.calls (i+1) := by exact_mod_cast G.calls_pos _
  unfold coeff
  rcases G.split i with h | h <;> rw [h] <;> push_cast <;> constructor <;> field_simp <;> norm_num

theorem levels : (↑(G.d + 1) : ℝ) ≤ 5 * U.J := by
  let X := U.a * fourthRoot T m
  have hx : 1 ≤ X := U.floor_le
  have hj := U.one_le_J
  have hu : (2 : ℝ) ^ G.d ≤ (2 * X) ^ 2 := by
    apply G.bottom.trans
    have he := (le_mul_of_one_le_right (show (0 : ℝ) ≤ 2 ^ G.e by positivity) hj).trans G.upper
    rw [← root_sq] at he
    unfold X
    nlinarith only [mul_le_mul_of_nonneg_left he (sq_nonneg U.a)]
  have hx0 : 0 < X := by linarith
  have h := Real.log_le_log (by positivity) hu
  rw [Real.log_pow, Real.log_pow, Real.log_mul (by norm_num) hx0.ne'] at h
  have h₂ : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have := Real.le_log_one_add_of_nonneg (show (0 : ℝ) ≤ 1 by norm_num)
    norm_num at this
    linarith
  have h₃ := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  have hx' := Real.log_le_log hx0 (show X ≤ 1 + X by linarith)
  change 1 ≤ 1 + Real.log (1 + X) at hj
  change _ ≤ 5 * (1 + Real.log (1 + X))
  push_cast at *
  linarith [mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α := ℝ) G.d)]

theorem geom (d : ℕ) : ∑ i : Fin (d + 1), (2 : ℝ) ^ i.val ≤ 2 * 2 ^ d := by
  rw [Fin.sum_univ_eq_sum_range (fun i => (2 : ℝ) ^ i)]
  have h := geom_sum_mul (2 : ℝ) (d + 1)
  rw [pow_succ] at h
  linarith

noncomputable def volume := ∑ i : Fin (G.d + 1), (G.calls i : ℝ) * 2 ^ i.val

theorem volume_le : G.volume ≤ 114688 * (√m * √T) := by
  have h : G.volume ≤ 4096 * ((↑(G.d + 1) : ℝ) * G.M + 2 * 2 ^ G.d) := by
    calc
      _ ≤ ∑ i : Fin (G.d + 1), 4096 * (G.M + 2 ^ i.val) := by
        refine sum_le_sum fun i _ => ?_
        rw [G.demand, scale, mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        rw [max_mul_of_nonneg _ _ (by positivity), div_mul_cancel₀ _ (by positivity), one_mul]
        exact max_le (le_add_of_nonneg_left G.M_pos.le) (le_add_of_nonneg_right (by positivity))
      _ ≤ _ := by
        rw [← mul_sum, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        gcongr
        exact geom _
  have hb := G.bottom.trans (mul_le_mul_of_nonneg_right U.a_sq G.M_pos.le)
  change (2 : ℝ) ^ G.d ≤ U.J * G.M at hb
  have hn := mul_le_mul_of_nonneg_right G.levels G.M_pos.le
  have hu : G.M * U.J ≤ 4 * (√m * √T) := G.upper
  linarith only [h, hb, hn, hu]

end Grid
end Lemmata.RollingBallRegret.Unknown
