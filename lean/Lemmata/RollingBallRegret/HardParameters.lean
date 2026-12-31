module

public import Lemmata.RollingBallRegret.HardnessStatement
public import Mathlib.Tactic

/-! Block count and numerical comparison with the cited constant 0.23/√5. -/

@[expose] public section
namespace Lemmata.RollingBallRegret.Minimax

theorem block_choice (T m : ℕ) {D r : ℝ} (hd : 2*r ≤ D) :
    ∃ k : ℕ, 0 < k ∧ (T-1)*m < k*k ∧
      hardnessScale D r T m ≤ (((D-2*r)/3)/Real.sqrt k)/2 := by
  let N := m*(T-1)+1
  let k := ⌈Real.sqrt N⌉₊
  have n0 : 0 < (N:ℝ) := by dsimp [N]; positivity
  have n1 : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N by dsimp [N]; omega)
  have kpos : 0 < k := Nat.ceil_pos.mpr (Real.sqrt_pos.mpr n0)
  have root := Real.sq_sqrt n0.le
  have lo : Real.sqrt N ≤ (k:ℝ) := Nat.le_ceil _
  have Nle : N ≤ k*k := by
    have sq := mul_le_mul lo lo (Real.sqrt_nonneg _) (by positivity : 0 ≤ (k:ℝ))
    exact_mod_cast (show (N:ℝ) ≤ (k:ℝ)*(k:ℝ) by nlinarith only [root,sq])
  have fits : (T-1)*m < k*k := by rw [Nat.mul_comm]; dsimp [N] at Nle; omega
  have high : (k:ℝ) ≤ 2*Real.sqrt N := by
    have := Nat.ceil_lt_add_one (Real.sqrt_nonneg (N:ℝ))
    have h1 : 1 ≤ Real.sqrt N := by simpa using Real.sqrt_le_sqrt n1
    dsimp only [k]; linarith
  let x := (N:ℝ)^(1/4:ℝ)
  have xp : 0 < x := Real.rpow_pos_of_pos n0 _
  have x2 : x^2 = Real.sqrt N := by
    dsimp [x]; rw [← Real.rpow_mul_natCast n0.le,Real.sqrt_eq_rpow]; norm_num
  have sk := Real.sqrt_pos.mpr (by exact_mod_cast kpos : 0 < (k:ℝ))
  have hs : Real.sqrt k ≤ Real.sqrt 2 * x := by
    apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
    rw [Real.sq_sqrt (by positivity),mul_pow,Real.sq_sqrt (by norm_num),x2]
    exact high
  have h2 : Real.sqrt 2 ≤ 10/7 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  have h5 : 2 ≤ Real.sqrt 5 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  let c := (23/100:ℝ)/Real.sqrt 5
  have cpos : 0 < c := by dsimp [c]; positivity
  have const : 6*c*Real.sqrt 2 ≤ 1 := by
    have cc : c ≤ 23/200 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    nlinarith only [mul_le_mul cc h2 (Real.sqrt_nonneg _) (by norm_num : (0:ℝ)≤23/200)]
  have he : c*x⁻¹ ≤ 1/(6*Real.sqrt k) := by
    rw [← div_eq_mul_inv]
    apply (div_le_div_iff₀ xp (by positivity)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 6*c),
      mul_le_mul_of_nonneg_right const xp.le]
  have h := mul_le_mul_of_nonneg_right he (sub_nonneg.mpr hd)
  refine ⟨k,kpos,fits,?_⟩
  change c*(D-2*r)*(N:ℝ)^(-(1/4:ℝ)) ≤ _
  rw [Real.rpow_neg n0.le]
  change c*(D-2*r)*x⁻¹ ≤ _
  calc _ = c*x⁻¹*(D-2*r) := by ring
       _ ≤ _ := h
       _ = _ := by ring

end Lemmata.RollingBallRegret.Minimax
