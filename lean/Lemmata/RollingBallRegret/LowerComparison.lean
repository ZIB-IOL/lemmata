module

public import Lemmata.RollingBallRegret.Statement
public import Mathlib.Tactic

/-! Arithmetic in the addendum's comparison with the published lower bounds.
The two hypotheses are lower bounds on the same worst-case regret, so their
hard instances can differ. The external hardness theorems are hypotheses. -/

@[expose] public section
namespace Lemmata.RollingBallRegret

/-- Here `c = 0.23 / √5` in the cited Theorem 4.1 and `k` is the positive
constant from the cited Proposition 4.3. -/
theorem lower_comparison {D L r c k W : ℝ} {T m : ℕ} (hT : 0 < T) (hm : 0 < m)
    (hL : 0 ≤ L) (hr : 0 < r) (hD : 2*r ≤ D) (hc : 0 < c) (hc1 : c ≤ 1) (hk : 0 < k)
    (base : k*(L*D*Real.sqrt T) ≤ W)
    (oracle : let N := m*(T-1)+1
              let s := c*(D-2*r)*(N:ℝ)^(-(1/4:ℝ))
              L*T/(2*Real.sqrt 2)*min s (s^2/r) ≤ W) :
    0 < min k (c^2/(2*Real.sqrt 2))/2 ∧
      (min k (c^2/(2*Real.sqrt 2))/2)*rate D L r T m ≤ W := by
  let Δ := D-2*r
  let N := m*(T-1)+1
  let q := ((T:ℝ)*m)^(-(1/4:ℝ))
  let s := c*Δ*(N:ℝ)^(-(1/4:ℝ))
  let B := Δ*(T:ℝ)^(3/4:ℝ)*(m:ℝ)^(-(1/4:ℝ))
  let C := Δ^2/r*Real.sqrt ((T:ℝ)/m)
  let K := min k (c^2/(2*Real.sqrt 2))
  have hd : 0 ≤ Δ := sub_nonneg.mpr hD
  have hd' : 0 ≤ D := by linarith
  have ht : 0 < (T:ℝ) := by exact_mod_cast hT
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hN : 0 < (N:ℝ) := by dsimp [N]; positivity
  have hNs : N ≤ T*m := by
    have e : T = (T-1)+1 := by omega
    calc N ≤ (T-1)*m+m := by dsimp [N]; rw [Nat.mul_comm m]; omega
         _ = T*m := by rw [← Nat.succ_mul]; exact congrArg (· * m) e.symm
  have hq : q ≤ (N:ℝ)^(-(1/4:ℝ)) := Real.rpow_le_rpow_of_nonpos hN (by exact_mod_cast hNs) (by norm_num)
  have he1 : (T:ℝ)*q = (T:ℝ)^(3/4:ℝ)*(m:ℝ)^(-(1/4:ℝ)) := by
    dsimp [q]; rw [Real.mul_rpow ht.le hm'.le,← mul_assoc,← Real.rpow_one_add' ht.le (by norm_num : 1 + (-(1/4:ℝ)) ≠ 0)]
    norm_num
  have he2 : (T:ℝ)*q^2 = Real.sqrt ((T:ℝ)/m) := by
    dsimp [q]
    rw [← Real.rpow_mul_natCast (mul_nonneg ht.le hm'.le),show (-(1/4:ℝ))*(2:ℕ) = -(1/2:ℝ) by norm_num,
      Real.mul_rpow ht.le hm'.le,← mul_assoc,← Real.rpow_one_add' ht.le (by norm_num : 1 + (-(1/2:ℝ)) ≠ 0),
      Real.sqrt_div ht.le,Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,Real.rpow_neg hm'.le,div_eq_mul_inv]
    norm_num [div_eq_mul_inv]
  have hq0 : 0 ≤ q := by dsimp [q]; positivity
  have hsmall : c*Δ*q ≤ s := mul_le_mul_of_nonneg_left hq (mul_nonneg hc.le hd)
  have h1 : c^2*B ≤ T*s := by
    dsimp only [B]; rw [mul_assoc Δ,← he1]
    nlinarith only [mul_le_mul_of_nonneg_left hsmall ht.le,
      mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hc1) hc.le) hd) (mul_nonneg ht.le hq0)]
  have h2 : c^2*C ≤ T*(s^2/r) := by
    dsimp only [C]; rw [← he2]
    have h := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hsmall 2) hr.le) ht.le
    exact (by ring : c^2*(Δ^2/r*((T:ℝ)*q^2)) = (T:ℝ)*((c*Δ*q)^2/r)) ▸ h
  have hmin : c^2*min B C ≤ T*min s (s^2/r) := by
    rw [mul_min_of_nonneg _ _ (sq_nonneg c),mul_min_of_nonneg _ _ ht.le]
    exact min_le_min h1 h2
  have hden : 0 < 2*Real.sqrt 2 := by positivity
  have hor : (c^2/(2*Real.sqrt 2))*(L*min B C) ≤ W := by
    change L*T/(2*Real.sqrt 2)*min s (s^2/r) ≤ W at oracle
    refine le_trans ?_ oracle
    calc _ = (L/(2*Real.sqrt 2))*(c^2*min B C) := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_left hmin (div_nonneg hL hden.le)
         _ = _ := by ring
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hkb : K*(L*D*Real.sqrt T) ≤ W := (mul_le_mul_of_nonneg_right (min_le_left k (c^2/(2*Real.sqrt 2))) (mul_nonneg (mul_nonneg hL hd') (Real.sqrt_nonneg (T:ℝ)))).trans base
  have hko : K*(L*min B C) ≤ W := (mul_le_mul_of_nonneg_right (min_le_right k (c^2/(2*Real.sqrt 2))) (mul_nonneg hL (le_min hB hC))).trans hor
  refine ⟨div_pos (lt_min hk (div_pos (sq_pos_of_pos hc) hden)) (by norm_num),?_⟩
  change (K/2)*(L*(D*Real.sqrt T+min B C)) ≤ W
  change K*(L*D*Real.sqrt T) ≤ W at hkb
  change K*(L*min B C) ≤ W at hko
  linarith

end Lemmata.RollingBallRegret
