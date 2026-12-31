module

public import Lemmata.RollingBallRegret.Known.Average
public import Mathlib.Tactic

/-! Known-radius unique minimizers. Choose the better of the two finite
laws using the public parameters alone. The linear loss law is fixed
before the randomized strategy. -/

@[expose] public section
namespace Lemmata.RollingBallRegret.Known
open Minimax Real
variable {T m : ℕ} {D L r : ℝ}

theorem max_comparison :
    ∃ c : ℝ, 0 < c ∧ ∀ T m : ℕ, 0 < T → 0 < m → ∀ D L r : ℝ,
      0 < L → 0 < r → 2*r ≤ D →
      c * rate D L r T m ≤ max (L*D*√T/(2*√3)) (hardnessBound D L r T m) := by
  let c := (23/100:ℝ)/√5
  let k := (2*√3)⁻¹
  have cp : 0 < c := by unfold c; positivity
  have cl : c ≤ 1 := (div_le_iff₀ (by positivity)).mpr
    (by nlinarith [sq_sqrt (by norm_num : (0:ℝ)≤5),sqrt_nonneg 5])
  have kp : 0 < k := by unfold k; positivity
  refine ⟨min k (c^2/(2*√2))/2, by positivity [lt_min kp (by positivity : 0 < c^2/(2*√2))],?_⟩
  intro T m ht hm D L r hL hr hd
  let B := L*D*√T/(2*√3)
  let H := hardnessBound D L r T m
  apply (lower_comparison (W := max B H) ht hm hL.le hr hd cp cl kp ?_ (le_max_right B H)).2
  simpa only [k,B,div_eq_mul_inv,mul_comm (2*√3)⁻¹] using le_max_left B H

theorem lower :
    ∃ c : ℝ, 0 < c ∧ ∀ T m : ℕ, 0 < T → 0 < m → ∀ D L r : ℝ,
      0 < L → 0 < r → 2*r ≤ D → LowerAt T m D L r (c * rate D L r T m) := by
  obtain ⟨c,hc,h⟩ := max_comparison
  refine ⟨c,hc,?_⟩
  intro T m ht hm D L r hL hr hd
  let B := L*D*√T/(2*√3)
  let H := hardnessBound D L r T m
  have floor := baseline m ht hL.le hr hd
  have law : LowerAt T m D L r (max B H) := by
    rcases le_or_gt H B with he | he
    · rw [max_eq_left he]
      exact floor
    rw [max_eq_right he.le]
    apply oracle_lower T m hL hr
    apply hd.lt_of_ne
    intro eq
    have hz : H = 0 := by simp [H,hardnessBound,hardnessScale,eq.symm]
    have hD : 0 < D := by linarith
    have hb : 0 < B := by unfold B; positivity
    linarith
  exact law.mono (h T m ht hm D L r hL hr hd)

theorem rate_eq (ht : 0 < T) (hm : 0 < m) (D L r : ℝ) :
    rate D L r T m =
      let s := (D-2*r)*((m:ℝ)*T)^(-(1/4:ℝ))
      L*(D*√T + T*min s (s^2/r)) := by
  have ht' : 0 < (T:ℝ) := by exact_mod_cast ht
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  let q := ((T:ℝ)*m)^(-(1/4:ℝ))
  have he1 : (T:ℝ)*q = (T:ℝ)^(3/4:ℝ)*(m:ℝ)^(-(1/4:ℝ)) := by
    unfold q
    rw [mul_rpow ht'.le hm'.le,← mul_assoc,← rpow_one_add' ht'.le (by norm_num : 1 + (-(1/4:ℝ)) ≠ 0)]
    norm_num
  have he2 : (T:ℝ)*q^2 = √((T:ℝ)/m) := by
    unfold q
    rw [← rpow_mul_natCast (mul_nonneg ht'.le hm'.le),show (-(1/4:ℝ))*(2:ℕ) = -(1/2:ℝ) by norm_num,
      mul_rpow ht'.le hm'.le,← mul_assoc,← rpow_one_add' ht'.le (by norm_num : 1 + (-(1/2:ℝ)) ≠ 0),
      sqrt_div ht'.le,sqrt_eq_rpow,sqrt_eq_rpow,rpow_neg hm'.le,div_eq_mul_inv]
    norm_num [div_eq_mul_inv]
  dsimp only [rate]
  rw [mul_comm (m:ℝ) (T:ℝ), mul_min_of_nonneg _ _ ht'.le, ← he2,
    mul_assoc (D - 2*r) ((T:ℝ)^(3/4:ℝ)), ← he1]
  unfold q
  congr 3 <;> ring

/-- The preprint formula, with exact diameter and maximum rolling
radius, unique minimizers, and oblivious linear losses. -/
theorem lower_explicit :
    ∃ c : ℝ, 0 < c ∧ ∀ T m : ℕ, 0 < T → 0 < m → ∀ D L r : ℝ,
      0 < L → 0 < r → 2*r ≤ D →
      let s := (D-2*r)*((m:ℝ)*T)^(-(1/4:ℝ))
      LowerAt T m D L r (c * (L*(D*√T + T*min s (s^2/r)))) := by
  obtain ⟨c,hc,law⟩ := lower
  refine ⟨c,hc,?_⟩
  intro T m ht hm D L r hL hr hd
  simpa only [rate_eq ht hm] using law T m ht hm D L r hL hr hd

end Lemmata.RollingBallRegret.Known
