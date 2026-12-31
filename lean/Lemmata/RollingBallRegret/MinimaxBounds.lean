module

public import Lemmata.RollingBallRegret.PlanarLower
public import Lemmata.RollingBallRegret.LowerComparison

/-! Unconditional minimax bounds and the parameter region where the
quadratic branch is already dominated by the fixed planar lower bound. -/

@[expose] public section
namespace Lemmata.RollingBallRegret.Minimax
variable {T m : ℕ} {D L r : ℝ}

theorem baseline_and_upper (hT : 0 < T) (hm : 0 < m) (hL : 0 < L) (hr : 0 < r)
    (hd : 2*r ≤ D) : L*D*Real.sqrt T/(2*Real.sqrt 3) ≤ value T m D L r ∧
      value T m D L r ≤ 72*rate D L r T m := by
  let B := {b : ℝ | Achievable T m D L r b}
  have top : 72*rate D L r T m ∈ B := achievable_upper T m hT hm D L r hL hr hd
  have lower (x : ℝ) (hx : x ∈ B) := planar_lower hd hr.le hL.le hT hx
  exact ⟨le_csInf ⟨_,top⟩ lower,csInf_le ⟨_,lower⟩ top⟩

theorem two_sided_of_small_quadratic (hT : 0 < T) (hm : 0 < m) (hL : 0 < L)
    (hr : 0 < r) (hd : 2*r ≤ D) (small : (D-2*r)^2 ≤ r*D*Real.sqrt m) :
    rate D L r T m/(4*Real.sqrt 3) ≤ value T m D L r ∧
      value T m D L r ≤ 72*rate D L r T m := by
  obtain ⟨lower,upper⟩ := baseline_and_upper hT hm hL hr hd
  have mpos : 0 < Real.sqrt m := Real.sqrt_pos.mpr (by exact_mod_cast hm)
  have first : (D-2*r)^2/r ≤ D*Real.sqrt m := (div_le_iff₀ hr).mpr (by linarith)
  have quad : (D-2*r)^2/r * Real.sqrt ((T:ℝ)/m) ≤ D*Real.sqrt T := by
    rw [Real.sqrt_div (by positivity)]
    apply (mul_le_mul_of_nonneg_right first (div_nonneg (Real.sqrt_nonneg _) mpos.le)).trans_eq
    field_simp
  have h := (min_le_right ((D-2*r)*(T:ℝ)^(3/4:ℝ)*(m:ℝ)^(-(1/4:ℝ))) _).trans quad
  have bound : rate D L r T m ≤ 2*(L*D*Real.sqrt T) := by
    unfold rate; nlinarith only [mul_le_mul_of_nonneg_left h hL.le]
  refine ⟨le_trans ?_ lower,upper⟩
  calc _ ≤ (2*(L*D*Real.sqrt T))/(4*Real.sqrt 3) := by gcongr
       _ = _ := by ring

end Lemmata.RollingBallRegret.Minimax
