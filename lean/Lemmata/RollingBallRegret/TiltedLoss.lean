module

public import Lemmata.RollingBallRegret.FlatCore
public import Mathlib.Tactic

/-! The vertical tilt in the oracle lower bound. The ball layer can reduce
the unnormalized horizontal regret by at most a quadratic error. -/

@[expose] public section
namespace Lemmata.RollingBallRegret.Minimax
open scoped RealInnerProductSpace
variable {n : ℕ}

noncomputable def tiltedGradient (L ε : ℝ) (g v : Space n) :=
  (L/Real.sqrt (1+ε^2)) • (ε • g + v)

theorem tilted_norm (g v : Space n) (ε : ℝ) (hg : ‖g‖=1) (hv : ‖v‖=1) (perp : ⟪g,v⟫=0) :
    ‖ε • g+v‖ = Real.sqrt (1+ε^2) := by
  apply (Real.sqrt_eq_iff_eq_sq (by positivity) (norm_nonneg _)).mpr ?_ |>.symm
  rw [norm_add_sq_real,real_inner_smul_left,perp,hv,norm_smul,hg,Real.norm_eq_abs]
  ring_nf; simp

theorem norm_tiltedGradient {L : ℝ} (hL : 0 ≤ L) (ε : ℝ) (g v : Space n)
    (hg : ‖g‖=1) (hv : ‖v‖=1) (perp : ⟪g,v⟫=0) :
    ‖tiltedGradient L ε g v‖ = L := by
  rw [tiltedGradient,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),tilted_norm g v ε hg hv perp]
  exact div_mul_cancel₀ _ (by positivity)

theorem tilt_loss_lower (L ε r : ℝ) (hL : 0 ≤ L) (hr : 0 ≤ r) (g v x a u : Space n)
    (hg : ‖g‖=1) (hv : ‖v‖=1) (perp : ⟪g,v⟫=0) (flat : ⟪v,a-u⟫=0) (near : ‖x-a‖ ≤ r) :
    (L/Real.sqrt (1+ε^2))*(ε*⟪g,a-u⟫-r*ε^2/2) ≤
      ⟪tiltedGradient L ε g v,x-(u-r • v)⟫ := by
  let d := ε • g + v
  let k := Real.sqrt (1+ε^2)
  have hk : 0 ≤ k := Real.sqrt_nonneg _
  have norm : ‖d‖=k := tilted_norm g v ε hg hv perp
  have loss := (real_inner_le_norm d (-(x-a))).trans
    (by rw [norm,norm_neg]; exact mul_le_mul_of_nonneg_left near hk : ‖d‖*‖-(x-a)‖ ≤ k*r)
  rw [inner_neg_right] at loss
  have hs : k ≤ 1+ε^2/2 := by
    have := Real.sq_sqrt (by positivity : 0 ≤ 1+ε^2)
    nlinarith only [this,sq_nonneg (k-1),show k=Real.sqrt (1+ε^2) from rfl]
  rw [tiltedGradient,real_inner_smul_left]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  change _ ≤ ⟪d,x-(u-r • v)⟫
  rw [show x-(u-r • v)=(x-a)+(a-u)+r • v by abel,inner_add_right,inner_add_right,real_inner_smul_right]
  have dv : ⟪d,v⟫=1 := by simp [d,inner_add_left,real_inner_smul_left,perp,hv]
  have dg : ⟪d,a-u⟫=ε*⟪g,a-u⟫ := by simp [d,inner_add_left,real_inner_smul_left,flat]
  rw [dv,dg]; nlinarith only [loss,mul_le_mul_of_nonneg_right hs hr]

theorem optimize_tilt {s r : ℝ} (hs : 0 ≤ s) (hr : 0 < r) :
    let ε := min 1 (s/r)
    min s (s^2/r)/(2*Real.sqrt 2) ≤ (ε*s-r*ε^2/2)/Real.sqrt (1+ε^2) := by
  let ε := min 1 (s/r)
  have hε : 0 ≤ ε := le_min (by norm_num) (div_nonneg hs hr.le)
  have e1 : ε ≤ 1 := min_le_left ..
  have htop : min s (s^2/r)/2 ≤ ε*s-r*ε^2/2 := by
    by_cases h : s ≤ r
    · have hε' : ε=s/r := min_eq_right ((div_le_one hr).mpr h)
      rw [hε']
      apply (div_le_div_of_nonneg_right (min_le_right ..) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
      field_simp; ring
    · rw [show ε=1 from min_eq_left ((one_le_div hr).mpr (le_of_not_ge h))]
      have := min_le_left s (s^2/r)
      linarith
  have he2 : ε^2 ≤ 1 := by simpa using pow_le_pow_left₀ hε e1 2
  have den : Real.sqrt (1+ε^2) ≤ Real.sqrt 2 := Real.sqrt_le_sqrt (by linarith)
  change _ ≤ (ε*s-r*ε^2/2)/Real.sqrt (1+ε^2)
  rw [← div_div]
  refine (div_le_div_of_nonneg_left (by positivity [le_min hs (div_nonneg (sq_nonneg s) hr.le)] )
    (by positivity) den).trans ?_
  exact div_le_div_of_nonneg_right htop (Real.sqrt_nonneg _)

end Lemmata.RollingBallRegret.Minimax
