module

public import Lemmata.RollingBallRegret.Geometry
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Tactic

/-! The lifted ball target, its linear regret, and relative control of the
support deficit at a delayed gradient sum. -/

@[expose] public section
namespace Lemmata.RollingBallRegret.Unknown.Refresh
open Finset
open scoped RealInnerProductSpace
variable {n : ℕ} {B ρ : ℝ} {G H g : Space n}

abbrev Lift (n : ℕ) := WithLp 2 (Space n × ℝ)

def lifted (B : ℝ) (G : Space n) : Lift n := WithLp.toLp 2 (-G, B)
def axis (g : Space n) : Lift n := WithLp.toLp 2 (g, (0 : ℝ))
noncomputable def target (B : ℝ) (G : Space n) : Lift n := ‖lifted B G‖⁻¹ • lifted B G
noncomputable def ball (B : ℝ) (G : Space n) := (target B G).fst

theorem norm_lifted (B : ℝ) (G : Space n) :
    ‖lifted B G‖ = Real.sqrt (B ^ 2 + ‖G‖ ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg (lifted B G)), WithLp.prod_norm_sq_eq_of_L2]
  simp [lifted, add_comm]

theorem lift_pos (hB : 0 < B) (G : Space n) : 0 < ‖lifted B G‖ := by
  rw [norm_lifted]
  positivity

theorem norm_target (hB : 0 < B) (G : Space n) : ‖target B G‖ = 1 := by
  rw [target, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact inv_mul_cancel₀ (lift_pos hB _).ne'

theorem norm_ball (hB : 0 < B) (G : Space n) : ‖ball B G‖ ≤ 1 :=
  (WithLp.norm_fst_le _ _).trans_eq (norm_target hB G)

theorem lift_eq (hB : 0 < B) (G : Space n) :
    ‖lifted B G‖ • target B G = lifted B G := by
  rw [target, smul_smul, mul_inv_cancel₀ (lift_pos hB _).ne', one_smul]

theorem axis_inner (g : Space n) (x : Lift n) : ⟪axis g,x⟫ = ⟪g,x.fst⟫ := by
  simp [WithLp.prod_inner_apply, axis]

theorem target_step (hB : 0 < B) (G g : Space n) :
    ⟪g,ball B (G + g)⟫ ≤ ‖lifted B G‖ - ‖lifted B (G + g)‖ := by
  have he : lifted B G = lifted B (G + g) + axis g := by
    unfold lifted axis
    rw [← WithLp.toLp_add]
    simp
  have h := real_inner_le_norm (lifted B G) (target B (G + g))
  rw [norm_target hB, mul_one] at h
  have hi : ⟪lifted B (G + g),target B (G + g)⟫ = ‖lifted B (G + g)‖ := by
    conv_lhs => lhs; rw [← lift_eq hB (G + g)]
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, norm_target hB]
    ring
  conv_lhs at h => lhs; rw [he]
  rw [inner_add_left, hi, axis_inner] at h
  unfold ball
  linarith

/-- Linear regret of the ball part at the post-feedback targets. -/
theorem ball_regret (hB : 0 < B) (g : ℕ → Space n) (T : ℕ) {w : Space n} (hw : ‖w‖ ≤ 1) :
    ∑ i ∈ range T, ⟪g i,ball B (∑ j ∈ range (i + 1), g j) - w⟫ ≤ B := by
  let G (t : ℕ) := ∑ j ∈ range t, g j
  have hsum : ∑ i ∈ range T, ⟪g i,ball B (G (i + 1))⟫ ≤
      ‖lifted B (G 0)‖ - ‖lifted B (G T)‖ := by
    rw [← sum_range_sub' (fun i => ‖lifted B (G i)‖) T]
    refine sum_le_sum fun i _ => ?_
    unfold G
    rw [sum_range_succ]
    exact target_step hB _ _
  have h0 : ‖lifted B (G 0)‖ = B := by simp [G, norm_lifted, Real.sqrt_sq hB.le]
  have hend : ‖G T‖ ≤ ‖lifted B (G T)‖ := by
    simpa [lifted] using WithLp.norm_fst_le _ (lifted B (G T))
  have hi := (abs_real_inner_le_norm (G T) w).trans (mul_le_of_le_one_right (norm_nonneg _) hw)
  simp only [inner_sub_right, sum_sub_distrib, ← sum_inner]
  change ∑ i ∈ range T, ⟪g i,ball B (G (i + 1))⟫ - ⟪G T,w⟫ ≤ B
  linarith [(abs_le.mp hi).1]

theorem target_change (hB : 0 < B) (G H : Space n) :
    ‖lifted B G‖ * ‖target B H - target B G‖ ≤ 2 * ‖H - G‖ := by
  have hdist : ‖lifted B H - lifted B G‖ = ‖H - G‖ := by
    rw [lifted, lifted, ← WithLp.toLp_sub]
    rw [show (-H, B) - (-G, B) = (-(H - G), (0 : ℝ)) by ext <;> simp; abel,
      WithLp.norm_toLp_fst, norm_neg]
  have h := norm_sub_le_norm_sub_add_norm_sub (‖lifted B G‖ • target B H)
    (‖lifted B H‖ • target B H) (‖lifted B G‖ • target B G)
  rw [← smul_sub, ← sub_smul, norm_smul, norm_smul, norm_target hB, lift_eq hB,
    lift_eq hB, hdist, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), Real.norm_eq_abs] at h
  have he := abs_norm_sub_norm_le (lifted B G) (lifted B H)
  rw [norm_sub_rev, hdist] at he
  linarith

theorem lifted_room (hB : 0 < B) (hρ : 0 ≤ ρ) (hlag : 512 * ‖H - G‖ ≤ ρ * B) (g : Space n) :
    ‖target B H - target B G‖ ≤ ρ / 256 * ‖target B G - axis g‖ := by
  have h : B ≤ ‖lifted B G‖ * ‖target B G - axis g‖ := by
    have hs := WithLp.norm_snd_le _ (‖lifted B G‖ • (target B G - axis g))
    rw [norm_smul, Real.norm_eq_abs ‖lifted B G‖, abs_of_nonneg (norm_nonneg _)] at hs
    conv_lhs at hs => rw [smul_sub, lift_eq hB]
    simpa [axis, lifted, abs_of_pos hB] using hs
  apply le_of_mul_le_mul_left _ (lift_pos hB G)
  linarith only [target_change hB G H, hlag, mul_le_mul_of_nonneg_left h hρ]

theorem ball_lag (hB : 0 < B) (hρ : 0 ≤ ρ) (hlag : 512 * ‖H - G‖ ≤ ρ * B) :
    ‖ball B G - ball B H‖ ≤ ρ := by
  rw [norm_sub_rev]
  apply (WithLp.norm_fst_le _ (target B H - target B G)).trans
  apply (lifted_room hB hρ hlag 0).trans
  rw [show axis (0 : Space n) = 0 by rfl, sub_zero, norm_target hB]
  linarith

theorem relative_square {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hρ' : ρ ≤ 2) (h : |y - x| ≤ ρ / 256 * x) :
    |y ^ 2 - x ^ 2| ≤ ρ / 64 * x ^ 2 := by
  have hsum : y + x ≤ 4 * x := by
    nlinarith [(abs_le.mp h).2]
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg hy hx)]
  apply (mul_le_mul hsum h (by positivity) (by positivity)).trans
  exact le_of_eq (by ring)

/-- Relative error is controlled even in nearly exposed directions. -/
theorem room (hB : 0 < B) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 2)
    (hlag : 512 * ‖H - G‖ ≤ ρ * B) (hg : ‖g‖ = 1) :
    |(1 - ⟪g,ball B H⟫) - (1 - ⟪g,ball B G⟫)| ≤ ρ / 64 * (1 - ⟪g,ball B G⟫) := by
  have he (V : Space n) : ‖target B V - axis g‖ ^ 2 = 2 * (1 - ⟪g,ball B V⟫) := by
    rw [norm_sub_sq_real, norm_target hB, real_inner_comm, axis_inner,
      show ‖axis g‖ = 1 by simp [axis, WithLp.norm_toLp_fst, hg]]
    unfold ball
    ring
  have h := abs_norm_sub_norm_le (target B H - axis g) (target B G - axis g)
  rw [sub_sub_sub_cancel_right] at h
  have hs := relative_square (norm_nonneg _) (norm_nonneg _) hρ'
    (h.trans (lifted_room hB hρ hlag g))
  rw [he, he, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hs
  linarith

end Lemmata.RollingBallRegret.Unknown.Refresh
