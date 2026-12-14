module

public import Lemmata.LinearOracleStronglyConvex.Proof.Defs
public import Mathlib.Tactic

/-! Ball-convention strong convexity (`Curved`) of closed unit balls, intersections and dilations
(`lem:averages`, first part), and support points obtained from a tangent unit ball. -/

@[expose] public section
open scoped InnerProductSpace Pointwise
namespace Lemmata.LinearOracleStronglyConvex.Proof
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `‖(1-θ)a+θb‖² = (1-θ)‖a‖²+θ‖b‖²-θ(1-θ)‖a-b‖²`. -/
lemma norm_sq_convex_comb (a b : E) (θ : ℝ) :
    ‖(1-θ) • a + θ • b‖^2 = (1-θ)*‖a‖^2 + θ*‖b‖^2 - θ*(1-θ)*‖a-b‖^2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_comm a b]
  ring

/-- Closed unit balls are `1`-strongly convex in the ball convention (`lem:averages`). -/
theorem closedBall_one_curved (c : E) : Curved (Metric.closedBall c 1) 1 := by
  intro x hx z hz θ hθ v hv
  rw [Metric.mem_closedBall, dist_eq_norm] at hx hz hv ⊢
  have hθ0 := hθ.1; have hθ1 := hθ.2
  set m := (1-θ) • x + θ • z
  set r := 1/2*θ*(1-θ)*‖x-z‖^2
  have hm : m - c = (1-θ) • (x - c) + θ • (z - c) := by
    simp only [m]; module
  have hxz : ‖x - z‖ ≤ 2 := by
    calc ‖x - z‖ = ‖(x - c) - (z - c)‖ := by congr 1; abel
      _ ≤ ‖x - c‖ + ‖z - c‖ := norm_sub_le _ _
      _ ≤ 2 := by linarith
  have hθθ : θ*(1-θ) ≤ 1/4 := by nlinarith [sq_nonneg (θ - 1/2)]
  have hr0 : 0 ≤ r := by simp only [r]; positivity [mul_nonneg hθ0 (sub_nonneg.2 hθ1)]
  have hr1 : r ≤ 1/2 := by
    have : ‖x - z‖^2 ≤ 4 := by nlinarith [norm_nonneg (x - z)]
    simp only [r]; nlinarith [mul_nonneg hθ0 (sub_nonneg.2 hθ1), sq_nonneg ‖x - z‖]
  have hms : ‖m - c‖^2 ≤ 1 - 2*r := by
    rw [hm, norm_sq_convex_comb]
    have hdiff : (x - c) - (z - c) = x - z := by abel
    rw [hdiff]
    have h1 : ‖x - c‖^2 ≤ 1 := by nlinarith [norm_nonneg (x - c)]
    have h2 : ‖z - c‖^2 ≤ 1 := by nlinarith [norm_nonneg (z - c)]
    simp only [r]
    nlinarith [mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hθ1), mul_le_mul_of_nonneg_left h2 hθ0]
  have hm1 : ‖m - c‖ ≤ 1 - r := by
    have h0 : 0 ≤ 1 - r := by linarith
    nlinarith [norm_nonneg (m - c), sq_nonneg r]
  calc ‖v - c‖ = ‖(v - m) + (m - c)‖ := by congr 1; abel
    _ ≤ ‖v - m‖ + ‖m - c‖ := norm_add_le _ _
    _ ≤ r + (1 - r) := add_le_add (by simpa [m, r] using hv) hm1
    _ = 1 := by ring

/-- Intersections of `α`-strongly convex sets are `α`-strongly convex. -/
theorem curved_iInter {ι : Sort*} {S : ι → Set E} {α : ℝ} (h : ∀ i, Curved (S i) α) :
    Curved (⋂ i, S i) α := by
  intro x hx z hz θ hθ
  exact Set.subset_iInter fun i => h i x (Set.mem_iInter.1 hx i) z (Set.mem_iInter.1 hz i) θ hθ

/-- Scaling by `R > 0` divides the strong convexity constant by `R`. -/
theorem curved_smul {S : Set E} {α R : ℝ} (hR : 0 < R) (h : Curved S α) :
    Curved (R • S) (α / R) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨z, hz, rfl⟩ θ hθ v hv
  refine ⟨R⁻¹ • v, ?_, by simp [smul_smul, hR.ne']⟩
  apply h x hx z hz θ hθ
  rw [Metric.mem_closedBall, dist_eq_norm] at hv ⊢
  have e1 : R⁻¹ • ((1-θ) • (R • x)) = (1-θ) • x := by
    rw [smul_comm R⁻¹ (1-θ), smul_smul R⁻¹ R, inv_mul_cancel₀ hR.ne', one_smul]
  have e2 : R⁻¹ • (θ • (R • z)) = θ • z := by
    rw [smul_comm R⁻¹ θ, smul_smul R⁻¹ R, inv_mul_cancel₀ hR.ne', one_smul]
  have hv' : R⁻¹ • v - ((1-θ) • x + θ • z) = R⁻¹ • (v - ((1-θ) • (R • x) + θ • (R • z))) := by
    rw [smul_sub, smul_add, e1, e2]
  rw [hv', norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hR)]
  have hxz : R • x - R • z = R • (x - z) := by rw [smul_sub]
  rw [hxz, norm_smul, Real.norm_eq_abs, abs_of_pos hR] at hv
  calc R⁻¹ * ‖v - ((1-θ) • (R • x) + θ • (R • z))‖
      ≤ R⁻¹ * (α / R / 2 * θ * (1 - θ) * (R * ‖x - z‖)^2) :=
        mul_le_mul_of_nonneg_left hv (inv_nonneg.2 hR.le)
    _ = α / 2 * θ * (1 - θ) * ‖x - z‖^2 := by field_simp

/-- A boundary point of a unit ball containing `S` supports `S` in the outward direction. -/
theorem supports_of_ball {S : Set E} {c p n : E} (hS : S ⊆ Metric.closedBall c 1)
    (hp : p ∈ S) (hpn : p - c = n) (hn : ‖n‖ = 1) : Supports S n p := by
  refine ⟨hp, fun z hz => ?_⟩
  have hz1 : ‖z - c‖ ≤ 1 := by simpa [dist_eq_norm] using hS hz
  have h1 : ⟪n, z - c⟫_ℝ ≤ 1 := (real_inner_le_norm _ _).trans (by rw [hn, one_mul]; exact hz1)
  have h2 : ⟪n, p - c⟫_ℝ = 1 := by rw [hpn, real_inner_self_eq_norm_sq, hn]; norm_num
  rw [inner_sub_right] at h1 h2
  linarith


lemma supports_smul {S : Set E} {n y : E} {R : ℝ} (hR : 0 ≤ R) (h : Supports S n y) :
    Supports (R • S) n (R • y) := by
  refine ⟨Set.smul_mem_smul_set h.1, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  simp only [real_inner_smul_right]
  exact mul_le_mul_of_nonneg_left (h.2 z hz) hR

end Lemmata.LinearOracleStronglyConvex.Proof
