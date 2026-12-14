module

public import Lemmata.LinearOracleStronglyConvex.Proof.Defs
public import Mathlib.Tactic

@[expose] public section
open scoped InnerProductSpace
namespace Lemmata.LinearOracleStronglyConvex.Proof
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Eq. (support-ball), derived from the ball-inclusion definition. -/
theorem support_inequality {S : Set E} {α : ℝ} (ha : 0 < α) (hS : Curved S α)
    {n x z : E} (hn : ‖n‖ = 1) (hx : Supports S n x) (hz : z ∈ S) :
    α / 2 * ‖x-z‖^2 ≤ ⟪n,x-z⟫_ℝ := by
  let A := α/2 * ‖x-z‖^2
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have key (θ : ℝ) (hθ : 0 < θ) (h1 : θ ≤ 1) : (1-θ)*A ≤ ⟪n,x-z⟫_ℝ := by
    let m := (1-θ) • x + θ • z
    let r := α/2*θ*(1-θ)*‖x-z‖^2
    have hr : 0 ≤ r := by dsimp [r]; positivity [sub_nonneg.mpr h1]
    have hmem : m + r • n ∈ Metric.closedBall m r := by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, hn,
        Real.norm_eq_abs, abs_of_nonneg hr, mul_one]
    have hs := hx.2 _ (hS x hx.1 z hz θ ⟨hθ.le,h1⟩ hmem)
    simp only [m, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hn,
      one_pow, mul_one] at hs
    rw [inner_sub_right]
    apply (mul_le_mul_iff_right₀ hθ).mp
    dsimp [r, A] at *
    linarith only [hs]
  change A ≤ _
  by_contra! h
  let θ := min 1 ((A-⟪n,x-z⟫_ℝ)/(2*(A+1)))
  have hθ : 0 < θ := lt_min zero_lt_one (div_pos (by linarith) (by linarith))
  have hθ' := (le_div_iff₀ (by linarith : 0 < 2*(A+1))).mp
    (min_le_right (1:ℝ) ((A-⟪n,x-z⟫_ℝ)/(2*(A+1))))
  change θ * _ ≤ _ at hθ'
  have hh := key θ hθ (min_le_left ..)
  nlinarith [mul_nonneg hθ.le hA]

/-- Unit-normal version of the support oracle Lipschitz estimate. -/
theorem support_lipschitz {S : Set E} {α : ℝ} (ha : 0 < α) (hS : Curved S α)
    {p q x z : E} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (hx : Supports S p x) (hz : Supports S q z) : α*‖x-z‖ ≤ ‖p-q‖ := by
  have h₁ := support_inequality ha hS hp hx hz.1
  have h₂ := support_inequality ha hS hq hz hx.1
  rw [norm_sub_rev z x, ← neg_sub x z, inner_neg_right] at h₂
  have h₃ := real_inner_le_norm (p-q) (x-z)
  rw [inner_sub_left] at h₃
  rcases eq_or_lt_of_le (norm_nonneg (x-z)) with h|h
  · rw [← h, mul_zero]; exact norm_nonneg _
  apply (mul_le_mul_iff_left₀ h).mp
  nlinarith only [h₁,h₂,h₃]

/-- The inball constructed by the two first oracle answers (lem:inball).
A diametral pair is supplied; compactness is used only to get that pair. -/
theorem two_atom_inball {S : Set E} {α D : ℝ} (ha : 0 < α) (hS : Curved S α)
    {x z n a b : E} (hx : x ∈ S) (hz : z ∈ S) (hD : ‖x-z‖ = D)
    (hn : ‖n‖ = 1) (hmax : Supports S n a) (hmin : Supports S (-n) b) :
    Metric.closedBall ((1/2:ℝ) • a + (1/2:ℝ) • b) (α*‖a-b‖^2/8) ⊆ S ∧
      α^3*D^4/128 ≤ α*‖a-b‖^2/8 := by
  have halfball (u v : E) (hu : u ∈ S) (hv : v ∈ S) :
      Metric.closedBall ((1/2:ℝ) • u + (1/2:ℝ) • v) (α*‖u-v‖^2/8) ⊆ S := by
    have h := hS u hu v hv (1/2) (by constructor <;> norm_num)
    norm_num at h
    convert h using 2; ring
  refine ⟨halfball a b hmax.1 hmin.1, ?_⟩
  let m := (1/2:ℝ) • x + (1/2:ℝ) • z
  let r := α*D^2/8
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hb : Metric.closedBall m r ⊆ S := by simpa [m,r,hD] using halfball x z hx hz
  have hm (v : E) (hv : ‖v‖=1) : m+r • v ∈ S := by
    apply hb
    simp [Metric.mem_closedBall, dist_eq_norm, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr,hv]
  have h₁ := hmax.2 _ (hm n hn)
  have h₂ := hmin.2 _ (hm (-n) (by simpa using hn))
  simp only [inner_neg_left, inner_add_right, real_inner_smul_right, inner_neg_right,
    real_inner_self_eq_norm_sq,hn,one_pow,mul_one,mul_neg] at h₁ h₂
  have h₃ := real_inner_le_norm n (a-b)
  rw [inner_sub_right, hn, one_mul] at h₃
  have hh : 2*r ≤ ‖a-b‖ := by linarith
  have hh' := (sq_le_sq₀ (by positivity : 0 ≤ 2*r) (norm_nonneg _)).2 hh
  dsimp [r] at hh'
  nlinarith only [mul_le_mul_of_nonneg_left hh' ha.le]
end Lemmata.LinearOracleStronglyConvex.Proof
