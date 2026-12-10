module

public import Lemmata.LinearOracleStronglyConvex.Proof.Defs
public import Mathlib.Tactic

@[expose] public section
namespace Lemmata.LinearOracleStronglyConvex.Proof
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The inexact projected-gradient contraction, including derivation from the
smooth upper and strongly convex lower models. `hsolve` is the explicit
interface to the inner solver; this theorem does not assert it for Algorithm 2. -/
theorem outer_rate {S : Set E} (hc : Convex ℝ S) (f : E → ℝ) (g : E → E)
    {μ L H : ℝ} (hμ : 0 < μ) (hL : μ ≤ L) (x : ℕ → E) (xs : E)
    (hs : xs ∈ S) (hx : ∀ k, x k ∈ S)
    (hinit : f (x 0)-f xs ≤ H)
    (hlower : ∀ u ∈ S, ∀ v ∈ S, model f g μ u v ≤ f v)
    (hupper : ∀ u ∈ S, ∀ v ∈ S, f v ≤ model f g L u v)
    (hsolve : ∀ k z, z ∈ S → model f g L (x k) (x (k+1)) ≤
      model f g L (x k) z + (μ/L/2)*H*(1-μ/L/2)^k) (k : ℕ) :
    f (x k)-f xs ≤ H*(1-μ/L/2)^k := by
  have hLp := hμ.trans_le hL
  let θ := μ/L
  have hθ : 0 ≤ θ := div_nonneg hμ.le hLp.le
  have h1 : 0 ≤ 1-θ := sub_nonneg.mpr ((div_le_one hLp).2 hL)
  have hcoef : L*θ=μ := by dsimp [θ]; field_simp
  induction k with
  | zero => simpa using hinit
  | succ k ih =>
    let z := (1-θ) • x k + θ • xs
    have hz : z ∈ S := hc (hx k) hs h1 hθ (by ring)
    have hdiff : z-x k = θ • (xs-x k) := by dsimp [z]; module
    have hl := hlower _ (hx k) _ hs
    have hu := hupper _ (hx k) _ (hx (k+1))
    have he := hsolve k z hz
    simp only [model, hdiff, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hθ] at he
    unfold model at hl hu
    change _ ≤ _ + θ/2*H*(1-θ/2)^k at he
    change f (x k)-f xs ≤ H*(1-θ/2)^k at ih
    change f (x (k+1))-f xs ≤ H*(1-θ/2)^(k+1)
    rw [pow_succ]
    nlinarith only [he,hu,mul_le_mul_of_nonneg_left hl hθ,
      mul_le_mul_of_nonneg_right ih h1,
      congrArg (fun v : ℝ => v * θ * ‖xs-x k‖^2) hcoef]

/-- Maximum total inner work for a geometrically increasing per-step budget.
`r=τ^(-1/4)`. No factor `K` is lost when summing the inner costs. -/
theorem geometric_work (cost : ℕ → ℝ) {C r : ℝ} (hr : 1 < r)
    (hc : ∀ k, cost k ≤ C*r^k) (K : ℕ) :
    ∑ k ∈ Finset.range K, cost k ≤ C*(r^K-1)/(r-1) := by
  calc
    _ ≤ ∑ k ∈ Finset.range K, C*r^k := Finset.sum_le_sum (fun i _ => hc i)
    _ = _ := by rw [← Finset.mul_sum, geom_sum_eq (ne_of_gt hr)]; ring

/-- Invert a fixed-parameter fourth-root budget without replacing the actual
error by a fitted power law. Here `u=ε^(1/4)`. -/
theorem invert_fourth_root {T C u gap : ℝ} (hT : 0 < T) (hu : 0 ≤ u)
    (hbudget : T*u ≤ C) (hgap : gap ≤ u^4) : gap ≤ C^4 / T^4 := by
  rw [← div_pow]
  exact hgap.trans (pow_le_pow_left₀ hu ((le_div_iff₀ hT).2 (by simpa [mul_comm] using hbudget)) 4)
end Lemmata.LinearOracleStronglyConvex.Proof
