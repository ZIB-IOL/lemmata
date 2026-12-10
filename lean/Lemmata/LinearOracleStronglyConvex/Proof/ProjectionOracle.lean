module

public import Lemmata.LinearOracleStronglyConvex.Proof.SlidingRun
public import Mathlib.Tactic

@[expose] public section
namespace Lemmata.LinearOracleStronglyConvex.Proof
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Black-box inexact projected gradient. The caller supplies feasible outputs with a
projection *objective gap*, not a distance-to-projection or a hypothesis on the outer error.
The projection oracle's internal cost does not appear. Any feasible comparator is allowed. -/
theorem projection_oracle_rate [CompleteSpace E] {S : Set E} (hc : Convex ℝ S)
    (f : E → ℝ) (g : E → E) {L μ : ℝ} (hμ : 0<μ) (hL : μ≤L)
    (hg : ∀ x, HasGradientAt f (g x) x) (hLip : ∀ x z, ‖g x-g z‖ ≤ L*‖x-z‖)
    (hlower : ∀ x z, model f g μ x z ≤ f z) (x : ℕ → E) (hx : ∀ k, x k∈S)
    (δ : ℕ → ℝ) (hproj : ∀ k v, v∈S → qval (x k-L⁻¹ • g (x k)) (x (k+1)) ≤
      qval (x k-L⁻¹ • g (x k)) v+δ k) {v : E} (hv : v∈S) (K : ℕ) :
    let ρ := 1-μ/L
    f (x K)-f v ≤ ρ^K*(f (x 0)-f v)+L*∑ j ∈ Finset.range K, ρ^(K-1-j)*δ j := by
  let ρ := 1-μ/L; have hLp := hμ.trans_le hL
  have hr : 0≤ρ := sub_nonneg.mpr ((div_le_one hLp).2 hL)
  have step (k : ℕ) : f (x (k+1))-f v ≤ ρ*(f (x k)-f v)+L*δ k := by
    obtain ⟨z,hz,hm⟩ := model_contract hμ hL hc (fun a _ b _ => hlower a b) (hx k) hv
    have he : model f g L (x k) (x (k+1)) ≤ model f g L (x k) z+L*δ k := by
      rw [model_shift f g hLp,model_shift f g hLp]
      linarith only [mul_le_mul_of_nonneg_left (hproj k z hz) hLp.le]
    have hu := smooth_model f g hg hLip (x k) (x (k+1))
    dsimp [ρ]; nlinarith only [he,hm,hu]
  change f (x K)-f v ≤ ρ^K*(f (x 0)-f v)+L*∑ j ∈ Finset.range K, ρ^(K-1-j)*δ j
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ]; simp only [Nat.add_sub_cancel,Nat.sub_self,pow_zero,one_mul]
    have hsum : (∑ j ∈ Finset.range K, ρ^(K-j)*δ j)=ρ*∑ j ∈ Finset.range K, ρ^(K-1-j)*δ j := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j hj
      have hlt := Finset.mem_range.mp hj
      rw [show K-j=(K-1-j)+1 by omega,pow_succ]; ring
    rw [hsum,pow_succ]; nlinarith only [step K,mul_le_mul_of_nonneg_left ih hr]
end Lemmata.LinearOracleStronglyConvex.Proof
