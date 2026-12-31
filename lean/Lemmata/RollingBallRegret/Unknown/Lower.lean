module

public import Lemmata.RollingBallRegret.Unknown.Conditioning

/-! The distributional lower half of the unknown-radius theorem. -/

@[expose] public section
namespace Lemmata.RollingBallRegret.Unknown

/-- A single finite law per choice of parameters, before the learner.
Each body has exactly the prescribed diameter and maximum rolling radius.
The hard losses are oblivious and the oracle selector is fixed. -/
theorem lower : DistributionalLower :=
  Tree.lower_of_frame Tree.frame_construction

/-- The formula of `upper_explicit`, with the same ball convention.
The dimension constant and regret constant are universal. -/
theorem lower_explicit :
    ∃ c : ℝ, 0 < c ∧ ∃ K : ℕ, ∀ T m : ℕ, 0 < T → 0 < m →
      ∀ D L r : ℝ, 0 < L → 0 < r → 2 * r ≤ D →
        LowerAt T m D L r (K * (m * T) ^ 5) (c * (L * (D * Real.sqrt T +
          (D - 2 * r) ^ 2 / r * Real.sqrt ((T : ℝ) / m) *
          Real.log (1 + r / (D - 2 * r) * ((m : ℝ) * T) ^ (1 / 4 : ℝ))))) := by
  obtain ⟨c, hc, K, law⟩ := lower
  refine ⟨c, hc, K, ?_⟩
  intro T m ht hm D L r hL hr hd
  rw [← rate_eq ht hm hr hd]
  exact law T m ht hm D L r hL hr hd

end Lemmata.RollingBallRegret.Unknown
