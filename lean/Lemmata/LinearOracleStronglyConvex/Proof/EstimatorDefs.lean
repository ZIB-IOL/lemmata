module

public import Lemmata.DistributionalLowerBounds.Proof.UnconditionalController

@[expose] public section

namespace Lemmata.LinearOracleStronglyConvex.Proof
open Lemmata.DistributionalLowerBounds.Proof
/-- Half squared horizontal estimation error. No membership in the base set is required. -/
noncomputable def halfMSE {d : ℕ} (rho : ℝ) (π : Equiv.Perm (Fin d)) (y : Fin d → ℝ) :=
  (1/2:ℝ) * ∑ i, (y i - optimizerPoint rho (hardTopWeight d) (permutedHardWeight d π) i)^2
end Lemmata.LinearOracleStronglyConvex.Proof
