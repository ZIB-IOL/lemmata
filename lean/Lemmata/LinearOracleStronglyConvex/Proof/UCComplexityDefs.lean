module

public import Lemmata.LinearOracleStronglyConvex.Proof.ComplexityDefs
public import Lemmata.LinearOracleStronglyConvex.Proof.UCDefs
public import Lemmata.FrankWolfe.Defs

@[expose] public section

/-! Definitions for the oracle complexity on uniformly convex sets (statements only): the instance
class of `cor:uc` and the two constants of its rate. The complexity `V_T` (`VTrand`, `VTdet`) and
`callsFor` are those of `ComplexityDefs`, applied to this class. -/

namespace Lemmata.LinearOracleStronglyConvex.Proof
open scoped InnerProductSpace
open Lemmata.FrankWolfe (IsUniformlyConvexSet)

/-- The class of `cor:uc`: as `Admissible`, with `(α, q)`-uniform convexity (Lemmata's
`IsUniformlyConvexSet`; `q = 2` is `2α`-strong convexity) in place of strong convexity. `L`, `μ`
and `α` are bounds, and `D` is the diameter. -/
def UCAdmissible (L μ α q D : ℝ) {n : ℕ} (I : Inst n) : Prop :=
  (∀ x, HasGradientAt I.f (I.g x) x) ∧ (∀ x z, ‖I.g x - I.g z‖ ≤ L * ‖x - z‖) ∧
  (∀ x z, model I.f I.g μ x z ≤ I.f z) ∧ IsCompact I.S ∧ Convex ℝ I.S ∧
  IsUniformlyConvexSet I.S α q ∧ Metric.diam I.S = D ∧
  (∀ p, I.lmo p ∈ I.S ∧ ∀ z ∈ I.S, ⟪p, I.lmo p⟫_ℝ ≤ ⟪p, z⟫_ℝ) ∧ I.xin ∈ I.S

/-- The constant of the lower bound in `cor:uc`, a function of `q` and `β = αD^{q-1}`:
`min{β^{2/(q-1)}/(768·128), 128^{-p} (2^{2q+4}·192^{q-2})^{-1/(q-1)}}/36864`, `p = (q+2)/(q-1)`.
The first argument is the first term of `eq:uc-lower` at `T = 0`, the second its second term; so
this is the largest constant `c` with `c L α^{-2/(q-1)} (T+1)^{-p} ≤` `eq:uc-lower` for all `T`. -/
noncomputable def ucLowConst (q β : ℝ) : ℝ :=
  min (β ^ (2 / (q - 1)) / (768 * 128))
    ((128:ℝ) ^ (-((q + 2) / (q - 1))) *
      ((2:ℝ) ^ (2 * q + 4) * 192 ^ (q - 2)) ^ (-1 / (q - 1))) / 36864

/-- The constant of the upper bound in `cor:uc`, a function of `q`, `κ` and `β = αD^{q-1}`:
`β^{2/(q-1)} (32p + 2C)^p κ^{p+1}` with `p = (q+2)/(q-1)` and `C = ucUpperK q β 1`, the constant
of `uc_upper_bound` (which depends on `α` and `D` only through `β`). -/
noncomputable def ucUpConst (q κ β : ℝ) : ℝ :=
  β ^ (2 / (q - 1)) * (32 * ((q + 2) / (q - 1)) + 2 * ucUpperK q β 1) ^ ((q + 2) / (q - 1)) *
    κ ^ ((q + 2) / (q - 1) + 1)

end Lemmata.LinearOracleStronglyConvex.Proof
