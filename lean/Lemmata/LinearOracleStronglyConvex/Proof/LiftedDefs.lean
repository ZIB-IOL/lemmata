module

public import Lemmata.LinearOracleStronglyConvex.Proof.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Definitions for the lifted hard family of `thm:lower` (Section 5, `eq:body`):
coordinates `y = (x, t, z) ∈ ℝ^d × ℝ × ℝ` with the Euclidean norm, the hidden summand `H_π`,
the public summand `P_a`, the lifted body `K_π = R(ηH_π + (1-η)P_a)`, the common objective and
the outward normal `n_π`. `BaseFacts` collects the inherited facts about the permuted family of
Pokutta (2026) that the lift uses; `HardGeometry` discharges them from Lemmata. -/

@[expose] public section
open scoped InnerProductSpace Pointwise
namespace Lemmata.LinearOracleStronglyConvex.Proof
/-- The space `ℝ^d × ℝ × ℝ` of points `y = (x, t, z)` with the Euclidean norm. -/
abbrev Lifted (d : ℕ) := EuclideanSpace ℝ (Fin d ⊕ Fin 2)
/-- The coordinate `x_i` of `y = (x, t, z)`. -/
def hor {d : ℕ} (y : Lifted d) (i : Fin d) : ℝ := y (Sum.inl i)
/-- The coordinate `t` of `y = (x, t, z)`. -/
def tco {d : ℕ} (y : Lifted d) : ℝ := y (Sum.inr 0)
/-- The coordinate `z` of `y = (x, t, z)`. -/
def zco {d : ℕ} (y : Lifted d) : ℝ := y (Sum.inr 1)
/-- The point `(x, t, z)`. -/
noncomputable def mkL {d : ℕ} (x : Fin d → ℝ) (t z : ℝ) : Lifted d :=
  WithLp.toLp 2 (Sum.elim x ![t, z])

/-! ### The lifted family (`eq:body`) -/

/-- The hidden summand `H_π = {y : ‖y‖² + 2a∑ wᵢ|xᵢ| + 2b|t| ≤ 2a²C²}`. -/
def hiddenSummand {d : ℕ} (w : Fin d → ℝ) (a b C : ℝ) : Set (Lifted d) :=
  {y | ‖y‖ ^ 2 + 2 * a * ∑ i, w i * |hor y i| + 2 * b * |tco y| ≤ 2 * a ^ 2 * C ^ 2}

/-- The public summand `P_a = {y : (‖x‖ + a)² + t² + z² ≤ 1}`. -/
def publicSummand (d : ℕ) (a : ℝ) : Set (Lifted d) :=
  {y | (Real.sqrt (∑ i, hor y i ^ 2) + a) ^ 2 + tco y ^ 2 + zco y ^ 2 ≤ 1}

/-- The lifted body `K_π = R(ηH_π + (1-η)P_a)`. -/
def liftedBody {d : ℕ} (w : Fin d → ℝ) (a b C η R : ℝ) : Set (Lifted d) :=
  R • mixSet η (hiddenSummand w a b C) (publicSummand d a)

/-- The common objective `f(x,t,z) = (L/2)‖x - c𝟏‖² + (μ/2)((t - t_c)² + z²)`, with `c = sM`. -/
noncomputable def liftObjective {d : ℕ} (L μ c tc : ℝ) (y : Lifted d) : ℝ :=
  L / 2 * ∑ i, (hor y i - c) ^ 2 + μ / 2 * ((tco y - tc) ^ 2 + zco y ^ 2)


/-- The common outward normal `n_π = (a q_π, b, 0)` with `q_π = u_π + w^π`. -/
noncomputable def liftNormal {d : ℕ} (u w : Fin d → ℝ) (a b : ℝ) : Lifted d :=
  mkL (fun i => a * (u i + w i)) b 0

/-- The base-family facts used below: nonnegative weights and optimizer, the
normalization `∑ wᵢ² + 2C² = 1`, and the boundary equation of the optimizer. -/
structure BaseFacts {d : ℕ} (w u : Fin d → ℝ) (C : ℝ) : Prop where
  w_nonneg : ∀ i, 0 ≤ w i
  u_nonneg : ∀ i, 0 ≤ u i
  normalization : ∑ i, w i ^ 2 + 2 * C ^ 2 = 1
  boundary : 1 / 2 * ∑ i, u i ^ 2 + ∑ i, w i * u i = C ^ 2


/-- The horizontal block of a lifted point, as a Euclidean vector. -/
noncomputable def horV {d : ℕ} (y : Lifted d) : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (hor y)

end Lemmata.LinearOracleStronglyConvex.Proof
