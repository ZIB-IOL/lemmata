module

public import Lemmata.LinearOracleStronglyConvex.Proof.Defs
public import Lemmata.DistributionalLowerBounds.Proof.UnconditionalController
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

@[expose] public section

/-! Definitions for `eq:complexity` and `cor:main` (statements only): instances in `ℝⁿ` with the
paired oracle, the admissible class and the class attaining the constants exactly, randomized and
deterministic methods (Lemmata's deterministic adaptive strategies, one per dimension and starting
point, indexed by a seed), the horizon-dependent complexity `V_T` for both kinds of methods, and
the minimum number of calls for accuracy `ε`. -/

namespace Lemmata.LinearOracleStronglyConvex.Proof
open MeasureTheory Lemmata.DistributionalLowerBounds.Proof
open scoped InnerProductSpace

/-- Euclidean space `ℝⁿ`. -/
abbrev Rn (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- An instance in dimension `n`: the objective `f` with its gradient `g`, the feasible set `S`,
an LMO selection, and the feasible starting point given to the method. -/
structure Inst (n : ℕ) where
  f : Rn n → ℝ
  g : Rn n → Rn n
  S : Set (Rn n)
  lmo : Rn n → Rn n
  xin : Rn n

/-- The paired oracle `(x, p) ↦ (f(x), ∇f(x), LMO_S(p))` of `sec:model`. -/
def Inst.oracle {n : ℕ} (I : Inst n) : Unit → Rn n × Rn n → ℝ × Rn n × Rn n :=
  fun _ q => (I.f q.1, I.g q.1, I.lmo q.2)

/-- The class of `eq:complexity`: `f` is `L`-smooth (`L`-Lipschitz gradient) and `μ`-strongly
convex, `S` is compact, convex, `α`-strongly convex with diameter exactly `D`, the oracle uses an
arbitrary exact LMO selection, and the starting point is feasible. `L`, `μ`, `α` are bounds. -/
def Admissible (L μ α D : ℝ) {n : ℕ} (I : Inst n) : Prop :=
  (∀ x, HasGradientAt I.f (I.g x) x) ∧ (∀ x z, ‖I.g x - I.g z‖ ≤ L * ‖x - z‖) ∧
  (∀ x z, model I.f I.g μ x z ≤ I.f z) ∧ IsCompact I.S ∧ Convex ℝ I.S ∧ Curved I.S α ∧
  Metric.diam I.S = D ∧ (∀ p, I.lmo p ∈ I.S ∧ ∀ z ∈ I.S, ⟪p, I.lmo p⟫_ℝ ≤ ⟪p, z⟫_ℝ) ∧
  I.xin ∈ I.S

/-- Admissible instances that attain the constants exactly: neither `L` nor `μ` nor `α` can be
improved. -/
def ExactInst (L μ α D : ℝ) {n : ℕ} (I : Inst n) : Prop :=
  Admissible L μ α D I ∧ (∀ L' < L, ¬ ∀ x z, ‖I.g x - I.g z‖ ≤ L' * ‖x - z‖) ∧
  (∀ μ' > μ, ¬ ∀ x z, model I.f I.g μ' x z ≤ I.f z) ∧ (∀ β, α < β → ¬ Curved I.S β)

/-- The error `f(x) - f⋆` as an extended nonnegative real (`f⋆ = inf_S f`). -/
noncomputable def Inst.err {n : ℕ} (I : Inst n) (x : Rn n) : ENNReal :=
  ⨆ z ∈ I.S, ENNReal.ofReal (I.f x - I.f z)

/-- A randomized method: a seed law and, for every dimension and starting point, one
deterministic adaptive strategy per seed. Runs of `T` calls cover methods with at most `T`
calls. -/
structure RandMethod where
  U : Type
  [mU : MeasurableSpace U]
  ν : Measure U
  [prob : IsProbabilityMeasure ν]
  strat : (n : ℕ) → Rn n → U →
    DeterministicAdaptiveStrategy (Rn n × Rn n) (ℝ × Rn n × Rn n) (Rn n)

attribute [instance] RandMethod.mU RandMethod.prob

/-- Output of a randomized method after `T` calls. -/
def RandMethod.out (m : RandMethod) (T : ℕ) {n : ℕ} (I : Inst n) (u : m.U) : Rn n :=
  (m.strat n I.xin u).run I.oracle () T

/-- A deterministic method. -/
structure DetMethod where
  strat : (n : ℕ) → Rn n → DeterministicAdaptiveStrategy (Rn n × Rn n) (ℝ × Rn n × Rn n) (Rn n)

/-- Output of a deterministic method after `T` calls. -/
def DetMethod.out (m : DetMethod) (T : ℕ) {n : ℕ} (I : Inst n) : Rn n :=
  (m.strat n I.xin).run I.oracle () T

/-- **`eq:complexity`** for randomized methods and an instance class `C`: the infimum over
methods whose outputs are feasible and measurable in the seed on every instance of `C`, of the
supremum over dimensions and instances of `C` of the expected error. -/
noncomputable def VTrand (C : ∀ {n : ℕ}, Inst n → Prop) (T : ℕ) : ENNReal :=
  ⨅ (m : RandMethod) (_ : ∀ (n : ℕ) (I : Inst n), C I →
      (∀ u, m.out T I u ∈ I.S) ∧ Measurable (m.out T I)),
    ⨆ (n : ℕ) (I : Inst n) (_ : C I), ∫⁻ u, I.err (m.out T I u) ∂m.ν

/-- `eq:complexity` with the infimum over deterministic methods only. -/
noncomputable def VTdet (C : ∀ {n : ℕ}, Inst n → Prop) (T : ℕ) : ENNReal :=
  ⨅ (m : DetMethod) (_ : ∀ (n : ℕ) (I : Inst n), C I → m.out T I ∈ I.S),
    ⨆ (n : ℕ) (I : Inst n) (_ : C I), I.err (m.out T I)

/-- The minimum number of calls that guarantees error at most `ε` (`eq:intro-rate`). -/
noncomputable def callsFor (V : ℕ → ENNReal) (ε : ℝ) : ℕ := sInf {T | V T ≤ ENNReal.ofReal ε}

end Lemmata.LinearOracleStronglyConvex.Proof
