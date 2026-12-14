module

public import Lemmata.LinearOracleStronglyConvex.Proof.SimulationDefs
public import Lemmata.LinearOracleStronglyConvex.Proof.HorizonDefs

@[expose] public section

/-! Definitions for the unconditional form of `prop:horizon`: the lifted family of `thm:lower`
at every horizon (with the canonical exact LMO and a root of the shape equation), the instance
space `Σ T, Perm(Fin (64(T+1)))`, the per-horizon uniform laws, and methods that work in every
dimension with a common seed and call budget. -/

namespace Lemmata.LinearOracleStronglyConvex.Proof
open MeasureTheory Lemmata.DistributionalLowerBounds.Proof
open scoped InnerProductSpace

section Family
variable (L μ α D : ℝ)

/-- A root `b ∈ (0,1)` of the shape equation at horizon `T` (chosen; it exists by `shape_exists`
when `0 < αD < 2`). -/
noncomputable def shapeRoot (T : ℕ) : ℝ := by
  classical
  exact if h : ∃ b ∈ Set.Ioo (0:ℝ) 1,
      min (1 - α * D / 2) (α * D / 2 / (Real.sqrt 2 * hardC (linearProofDimension T))) / 2
        * (Real.sqrt 2 * hardC (linearProofDimension T)) * Real.sqrt (1 - b ^ 2)
      + (1 - min (1 - α * D / 2) (α * D / 2 / (Real.sqrt 2 * hardC (linearProofDimension T))) / 2)
        * b = α * D / 2
    then h.choose else 1 / 2

/-- `η` at horizon `T`. -/
noncomputable def hEta (T : ℕ) : ℝ :=
  min (1 - α * D / 2) (α * D / 2 / (Real.sqrt 2 * hardC (linearProofDimension T))) / 2
/-- `a = √(1-b²)` at horizon `T`. -/
noncomputable def hA (T : ℕ) : ℝ := Real.sqrt (1 - shapeRoot α D T ^ 2)
/-- `s = Rηa`. -/
noncomputable def hS (T : ℕ) : ℝ := 1 / α * hEta α D T * hA α D T
/-- `t₀ = R(1-η)b`. -/
noncomputable def hT0 (T : ℕ) : ℝ := 1 / α * (1 - hEta α D T) * shapeRoot α D T
/-- `t_c`. -/
noncomputable def hTc (T : ℕ) : ℝ :=
  hT0 α D T + L * (1 / α) * hEta α D T * optimizerMultiplier (hardRho T) * shapeRoot α D T / μ
/-- `sM`. -/
noncomputable def hSM (T : ℕ) : ℝ :=
  hS α D T * objectiveCenter (hardRho T) (hardTopWeight (linearProofDimension T))

/-- The lifted body at horizon `T` for the permutation `π`. -/
def hBody (T : ℕ) (π : Equiv.Perm (Fin (linearProofDimension T))) : Set (Lifted (linearProofDimension T)) :=
  liftedBody (permutedHardWeight (linearProofDimension T) π) (hA α D T) (shapeRoot α D T)
    (hardC (linearProofDimension T)) (hEta α D T) (1 / α)

/-- The canonical exact linear minimization oracle of `hBody T π` (answer `0` at `0`). -/
noncomputable def hLMO (T : ℕ) (π : Equiv.Perm (Fin (linearProofDimension T)))
    (P : Lifted (linearProofDimension T)) : Lifted (linearProofDimension T) :=
  liftAnswer (hardC (linearProofDimension T)) (hA α D T) (shapeRoot α D T) (hEta α D T) (1 / α) P
    (concreteLMO (linearProofDimension T) π (fun i => hor P i))

/-- The lifted optimizer at horizon `T`. -/
noncomputable def hStar (T : ℕ) (π : Equiv.Perm (Fin (linearProofDimension T))) :
    Lifted (linearProofDimension T) :=
  mkL (fun i => hS α D T * optimizerPoint (hardRho T) (hardTopWeight (linearProofDimension T))
    (permutedHardWeight (linearProofDimension T) π) i) (hT0 α D T) 0

end Family

/-- Instances of all horizons: a horizon `T` and a hidden permutation in dimension `64(T+1)`. -/
abbrev HInst := Σ T : ℕ, Equiv.Perm (Fin (linearProofDimension T))

/-- Every set of instances is measurable. -/
instance : MeasurableSpace HInst := ⊤

/-- The uniform law on the instances of horizon `T` (`𝒟_T` of `prop:horizon`). -/
noncomputable def hDist (T : ℕ) : Measure HInst :=
  ∑ π : Equiv.Perm (Fin (linearProofDimension T)),
    ENNReal.ofReal (1 / (Fintype.card (Equiv.Perm (Fin (linearProofDimension T))) : ℝ)) •
      Measure.dirac (⟨T, π⟩ : HInst)

/-- A randomized method for every dimension: a common seed space, a call budget, and one
seed-indexed strategy per horizon, returning feasible points measurably in the seed. -/
structure LiftMethod (L μ α D : ℝ) (U : Type) [MeasurableSpace U] where
  budget : ℕ
  strat : (T : ℕ) → U →
    DeterministicAdaptiveStrategy (LQuery (linearProofDimension T)) (LAnswer (linearProofDimension T))
      (Lifted (linearProofDimension T))
  feasible : ∀ T u π, (strat T u).run (liftedOracle L μ (hSM α D T) (hTc L μ α D T) (hLMO α D T))
    π budget ∈ hBody α D T π
  measurable : ∀ T π, Measurable fun u =>
    (strat T u).run (liftedOracle L μ (hSM α D T) (hTc L μ α D T) (hLMO α D T)) π budget

/-- Expected error (over the seed) of a method on an instance, as an extended nonnegative real. -/
noncomputable def liftErr {L μ α D : ℝ} {U : Type} [MeasurableSpace U] (ν : Measure U)
    (m : LiftMethod L μ α D U) (x : HInst) : ENNReal :=
  ENNReal.ofReal (∫ u, (liftObjective L μ (hSM α D x.1) (hTc L μ α D x.1)
      ((m.strat x.1 u).run (liftedOracle L μ (hSM α D x.1) (hTc L μ α D x.1) (hLMO α D x.1)) x.2
        m.budget)
    - liftObjective L μ (hSM α D x.1) (hTc L μ α D x.1) (hStar α D x.1 x.2)) ∂ν)

end Lemmata.LinearOracleStronglyConvex.Proof
