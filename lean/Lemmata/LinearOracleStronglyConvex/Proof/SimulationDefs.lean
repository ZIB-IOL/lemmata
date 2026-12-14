module

public import Lemmata.LinearOracleStronglyConvex.Proof.LiftedDefs
public import Lemmata.LinearOracleStronglyConvex.Proof.HorizonDefs
public import Lemmata.DistributionalLowerBounds.Proof.UnconditionalController
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

/-! Definitions for `lem:simulate` and `thm:lower` (statements only):
* the soft-threshold energy `wEnergy`, the original multiplier `recMult` and proxy weights
  `recWeight` recovered from one original answer, the hidden-summand candidate `hidCand`, the
  public-summand minimizer `pubCand`, and the lifted answer `liftAnswer`;
* the transfer of a method along an answer translation (`rebuild`, `transferStrategy`);
* the lifted paired oracle (`liftGrad`, `liftedOracle`) and the constant `lowerConst`. -/

@[expose] public section
open scoped InnerProductSpace Pointwise
namespace Lemmata.LinearOracleStronglyConvex.Proof
open Lemmata.DistributionalLowerBounds.Proof

/-- Weighted energy `∑ⱼ (½ yⱼ² + cⱼ |yⱼ|)`. -/
noncomputable def wEnergy {ι : Type*} [Fintype ι] (c y : ι → ℝ) : ℝ :=
  ∑ j, ((1 / 2 : ℝ) * y j ^ 2 + c j * |y j|)

/-- The original multiplier, recovered from the direction `p` and the answer `u`
(`ℓ_old = ∑|pᵢuᵢ| / (C² + ‖u‖²/2)`). -/
noncomputable def recMult {d : ℕ} (C : ℝ) (p u : Fin d → ℝ) : ℝ :=
  (∑ i, |p i| * |u i|) / (C ^ 2 + (1 / 2 : ℝ) * ∑ i, u i ^ 2)

/-- Proxy weights: exact on active coordinates, the threshold `|pᵢ|/ℓ_old` on inactive ones. -/
noncomputable def recWeight {d : ℕ} (C : ℝ) (p u : Fin d → ℝ) (i : Fin d) : ℝ :=
  if u i ≠ 0 then |p i| / recMult C p u - |u i| else |p i| / recMult C p u

/-- The soft-threshold point of a lifted direction with weights `c` at multiplier `ℓ`. -/
noncomputable def softPt {d : ℕ} (P : Lifted d) (c : Fin d ⊕ Fin 2 → ℝ) (ℓ : ℝ) : Lifted d :=
  WithLp.toLp 2 (fun j => softCoordinate (P j) (c j) ℓ)

/-- Proxy weights of the hidden summand, computed from `(P, u)` only. -/
noncomputable def proxyWeights {d : ℕ} (C a b : ℝ) (P : Lifted d) (u : Fin d → ℝ) :
    Fin d ⊕ Fin 2 → ℝ :=
  Sum.elim (fun i => a * recWeight C (fun i => hor P i) u i) ![b, 0]

/-- The property defining an admissible level. -/
def GoodLevel {d : ℕ} (C a b : ℝ) (P : Lifted d) (u : Fin d → ℝ) (ℓ : ℝ) : Prop :=
  0 < ℓ ∧ ((∃ i, hor P i ≠ 0) → recMult C (fun i => hor P i) u / a ≤ ℓ) ∧
    wEnergy (proxyWeights C a b P u) (fun j => softCoordinate (P j) (proxyWeights C a b P u j) ℓ)
      = a ^ 2 * C ^ 2

/-- A level chosen from `(P, u)` (and public constants) only. -/
noncomputable def hidLevel {d : ℕ} (C a b : ℝ) (P : Lifted d) (u : Fin d → ℝ) : ℝ := by
  classical
  exact if h : ∃ ℓ, GoodLevel C a b P u ℓ then h.choose else 1

/-- The hidden-summand candidate: a function of the direction and the original answer. -/
noncomputable def hidCand {d : ℕ} (C a b : ℝ) (P : Lifted d) (u : Fin d → ℝ) : Lifted d :=
  softPt P (proxyWeights C a b P u) (hidLevel C a b P u)

/-- Minimizer of `⟪P,·⟫` over `P_a` (eq:public-support, minimization form). -/
noncomputable def pubCand {d : ℕ} (a b : ℝ) (P : Lifted d) : Lifted d :=
  if a * ‖P‖ < ‖horV P‖ then
    mkL (fun i => -((1 / ‖P‖ - a / ‖horV P‖) * hor P i)) (-(tco P / ‖P‖)) (-(zco P / ‖P‖))
  else
    mkL (fun _ => 0) (-(b * tco P / Real.sqrt (tco P ^ 2 + zco P ^ 2)))
      (-(b * zco P / Real.sqrt (tco P ^ 2 + zco P ^ 2)))

/-- The lifted LMO answer, computed from the lifted direction and **one** original answer `u`
(and public constants only). The zero direction is answered by `0`. -/
noncomputable def liftAnswer {d : ℕ} (C a b η R : ℝ) (P : Lifted d) (u : Fin d → ℝ) : Lifted d := by
  classical
  exact if P = 0 then 0 else R • (η • hidCand C a b P u + (1 - η) • pubCand a b P)

section TransferDefs
variable {Q A Q' A' Out Out' : Type}

/-- Rebuild the history of the simulated (lifted) run from the original answers. -/
def rebuild (S : DeterministicAdaptiveStrategy Q A Out) (tr : Q → A' → A) (l : List A') : List A :=
  l.foldl (fun acc a' => acc ++ [tr (S.nextQuery acc.length acc) a']) []

/-- The original-oracle method that simulates `S`: it asks `qmap` of the lifted query and
translates each original answer back with `tr`. -/
def transferStrategy (S : DeterministicAdaptiveStrategy Q A Out) (qmap : Q → Q')
    (tr : Q → A' → A) (omap : Out → Out') : DeterministicAdaptiveStrategy Q' A' Out' where
  nextQuery t h := qmap (S.nextQuery t (rebuild S tr h))
  output h := omap (S.output (rebuild S tr h))

end TransferDefs

/-- Lifted queries `(y, P)` and answers `(f(y), ∇f(y), LMO(P))`. -/
abbrev LQuery (d : ℕ) := Lifted d × Lifted d
/-- Answers `(f(y), ∇f(y), LMO(P))` to lifted queries. -/
abbrev LAnswer (d : ℕ) := ℝ × Lifted d × Lifted d

/-- Gradient of the common objective `liftObjective L μ c tc`. -/
noncomputable def liftGrad {d : ℕ} (L μ c tc : ℝ) (y : Lifted d) : Lifted d :=
  mkL (fun i => L * (hor y i - c)) (μ * (tco y - tc)) (μ * zco y)

/-- The paired oracle of the lifted instance `π`, with linear minimization selection `O π`. -/
noncomputable def liftedOracle {d : ℕ} {Ω : Type} (L μ c tc : ℝ) (O : Ω → Lifted d → Lifted d)
    (π : Ω) (q : LQuery d) : LAnswer d :=
  (liftObjective L μ c tc q.1, liftGrad L μ c tc q.1, O π q.2)

/-- The explicit absolute constant of `thm:lower`. -/
noncomputable def lowerConst : ℝ := 1 / (6144 * 64 ^ 4)

end Lemmata.LinearOracleStronglyConvex.Proof
