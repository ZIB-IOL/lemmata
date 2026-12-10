module

public import Lemmata.LinearOracleStronglyConvex.Proof.SlidingDefs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Definitions for uniformly convex sets (statements only): the inexact-model version of
Algorithm 2 (`ucLength`, `DualModel`, `levelsG`, `innerSolveG`), its stage constants for
`(α, q)`-uniformly convex sets (`ucK1`, `ucK2`, `ucRho`, `ucB`, `ucDelta`, `ucBeta1`, `ucBeta2`,
`ucC1`, `ucC2`, `ucInnerK`), the outer loop with an arbitrary inner routine and the whole method
(`slidingStepG`, `slidingRunG`, `ucSlidingSolve`, `ucChiMax`, `ucUpperK`), and the parameters and
rate of the uniformly convex lower bound (`ucRHstar`, `ucRH`, `ucLowerRate`). -/

@[expose] public section
namespace Lemmata.LinearOracleStronglyConvex.Proof
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Stage length of the inexact solver: `⌈32 √B⌉`, so that `√(mass) ≥ 16`. -/
noncomputable def ucLength (B : ℝ) : ℕ := ⌈32 * Real.sqrt B⌉₊

/-- The dual model with constants `B` and `δ` on the halfspace `Q_h`. -/
def DualModel (atom : E → E) (y u : E) (h B δ : ℝ) : Prop :=
  ∀ p ∈ halfSet u h, ∀ t, dualValue atom y t ≤
    dualValue atom y p + ⟪p+atom p-y,t-p⟫_ℝ + B/2*‖t-p‖^2 + δ

/-- Warm-started stages at heights `D, D/2, …` with stage constant `Bf h` and length
`ucLength (Bf h)`; the second component counts all calls so far. -/
noncomputable def levelsG (atom : E → E) (y c x u : E) (D : ℝ) (Bf : ℝ → ℝ) :
    ℕ → StageState E × ℕ
  | 0 =>
    let B := Bf D
    let s := stageRun atom y c u (halfProj u D (y-x)) D B (ucLength B)
    (s,s.calls)
  | j+1 =>
    let prev := levelsG atom y c x u D Bf j
    let h := height D (j+1)
    let B := Bf h
    let s := stageRun atom y c u prev.1.w h B (ucLength B)
    (s,prev.2+s.calls)

/-- The inexact-model inner solver (Algorithm 2 with stage constants `Bf`). -/
noncomputable def innerSolveG (atom : E → E) (y c x : E) (r D e : ℝ) (Bf : ℝ → ℝ) : E × ℕ := by
  classical
  exact if y=c then (c,0) else
    let χ := D/r
    let s := levelsG atom y c x (‖y-c‖⁻¹ • (y-c)) D Bf (lastLevel D (e/(χ*(χ+2))))
    (segProj y c s.1.avg,s.2)

/-- The constant of the first term of `ρ_h`: `(1/(132α))^{1/q}`. -/
noncomputable def ucK1 (q α : ℝ) : ℝ := (1/(132*α))^(1/q)

/-- The constant of the second term of `ρ_h`: `(√2/(132√α))^{2/(q+2)}`. -/
noncomputable def ucK2 (q α : ℝ) : ℝ := (Real.sqrt 2/(132*Real.sqrt α))^(2/(q+2))

/-- The splitting radius `ρ_h = min{(h/(132α))^{1/q}, (√2 h^{3/2}/(132√α))^{2/(q+2)}}` at height `h`. -/
noncomputable def ucRho (q α h : ℝ) : ℝ := min (ucK1 q α * h^(1/q)) (ucK2 q α * h^(3/(q+2)))

/-- The stage constant `B_h = 1 + 1/(2αh ρ_h^{q-2})` for `(α, q)`-uniformly convex sets. -/
noncomputable def ucB (q α h : ℝ) : ℝ := 1 + 1/(2*α*h*(ucRho q α h)^(q-2))

/-- The additive error `δ_h = αh ρ_h^q` of the dual model at height `h`. -/
noncomputable def ucDelta (q α h : ℝ) : ℝ := α*h*(ucRho q α h)^q

/-- The exponent `(q-1)/q`. -/
noncomputable def ucBeta1 (q : ℝ) : ℝ := (q-1)/q

/-- The exponent `2(q-1)/(q+2)` of the projection work. -/
noncomputable def ucBeta2 (q : ℝ) : ℝ := 2*(q-1)/(q+2)

/-- The constant `c₁` of the stage lengths. -/
noncomputable def ucC1 (q α : ℝ) : ℝ := Real.sqrt (1/(2*α*ucK1 q α^(q-2)))

/-- The constant `c₂` of the stage lengths. -/
noncomputable def ucC2 (q α : ℝ) : ℝ := Real.sqrt (1/(2*α*ucK2 q α^(q-2)))

/-- The constant of the inner work bound `N(e) ≤ ucInnerK · (D/e)^{β₂}`. -/
noncomputable def ucInnerK (q α D χ : ℝ) : ℝ :=
  33*(1 + ucC1 q α*D^(-ucBeta1 q) + ucC2 q α*D^(-ucBeta2 q)) *
    ((2:ℝ)^(ucBeta2 q)/((2:ℝ)^(ucBeta2 q) - 1)) * (2*χ*(χ+2))^(ucBeta2 q)

/-- One outer step with an arbitrary inner projection routine `inner y x̃ e`. -/
noncomputable def slidingStepG (atom g : E → E) (inner : E → E → ℝ → E × ℕ) (L η D : ℝ) (i : ℕ)
    (prev : SlidingState E) : SlidingState E := by
  classical
  exact if prev.halted then prev else
    let grad := g prev.point
    if grad=0 then ⟨prev.point,prev.atoms,prev.grads+1,true⟩ else
    let y := prev.point-L⁻¹ • grad
    let xt := segProj y prev.point (atom (-grad))
    let out := inner y xt (outerTol D η i)
    ⟨segProj y xt out.1,prev.atoms+1+out.2,prev.grads+1,false⟩

/-- The outer iterations with an arbitrary inner projection routine. -/
noncomputable def slidingRunG (atom g : E → E) (inner : E → E → ℝ → E × ℕ) (start : E) (L η D : ℝ) :
    ℕ → SlidingState E
  | 0 => ⟨start,3,2,false⟩
  | i+1 => slidingStepG atom g inner L η D i (slidingRunG atom g inner start L η D i)

/-- Algorithm 1 for `(α, q)`-uniformly convex sets: the inball from two atoms has radius
`α‖b-a‖^q/4`, and every projection runs Algorithm 2 with the stage constants `ucB q α`. -/
noncomputable def ucSlidingSolve (atom g : E → E) (xin : E) (L μ α q D ε : ℝ) : SlidingState E := by
  classical
  let gin := g xin
  exact if gin=0 then ⟨xin,0,1,true⟩ else
    let a := atom (-gin); let b := atom gin
    let c := (1/2:ℝ) • a+(1/2:ℝ) • b
    let r := α*‖b-a‖^q/4
    let gc := g c
    if gc=0 then ⟨c,2,2,true⟩ else
    let start := segProj (c-L⁻¹ • gc) c (atom (-gc))
    let η := μ/L/2
    slidingRunG atom g (fun y xt e => innerSolveG atom y c xt r D e (ucB q α)) start L η D
      (outerLength (L*D^2/2) (1-η) ε)

/-- Upper bound on the inball ratio `D/r` of the two-atom ball. -/
noncomputable def ucChiMax (q α D : ℝ) : ℝ := 4*D/(α*(α*D^q/2)^q)

/-- The constant of the uniformly convex upper bound. -/
noncomputable def ucUpperK (q α D : ℝ) : ℝ := ucInnerK q α D (ucChiMax q α D) * (2/((q-1)/(q+2)))

/-- Largest hidden scale allowed by `(α, q)`-uniform convexity of the hidden summand. -/
noncomputable def ucRHstar (q α C : ℝ) : ℝ := (1/(2^q*α*(Real.sqrt 6*C)^(q-2)))^(1/(q-1))

/-- Hidden scale of the uniformly convex lift. -/
noncomputable def ucRH (q α D C : ℝ) : ℝ := min (ucRHstar q α C) (D/(2*Real.sqrt 6*C))

/-- The rate of the uniformly convex lower bound, `d = 64(T+1)`. -/
noncomputable def ucLowerRate (q α D L : ℝ) (T : ℕ) : ℝ :=
  L/(1024*(64*((T:ℝ)+1))^2) * min (D^2/24)
    ((2^q*α)^(-2/(q-1)) * 6^(-(q-2)/(q-1)) * (2*(64*((T:ℝ)+1))^2)^(-1/(q-1)))

end Lemmata.LinearOracleStronglyConvex.Proof
