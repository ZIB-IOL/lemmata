module

public import Lemmata.LinearOracleStronglyConvex.Proof.SolverDefs

@[expose] public section
namespace Lemmata.LinearOracleStronglyConvex.Proof
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Oracle counts include initialization; `halted` prevents recharging a zero-gradient return. -/
structure SlidingState (E : Type*) where
  point : E
  atoms : ℕ
  grads : ℕ
  halted : Bool

/-- The number of outer iterations: the first `k` with `H τ^k ≤ ε`. -/
noncomputable def outerLength (H τ ε : ℝ) := sInf {k : ℕ | H*τ^k ≤ ε}
/-- The projection tolerance `ε_k = D √(η (1-η)^k)` of outer iteration `k`, with `η = μ/(2L)`. -/
noncomputable def outerTol (D η : ℝ) (k : ℕ) := D*Real.sqrt (η*(1-η)^k)
/-- The fourth root `t^{1/4} = √√t`. -/
noncomputable def fourth (t : ℝ) := Real.sqrt (Real.sqrt t)

/-- One outer iteration of Algorithm 1: a gradient, the Frank–Wolfe atom and the segment point
`x̃`, the approximate projection of `y = x - ∇f(x)/L` by Algorithm 2 (`innerSolve`), and the best
point of the segment between `x̃` and its output. A zero gradient halts the run. -/
noncomputable def slidingStep (atom g : E → E) (c : E) (r L η α D : ℝ) (i : ℕ)
    (prev : SlidingState E) : SlidingState E := by
  classical
  exact if prev.halted then prev else
    let grad := g prev.point
    if grad=0 then ⟨prev.point,prev.atoms,prev.grads+1,true⟩ else
    let y := prev.point-L⁻¹ • grad
    let xt := segProj y prev.point (atom (-grad))
    let out := innerSolve atom y c xt r D α (outerTol D η i)
    ⟨segProj y xt out.1,prev.atoms+1+out.2,prev.grads+1,false⟩

/-- The post-initialization run. Here `η=μ/(2L)`. At the precision specified by the outer
loop, all inner calls are made by `innerSolve`, not an accuracy oracle. -/
noncomputable def slidingRun (atom g : E → E) (c start : E) (r L η α D : ℝ) : ℕ → SlidingState E
  | 0 => ⟨start,3,2,false⟩
  | i+1 => slidingStep atom g c r L η α D i (slidingRun atom g c start r L η α D i)

/-- **Algorithm 1**, projected gradient with approximate projections, from the feasible starting
point `xin`: two atoms give the ball `B(c, r)` with `c = (a+b)/2` and `r = α‖b - a‖²/8`, a segment
step from `c` gives the first iterate, and `slidingRun` performs the outer iterations.
`atom p` is the support point in direction `p`, i.e. `LMO(-p)`, and `g` is the gradient map. -/
noncomputable def slidingSolve (atom g : E → E) (xin : E) (L μ α D ε : ℝ) : SlidingState E := by
  classical
  let gin := g xin
  exact if gin=0 then ⟨xin,0,1,true⟩ else
    let a := atom (-gin); let b := atom gin
    let c := (1/2:ℝ) • a+(1/2:ℝ) • b
    let r := α*‖b-a‖^2/8
    let gc := g c
    if gc=0 then ⟨c,2,2,true⟩ else
    let start := segProj (c-L⁻¹ • gc) c (atom (-gc))
    let η := μ/L/2
    slidingRun atom g c start r L η α D (outerLength (L*D^2/2) (1-η) ε)
end Lemmata.LinearOracleStronglyConvex.Proof
