module

public import Lemmata.LinearOracleStronglyConvex.Proof.SlidingDefs

@[expose] public section
namespace Lemmata.LinearOracleStronglyConvex.Proof
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `first` is the result of the stopping-test query at p₀. A failed test shares it
with iteration one instead of paying for it a second time. `calls` counts it once. -/
noncomputable def stageAfterProbe (atom : E → E) (y c u p₀ first : E) (h B : ℝ) : ℕ → StageState E
  | 0 => ⟨p₀,p₀,c,0⟩
  | i+1 =>
    let prev := stageAfterProbe atom y c u p₀ first h B i
    let A := mass B i; let a := ((i:ℝ)+1)/(2*B)
    let p := (A/(A+a)) • prev.w + (a/(A+a)) • prev.z
    let s := if i=0 then first else atom p
    let avg := (A/(A+a)) • prev.avg + (a/(A+a)) • s
    ⟨halfProj u h (p-B⁻¹ • (p+s-y)), halfProj u h ((1+(A+a))⁻¹ • (p₀+(A+a) • (y-avg))), avg,prev.calls+1⟩

/-- A probe of the duality-gap routine: the feasible candidate, the dual point at which the gap
is evaluated next, and the linear minimizations spent so far. -/
structure ProjectionProbe (E : Type*) where
  point : E
  dir : E
  spent : ℕ

/-- The probes of the duality-gap routine: probe `j+1` is obtained from probe `j` by one stage of
Algorithm 2 at height `h_j`, started at the dual point of probe `j` and reusing its atom. -/
noncomputable def probes (atom : E → E) (y c u : E) (D α : ℝ) : ℕ → ProjectionProbe E
  | 0 => ⟨c,halfProj u D (y-c),0⟩
  | j+1 =>
    let p := probes atom y c u D α j
    let h := height D j; let B := 1+α⁻¹/h
    let st := stageAfterProbe atom y c u p.dir (atom p.dir) h B (stageLength B)
    ⟨segProj y c st.avg,st.w,p.spent+st.calls⟩

/-- The duality gap `C_y(z, p) = min{q_y(z), q_y(z) + g(p, s)}` for a feasible candidate `z`, a dual
point `p` and its atom `s = atom p`; it bounds the projection error of `z`. -/
noncomputable def projCert (y z p s : E) := min (qval y z) (qval y z+atomModel y p s)

/-- First observable passing test; one extra atom is charged on its successful probe.
The prefix `probes` shares each failed probe with its stage. No radius is an input. -/
noncomputable def certSolve (atom : E → E) (y c : E) (D α e : ℝ) : E × ℕ := by
  classical
  exact if y=c then (c,0) else
    let seq := probes atom y c (‖y-c‖⁻¹ • (y-c)) D α
    let j := sInf {j : ℕ | projCert y (seq j).point (seq j).dir (atom (seq j).dir) ≤ e^2/2}
    let p := seq j
    (p.point,p.spent+1)

/-- One outer iteration of the variant that stops by the duality gap: a gradient, the
approximate projection `certSolve`, and the better of its output and the current point. -/
noncomputable def compactStep (atom g : E → E) (c : E) (L η α D : ℝ) (i : ℕ)
    (prev : SlidingState E) : SlidingState E := by
  classical
  exact if prev.halted then prev else
    let grad := g prev.point
    if grad=0 then ⟨prev.point,prev.atoms,prev.grads+1,true⟩ else
    let y := prev.point-L⁻¹ • grad
    let out := certSolve atom y c D α (outerTol D η i)
    let z := if qval y out.1 < qval y prev.point then out.1 else prev.point
    ⟨z,prev.atoms+out.2,prev.grads+1,false⟩

/-- The outer iterations of the variant that stops by the duality gap. -/
noncomputable def compactRun (atom g : E → E) (c start : E) (L η α D : ℝ) : ℕ → SlidingState E
  | 0 => ⟨start,2,1,false⟩
  | i+1 => compactStep atom g c L η α D i (compactRun atom g c start L η α D i)

/-- **The variant of Algorithm 1 that stops by the duality gap** (Proposition `prop:compact`): no
radius is computed, the projections are `certSolve`, and the first iterate is a segment step
from the starting point. -/
noncomputable def compactSolve (atom g : E → E) (xin : E) (L μ α D ε : ℝ) : SlidingState E := by
  classical
  let grad := g xin
  exact if grad=0 then ⟨xin,0,1,true⟩ else
    let a := atom (-grad); let b := atom grad; let c := (1/2:ℝ) • a+(1/2:ℝ) • b
    let start := segProj (xin-L⁻¹ • grad) xin a; let η := μ/L/2
    compactRun atom g c start L η α D (outerLength (L*D^2/2) (1-η) ε)
end Lemmata.LinearOracleStronglyConvex.Proof
