module

public import Lemmata.LinearOracleStronglyConvex.Proof.CompactDefs

@[expose] public section
namespace Lemmata.LinearOracleStronglyConvex.Proof
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `certSolve` together with a dual witness (Section 5.4): the same probes, stopping
index and charged calls. The witness is `0` on a residual exit and the last probe
direction otherwise, so `qval y z + dualValue atom y witness` is the certificate. -/
noncomputable def certPair (atom : E → E) (y c : E) (D α e : ℝ) : E × E × ℕ := by
  classical
  exact if y=c then (c,0,0) else
    let seq := probes atom y c (‖y-c‖⁻¹ • (y-c)) D α
    let j := sInf {j : ℕ | projCert y (seq j).point (seq j).dir (atom (seq j).dir) ≤ e^2/2}
    let p := seq j
    (p.point,(if qval y p.point ≤ qval y p.point+atomModel y p.dir (atom p.dir) then 0 else p.dir),
      p.spent+1)

/-- State of the accelerated outer loop: output `y`, prox center `v`, oracle counters. -/
structure AccState (E : Type*) where
  y : E
  v : E
  atoms : ℕ
  grads : ℕ

/-- Inner step `k+1` of a phase, with `γ = 2/(k+2)` and `β = 2L/(k+1)`. The gradient
point and the prox center may be infeasible; `y` is a convex combination of feasible
certified outputs. One gradient per step; the projection charges its own calls. -/
noncomputable def accStep (atom g : E → E) (c : E) (L α D e : ℝ) (k : ℕ) (st : AccState E) :
    AccState E :=
  let γ : ℝ := 2/((k:ℝ)+2)
  let β : ℝ := 2*L/((k:ℝ)+1)
  let z := (1-γ) • st.y+γ • st.v
  let t := st.v-β⁻¹ • g z
  let out := certPair atom t c D α e
  ⟨(1-γ) • st.y+γ • out.1,t-out.2.1,st.atoms+out.2.2,st.grads+1⟩

/-- The first `k` inner steps of a phase. -/
noncomputable def accPhase (atom g : E → E) (c : E) (L α D e : ℝ) (st₀ : AccState E) :
    ℕ → AccState E
  | 0 => st₀
  | k+1 => accStep atom g c L α D e k (accPhase atom g c L α D e st₀ k)

/-- Steps per phase, `N = ⌈4√κ⌉`. -/
noncomputable def accLength (κ : ℝ) : ℕ := ⌈4*Real.sqrt κ⌉₊

/-- Projection tolerance of phase `s`: `min(D, √((N+1)Δ/(8L)))` with `Δ = H/2^s`;
the model error is half its square. -/
noncomputable def accTol (L D H : ℝ) (N s : ℕ) : ℝ :=
  min D (Real.sqrt (((N:ℝ)+1)*(H/2^s)/(8*L)))

/-- Completed phases. Phase `s` restarts from `y = v = p_s` and returns `p_{s+1}`. -/
noncomputable def accRun (atom g : E → E) (c : E) (L α D H : ℝ) (N : ℕ) (start : E) :
    ℕ → AccState E
  | 0 => ⟨start,start,2,1⟩
  | s+1 =>
    let prev := accRun atom g c L α D H N start s
    let st := accPhase atom g c L α D (accTol L D H N s) ⟨prev.y,prev.y,prev.atoms,prev.grads⟩ N
    ⟨st.y,st.y,st.atoms,st.grads⟩

/-- Section 5.4: the restarted accelerated outer loop with certified projections.
The setup is that of `compactSolve`; the number of phases is the first `s` with
`H/2^s ≤ ε`, `H = LD²/2`. No radius, optimum or true gap is an input. -/
noncomputable def accSolve (atom g : E → E) (xin : E) (L μ α D ε : ℝ) : AccState E := by
  classical
  let grad := g xin
  exact if grad=0 then ⟨xin,xin,0,1⟩ else
    let a := atom (-grad); let b := atom grad; let c := (1/2:ℝ) • a+(1/2:ℝ) • b
    let start := segProj (xin-L⁻¹ • grad) xin a; let H := L*D^2/2
    accRun atom g c L α D H (accLength (L/μ)) start (outerLength H (1/2) ε)
end Lemmata.LinearOracleStronglyConvex.Proof
