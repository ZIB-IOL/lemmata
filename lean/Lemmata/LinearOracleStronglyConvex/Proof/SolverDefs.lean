module

public import Lemmata.LinearOracleStronglyConvex.Proof.Defs
public import Mathlib.Order.Lattice.Nat

@[expose] public section
namespace Lemmata.LinearOracleStronglyConvex.Proof
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The oracle is written in support (maximization) convention: `atom p` is LMO(-p). -/
def SupportOracle (S : Set E) (atom : E → E) : Prop := ∀ p, Supports S p (atom p)

/-- The halfspace `Q_h = {p : ⟪u, p⟫ ≥ h}` of dual points at height `h` in direction `u`. -/
def halfSet (u : E) (h : ℝ) : Set E := {p | h ≤ ⟪u,p⟫_ℝ}
/-- The Euclidean projection onto `Q_h` (for a unit vector `u`). -/
noncomputable def halfProj (u : E) (h : ℝ) (v : E) := v + max (h-⟪u,v⟫_ℝ) 0 • u
/-- The point of the segment `[c, s]` closest to `y`. -/
noncomputable def segProj (y c s : E) :=
  c + min 1 (max 0 (⟪y-c,s-c⟫_ℝ / ‖s-c‖^2)) • (s-c)
/-- `g(p, s) = ‖p‖²/2 + ⟪s - y, p⟫`, the dual model of the projection of `y` for one atom `s`. -/
noncomputable def atomModel (y p s : E) := ‖p‖^2/2 + ⟪s-y,p⟫_ℝ
/-- The dual objective `G_y(p) = max_{s ∈ S} g(p, s) = g(p, atom p)` of the projection of `y`. -/
noncomputable def dualValue (atom : E → E) (y p : E) := atomModel y p (atom p)
/-- The accumulated weight `A_i = i(i+1)/(4B)` of a stage with smoothness constant `B`. -/
noncomputable def mass (B : ℝ) (i : ℕ) : ℝ := (i:ℝ)*(i+1)/(4*B)
/-- The stage length `N = ⌈16 √B⌉` of Algorithm 2. -/
noncomputable def stageLength (B : ℝ) : ℕ := ⌈16*Real.sqrt B⌉₊

/-- State of a stage of Algorithm 2: the dual iterate `w`, the minimizer `z` of the weighted
dual model, the weighted average `avg` of the atoms, and the number of linear minimizations. -/
structure StageState (E : Type*) where
  w : E
  z : E
  avg : E
  calls : ℕ

/-- One halfspace stage, Alg. 2. The sole call in a successor step is reused in both updates. -/
noncomputable def stageRun (atom : E → E) (y c u p₀ : E) (h B : ℝ) : ℕ → StageState E
  | 0 => ⟨p₀,p₀,c,0⟩
  | i+1 =>
    let prev := stageRun atom y c u p₀ h B i
    let A := mass B i
    let a := ((i:ℝ)+1)/(2*B)
    let p := (A/(A+a)) • prev.w + (a/(A+a)) • prev.z
    let s := atom p
    let avg := (A/(A+a)) • prev.avg + (a/(A+a)) • s
    ⟨halfProj u h (p-B⁻¹ • (p+s-y)),
     halfProj u h ((1+(A+a))⁻¹ • (p₀+(A+a) • (y-avg))), avg,prev.calls+1⟩

/-- The heights `h_j = D/2^j` of the stages. -/
noncomputable def height (D : ℝ) (j : ℕ) := D/(2:ℝ)^j
/-- The first index `j` with `h_j ≤ cut`: the last stage that Algorithm 2 runs. -/
noncomputable def lastLevel (D cut : ℝ) := sInf {j : ℕ | height D j ≤ cut}

/-- Result of the last completed stage and the cumulative number of its and all preceding queries. -/
noncomputable def levels (atom : E → E) (y c x u : E) (R D : ℝ) : ℕ → StageState E × ℕ
  | 0 =>
    let B := 1+R/D
    let s := stageRun atom y c u (halfProj u D (y-x)) D B (stageLength B)
    (s,s.calls)
  | j+1 =>
    let prev := levels atom y c x u R D j
    let h := height D (j+1)
    let B := 1+R/h
    let s := stageRun atom y c u prev.1.w h B (stageLength B)
    (s,prev.2+s.calls)

/-- The exact-real inner solver and its LMO counter; no target optimum, certificate or hidden
membership query is an input. Minimization of the model on a segment is explicit. -/
noncomputable def innerSolve (atom : E → E) (y c x : E) (r D α e : ℝ) : E × ℕ := by
  classical
  exact if y=c then (c,0) else
    let χ := D/r
    let s := levels atom y c x (‖y-c‖⁻¹ • (y-c)) α⁻¹ D (lastLevel D (e/(χ*(χ+2))))
    (segProj y c s.1.avg,s.2)
end Lemmata.LinearOracleStronglyConvex.Proof
