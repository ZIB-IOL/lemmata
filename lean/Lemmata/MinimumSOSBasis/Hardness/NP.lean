module

public import Lemmata.MinimumSOSBasis.Hardness.PolynomialEmitter
public import Lemmata.MinimumSOSBasis.Dependency.Complexity.CookLevinEmitter
public import Lemmata.MinimumSOSBasis.Dependency.Complexity.StackTableauMachineBounds

@[expose] public section
noncomputable section
namespace Lemmata.MinimumSOSBasis.Hardness
open _root_.Lemmata.MinimumSOSBasis.Dependency.Complexity _root_.Lemmata.MinimumSOSBasis.Dependency.Complexity.StackTableauEmitter

def numPow {m : ℕ} (e : NumExpr m) : ℕ → NumExpr m
  | 0 => .const 1
  | k+1 => .mul (numPow e k) e

@[simp] theorem eval_numPow {m : ℕ} (e : NumExpr m) (k : ℕ) (env : Env m) :
    (numPow e k).eval env = (e.eval env)^k := by
  induction k <;> simp [numPow,NumExpr.eval,pow_succ, *]

/-- Convert the compiler's polynomial envelope into an arithmetic expression
available to the fixed reduction machine. -/
theorem exists_bound (p : ClauseProgram 1) :
    ∃ bound : NumExpr 1, ∀ len, p.envelope len ≤ bound.eval (fun _ => len) := by
  obtain ⟨c,k,h⟩ := p.envelope_polynomial
  refine ⟨.mul (.const c) (numPow (.add (.var 0) (.const 1)) k),?_⟩
  intro len
  simpa [NumExpr.eval,powerBound_eq] using h len

theorem polynomialProgram_reduces (p : ClauseProgram 1) (bound : NumExpr 1)
    (hbound : ∀ len, p.envelope len ≤ bound.eval (fun _ => len)) (input : Word) :
    SAT.Satisfiable (p.emit input (fun _ => input.length)) ↔
      SparseGramLanguage (SAT.encode ((polynomialProgram p bound).emit input (fun _ => input.length))) := by
  rw [polynomialProgram_emit]
  simp only [outputVariables]
  rw [language_of_graphSum _ _ _ (fun _ _ f => polynomialBody_correct f p bound input input.length)]
  have hfit := p.fits_of_envelope input (fun _ => input.length) input.length _
    (fun _ => Nat.le_refl _) (hbound input.length)
  have hB : 0 < bound.eval (fun _ => input.length) := by
    have hh := (p.envelope_pos input.length).trans (hbound input.length)
    omega
  exact satisfiable_iff_sparseGram p input _ hfit hB

/-- Sparse Gram diagonal-support minimization is NP-hard under polynomial-time
many-one reductions on binary words. The quantifier ranges over machine-defined
NP languages, with no source-hardness hypothesis. -/
theorem np_hard : _root_.Lemmata.MinimumSOSBasis.Dependency.Complexity.NPHard SparseGramLanguage := by
  intro L hL
  obtain ⟨p,hp⟩ := CookLevinEmitter.inNP_emitter hL
  obtain ⟨bound,hbound⟩ := exists_bound p
  refine ⟨fun input => SAT.encode ((polynomialProgram p bound).emit input (fun _ => input.length)),
    polyTime_emitter (polynomialProgram p bound),?_⟩
  intro input
  exact (hp input).trans ((SAT.SAT_encode_iff _).trans (polynomialProgram_reduces p bound hbound input))

end Lemmata.MinimumSOSBasis.Hardness
