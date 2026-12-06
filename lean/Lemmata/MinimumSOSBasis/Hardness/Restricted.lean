module

public import Lemmata.MinimumSOSBasis.Hardness.NP
public import Lemmata.MinimumSOSBasis.Homogeneity

@[expose] public section
noncomputable section
namespace Lemmata.MinimumSOSBasis.Hardness
open _root_.Lemmata.MinimumSOSBasis.Dependency.Complexity _root_.Lemmata.MinimumSOSBasis.Dependency.Complexity.StackTableauEmitter

theorem graphQuarticInput_sos {input : Word} (h : GraphQuarticInput input) :
    ∃ (n t : ℕ) (rows : List Row), SAT.encode (header n t :: rows) = input ∧
      (∀ r ∈ rows, ValidTerm n r) ∧ IsSumSq (termsPolynomial n rows) ∧
      ∀ d ∈ (termsPolynomial n rows).support, d.degree = 4 := by
  obtain ⟨n,t,rows,G,he,hv,hp⟩ := h
  refine ⟨n,t,rows,he,hv,?_,?_⟩
  · rw [hp]; exact graphPolynomial_isSumSq G
  · rw [hp]; exact graphPolynomial_homogeneous G

theorem polynomialProgram_graphQuartic (p : ClauseProgram 1) (bound : NumExpr 1) (input : Word) :
    GraphQuarticInput (SAT.encode ((polynomialProgram p bound).emit input (fun _ => input.length))) := by
  rw [polynomialProgram_emit]
  let B := bound.eval (fun _ => input.length)
  let G := boost (M:=boosterCount p B) (emittedGraph p B input (fun _ => input.length))
  let rows := (polynomialBody p bound).emit input (fun _ => input.length)
  have hr : ∀ (M : Type) [AddCommMonoid M] (f : Row → M), rowSum f rows = graphSum f Fin.val G :=
    fun _ _ f => polynomialBody_correct f p bound input input.length
  exact ⟨outputVariables p B,outputThreshold p B,rows,G,rfl,
    rows_valid_of_graphSum G rows hr,(hr _ _).trans (graphSum_polynomial G)⟩

/-- The hardness already holds on the restricted graph-quartic SOS inputs. -/
theorem graphQuartic_np_hard : _root_.Lemmata.MinimumSOSBasis.Dependency.Complexity.NPHard GraphQuarticLanguage := by
  intro L hL
  obtain ⟨p,hp⟩ := CookLevinEmitter.inNP_emitter hL
  obtain ⟨bound,hbound⟩ := exists_bound p
  refine ⟨fun input => SAT.encode ((polynomialProgram p bound).emit input (fun _ => input.length)),
    polyTime_emitter (polynomialProgram p bound),?_⟩
  intro input
  have hs := (hp input).trans ((SAT.SAT_encode_iff _).trans (polynomialProgram_reduces p bound hbound input))
  exact hs.trans (and_iff_right (polynomialProgram_graphQuartic p bound input)).symm

end Lemmata.MinimumSOSBasis.Hardness
