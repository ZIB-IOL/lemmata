module

public import Lemmata.MinimumSOSBasis.Statement
public import Lemmata.MinimumSOSBasis.GlobalReduction

@[expose] public section

namespace Lemmata.MinimumSOSBasis

-- DOCS_BEGIN_MAIN
/-- Selecting a smallest monomial basis across all real SOS decompositions is NP-hard. -/
theorem globalSOSBasis_np_hard : GlobalSOSBasisNPHard := by
  intro L hL
  obtain ⟨f, hf, h⟩ := global_reduction_with_squares L hL
  exact ⟨f, hf, fun w => (h w).2⟩

/-- The reduction outputs the rational SOS summands along with the quartic,
whose nonzero coefficients belong to {1, 2}. -/
theorem globalSOSBasis_explicit_hardness : ExplicitGlobalSOSBasisHardness :=
  global_reduction_with_squares

/-- Restricting the global basis problem to graph quartics preserves NP-hardness. -/
theorem graphQuartic_globalSOSBasis_np_hard : GraphQuarticGlobalSOSBasisNPHard := by
  intro L hL
  obtain ⟨f, hf, h⟩ := Hardness.graphQuartic_np_hard L hL
  exact ⟨f, hf, fun w => (h w).trans (and_congr_right fun _ => (globalSOSBasisLanguage_iff _).symm)⟩

/-- Canonical Gram diagonal-support minimization is NP-hard under
polynomial-time many-one reductions on binary words. -/
theorem sparseGram_np_hard : SparseGramNPHard :=
  Hardness.np_hard

/-- Hardness already holds for the homogeneous quartic SOS graph polynomials. -/
theorem graphQuartic_sparseGram_np_hard : GraphQuarticNPHard :=
  Hardness.graphQuartic_np_hard

/-- The exact minimum support is the vertex count plus the minimum number
of edges whose deletion leaves a disjoint union of cliques. -/
theorem graph_quartic_optimum_identity {n : ℕ} (G : SimpleGraph (Fin n)) :
    gramOptimum G = n + clusterOptimum G :=
  optimum_identity G

/-- Every graph quartic is a sum of squares, independently of the threshold. -/
theorem graph_quartic_sos {n : ℕ} (G : SimpleGraph (Fin n)) :
    IsSumSq (graphPolynomial G) :=
  graphPolynomial_isSumSq G
-- DOCS_END_MAIN

end Lemmata.MinimumSOSBasis
