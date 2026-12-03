module

public import Lemmata.MatchingSymmetricSDP.Statement
public import Lemmata.MatchingSymmetricSDP.Proof.SumOfSquares
public import Lemmata.MatchingSymmetricSDP.Proof.DerivationTheorem
public import Lemmata.MatchingSymmetricSDP.Proof.MainTheorem
public import Lemmata.MatchingSymmetricSDP.Proof.Literal
public import Lemmata.MatchingSymmetricSDP.Proof.TourDerivationTheorem
public import Lemmata.MatchingSymmetricSDP.Proof.TourLiteral
public import Lemmata.MatchingSymmetricSDP.Proof.TourMain

@[expose] public section

/-!
# The matching problem has no small symmetric SDP

Each theorem proves the proposition of the same name in `Statement.lean`. The proofs are in
`Proof/`.
-/

namespace Lemmata.MatchingSymmetricSDP

open Lemmata.ExtendedFormulations Equiv

-- DOCS_BEGIN_MAIN
/-- Perfect matchings with the same edges inside a small set are conjugate by an even permutation
that fixes the set pointwise. -/
theorem even_permutation : EvenPermutation := fun W _ _ h₁ h₂ hW h =>
  exists_even_perm_of_agreeOn W h₁ h₂ hW h

/-- The functions of a small invariant set of functions on the perfect matchings are juntas. -/
theorem matching_juntas : MatchingJuntas := fun k H hn hk hfin hcard hinv =>
  isJunta_of_invariant k H hn hk hfin hcard hinv

/-- A small symmetric SDP formulation of the matching problem gives sums of squares of juntas. -/
theorem symmetric_sdp_juntas : SymmetricSDPJuntas := fun ε k L P p w ρ hn hk hd hsdp U hU =>
  sumOfSquares_juntas ε k L P p w ρ hn hk hd hsdp U hU

/-- Derivations from the matching constraints vanish at the perfect matchings. -/
theorem derivations_vanish : DerivationsVanish := fun _ _ _ _ hμ hF =>
  eval_of_mem_derivations hμ hF

/-- Derivations can be weakened, multiplied by polynomials and moved by permutations. -/
theorem derivation_rules : DerivationRules := fun S _ _ _ _ hF =>
  ⟨fun h => derivations_mono S h hF, fun hq => mul_mem_derivations hF hq,
    fun _ hσ => permPoly_mem_derivations hσ hF⟩

/-- Multiplying by the variable of a new edge raises the degree of a derivation by one. -/
theorem degree_increase : DegreeIncrease := fun _ _ _ _ _ ha hb hab hF =>
  mul_edgeVar_mem_derivations ha hb hab hF

/-- The symmetrization of a polynomial is congruent to a constant. -/
theorem symmetrization_constant : SymmetrizationConstant := fun S d _ hG hd =>
  symm_sub_const_mem S d hG hd

/-- A polynomial that vanishes on the perfect matchings of a clique has a derivation of degree
`2 deg F - 1`. -/
theorem derivation_theorem_clique : DerivationTheoremClique := fun S F hS hF hvan =>
  mem_derivations_of_eval_eq_zero F.totalDegree S hS F hF le_rfl hvan

/-- A polynomial that vanishes on the perfect matchings of the complete graph has a derivation of
degree `2 deg F - 1`. -/
theorem derivation_theorem : DerivationTheorem := fun F hV hvan =>
  mem_derivations_univ_of_eval_eq_zero hV F hvan

/-- For cliques with at least two vertices the degree of a derivation is the one of the paper. -/
theorem derivations_literal : DerivationsLiteral := fun _ d hS => derivations_eq_span_mul hS d

/-- A junta is the restriction of a polynomial of low degree. -/
theorem junta_polynomial : JuntaPolynomial := fun _ _ hh => exists_poly_of_isJunta hh

/-- A small symmetric SDP formulation of the matching problem gives a sum of squares refutation
of low degree for odd cliques. -/
theorem symmetric_sdp_refutation : SymmetricSDPRefutation :=
  fun ε k m L P p w ρ hε hn hV hm hmn hk2 hk hlt hsdp =>
    exists_refutation_of_sdp ε k m L P p w ρ hε hn hV hm hmn hk2 hk hlt hsdp

/-- The matching problem has no small symmetric SDP, given a degree bound for odd cliques. -/
theorem symmetric_sdp_bound : SymmetricSDPBound :=
  fun lb hlb _ _ _ _ _ _ _ _ _ ε k m L P p w ρ hε hn hV hm hmn hk2 hk hkm hsdp =>
    choose_le_of_oddCliqueDegreeBound lb hlb ε k m L P p w ρ hε hn hV hm hmn hk2 hk hkm hsdp

/-- With a linear degree bound for odd cliques, symmetric SDP formulations of the matching
problem have exponential size. -/
theorem symmetric_sdp_exponential : SymmetricSDPExponential :=
  fun t ht hlb _ _ _ _ _ _ _ _ _ ε L P p w ρ hε hn hV hnt hsdp =>
    two_pow_le_of_oddCliqueDegreeBound t ht hlb ε L P p w ρ hε hn hV hnt hsdp

/-- Derivations from the tour constraints vanish at the tours. -/
theorem tour_derivations_vanish : TourDerivationsVanish := fun _ _ _ _ _ hπ hF =>
  Tour.eval_of_mem hπ hF

/-- Derivations from the tour constraints can be weakened, multiplied by polynomials and moved by
permutations of the vertices. -/
theorem tour_derivation_rules : TourDerivationRules := fun S T _ _ _ _ hF =>
  ⟨fun h => Tour.derivations_mono S T h hF, fun hq => Tour.mul_mem hF hq,
    fun _ hσ => Tour.vertexPerm_mem hσ hF⟩

/-- Multiplying by the variable of a new cell raises the degree of a derivation by one. -/
theorem tour_degree_increase : TourDegreeIncrease := fun _ _ _ _ _ _ ha hb hF =>
  Tour.mul_X_mem ha hb hF

/-- The symmetrization of a tour polynomial is congruent to a constant. -/
theorem tour_symmetrization_constant : TourSymmetrizationConstant := fun S T d _ hG hd => by
  classical
  exact Tour.tourSymm_sub_const_mem S T d hG hd

/-- A polynomial that vanishes on the tours of a set of vertices through a set of positions has
a derivation of degree `2 deg F - 1`. -/
theorem tour_derivation_theorem_sets : TourDerivationTheoremSets := fun S T F hST hF hvan => by
  classical
  exact Tour.mem_of_eval_eq_zero F.totalDegree S T hST F hF le_rfl hvan

/-- A polynomial that vanishes on all tours has a derivation of degree `2 deg F - 1`. -/
theorem tour_derivation_theorem : TourDerivationTheorem := fun F hcard hvan => by
  classical
  exact Tour.mem_univ_of_eval_eq_zero hcard F hvan

/-- For sets of the same size the degree of a derivation from the tour constraints is the one of
the paper. -/
theorem tour_derivations_literal : TourDerivationsLiteral := fun _ _ d hST =>
  Tour.derivations_eq_span_mul hST d

/-- The optimum is a lower bound on the values of the tours, and it is attained. -/
theorem tour_opt_spec : TourOptSpec := fun _ d =>
  ⟨fun σ => Tour.tourOpt_le d σ, fun h => by
    have := h
    exact Tour.exists_tourValue_eq_tourOpt d⟩

/-- The functions of a small invariant set of functions on the tours are juntas. -/
theorem tour_juntas : TourJuntas := fun _ k H hn hk hfin hcard hinv =>
  Tour.isTourJunta_of_invariant k H hn hk hfin hcard hinv

/-- Doubled tours have the value of the tour, are optimal among the tours of the doubled
instance, and differ by even permutations. -/
theorem even_tours : EvenTours := fun _ _ hd =>
  ⟨Tour.isMetric_doubleMetric hd, Tour.doubleTour_injective,
    fun σ => Tour.tourValue_doubleTour hd.2.1 σ, fun τ => by
      obtain ⟨σ, hσ⟩ := Tour.exists_tourValue_le_double hd τ
      exact ⟨σ, by rw [Tour.tourValue_doubleTour hd.2.1]; exact hσ⟩,
    fun σ₁ σ₂ => Tour.sign_doubleTour σ₁ σ₂⟩

/-- The doubled instance has the same optimum. -/
theorem tour_opt_double : TourOptDouble := fun n _ hd => Tour.tourOpt_doubleMetric hd n

/-- The polynomial of the value of a tour takes the value of the tour at its point. -/
theorem tour_poly_value : TourPolyValue := fun _ d σ => Tour.eval_tourPoly d σ

/-- A lower bound proved by a sum of squares relaxation holds for all tours. -/
theorem lasserre_bound_sound : LasserreBoundSound := fun _ _ _ _ h σ =>
  Tour.le_tourValue_of_isLasserreBound h σ

/-- A function of the positions of the vertices in a set `W` is a polynomial of degree at most
`|W|`. -/
theorem positions_polynomial : PositionsPolynomial := fun _ W g hg =>
  Tour.exists_poly_of_positions W g hg

/-- A small symmetric SDP formulation of the traveling salesperson problem on `2n` vertices shows
that a sum of squares relaxation of low level is as good on `n` vertices. -/
theorem lasserre_optimal : LasserreOptimal :=
  fun _ k ρ L P p w r hV hn hk2 hk hlt hsdp _ hd =>
    Tour.isLasserreBound_of_sdp k ρ L P p w r hV hn hk2 hk hlt hsdp hd
-- DOCS_END_MAIN

end Lemmata.MatchingSymmetricSDP
