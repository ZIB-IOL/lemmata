module

public import Lemmata.ExtendedFormulations.Statement
public import Lemmata.ExtendedFormulations.Proof.Duality
public import Lemmata.ExtendedFormulations.Proof.Sandwich
public import Lemmata.ExtendedFormulations.Proof.Calculus
public import Lemmata.ExtendedFormulations.Proof.RankAlgebra
public import Lemmata.ExtendedFormulations.Proof.Cover
public import Lemmata.ExtendedFormulations.Proof.PSDAlgebra
public import Lemmata.ExtendedFormulations.Proof.PSDCalculus
public import Lemmata.ExtendedFormulations.Proof.Problem
public import Lemmata.ExtendedFormulations.Proof.SeedLaw
public import Lemmata.ExtendedFormulations.Proof.Symmetric
public import Lemmata.ExtendedFormulations.Proof.Union
public import Lemmata.ExtendedFormulations.Proof.PSDRankBound
public import Lemmata.ExtendedFormulations.Proof.Relabel
public import Lemmata.ExtendedFormulations.Proof.Cut
public import Lemmata.ExtendedFormulations.Proof.LogBound
public import Lemmata.ExtendedFormulations.Proof.PSDSquare
public import Lemmata.ExtendedFormulations.Proof.SumOfSquares
public import Lemmata.ExtendedFormulations.Proof.Matching
public import Lemmata.ExtendedFormulations.Proof.MatchingProblem
public import Lemmata.ExtendedFormulations.Proof.MatchingOn
public import Lemmata.ExtendedFormulations.Proof.SeedFormula
public import Lemmata.ExtendedFormulations.Proof.SpanningTree
public import Lemmata.ExtendedFormulations.Proof.Binomial
public import Lemmata.ExtendedFormulations.Proof.GraphProblems
public import Lemmata.ExtendedFormulations.Proof.Bundled
public import Lemmata.ExtendedFormulations.Proof.SelfScaled

@[expose] public section

/-!
# Extended formulations: the core

Each theorem proves the proposition of the same name in `Statement.lean`. The proofs are in
`Proof/`.
-/

namespace Lemmata.ExtendedFormulations

-- DOCS_BEGIN_MAIN
/-- Farkas' lemma for finitely many functionals on a vector space over an ordered field. -/
theorem farkas_lemma : FarkasLemma := fun a c h => Proof.farkas a c h

/-- Farkas' lemma for an affine function that is nonnegative on a nonempty polyhedron. -/
theorem affine_farkas : AffineFarkas := fun s w hne hw => Proof.affine_farkas s w hne hw

/-- The affine form of Farkas' lemma on an affine subspace. -/
theorem affine_farkas_on : AffineFarkasOn := fun L s w hne hw =>
  Proof.affine_farkas_on L s w hne hw

/-- The certificate of an infeasible system of affine inequalities. -/
theorem farkas_infeasible : FarkasInfeasible := fun s => Proof.farkas_infeasible s

/-- Linear programming duality, with attainment. -/
theorem lp_duality : LPDuality := fun s w hne hb => Proof.lp_duality s w hne hb

/-- The nonnegative rank through factorizations. -/
theorem nonnegRank_spec : NonnegRankSpec := fun _ =>
  ⟨fun _ => nonnegRank_le_iff, fun _ _ h => h.nonnegRank_le⟩

/-- The LP rank through factorizations. -/
theorem lpRank_spec : LPRankSpec := fun _ =>
  ⟨fun _ => lpRank_le_iff, fun _ _ _ h => h.lpRank_le⟩

/-- LP rank and nonnegative rank differ by at most one. -/
theorem lpRank_bounds : LPRankBounds := fun M =>
  ⟨Proof.lpRank_le_nonnegRank M, Proof.nonnegRank_le_lpRank_add_one M⟩

/-- Two rows with zeros and constant sum absorb the shift of an LP factorization. -/
theorem absorb_shift : AbsorbShift := fun _ _ _ _ h _ _ _ hc hsum hz₁ hz₂ =>
  h.absorb hc hsum hz₁ hz₂

/-- Two rows with constant sum, one of them not constant: the LP rank is the nonnegative rank. -/
theorem lpRank_eq_nonnegRank : LPRankEqNonnegRank := fun M _ _ _ hsum ⟨_, _, hne⟩ =>
  Proof.lpRank_eq_nonnegRank_of_rows M hsum hne

/-- Neither rank increases when rows and columns are selected. -/
theorem rank_submatrix : RankSubmatrix := fun M f g =>
  ⟨Proof.nonnegRank_submatrix_le M f g, Proof.lpRank_submatrix_le M f g⟩

/-- The nonnegative rank through bundled factorizations. -/
theorem bundled_rank : BundledRank := fun _ =>
  ⟨fun _ => nonnegativeRank_le_iff, fun _ h => le_nonnegativeRank h,
    fun _ F => exists_minimal_factorization F⟩

/-- An LP formulation of a matrix gives an LP factorization of the same size. -/
theorem formulation_factorization : FormulationFactorization := fun M L s p w h =>
  Proof.formulation_factorization M L s p w h

/-- An LP factorization of a matrix is an LP formulation over the nonnegative orthant. -/
theorem factorization_formulation : FactorizationFormulation := fun M T U μ h =>
  Proof.factorization_formulation M T U μ h

/-- The LP rank is the least number of inequalities of an LP formulation. -/
theorem formulation_complexity : FormulationComplexity := fun M r =>
  Proof.formulation_complexity M r

/-- The extension complexity through extensions. -/
theorem xc_spec : XcSpec := fun _ => ⟨fun _ => xc_le_iff, fun _ _ _ h => h.xc_le⟩

/-- An extension between points and inequalities gives an LP factorization of the slack matrix. -/
theorem extension_factorization : ExtensionFactorization := fun _ _ _ _ h v hK hv hh =>
  Proof.extension_factorization hK h v hv hh

/-- An LP factorization of a slack matrix gives an extension between points and inequalities. -/
theorem factorization_extension : FactorizationExtension := fun h v T U μ hf =>
  Proof.factorization_extension h v T U μ hf

/-- The factorization theorem for pairs. -/
theorem sandwich_theorem : SandwichTheorem := fun h v => Proof.sandwich h v

/-- The LP rank of a slack matrix is a lower bound on the extension complexity. -/
theorem slack_lower_bound_lp : SlackLowerBoundLP := fun _ h v hv hh =>
  Proof.lpRank_slackMatrix_le_xc h v hv hh

/-- The nonnegative rank of a slack matrix is a lower bound on the extension complexity. -/
theorem slack_lower_bound : SlackLowerBound := fun h v hh hne =>
  Proof.nonnegRank_slackMatrix_le_xc h v hh hne

/-- Yannakakis' theorem with the LP rank. -/
theorem yannakakis_lp : YannakakisLP := fun h v hP => Proof.yannakakis_lp h v hP

/-- Yannakakis' theorem for polytopes with two distinct points. -/
theorem yannakakis_polytope : YannakakisPolytope := fun h v hP hne =>
  Proof.yannakakis_polytope h v hP hne

/-- The extension complexity does not increase under affine maps. -/
theorem xc_image : XcImage := fun g P => Proof.xc_image_le g P

/-- The extension complexity does not increase under slicing by an affine subspace. -/
theorem xc_slice : XcSlice := fun P A => Proof.xc_inter_affine_le P A

/-- A projection of a face has at most the extension complexity of the set. -/
theorem xc_face_projection : XcFaceProjection := fun P g π => xc_image_face_le P g π

/-- Intersecting with a halfspace costs at most one inequality. -/
theorem xc_halfspace : XcHalfspace := fun P g => Proof.xc_inter_halfspace_le P g

/-- The extension complexity of a product is at most the sum. -/
theorem xc_product : XcProduct := fun P Q => Proof.xc_prod_le P Q

/-- The extension complexity of an intersection is at most the sum. -/
theorem xc_intersection : XcIntersection := fun P Q => Proof.xc_inter_le P Q

/-- A polyhedron with `m` inequalities has extension complexity at most `m`. -/
theorem xc_polyhedron : XcPolyhedron := fun h => Proof.xc_polyhedron_le h

/-- The convex hull of `n` points has extension complexity at most `n`. -/
theorem xc_convexHull : XcConvexHull := fun v => Proof.xc_convexHull_le v

/-- The faces of a convex hull are the convex hulls of the points on them. -/
theorem convexHull_face : ConvexHullFace := fun v g hg => Proof.convexHull_inter_zero v g hg

/-- Balas' bound for the convex hull of a union. -/
theorem xc_convexHull_union : XcConvexHullUnion := fun P₁ P₂ h₁ h₂ =>
  Proof.xc_convexHull_union_le P₁ P₂ h₁ h₂

/-- The convex hull of finitely many points contains no half-line. -/
theorem convexHull_no_halfLine : ConvexHullNoHalfLine := fun v x d h =>
  Proof.convexHull_no_halfLine v x d h

/-- Monotonicity, sets in between and affine images for pairs. -/
theorem xcPair_rules : XcPairRules := fun P Q =>
  ⟨fun _ _ hP hQ => (xcPair_mono_right hQ).trans (xcPair_mono_left hP),
    fun _ h1 h2 => xcPair_le_xc h1 h2, fun g => xcPair_image_le g P Q⟩

/-- The rank is at most the nonnegative rank. -/
theorem rank_le_nonnegRank : RankLeNonnegRank := fun M => Proof.rank_le_nonnegRank M

/-- The nonnegative rank is at most the number of rows and the number of columns. -/
theorem nonnegRank_le_card : NonnegRankLeCard := fun M hM =>
  ⟨Proof.nonnegRank_le_card_rows M hM, Proof.nonnegRank_le_card_cols M hM⟩

/-- A matrix and its transpose have the same nonnegative rank. -/
theorem nonnegRank_transpose : NonnegRankTranspose := fun M => Proof.nonnegRank_transpose M

/-- Both ranks are subadditive. -/
theorem rank_add : RankAdd := fun M N => ⟨Proof.nonnegRank_add_le M N, Proof.lpRank_add_le M N⟩

/-- Products with nonnegative matrices do not increase the nonnegative rank. -/
theorem nonnegRank_mul : NonnegRankMul := fun A M B hA hB =>
  ⟨Proof.nonnegRank_mul_left_le A hA M, Proof.nonnegRank_mul_right_le M B hB⟩

/-- Products with nonnegative matrices do not increase the LP rank, with unit column sums on the
right. -/
theorem lpRank_mul : LPRankMul := fun A M B hA hB hsum =>
  ⟨Proof.lpRank_mul_left_le A hA M, Proof.lpRank_mul_right_le M B hB hsum⟩

/-- The nonnegative rank is submultiplicative under the Kronecker product. -/
theorem nonnegRank_kronecker : NonnegRankKronecker := fun M N =>
  Proof.nonnegRank_kronecker_le M N

/-- The nonnegative rank is submultiplicative under the entrywise product. -/
theorem nonnegRank_hadamard : NonnegRankHadamard := fun M N => Proof.nonnegRank_hadamard_le M N

/-- Nonnegative scaling of rows and columns does not increase the nonnegative rank. -/
theorem nonnegRank_scale : NonnegRankScale := fun M d e hd he =>
  Proof.nonnegRank_scale_le M d e hd he

/-- Nonnegative rank zero and nonnegative rank at most one. -/
theorem nonnegRank_small : NonnegRankSmall := fun M =>
  ⟨nonnegRank_eq_zero_iff, Proof.nonnegRank_le_one_iff M⟩

/-- The rectangle covering number through covers. -/
theorem rectangleCover_spec : RectangleCoverSpec := fun _ =>
  ⟨fun _ => rectangleCoverNumber_le_iff, fun _ _ h => h.number_le⟩

/-- The rank-one terms of a nonnegative factorization cover the support by rectangles. -/
theorem factorization_cover : FactorizationCover := fun _ _ _ h =>
  Proof.rectangleCover_of_factorization h

/-- The rectangle covering number of the support is at most the nonnegative rank. -/
theorem rectangleCover_bound : RectangleCoverBound := fun M =>
  Proof.rectangleCoverNumber_le_nonnegRank M

/-- A fooling set bounds the rectangle covering number from below. -/
theorem foolingSet_bound : FoolingSetBound := fun _ _ hF =>
  Proof.foolingSet_le_rectangleCoverNumber hF

/-- Weights with light rectangles bound the size of a rectangle cover from below. -/
theorem weightedCover_bound : WeightedCoverBound := fun _ _ _ w c hc hw hrect =>
  Proof.weight_le_cover hc w hw c hrect

/-- The hyperplane separation bound. -/
theorem hyperplane_separation : HyperplaneSeparation := fun _ _ _ W _ _ h hm0 hm hW =>
  Proof.hyperplane_separation h W hm0 hm hW

/-- A matrix of LP rank `r` has at most `2^r` columns with different zero patterns. -/
theorem logarithmic_bound : LogarithmicBound := fun M C r hC hr =>
  Proof.card_le_two_pow_of_lpRank M C r hC hr

/-- A set with an extension with `r` inequalities has at most `2^r` vertices. -/
theorem vertex_count_bound : VertexCountBound := fun K h v C r hv hh hC hr =>
  Proof.card_le_two_pow_of_xc K h v C r hv hh hC hr

/-- The support of a slack matrix has a rectangle cover with at most `xc` rectangles. -/
theorem slack_cover_bound : SlackCoverBound := fun h v hh hne =>
  Proof.rectangleCover_slack_le_xc h v hh hne

/-- The self-scaled bound through dominated decompositions. -/
theorem selfScaled_spec : SelfScaledSpec := fun M =>
  ⟨fun w T U h => Proof.selfScaledBound_le M w T U h, fun b h => Proof.le_selfScaledBound M b h⟩

/-- The self-scaled bound is at most the nonnegative rank. -/
theorem selfScaled_le_nonnegRank : SelfScaledLeNonnegRank := fun M =>
  Proof.selfScaledBound_le_nonnegRank M

/-- Weighted positive entries bound the self-scaled bound from below. -/
theorem selfScaled_weighted_bound : SelfScaledWeightedBound :=
  fun M row col w c hw hpos hrect => Proof.weighted_le_selfScaledBound M row col w c hw hpos hrect

/-- The self-scaled bound of a slack matrix is at most the extension complexity. -/
theorem selfScaled_slack_bound : SelfScaledSlackBound := fun h v hh hne =>
  Proof.selfScaledBound_slack_le_xc h v hh hne

/-- The entries of the matrix of unique disjointness. -/
theorem udisj_entries : UdisjEntries := fun a b =>
  ⟨udisjMatrix_nonneg a b, udisjMatrix_of_disjoint, by
    have h := udisjMatrix_ne_zero_iff a b
    constructor
    · intro h0
      by_contra h1
      exact (h.mpr h1) h0
    · intro h1
      by_contra h0
      exact (h.mp h0) h1⟩

/-- A valid set of pairs of disjoint subsets of an `n`-element set has at most `2 ^ n`
elements. -/
theorem disjoint_pairs_bound : DisjointPairsBound := fun R h1 h2 =>
  Proof.disjoint_pairs_bound R h1 h2

/-- There are `3 ^ n` disjoint pairs, and a rectangle in the support contains at most `2 ^ n`. -/
theorem disjoint_pairs_count : DisjointPairsCount :=
  ⟨card_disjoint_pairs, fun A B h R hR => Proof.card_disjoint_in_rectangle A B h R hR⟩

/-- The nonnegative rank of the matrix of unique disjointness is at least `(3/2) ^ n`. -/
theorem nonnegRank_udisj : NonnegRankUdisj := fun k hk =>
  ⟨natCast_lt_of_forall_le Proof.rectangleCoverNumber_udisj k hk,
    natCast_lt_of_forall_le Proof.nonnegRank_udisj k hk⟩

/-- The matrix of unique disjointness is a slack matrix of the correlation polytope. -/
theorem cor_slack : CorSlack := ⟨Proof.cor_slack, corPolytope_subset_corRelaxation⟩

/-- The extension complexity of the correlation polytope is between `(3/2) ^ n` and `2 ^ n`. -/
theorem xc_corPolytope : XcCorPolytope :=
  ⟨fun k hk => natCast_lt_of_forall_le Proof.xc_corPolytope k hk, Proof.xc_corPolytope_le⟩

/-- The cut polytope on `n + 1` vertices and the correlation polytope of an `n`-element set
are linearly isomorphic. -/
theorem cut_correlation : CutCorrelation := Proof.cut_correlation

/-- The extension complexity of the cut polytope is monotone in the vertex set. -/
theorem xc_cut_mono : XcCutMono := fun f =>
  ⟨⟨LinearMap.funLeft ℝ ℝ (edgeMap f), fun _ _ _ _ _ => rfl, funLeft_image_cutPolytope f⟩,
    Proof.xc_cut_mono f⟩

/-- The extension complexity of the cut polytope on `n` vertices is at least
`(3/2) ^ (n - 1)`. -/
theorem xc_cutPolytope : XcCutPolytope :=
  ⟨Proof.xc_cutPolytope_option, fun hV k hk =>
    natCast_lt_of_forall_le (Proof.xc_cutPolytope hV) k hk⟩

/-- A finite set with an even number of elements has a perfect matching. -/
theorem perfectMatching_exists : PerfectMatchingExists := fun h => exists_isPerfectMatching h

/-- The number of crossing edges of a perfect matching has the parity of the set. -/
theorem crossing_parity : CrossingParity := fun _ hμ U =>
  ⟨odd_crossing_iff hμ U, fun hU => one_le_crossing hμ hU⟩

/-- The edges inside a set and the crossing edges account for its vertices. -/
theorem insideEdges_spec : InsideEdgesSpec := fun μ U =>
  ⟨insideEdges_eq μ U, fun hμ hU => insideEdges_le hμ hU⟩

/-- Perfect matchings and their crossing numbers are transported along bijections. -/
theorem matching_relabel : MatchingRelabel := fun e μ =>
  ⟨fun hμ => hμ.conjMap e, fun U => crossing_conjMap e μ U⟩

/-- Perfect matchings of a set of vertices: existence, a new edge, and parity. -/
theorem perfectMatchingOn_spec : PerfectMatchingOnSpec := fun S =>
  ⟨fun h => exists_isPerfectMatchingOn _ S rfl h,
    fun μ a b hμ ha hb hab => ⟨addEdge a b μ, hμ.addEdge ha hb hab, addEdge_left a b μ,
      fun _ hx => addEdge_of_ne μ (fun e => ha (e ▸ hx)) fun e => hb (e ▸ hx)⟩,
    fun _ _ hμ hU => hμ.odd_crossing_iff hU⟩

/-- The perfect matchings of the set of all vertices are the perfect matchings. -/
theorem perfectMatchingOn_univ : PerfectMatchingOnUniv := fun _ => isPerfectMatchingOn_univ_iff

/-- The slack matrix of the matching problem on odd sets, and its rank. -/
theorem matching_problem_slack : MatchingProblemSlack := fun _ _ ε =>
  ⟨fun μ U => matching_slack_eq ε μ.1 U.1, Proof.nonnegRank_matchingSlack_le ε⟩

/-- The complement of a vertex cover is an independent set, and conversely. -/
theorem vertexCover_compl : VertexCoverCompl := fun G U => by
  constructor
  · intro h a ha b hb hab
    rw [Finset.mem_compl] at ha hb
    exact (h a b hab).elim ha hb
  · intro h a b hab
    by_contra hne
    rw [not_or] at hne
    exact h a (Finset.mem_compl.mpr hne.1) b (Finset.mem_compl.mpr hne.2) hab

/-- The optima of the vertex cover and independent set instances are attained. -/
theorem graphOptimum_spec : GraphOptimumSpec := fun G W =>
  ⟨⟨fun U hU => vertexCoverOpt_le G W ⟨U, hU⟩, exists_vertexCover_eq G W⟩,
    fun I hI => le_independentSetOpt G W ⟨I, hI⟩, exists_independentSet_eq G W⟩

/-- Larger approximation factors do not increase the formulation complexities. -/
theorem graphFactor_monotone : GraphFactorMonotone := fun G _ _ h =>
  ⟨fun hρ => fcVertexCover_anti G hρ h, fcIndependentSet_anti G h⟩

/-- The entries of the incidence vector of a graph. -/
theorem graphIncidence_spec : GraphIncidenceSpec := fun _ _ _ =>
  ⟨fun h => graphIncidence_of_mem h, fun h => graphIncidence_of_notMem h⟩

/-- The action of the permutations of the vertices on the edge space. -/
theorem edgeAction_spec : EdgeActionSpec := fun _ _ _ _ => rfl

/-- Incidence vectors and the spanning tree polytope under a permutation of the vertices. -/
theorem graphIncidence_relabel : GraphIncidenceRelabel := fun g =>
  ⟨fun G => graphIncidence_map g G, fun _ hx => edgeAction_mem_spanningTreePolytope g hx⟩

/-- A forest has at most `|U| - 1` edges inside a nonempty finite set `U`. -/
theorem forest_edges_inside : ForestEdgesInside := fun _ hG U hU =>
  sum_graphIncidence_sym2_le hG U hU

/-- The subtour inequalities hold on the spanning tree polytope. -/
theorem subtour_inequalities : SubtourInequalities := fun _ hx => spanningTreePolytope_valid hx

/-- Farkas' lemma for spectrahedra, without a strictly feasible point. -/
theorem sdp_farkas : SDPFarkas := fun L G w hne hw => Proof.sdp_farkas L G w hne hw

/-- The trace of a product of two positive semidefinite matrices is nonnegative. -/
theorem trace_mul_nonneg : TraceMulNonneg := fun _ _ hA hB => Proof.trace_mul_nonneg hA hB

/-- The PSD rank through factorizations. -/
theorem psdRank_spec : PSDRankSpec := fun _ =>
  ⟨fun _ => psdRank_le_iff, fun _ _ h => h.psdRank_le⟩

/-- The SDP rank through factorizations. -/
theorem sdpRank_spec : SDPRankSpec := fun _ =>
  ⟨fun _ => sdpRank_le_iff, fun _ _ _ h => h.sdpRank_le⟩

/-- SDP rank and PSD rank differ by at most one. -/
theorem sdpRank_bounds : SDPRankBounds := fun M =>
  ⟨Proof.sdpRank_le_psdRank M, Proof.psdRank_le_sdpRank_add_one M⟩

/-- The semidefinite ranks are at most the linear ones. -/
theorem semidefinite_le_linear : SemidefiniteLeLinear := fun M =>
  ⟨Proof.psdRank_le_nonnegRank M, Proof.sdpRank_le_lpRank M⟩

/-- Neither semidefinite rank increases when rows and columns are selected. -/
theorem psdRank_submatrix : PSDRankSubmatrix := fun M f g =>
  ⟨Proof.psdRank_submatrix_le M f g, Proof.sdpRank_submatrix_le M f g⟩

/-- Two rows with zeros and constant sum absorb the shift of an SDP factorization. -/
theorem absorb_shift_sdp : AbsorbShiftSDP := fun _ _ _ _ h _ _ _ hc hsum hz₁ hz₂ =>
  h.absorb hc hsum hz₁ hz₂

/-- Two rows with constant sum, one of them not constant: the SDP rank is the PSD rank. -/
theorem sdpRank_eq_psdRank : SDPRankEqPSDRank := fun M _ _ _ hsum ⟨_, _, hne⟩ =>
  Proof.sdpRank_eq_psdRank_of_rows M hsum hne

/-- A matrix and its transpose have the same PSD rank. -/
theorem psdRank_transpose : PSDRankTranspose := fun M => Proof.psdRank_transpose M

/-- Both semidefinite ranks are subadditive. -/
theorem psdRank_add : PSDRankAdd := fun M N =>
  ⟨Proof.psdRank_add_le M N, Proof.sdpRank_add_le M N⟩

/-- Products with nonnegative matrices do not increase the PSD rank. -/
theorem psdRank_mul : PSDRankMul := fun R M C hR hC =>
  ⟨Proof.psdRank_mul_left_le R hR M, Proof.psdRank_mul_right_le M C hC⟩

/-- Products with nonnegative matrices do not increase the SDP rank, with unit column sums on
the right. -/
theorem sdpRank_mul : SDPRankMul := fun R M C hR hC hsum =>
  ⟨Proof.sdpRank_mul_left_le R hR M, Proof.sdpRank_mul_right_le M C hC hsum⟩

/-- The PSD rank is submultiplicative under the Kronecker product. -/
theorem psdRank_kronecker : PSDRankKronecker := fun M N => Proof.psdRank_kronecker_le M N

/-- The PSD rank is submultiplicative under the entrywise product. -/
theorem psdRank_hadamard : PSDRankHadamard := fun M N => Proof.psdRank_hadamard_le M N

/-- The rank is at most the dimension of the symmetric matrices of the size of the PSD rank. -/
theorem rank_le_psdRank : RankLePSDRank := fun M r h => Proof.rank_le_choose_of_psdRank_le M r h

/-- An SDP formulation of a matrix gives an SDP factorization of the same size. -/
theorem sdp_formulation_factorization : SDPFormulationFactorization := fun M L G p w h =>
  Proof.sdp_formulation_factorization M L G p w h

/-- An SDP factorization of a matrix is an SDP formulation over the positive semidefinite cone. -/
theorem sdp_factorization_formulation : SDPFactorizationFormulation := fun M A B μ h =>
  Proof.sdp_factorization_formulation M A B μ h

/-- The SDP rank is the least size of an SDP formulation. -/
theorem sdp_formulation_complexity : SDPFormulationComplexity := fun M r =>
  Proof.sdp_formulation_complexity M r

/-- The semidefinite extension complexity through extensions. -/
theorem xcPSD_spec : XcPSDSpec := fun _ => ⟨fun _ => xcPSD_le_iff, fun _ _ _ h => h.xcPSD_le⟩

/-- The semidefinite extension complexity is at most the extension complexity. -/
theorem xcPSD_le_xc : XcPSDLeXc := fun S => Proof.xcPSD_le_xc S

/-- A PSD extension between points and inequalities gives an SDP factorization of the slack
matrix. -/
theorem psd_extension_factorization : PSDExtensionFactorization := fun _ _ _ _ h v hK hv hh =>
  Proof.psd_extension_factorization hK h v hv hh

/-- An SDP factorization of a slack matrix gives a PSD extension between points and
inequalities. -/
theorem psd_factorization_extension : PSDFactorizationExtension := fun h v A B μ hf =>
  Proof.psd_factorization_extension h v A B μ hf

/-- The factorization theorem for pairs, semidefinite case. -/
theorem psd_sandwich_theorem : PSDSandwichTheorem := fun h v => Proof.psd_sandwich h v

/-- The SDP rank of a slack matrix is a lower bound on the semidefinite extension complexity. -/
theorem psd_slack_lower_bound_sdp : PSDSlackLowerBoundSDP := fun _ h v hv hh =>
  Proof.sdpRank_slackMatrix_le_xcPSD h v hv hh

/-- The PSD rank of a slack matrix is a lower bound on the semidefinite extension complexity. -/
theorem psd_slack_lower_bound : PSDSlackLowerBound := fun h v hh hne =>
  Proof.psdRank_slackMatrix_le_xcPSD h v hh hne

/-- Yannakakis' theorem, semidefinite case with the SDP rank. -/
theorem yannakakis_sdp : YannakakisSDP := fun h v hP => Proof.yannakakis_sdp h v hP

/-- Yannakakis' theorem, semidefinite case, for polytopes with two distinct points. -/
theorem yannakakis_psd : YannakakisPSD := fun h v hP hne => Proof.yannakakis_psd h v hP hne

/-- The semidefinite extension complexity does not increase under affine maps. -/
theorem xcPSD_image : XcPSDImage := fun g S => Proof.xcPSD_image_le g S

/-- The semidefinite extension complexity does not increase under slicing. -/
theorem xcPSD_slice : XcPSDSlice := fun S A => Proof.xcPSD_inter_affine_le S A

/-- The semidefinite extension complexity of a product is at most the sum. -/
theorem xcPSD_product : XcPSDProduct := fun S S' => Proof.xcPSD_prod_le S S'

/-- The semidefinite extension complexity of an intersection is at most the sum. -/
theorem xcPSD_intersection : XcPSDIntersection := fun S S' => Proof.xcPSD_inter_le S S'

/-- The PSD rank of an entrywise square is at most the size of a factorization. -/
theorem psdRank_square : PSDRankSquare := fun M t u h => Proof.psdRank_square M t u h

/-- The PSD rank of an entrywise square is at most the rank. -/
theorem psdRank_square_rank : PSDRankSquareRank := fun M N h => Proof.psdRank_square_rank M N h

/-- A polytope with a 0/1 slack matrix has a small semidefinite extension. -/
theorem xcPSD_zero_one : XcPSDZeroOne := fun h v hP h01 => Proof.xcPSD_zero_one h v hP h01

/-- The PSD rank of the matrix of unique disjointness is at most `n + 1`. -/
theorem psdRank_udisj : PSDRankUdisj := ⟨udisjMatrix_eq_sq, Proof.psdRank_udisj⟩

/-- Between the correlation polytope and its relaxation: linear extensions are large, and a
semidefinite extension is small. -/
theorem cor_sandwich : CorSandwich :=
  ⟨fun k hk => not_le.mp fun hx => absurd (Proof.xcPair_cor k hx) (not_le.mpr hk),
    Proof.xcPSDPair_cor⟩

/-- The dilates of the relaxation of the correlation polytope. -/
theorem cor_dilate : CorDilate := fun ρ hρ =>
  ⟨by
    rw [smul_corRelaxation_eq hρ]
    ext x
    simp only [Set.mem_ofPred_eq, corSlackDilate_apply, sub_nonneg],
  fun a b => by
    have h := congrFun (congrFun (slackMatrix_cor_dilate (α := _) ρ) a) b
    change corSlackDilate ρ a (corPoint b) = _ at h
    rw [corSlackDilate_apply] at h
    exact h,
  Proof.xcPair_cor_dilate_eq hρ⟩

/-- Shifts and row scaling increase neither the LP rank nor the SDP rank. -/
theorem row_operations : RowOperations := fun M t ht =>
  ⟨Proof.lpRank_shift_le M t ht, Proof.sdpRank_shift_le M t ht,
    Proof.lpRank_scaleRows_le M t ht, Proof.sdpRank_scaleRows_le M t ht⟩

/-- Affine reductions bound the LP rank and the SDP rank. -/
theorem affine_reduction_rank : AffineReductionRank :=
  fun M₁ M₂ A B R C t hR hC hsum ht h =>
    ⟨Proof.lpRank_affine_combination M₁ M₂ A B R C t hR hC hsum ht h,
      Proof.sdpRank_affine_combination M₁ M₂ A B R C t hR hC hsum ht h⟩

/-- Reductions with distortion bound the LP rank and the SDP rank. -/
theorem reduction_rank : ReductionRank := fun M₂ f g N₁ N₂ =>
  ⟨Proof.lpRank_reduction M₂ f g N₁ N₂, Proof.sdpRank_reduction M₂ f g N₁ N₂⟩

/-- The LP formulation complexity through formulations. -/
theorem fcLP_spec : FcLPSpec := fun _ hτ val C Sd =>
  ⟨fun r => Proof.fcLP_le_iff hτ val C Sd r, fun _ _ _ _ h => Proof.fcLP_le_card hτ h⟩

/-- The SDP formulation complexity through formulations. -/
theorem fcSDP_spec : FcSDPSpec := fun _ hτ val C Sd =>
  ⟨fun r => Proof.fcSDP_le_iff hτ val C Sd r, fun _ _ _ _ h => Proof.fcSDP_le_card hτ h⟩

/-- The formulation complexities of a problem are the LP rank and the SDP rank of its slack
matrix. -/
theorem problem_factorization : ProblemFactorization := fun _ hτ val C Sd =>
  ⟨Proof.fcLP_eq hτ val C Sd, Proof.fcSDP_eq hτ val C Sd⟩

/-- The formulation complexities of a problem are the extension complexities of a pair, for
every linear encoding. -/
theorem problem_encoding : ProblemEncoding := fun _ hτ val C Sd p w hw =>
  Proof.problem_encoding hτ val C Sd p w hw

/-- If the guarantees describe the convex hull of the encoded solutions, the formulation
complexities are its extension complexities. -/
theorem problem_exact : ProblemExact := fun _ hτ val C Sd p w hw hP =>
  Proof.problem_exact hτ val C Sd p w hw hP

/-- The formulation complexities are monotone in the guarantees. -/
theorem guarantee_monotone : GuaranteeMonotone := fun _ hτ val C₁ Sd₁ C₂ Sd₂ hC hS =>
  Proof.fc_mono hτ val C₁ Sd₁ C₂ Sd₂ hC hS

/-- Affine reductions between optimization problems. -/
theorem affine_reduction : AffineReduction :=
  fun _ _ hτ₁ hτ₂ val₁ C₁ Sd₁ val₂ C₂ Sd₂ A B b a μ ha h =>
    Proof.affine_reduction hτ₁ hτ₂ val₁ C₁ Sd₁ val₂ C₂ Sd₂ A B b a μ ha h

/-- Reductions with distortion between optimization problems. -/
theorem problem_reduction : ProblemReduction :=
  fun _ _ hτ₁ hτ₂ val₁ C₁ Sd₁ val₂ C₂ Sd₂ inst sol N₁ N₂ h =>
    Proof.problem_reduction hτ₁ hτ₂ val₁ C₁ Sd₁ val₂ C₂ Sd₂ inst sol N₁ N₂ h

/-- Reductions by maps between optimization problems. -/
theorem map_reduction : MapReduction :=
  fun _ _ hτ₁ hτ₂ val₁ C₁ Sd₁ val₂ C₂ Sd₂ inst sol ρ σ h =>
    Proof.map_reduction hτ₁ hτ₂ val₁ C₁ Sd₁ val₂ C₂ Sd₂ inst sol ρ σ h

/-- From completeness and soundness to an approximation factor of a minimization problem. -/
theorem reduction_to_min : ReductionToMin :=
  fun val₁ val₂ opt₂ inst sol μ ζ _ _ hc hs hζ hopt hval hexact =>
    Proof.reduction_to_min val₁ val₂ opt₂ inst sol μ ζ hc hs hζ hopt hval hexact

/-- From completeness and soundness to an approximation factor of a maximization problem. -/
theorem reduction_to_max : ReductionToMax :=
  fun val₁ val₂ opt₂ inst sol μ ζ _ _ hc hs hζ hopt hval hexact =>
    Proof.reduction_to_max val₁ val₂ opt₂ inst sol μ ζ hc hs hζ hopt hval hexact

/-- The entropy of a distribution lies between zero and the logarithm of the number of points. -/
theorem entropy_bounds : EntropyBounds := fun _ hp => ⟨entropy_nonneg hp, entropy_le_log_card hp⟩

/-- Laws of random variables. -/
theorem law_spec : LawSpec := fun P X =>
  ⟨fun hP => hP.law X, fun g => sum_law_mul P X g, fun f => law_comp P X f⟩

/-- Gibbs' inequality, with its case of equality. -/
theorem gibbs_inequality : GibbsInequality := fun q r hq hr hac =>
  ⟨gibbs q r hq hr hac, fun h => gibbs_eq q r hq hr hac h⟩

/-- A function of a random variable has less entropy. -/
theorem entropy_of_function : EntropyOfFunction := fun _ hP X f =>
  ⟨entropy_law_comp_le hP X f, fun g hg =>
    entropy_law_congr hP f g (fun _ => rfl) fun ω => (hg ω).symm⟩

/-- Conditional mutual information is nonnegative. -/
theorem strong_subadditivity : StrongSubadditivity := fun _ hP X Y Z =>
  condMutualInfo_nonneg hP X Y Z

/-- The bounds on the conditional entropy. -/
theorem condEntropy_bounds : CondEntropyBounds := fun _ hP X Y Z =>
  ⟨condEntropy_nonneg hP.1 X _, condEntropy_pair_le hP.1 X Y Z, condEntropy_le_entropy hP X Z,
    entropy_law_le_log_card hP X⟩

/-- The bounds on mutual information. -/
theorem mutualInfo_bounds : MutualInfoBounds := fun _ hP X Y Z =>
  ⟨condMutualInfo_comm hP.1 X Y Z, condMutualInfo_le_condEntropy hP.1 X Y Z,
    condMutualInfo_const hP X Y, mutualInfo_nonneg hP X Y⟩

/-- The chain rules for entropy and mutual information. -/
theorem chain_rule : ChainRule := fun _ hP X X' Y Z =>
  ⟨condEntropy_pair hP X Y Z, condMutualInfo_pair hP X X' Y Z,
    condMutualInfo_pair_right hP Y X X' Z⟩

/-- The data processing inequality. -/
theorem data_processing : DataProcessing := fun _ hP X f Y Z =>
  ⟨condMutualInfo_comp_le hP X f Y Z, condMutualInfo_comp_right_le hP Y X f Z,
    condEntropy_comp_le hP X f Z⟩

/-- Conditional independence through the joint law. -/
theorem conditional_independence : ConditionalIndependence := fun _ hP X Y Z =>
  ⟨condMutualInfo_eq_zero_iff hP X Y Z, fun f g h =>
    condMutualInfo_eq_zero_of_prod hP X Y Z f g h⟩

/-- Conditioning on an independent variable does not increase the information. -/
theorem conditioning_monotone : ConditioningMonotone := fun _ hP X Y C Z h =>
  condMutualInfo_cond_le hP X Y C Z h

/-- The direct sum inequality for two variables. -/
theorem direct_sum_pair : DirectSumPair := fun _ hP X₁ X₂ Y Z h =>
  condMutualInfo_pair_ge hP X₁ X₂ Y Z h

/-- The conditional entropy of a family is subadditive, and additive for product laws. -/
theorem condEntropy_subadditive : CondEntropySubadditive := fun _ hP X W =>
  ⟨condEntropy_pi_le hP X W, fun g h => condEntropy_pi_of_prod X W hP g h⟩

/-- The direct sum inequality. -/
theorem direct_sum : DirectSum := fun _ hP X Y Z g h =>
  sum_condMutualInfo_le_of_prod hP X Y Z g h

/-- Conditional entropy and conditional mutual information as averages. -/
theorem conditioning_average : ConditioningAverage := fun _ hP X Y Z =>
  ⟨fun _ hc => isDistribution_condOn hP hc, condEntropy_eq_sum_condOn hP X Z,
    condMutualInfo_eq_sum_condOn hP X Y Z⟩

/-- The entropy of a product distribution. -/
theorem entropy_product : EntropyProduct := fun _ _ hp hq => entropy_prod hp hq

/-- Conditional mutual information depends only on the joint law. -/
theorem information_of_law : InformationOfLaw := fun P =>
  ⟨fun P' X Y Z X' Y' Z' h => condMutualInfo_eq_of_law P P' X Y Z X' Y' Z' h,
    fun Φ A B C => condMutualInfo_law_comp P Φ A B C⟩

/-- The condition, the row and the column of a seed have a law that depends only on the matrix
and the condition. -/
theorem seed_marginal : SeedMarginal := fun _ ω _ _ h z a b => law_seedLaw_condition ω h z a b

/-- Rows and columns are independent given the seed, for product conditions. -/
theorem seed_independence : SeedIndependence := fun _ _ _ f g hω hT hU hprod =>
  ⟨condMutualInfo_seedLaw_eq_zero hω hT hU f g hprod,
    condMutualInfo_le_seedInfo hω hT hU f g hprod⟩

/-- The information of a seed is between zero and the logarithm of the number of its values. -/
theorem seedInfo_bounds : SeedInfoBounds := fun _ _ _ hω hT hU =>
  ⟨seedInfo_nonneg hω hT hU, seedInfo_le_log_card hω hT hU⟩

/-- The common information through seeds. -/
theorem commonInfo_spec : CommonInfoSpec := fun M _ hω =>
  ⟨commonInfoGiven_nonneg hω M, fun _ _ h => commonInfoGiven_le hω h, fun _ hM h =>
    le_commonInfoGiven hM h⟩

/-- The common information is at most the logarithm of the nonnegative rank. -/
theorem commonInfo_le_log_rank : CommonInfoLeLogRank := fun M _ hω r hr =>
  Proof.commonInfoGiven_le_log_rank hω M r hr

/-- The common information is invariant under positive scaling. -/
theorem commonInfo_scale : CommonInfoScale := fun M ω _ hc => Proof.commonInfoGiven_smul M ω hc

/-- The common information lies between the mutual information and the entropies of the row and
the column. -/
theorem commonInfo_bounds : CommonInfoBounds := fun _ hM => Proof.commonInfo_bounds hM

/-- The common information of an identity matrix. -/
theorem commonInfo_identity : CommonInfoIdentity := Proof.commonInfo_one

/-- The common information does not depend on the names of rows, columns and conditions. -/
theorem commonInfo_relabel : CommonInfoRelabel := fun M ω hM hω eΛ eI eJ =>
  ⟨commonInfoGiven_reindex M ω hM hω eΛ eI eJ, commonInfo_submatrix M hM eI eJ⟩

/-- The entropy mass is the total mass times the entropy of the normalized vector. -/
theorem entropyMass_spec : EntropyMassSpec := fun x hx hs => entropyMass_eq x hx hs

/-- The information of a seed in terms of the entropy masses of its rank-one terms. -/
theorem seedInfo_formula : SeedInfoFormula := fun _ _ _ h hW => seedInfo_trivial_eq h hW

/-- Averaging the left factor and the shift over a finite group. -/
theorem symmetric_average : SymmetricAverage := fun _ _ _ _ h hM hU =>
  ⟨_, _, h.average hM hU⟩

/-- A symmetric LP formulation gives a symmetric LP factorization. -/
theorem symmetric_formulation_factorization : SymmetricFormulationFactorization :=
  fun M L s p w ρ h => Proof.symmetric_formulation_factorization M L s p w ρ h

/-- A symmetric LP factorization is a symmetric LP formulation over the orthant. -/
theorem symmetric_factorization_formulation : SymmetricFactorizationFormulation :=
  fun M T U μ h => Proof.symmetric_factorization_formulation M T U μ h

/-- Averaging preimages gives a section that is permuted by the group. -/
theorem equivariant_section : EquivariantSection := fun Q hQ ρ η π v hstable hπ hv hpre =>
  exists_equivariant_section Q hQ ρ η π v hstable hπ hv hpre

/-- A symmetric extension gives symmetric LP factorizations of invariant slack matrices. -/
theorem symmetric_extension_factorization : SymmetricExtensionFactorization :=
  fun P L s π ρ η h v hext hv hh hvG hhG =>
    Proof.symmetric_extension_factorization P L s π ρ η hext h v hv hh hvG hhG

/-- A symmetric LP factorization of a slack matrix gives a symmetric extension. -/
theorem symmetric_factorization_extension : SymmetricFactorizationExtension :=
  fun η h v T U μ hf hhG => Proof.symmetric_factorization_extension η h v T U μ hf hhG

/-- Rows are invariant under stabilizers, which have small index. -/
theorem stabilizer_rows : StabilizerRows := fun _ k =>
  ⟨fun hU _ hg j => hU.apply_stabilizer k hg j, stabilizer_index_le k⟩

/-- The certificate of Braun and Pokutta, for matrices. -/
theorem symmetric_certificate_matrix : SymmetricCertificateMatrix :=
  fun M T U μ c blocks hf hU hc hblocks hsum i =>
    Proof.symmetric_certificate_matrix M T U μ hf hU c hc blocks hblocks hsum i

/-- The certificate of Braun and Pokutta against small symmetric extensions. -/
theorem symmetric_certificate : SymmetricCertificate :=
  fun P L s π ρ η v c blocks hext hv hvG hc hblocks hsum =>
    Proof.symmetric_certificate P L s π ρ η hext v hv hvG c hc blocks hblocks hsum

/-- Every row of a matrix with an SDP factorization is a sum of squares of linear combinations
of the entries of the square roots of the column factors. -/
theorem sum_of_squares_factorization : SumOfSquaresFactorization :=
  fun M A B μ hf hB => Proof.sumOfSquares_factorization M A B μ hf hB

/-- A symmetric SDP formulation gives sums of squares over a small invariant set of functions. -/
theorem symmetric_sdp_sum_of_squares : SymmetricSDPSumOfSquares :=
  fun τ val C Sd L P p w ρ h => Proof.symmetric_sdp_sumOfSquares τ val C Sd L P p w ρ h
-- DOCS_END_MAIN

end Lemmata.ExtendedFormulations
