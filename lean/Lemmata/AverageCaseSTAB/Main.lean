module

public import Lemmata.AverageCaseSTAB.Statement
public import Lemmata.AverageCaseSTAB.Proof.Extras
public import Lemmata.AverageCaseSTAB.Proof.InducedCopies
public import Lemmata.AverageCaseSTAB.Proof.Corollary
public import Lemmata.AverageCaseSTAB.Proof.Dense
public import Lemmata.AverageCaseSTAB.Proof.Polylog
public import Lemmata.AverageCaseSTAB.Proof.RandomLower
public import Lemmata.AverageCaseSTAB.Proof.Sparse
public import Lemmata.AverageCaseSTAB.Proof.Upper

public section

namespace Lemmata.AverageCaseSTAB

open Lemmata.ExtendedFormulations

-- DOCS_BEGIN_MAIN
/-- The number of vertices of the gadget. -/
theorem gadget_card : GadgetCard := Proof.gadget_card

/-- The stability number of the gadget. -/
theorem gadget_stability : GadgetStability := Proof.gadget_stability

/-- Lemma 4.2: a graph that contains the gadget of `K_t` as an induced subgraph. -/
theorem gadget_lower_bound : GadgetLowerBound := fun G t ℓ hℓ h k hk =>
  Proof.gadget_lower_bound G t ℓ hℓ h k hk

/-- The formulation complexity is at most the number of stable sets. -/
theorem few_stable_sets : FewStableSets := fun G => Proof.fcIndependentSet_le_card G

/-- Lemma 4.3 with the bound `g² e ^ g / 2`, for the denominator `n`. -/
theorem second_moment : SecondMoment := fun H d p hH hp0 hp1 hn =>
  Proof.second_moment H d p hH hp0 hp1 hn

/-- Lemma 4.3: the second moment lemma for induced copies in the random graph. -/
theorem second_moment_lambert : SecondMomentLambert := fun H d p hH hp0 hp1 hvn w hw0 hw =>
  Proof.second_moment_lambert H d p hH hp0 hp1 hvn w hw0 hw

/-- The constant `c₀` of Lemma 4.3 is well defined and below `5/4`. -/
theorem lambert_constant : LambertConstant := Proof.lambert_constant

/-- Lemma 4.1: the average degree of the induced subgraphs of the gadget. -/
theorem gadget_average_degree : GadgetAverageDegree := Proof.gadget_avgDegree

/-- The formulation complexity is at least the number of vertices. -/
theorem vertices_lower_bound : VerticesLowerBound := fun G => Proof.card_le_fcIndependentSet G

/-- Lemmas 4.1, 4.2 and 4.3 together: the first display of the proof of Main Theorem 4.4. -/
theorem random_graph_lower_bound : RandomGraphLowerBound := fun t ℓ p hℓ hp0 hp1 hn g hg => by
  rw [hg]
  exact Proof.gadget_random t ℓ p hℓ hp0 hp1 hn

/-- Main Theorem 4.4 (i): `p` with `n p⁴ → ∞`. -/
theorem random_graph_dense : RandomGraphDense := fun c hc0 hc η hη =>
  Proof.random_dense c hc0 hc η hη

/-- Main Theorem 4.4 (ii): small `p`, with the probability `1 - O(1 / (n p³)²)`. -/
theorem random_graph_middle : RandomGraphMiddle := Proof.random_middle

/-- Main Theorem 4.4 (iii): `p` up to `c n ^ (-1/3)`, with the probability `1 - O(δ⁸)`. -/
theorem random_graph_sparse : RandomGraphSparse := fun c hc => Proof.random_sparse c hc

/-- Corollary 4.5, display (14): `p = n ^ (-ε)` with `ε < 1/4`. -/
theorem special_dense : SpecialDense := fun ε hε η hη => Proof.special_dense ε hε η hη

/-- Corollary 4.5, display (15): `p = n ^ (-ε)` with `ε < 1/3`. -/
theorem special_middle : SpecialMiddle := fun ε hε0 hε η hη =>
  Proof.special_middle ε hε0 hε η hη

/-- Corollary 4.5, display (16): `p = n ^ (-ε)` with `ε ≥ 1/3`. -/
theorem special_sparse : SpecialSparse := fun ε hε η hη => Proof.special_sparse ε hε η hη

/-- Corollary 4.5, display (17): `p = (ln n) ^ (6 + ε) / n`. -/
theorem special_polylog : SpecialPolylog := fun ε hε η hη => Proof.special_polylog ε hε η hη

/-- Corollary 4.5, display (18): `p = δ / ln n`, with the natural logarithm of `3/2`. -/
theorem special_log : SpecialLog := fun δ hδ c hc0 hc η hη =>
  Proof.special_log δ hδ c hc0 hc η hη

/-- The first moment bound for the stability number of the random graph. -/
theorem stability_tail : StabilityTail := fun p r => by
  classical
  exact Proof.stability_tail p r

/-- A graph without large stable sets has few stable sets. -/
theorem few_stable_sets_stability : FewStableSetsStability := fun G r h =>
  Proof.fcIndependentSet_le_pow G r h

/-- Theorem 4.6 for every `r`, with the bound `(n e ^ (-p r / 2)) ^ (r + 1)`. -/
theorem upper_bound_exp : UpperBoundExp := fun p r => Proof.upper_bound_exp p r

/-- Theorem 4.6: the upper bound for the random graph. -/
theorem upper_bound : UpperBound := fun p r hr => Proof.upper_bound p r hr
-- DOCS_END_MAIN

end Lemmata.AverageCaseSTAB
