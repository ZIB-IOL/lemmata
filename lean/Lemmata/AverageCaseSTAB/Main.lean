module

public import Lemmata.AverageCaseSTAB.Statement
public import Lemmata.AverageCaseSTAB.Proof.Extras
public import Lemmata.AverageCaseSTAB.Proof.InducedCopies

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
-- DOCS_END_MAIN

end Lemmata.AverageCaseSTAB
