module

public import Lemmata.AverageCaseSTAB.Defs
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs

@[expose] public section

/-!
# Average case polyhedral complexity of the stable set problem: statements

The statements of the entry, as propositions. The stable set problem of a graph `G` is the
independent set problem of the core with factor one: the feasible solutions are the stable sets
of `G`, and there is an objective function for every induced subgraph. The random graph is the
binomial random graph of Mathlib, the measure `SimpleGraph.binomialRandom V p` on the graphs
with vertex set `V`.
-/

namespace Lemmata.AverageCaseSTAB

open Lemmata.ExtendedFormulations

universe u v

/-- **The size of the gadget.** The gadget of `K_t` has `t + (ℓ + 1) t (t - 1)` vertices. -/
def GadgetCard : Prop :=
  ∀ t ℓ : ℕ, Fintype.card (GadgetVertex t ℓ) = t + (ℓ + 1) * (t * (t - 1))

/-- **The stability number of the gadget.** For even `ℓ` and `t ≥ 1`, twice the stability number
of the gadget of `K_t` is `2 + (ℓ + 1) t (t - 1)`. -/
def GadgetStability : Prop :=
  ∀ t ℓ : ℕ, Even ℓ → 1 ≤ t →
    2 * independentSetOpt (gadget t ℓ) Finset.univ =
      2 + ((ℓ : ℝ) + 1) * ((t * (t - 1) : ℕ) : ℝ)

/-- **A gadget gives a lower bound.** If a graph `G` contains the gadget of `K_t`, for an even
`ℓ`, as an induced subgraph, then the formulation complexity of the stable set problem of `G` is
at least `(3/2) ^ t - 2`: every natural number below this bound is below the formulation
complexity. -/
def GadgetLowerBound : Prop :=
  ∀ {V : Type u} [DecidableEq V] (G : SimpleGraph V) (t ℓ : ℕ), Even ℓ →
    Nonempty (gadget t ℓ ↪g G) →
      ∀ k : ℕ, (k : ℝ) < (3 / 2 : ℝ) ^ t - 2 → (k : ℕ∞) < fcIndependentSet G 1

/-- **Few stable sets.** The formulation complexity of the stable set problem of a finite graph
is at most the number of its stable sets. -/
def FewStableSets : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    fcIndependentSet G 1 ≤ Nat.card {I : Finset V // IsIndependentSet G I}

/-- **The second moment lemma, with the exponential.** Let `H` be a graph with `v` vertices all
of whose induced subgraphs have average degree at most `d`, let `0 < p < 1`, and let
`g = v² p ^ (-d/2) (1 - p) ^ (-v/2) / n`. The probability that the binomial random graph on `n`
vertices has no induced copy of `H` is at most `g² e ^ g / 2`. -/
def SecondMoment : Prop :=
  ∀ {V : Type u} [Fintype V] {W : Type v} [Fintype W] (H : SimpleGraph W) (d : ℝ)
    (p : unitInterval), AvgDegreeLE H d → 0 < (p : ℝ) → (p : ℝ) < 1 → 0 < Fintype.card V →
      (SimpleGraph.binomialRandom V p).real {G | IsEmpty (H ↪g G)} ≤
        existenceRatio (Fintype.card V) (Fintype.card W) d p ^ 2 *
          Real.exp (existenceRatio (Fintype.card V) (Fintype.card W) d p) / 2

/-- **The second moment lemma.** In the same situation with `v < n`, and with the denominator
`n - v` in `g`, the probability that the binomial random graph on `n` vertices has no induced
copy of `H` is at most `c₀ g²`, where `c₀ = exp (2 w) / 2` for the positive number `w` with
`w exp w = 1/√2`, the value of the Lambert function at `1/√2`. -/
def SecondMomentLambert : Prop :=
  ∀ {V : Type u} [Fintype V] {W : Type v} [Fintype W] (H : SimpleGraph W) (d : ℝ)
    (p : unitInterval), AvgDegreeLE H d → 0 < (p : ℝ) → (p : ℝ) < 1 →
      Fintype.card W < Fintype.card V → ∀ w : ℝ, 0 < w → w * Real.exp w = 1 / Real.sqrt 2 →
        (SimpleGraph.binomialRandom V p).real {G | IsEmpty (H ↪g G)} ≤
          Real.exp (2 * w) / 2 *
            existenceRatio (Fintype.card V - Fintype.card W) (Fintype.card W) d p ^ 2

/-- **The constant of the second moment lemma.** There is exactly one positive number `w` with
`w exp w = 1/√2`, and the constant `exp (2 w) / 2` is below `5/4`. -/
def LambertConstant : Prop :=
  (∃! w : ℝ, 0 < w ∧ w * Real.exp w = 1 / Real.sqrt 2) ∧
    ∀ w : ℝ, 0 < w → w * Real.exp w = 1 / Real.sqrt 2 → Real.exp (2 * w) / 2 < 5 / 4

end Lemmata.AverageCaseSTAB
