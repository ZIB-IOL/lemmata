module

public import Lemmata.AverageCaseSTAB.Defs
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs
public import Mathlib.Probability.Distributions.SetBernoulli

@[expose] public section

/-!
# Average case polyhedral complexity of the stable set problem: statements

The statements of the entry, as propositions. The stable set problem of a graph `G` is the
independent set problem of the core with factor one: the feasible solutions are the stable sets
of `G`, and there is an objective function for every induced subgraph. The random graph is the
binomial random graph of Mathlib, the measure `SimpleGraph.binomialRandom V p` on the graphs
with vertex set `V`. The random family of graphs of the uniform model is the random subset
`ProbabilityTheory.setBernoulli Set.univ p` of the set of all graphs with vertices in `V`.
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

/-- **The average degree of the gadget.** Every induced subgraph of the gadget of `K_t` has
average degree at most `2 + 1 / (ℓ + 1)`. -/
def GadgetAverageDegree : Prop :=
  ∀ t ℓ : ℕ, AvgDegreeLE (gadget t ℓ) (2 + 1 / ((ℓ : ℝ) + 1))

/-- **The number of vertices is a lower bound.** The formulation complexity of the stable set
problem of a finite graph is at least its number of vertices. -/
def VerticesLowerBound : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    (Fintype.card V : ℕ∞) ≤ fcIndependentSet G 1

/-- **The lower bound for the random graph, for a given gadget.** Let `ℓ` be even, `0 < p < 1`
and `n ≥ 1`, and let `g` be the ratio of the second moment lemma for the gadget of `K_t`, with
its `t + (ℓ + 1) t (t - 1)` vertices and the average degree `2 + 1 / (ℓ + 1)`. The probability
that the formulation complexity of the stable set problem of the binomial random graph on `n`
vertices is below `(3/2) ^ t - 2` is at most `g² e ^ g / 2`. -/
def RandomGraphLowerBound : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] (t ℓ : ℕ) (p : unitInterval), Even ℓ →
    0 < (p : ℝ) → (p : ℝ) < 1 → 0 < Fintype.card V →
      ∀ g : ℝ, g = existenceRatio (Fintype.card V) (t + (ℓ + 1) * (t * (t - 1)))
          (2 + 1 / ((ℓ : ℝ) + 1)) p →
        (SimpleGraph.binomialRandom V p).real
            {G | fcIndependentSet G 1 < (⌈(3 / 2 : ℝ) ^ t - 2⌉₊ : ℕ∞)} ≤
          g ^ 2 * Real.exp g / 2

/-- **The random graph for large `p`.** For `0 < c < √2` and `η > 0` there is `M₀` such that
for all `n` and `p` with `n p⁴ ≥ M₀` the formulation complexity of the stable set problem of
the binomial random graph is below `(3/2) ^ (c √(ln (n p⁴) / p))` with probability at most
`η`. -/
def RandomGraphDense : Prop :=
  ∀ c : ℝ, 0 < c → c < Real.sqrt 2 → ∀ η : ℝ, 0 < η → ∃ M₀ : ℝ,
    ∀ {V : Type u} [Fintype V] [DecidableEq V] (p : unitInterval),
      M₀ ≤ (Fintype.card V : ℝ) * (p : ℝ) ^ 4 →
        (SimpleGraph.binomialRandom V p).real
            {G | fcIndependentSet G 1 < (⌈(3 / 2 : ℝ) ^ (c * Real.sqrt
              (Real.log ((Fintype.card V : ℝ) * (p : ℝ) ^ 4) / (p : ℝ)))⌉₊ : ℕ∞)} ≤ η

/-- **The random graph for small `p`.** There are constants `C` and `p₀ > 0` such that for all
`n ≥ 1` and `0 < p ≤ p₀` the formulation complexity of the stable set problem of the binomial
random graph is below `(3/2) ^ (1 / √(p ln (1/p)))` with probability at most `C / (n p³)²`. -/
def RandomGraphMiddle : Prop :=
  ∃ C p₀ : ℝ, 0 < p₀ ∧ ∀ {V : Type u} [Fintype V] [DecidableEq V] (p : unitInterval),
    0 < Fintype.card V → 0 < (p : ℝ) → (p : ℝ) ≤ p₀ →
      (SimpleGraph.binomialRandom V p).real
          {G | fcIndependentSet G 1 < (⌈(3 / 2 : ℝ) ^
            (1 / Real.sqrt ((p : ℝ) * Real.log (1 / (p : ℝ))))⌉₊ : ℕ∞)} ≤
        C / ((Fintype.card V : ℝ) * (p : ℝ) ^ 3) ^ 2

/-- **The random graph for very small `p`.** For every `c > 0` there are `C` and `n₀` such that
for all `n ≥ n₀`, all `p > 0` with `p³ n ≤ c³` and all `0 < δ < 1` the formulation complexity of
the stable set problem of the binomial random graph is below
`(3/2) ^ (δ √(√(p n) / ln (1/p)))` with probability at most `C δ⁸`. -/
def RandomGraphSparse : Prop :=
  ∀ c : ℝ, 0 < c → ∃ (C : ℝ) (n₀ : ℕ),
    ∀ {V : Type u} [Fintype V] [DecidableEq V] (p : unitInterval) (δ : ℝ),
      n₀ ≤ Fintype.card V → 0 < (p : ℝ) → (p : ℝ) ^ 3 * (Fintype.card V : ℝ) ≤ c ^ 3 →
        0 < δ → δ < 1 →
          (SimpleGraph.binomialRandom V p).real
              {G | fcIndependentSet G 1 < (⌈(3 / 2 : ℝ) ^ (δ * Real.sqrt
                (Real.sqrt ((p : ℝ) * Fintype.card V) / Real.log (1 / (p : ℝ))))⌉₊ : ℕ∞)} ≤
            C * δ ^ 8

/-- **The edge probability `n ^ (-ε)` with `ε < 1/4`.** For every `η > 0` and all sufficiently
large `n`, the formulation complexity of the stable set problem of the binomial random graph
with `p = n ^ (-ε)` is below `(3/2) ^ √((1 - 4 ε) n ^ ε ln n)` with probability at most `η`. -/
def SpecialDense : Prop :=
  ∀ ε : ℝ, ε < 1 / 4 → ∀ η : ℝ, 0 < η → ∃ n₀ : ℕ,
    ∀ {V : Type u} [Fintype V] [DecidableEq V] (p : unitInterval),
      n₀ ≤ Fintype.card V → (p : ℝ) = (Fintype.card V : ℝ) ^ (-ε) →
        (SimpleGraph.binomialRandom V p).real
            {G | fcIndependentSet G 1 < (⌈(3 / 2 : ℝ) ^ Real.sqrt
              ((1 - 4 * ε) * (Fintype.card V : ℝ) ^ ε * Real.log (Fintype.card V))⌉₊ : ℕ∞)} ≤
          η

/-- **The edge probability `n ^ (-ε)` with `ε < 1/3`.** For `0 < ε < 1/3`, every `η > 0` and all
sufficiently large `n`, the formulation complexity of the stable set problem of the binomial
random graph with `p = n ^ (-ε)` is below `(3/2) ^ (n ^ (ε/2) / √(ε ln n))` with probability at
most `η`. -/
def SpecialMiddle : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 / 3 → ∀ η : ℝ, 0 < η → ∃ n₀ : ℕ,
    ∀ {V : Type u} [Fintype V] [DecidableEq V] (p : unitInterval),
      n₀ ≤ Fintype.card V → (p : ℝ) = (Fintype.card V : ℝ) ^ (-ε) →
        (SimpleGraph.binomialRandom V p).real
            {G | fcIndependentSet G 1 < (⌈(3 / 2 : ℝ) ^ ((Fintype.card V : ℝ) ^ (ε / 2) /
              Real.sqrt (ε * Real.log (Fintype.card V)))⌉₊ : ℕ∞)} ≤ η

/-- **The edge probability `n ^ (-ε)` with `ε ≥ 1/3`.** For every `η > 0` and all sufficiently
large `n`, the formulation complexity of the stable set problem of the binomial random graph
with `p = n ^ (-ε)` is below `(3/2) ^ (n ^ ((1 - ε)/4) / ln n)` with probability at most `η`. -/
def SpecialSparse : Prop :=
  ∀ ε : ℝ, 1 / 3 ≤ ε → ∀ η : ℝ, 0 < η → ∃ n₀ : ℕ,
    ∀ {V : Type u} [Fintype V] [DecidableEq V] (p : unitInterval),
      n₀ ≤ Fintype.card V → (p : ℝ) = (Fintype.card V : ℝ) ^ (-ε) →
        (SimpleGraph.binomialRandom V p).real
            {G | fcIndependentSet G 1 < (⌈(3 / 2 : ℝ) ^ ((Fintype.card V : ℝ) ^ ((1 - ε) / 4) /
              Real.log (Fintype.card V))⌉₊ : ℕ∞)} ≤ η

/-- **The edge probability `(ln n) ^ (6 + ε) / n`.** For `ε > 0`, every `η > 0` and all
sufficiently large `n`, the formulation complexity of the stable set problem of the binomial
random graph with `p = (ln n) ^ (6 + ε) / n` is below `(3/2) ^ ((ln n) ^ (1 + ε/5))` with
probability at most `η`. -/
def SpecialPolylog : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ η : ℝ, 0 < η → ∃ n₀ : ℕ,
    ∀ {V : Type u} [Fintype V] [DecidableEq V] (p : unitInterval),
      n₀ ≤ Fintype.card V →
        (p : ℝ) = Real.log (Fintype.card V) ^ (6 + ε) / (Fintype.card V : ℝ) →
          (SimpleGraph.binomialRandom V p).real
              {G | fcIndependentSet G 1 <
                (⌈(3 / 2 : ℝ) ^ (Real.log (Fintype.card V) ^ (1 + ε / 5))⌉₊ : ℕ∞)} ≤ η

/-- **The edge probability `δ / ln n`.** For `δ > 0`, `0 < c < √2`, every `η > 0` and all
sufficiently large `n`, the formulation complexity of the stable set problem of the binomial
random graph with `p = δ / ln n` is below `n ^ (c ln (3/2) / √δ)` with probability at most
`η`. -/
def SpecialLog : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ c : ℝ, 0 < c → c < Real.sqrt 2 → ∀ η : ℝ, 0 < η → ∃ n₀ : ℕ,
    ∀ {V : Type u} [Fintype V] [DecidableEq V] (p : unitInterval),
      n₀ ≤ Fintype.card V → (p : ℝ) = δ / Real.log (Fintype.card V) →
        (SimpleGraph.binomialRandom V p).real
            {G | fcIndependentSet G 1 < (⌈(Fintype.card V : ℝ) ^
              (c * Real.log (3 / 2) / Real.sqrt δ)⌉₊ : ℕ∞)} ≤ η

/-- **The stability number of the random graph.** The binomial random graph on `n` vertices has
a stable set with at least `r` vertices with probability at most
`(n e ^ (-p (r - 1) / 2)) ^ r`. -/
def StabilityTail : Prop :=
  ∀ {V : Type u} [Fintype V] (p : unitInterval) (r : ℕ),
    (SimpleGraph.binomialRandom V p).real
        {G | ∃ I : Finset V, IsIndependentSet G I ∧ r ≤ I.card} ≤
      ((Fintype.card V : ℝ) * Real.exp (-((p : ℝ) * ((r : ℝ) - 1) / 2))) ^ r

/-- **Few stable sets, by the stability number.** If no stable set of a graph on `n` vertices
has more than `r` vertices, then the formulation complexity of its stable set problem is at
most `(n + 1) ^ r`. -/
def FewStableSetsStability : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (r : ℕ),
    (∀ I : Finset V, IsIndependentSet G I → I.card ≤ r) →
      fcIndependentSet G 1 ≤ (((Fintype.card V + 1) ^ r : ℕ) : ℕ∞)

/-- **The upper bound for the random graph, with the exponential.** The formulation complexity
of the stable set problem of the binomial random graph on `n` vertices exceeds `(n + 1) ^ r`
with probability at most `(n e ^ (-p r / 2)) ^ (r + 1)`. -/
def UpperBoundExp : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] (p : unitInterval) (r : ℕ),
    (SimpleGraph.binomialRandom V p).real
        {G | (((Fintype.card V + 1) ^ r : ℕ) : ℕ∞) < fcIndependentSet G 1} ≤
      ((Fintype.card V : ℝ) * Real.exp (-((p : ℝ) * r / 2))) ^ (r + 1)

/-- **The upper bound for the random graph.** For a natural number `r ≥ 4 ln n / p`, the
formulation complexity of the stable set problem of the binomial random graph on `n` vertices
exceeds `(n + 1) ^ r` with probability at most `n ^ (-(r + 1))`. -/
def UpperBound : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] (p : unitInterval) (r : ℕ),
    4 * Real.log (Fintype.card V) ≤ (p : ℝ) * r →
      (SimpleGraph.binomialRandom V p).real
          {G | (((Fintype.card V + 1) ^ r : ℕ) : ℕ∞) < fcIndependentSet G 1} ≤
        1 / (Fintype.card V : ℝ) ^ (r + 1)

/-! ### The uniform model -/

/-- **The stability number of the uniformly random graph.** For `n ≥ 4` and a natural number `r`
with `n³ ≤ 2 ^ r`, the binomial random graph on `n` vertices with edge probability `1/2` has a
stable set with at least `r` vertices with probability at most `1/n`. -/
def StabilityHalf : Prop :=
  ∀ {V : Type u} [Fintype V] (p : unitInterval) (r : ℕ), (p : ℝ) = 1 / 2 →
    4 ≤ Fintype.card V → Fintype.card V ^ 3 ≤ 2 ^ r →
      (SimpleGraph.binomialRandom V p).real
          {G | ∃ I : Finset V, IsIndependentSet G I ∧ r ≤ I.card} ≤
        1 / (Fintype.card V : ℝ)

/-- **The edge deletion objective.** For every family of graphs, the functions
`f_G(S) = |V(G) ∩ S| - |E(G[S])|` are objective functions of the uniform model. -/
def EdgeDeletionObjective : Prop :=
  ∀ {V : Type u} [DecidableEq V] (𝒢 : Set (VertexGraph V)),
    IsUniformObjective 𝒢 edgeDeletionObjective

/-- **Families with good graphs on many vertex sets.** Let `𝒢` be a family of graphs with
vertices in an `n`-element set, `F` a set of vertices and `s ≥ 1`, and suppose that for every
set `a ⊇ F` the family contains a graph with vertex set `a` and stability number at most `s`.
Then every problem of the uniform model for `𝒢` with relative error `ρ ≥ 0` has formulation
complexity at least `2 ^ ((n - |F|) / (8 (1 + ρ) s)) - 1`. -/
def UniformLowerBound : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] (𝒢 : Set (VertexGraph V))
    (f : VertexGraph V → Finset V → ℝ) (ρ : ℝ) (F : Finset V) (s : ℕ),
    IsUniformObjective 𝒢 f → 0 ≤ ρ → 1 ≤ s →
    (∀ a : Finset V, F ⊆ a → ∃ G ∈ 𝒢, G.1 = a ∧ G.2.indepNum ≤ s) →
      ∀ k : ℕ, (k : ℝ) + 1 < 2 ^ (((Fintype.card V : ℝ) - F.card) / (8 * ((1 + ρ) * s))) →
        (k : ℕ∞) < fcUniform 𝒢 f ρ

/-- **The uniform model for a random family, with relative error.** Let `n ≥ 6`, `k = ⌈n/4⌉`,
`ρ ≥ 0`, let `s` be a natural number with `4 n² ≤ 2 ^ s`, and let `2 ^ n ≤ p 2 ^ C(k, 2)`. Put
every graph with vertices in an `n`-element set into the family `𝒢` with probability `p`,
independently. The probability that some problem of the uniform model for `𝒢` with relative
error `ρ` has formulation complexity below `2 ^ ((n - k) / (8 (1 + ρ) s)) - 1` is at most
`2 ^ (-2 ^ n)`. -/
def UniformModel : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] (p : unitInterval) (ρ : ℝ) (s : ℕ), 0 ≤ ρ →
    6 ≤ Fintype.card V → 4 * Fintype.card V ^ 2 ≤ 2 ^ s →
    (2 : ℝ) ^ Fintype.card V ≤ (p : ℝ) * 2 ^ ((Fintype.card V + 3) / 4).choose 2 →
      (ProbabilityTheory.setBernoulli (Set.univ : Set (VertexGraph V)) p).real
          {𝒢 | ∃ f, IsUniformObjective 𝒢 f ∧ fcUniform 𝒢 f ρ <
            (⌈(2 : ℝ) ^ (((Fintype.card V : ℝ) - ((Fintype.card V + 3) / 4 : ℕ)) /
              (8 * ((1 + ρ) * s))) - 1⌉₊ : ℕ∞)} ≤
        1 / 2 ^ 2 ^ Fintype.card V

/-- **The uniform model for a random family.** The exact case `ρ = 0`: the probability that
some problem of the uniform model for the random family has formulation complexity below
`2 ^ ((n - k) / (8 s)) - 1` is at most `2 ^ (-2 ^ n)`. -/
def UniformModelExact : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] (p : unitInterval) (s : ℕ),
    6 ≤ Fintype.card V → 4 * Fintype.card V ^ 2 ≤ 2 ^ s →
    (2 : ℝ) ^ Fintype.card V ≤ (p : ℝ) * 2 ^ ((Fintype.card V + 3) / 4).choose 2 →
      (ProbabilityTheory.setBernoulli (Set.univ : Set (VertexGraph V)) p).real
          {𝒢 | ∃ f, IsUniformObjective 𝒢 f ∧ fcUniform 𝒢 f 0 <
            (⌈(2 : ℝ) ^ (((Fintype.card V : ℝ) - ((Fintype.card V + 3) / 4 : ℕ)) / (8 * s)) -
              1⌉₊ : ℕ∞)} ≤
        1 / 2 ^ 2 ^ Fintype.card V

end Lemmata.AverageCaseSTAB
