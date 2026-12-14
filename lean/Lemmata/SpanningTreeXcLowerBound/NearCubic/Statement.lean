module

public import Lemmata.SpanningTreeXcLowerBound.Sharp.Matrices
public import Lemmata.SpanningTreeXcLowerBound.Crossbar
public import Lemmata.SpanningTreeXcLowerBound.Subdivision
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-! Statements for the numerical lower bound. Unlike the double-broom proof, it uses
values of several entries in a single column, not just the support of the matrix. -/
namespace Lemmata.SpanningTreeXcLowerBound
open Lemmata.SpanningTreeMinSplit Lemmata.ExtendedFormulations
open scoped Classical
noncomputable section

/-- The first integer strictly greater than the real lower bound, for `log n ≥ 10^4`. -/
def nearCubicBound (n : ℕ) : ℕ :=
  ⌊(n : ℝ)^3 / (10^90 * (Real.log n)^7)⌋₊ + 1

/-- The integer bound on extension complexity and the strict inequality for every extension. -/
def NearCubicXc : Prop :=
  ∀ n : ℕ, 0 < n → 10^4 ≤ Real.log n →
    (nearCubicBound n : ℕ∞) ≤ xc (spanningTreePolytope (Fin n)) ∧
    ∀ r : ℕ, HasExtension (spanningTreePolytope (Fin n)) r →
      (n : ℝ)^3 / (10^90 * (Real.log n)^7) < r

/-- The same result in ordinary off-diagonal coordinates with explicit real matrices.
`r` counts only inequalities, not the `q` equations or the `d` variables. -/
def NearCubicMatrix : Prop :=
  ∀ n : ℕ, 0 < n → 10^4 ≤ Real.log n →
    let Eₙ := {e : Sym2 (Fin n) // ¬ e.IsDiag}
    ∀ (r d q : ℕ) (A : Fin r → Fin d → ℝ) (b : Fin r → ℝ)
      (E : Fin q → Fin d → ℝ) (h : Fin q → ℝ) (P : Fin d → Eₙ → ℝ) (t : Eₙ → ℝ),
      (fun y : Fin d → ℝ => (∑ j, y j • P j) + t) ''
        {y | (∀ i, (∑ j, y j * A i j) ≤ b i) ∧ (∀ i, (∑ j, y j * E i j) = h i)} =
        convexHull ℝ ((fun (G : SimpleGraph (Fin n)) (e : Eₙ) =>
          if e.val ∈ G.edgeSet then (1:ℝ) else 0) '' {G | G.IsTree}) →
      (n : ℝ)^3 / (10^90 * (Real.log n)^7) < r

/-- No saving of any fixed positive power of `n` is possible. -/
def NearCubicPower : Prop :=
  ∀ ε C : ℝ, 0 < ε → 0 < C → ∀ᶠ n : ℕ in Filter.atTop, ∀ r : ℕ,
    HasExtension (spanningTreePolytope (Fin n)) r → C * (n : ℝ) ^ (3 - ε) < r

/-- On every layer in the interval, the two bounds concern the very same matrix. -/
def NearCubicLayer : Prop :=
  ∀ n s : ℕ, 0 < n → 10^4 ≤ Real.log n → n ≤ 16*s → 8*s ≤ n →
    (nearCubicBound n : ℕ∞) ≤ nonnegativeRank (layerMatrix n s) ∧
    nonnegativeRank (layerMatrix n s) ≤ nonnegativeRank (subtourMatrix n) ∧
    nonnegativeRank (subtourMatrix n) ≤ nonnegativeRank (fullSlack n) ∧
    nonnegativeRank (fullSlack n) ≤ xc (spanningTreePolytope (Fin n)) ∧
    selfScaledBound (layerMatrix n s) ≤ ENNReal.ofReal (Real.exp 1 * n * ((n:ℝ)-1))

/-- Delete every size-`s` row tight on any one of the `m` specified trees.
The remaining matrix still has all tree columns. -/
def NearCubicResidual : Prop :=
  ∀ n s : ℕ, 0 < n → 10^4 ≤ Real.log n → n ≤ 16*s → 8*s ≤ n →
    ∀ m : ℕ, 4*m ≤ s → ∀ A : Fin m → Tree n,
      (nearCubicBound n : ℕ∞) ≤ nonnegativeRank
        (fun (S : {S : Finset (Fin n) // S.card = s ∧ ∀ i, subtourSlack (A i) S ≠ 0})
          (T : Tree n) => subtourSlack T S.val)

/-- Transfer the complete-graph bound, with its threshold, to an arbitrary connected host. -/
def NearCubicCliqueMinor : Prop :=
  ∀ {V : Type} [Finite V] {G : SimpleGraph V} {t : ℕ}, 0 < t → 10^4 ≤ Real.log t →
    G.Connected → HasMinor G (⊤ : SimpleGraph (Fin t)) →
    (nearCubicBound t : ℕ∞) ≤ xc (graphTreePolytope G)

/-- The two explicit families, with their original vertex sets and edges. -/
def NearCubicSparse : Prop :=
  ∀ k : ℕ, 0 < k → 10^4 ≤ Real.log k →
    (nearCubicBound k : ℕ∞) ≤ xc (graphTreePolytope (crossbar k)) ∧
    (nearCubicBound k : ℕ∞) ≤ xc (graphTreePolytope (subdividedClique k))

/-- With `N` host vertices and a minor of order `t ≥ b √N`, the bound grows as
`N √N / (log N)^7`. -/
def NearCubicSqrtMinor : Prop :=
  ∀ b : ℝ, 0 < b → ∃ N₀ : ℕ, ∀ {V : Type} [Finite V] {G : SimpleGraph V} {t : ℕ},
    let N := Nat.card V
    N₀ ≤ N → b * Real.sqrt N ≤ t → G.Connected → HasMinor G (⊤ : SimpleGraph (Fin t)) →
    ((⌊b^3 * N * Real.sqrt N / (10^90 * (Real.log N)^7)⌋₊ + 1 : ℕ) : ℕ∞) ≤
      xc (graphTreePolytope G)

end
end Lemmata.SpanningTreeXcLowerBound
