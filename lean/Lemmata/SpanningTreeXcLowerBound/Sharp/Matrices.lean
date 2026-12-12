module

public import Lemmata.SpanningTreeXcLowerBound.Statement
public import Lemmata.SpanningTreeXcLowerBound.Cap.Bias

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

open Lemmata.SpanningTreeMinSplit

/-- The subtour rows with precisely `s` vertices. -/
abbrev Layer (n s : ℕ) := {S : Subtour n // S.val.card = s}

/-- A tree has radius at most two if some vertex can reach every vertex by at most two edges. -/
def RadiusTwo {n : ℕ} (T : Tree n) : Prop :=
  ∃ t, ∀ v, v = t ∨ T.val.Adj t v ∨ ∃ u, T.val.Adj t u ∧ T.val.Adj u v

/-- Subtour slack on the `s`-th layer, against all trees. -/
noncomputable def layerMatrix (n s : ℕ) : Matrix (Layer n s) (Tree n) ℝ :=
  fun S T => subtourMatrix n S.val T

/-- The same row layer, using only trees of radius at most two. -/
noncomputable def shallowLayerMatrix (n s : ℕ) : Matrix (Layer n s) {T : Tree n // RadiusTwo T} ℝ :=
  fun S T => layerMatrix n s S T.val

end Lemmata.SpanningTreeXcLowerBound
