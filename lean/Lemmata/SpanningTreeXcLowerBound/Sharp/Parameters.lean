module

public import Lemmata.SpanningTreeXcLowerBound.Sharp.Densities

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound.Sharp

/-- Common hypotheses for the large-`n` arguments. -/
structure Regime (n r : ℕ) (L z : ℝ) : Prop where
  hL : (10:ℝ)^20 ≤ L
  hn : L^100 ≤ (n:ℝ)
  hlog : Real.log n = L
  hz : z = 1/L^5
  hr : (r:ℝ) ≤ (n:ℝ)^2*L

/-- The layer has `k` vertices in addition to the two hubs. -/
structure Band (n k : ℕ) (L p : ℝ) : Prop where
  hp : p * n = (k:ℝ)
  hk : L^40 ≤ (k:ℝ)
  hpL : p * L^20 ≤ 1

/-- The interval of thresholds used in the deletion argument. -/
structure Threshold (n U : ℕ) (L p : ℝ) : Prop where
  hu : L^6 ≤ p*U
  hU : (U:ℝ)*L^28 ≤ n

end Lemmata.SpanningTreeXcLowerBound.Sharp
