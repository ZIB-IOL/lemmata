module

public import Lemmata.RollingBallRegret.Unknown.Upper
public import Lemmata.RollingBallRegret.Unknown.Lower
public import Lemmata.RollingBallRegret.Unknown.Calls
public import Lemmata.RollingBallRegret.Unknown.UniqueMinimax

/-! Unknown-radius certification and sharp regret bounds.
See `Unknown.hull_certification`, `Unknown.upper_explicit` and
`Unknown.lower_explicit` for the two halves of the main theorem.
`Unknown.two_sided_minimax` uses the adaptive convex game and
`Unknown.sqrt_regret_iff` gives the call threshold at fixed r/D.

Under the unique-minimizer promise see `Unknown.unique_hull_certification`,
`Unknown.Unique.upper`, `Unknown.Unique.lower_explicit`,
`Unknown.Unique.two_sided_minimax` and `Unknown.Unique.sqrt_regret_iff`. -/
