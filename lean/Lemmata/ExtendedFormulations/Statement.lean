module

public import Lemmata.ExtendedFormulations.Defs.Extension
public import Lemmata.ExtendedFormulations.Defs.Bundled
public import Lemmata.ExtendedFormulations.Defs.Cover
public import Lemmata.ExtendedFormulations.Defs.PSD
public import Lemmata.ExtendedFormulations.Defs.Problem
public import Lemmata.ExtendedFormulations.Defs.CommonInformation
public import Lemmata.ExtendedFormulations.Defs.Symmetric
public import Lemmata.ExtendedFormulations.Defs.Correlation
public import Lemmata.ExtendedFormulations.Defs.SymmetricSDP
public import Lemmata.ExtendedFormulations.Defs.Matching
public import Lemmata.ExtendedFormulations.Defs.MatchingProblem
public import Lemmata.ExtendedFormulations.Defs.Graphs
public import Lemmata.ExtendedFormulations.Defs.GraphProblems
public import Lemmata.ExtendedFormulations.Defs.SpanningTree
public import Lemmata.ExtendedFormulations.Defs.SelfScaled
public import Mathlib.Basic.Real.ENatENNReal
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.Data.Set.Card
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Algebra.Group.Pointwise.Set.Scalar

@[expose] public section

/-!
# The results of the core, as statements without proofs

One proposition per result, about the objects of `Defs/`. `Main.lean` proves them; nothing here
depends on a proof.
-/

namespace Lemmata.ExtendedFormulations

open scoped Pointwise

open scoped Kronecker
open Matrix

universe u v w x y z

/-! ### Linear inequalities -/

/-- **Farkas' lemma.** Let `a i` be finitely many linear functionals and `c` a linear functional
on a vector space over an ordered field. If `c x ≤ 0` whenever `a i x ≤ 0` for all `i`, then `c`
is a nonnegative combination of the `a i`. -/
def FarkasLemma : Prop :=
  ∀ {𝕜 : Type u} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] {E : Type v}
    [AddCommGroup E] [Module 𝕜 E] {ι : Type w} [Fintype ι] (a : ι → E →ₗ[𝕜] 𝕜)
    (c : E →ₗ[𝕜] 𝕜),
    (∀ x, (∀ i, a i x ≤ 0) → c x ≤ 0) → ∃ t : ι → 𝕜, (∀ i, 0 ≤ t i) ∧ c = ∑ i, t i • a i

/-- **Farkas' lemma, affine form.** An affine function `w` that is nonnegative on a nonempty
polyhedron `{x | ∀ i, 0 ≤ s i x}` is a nonnegative combination of the `s i` plus a nonnegative
constant. -/
def AffineFarkas : Prop :=
  ∀ {𝕜 : Type u} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] {E : Type v}
    [AddCommGroup E] [Module 𝕜 E] {ι : Type w} [Fintype ι] (s : ι → E →ᵃ[𝕜] 𝕜)
    (w : E →ᵃ[𝕜] 𝕜),
    (∃ x, ∀ i, 0 ≤ s i x) → (∀ x, (∀ i, 0 ≤ s i x) → 0 ≤ w x) →
      ∃ (t : ι → 𝕜) (t₀ : 𝕜), (∀ i, 0 ≤ t i) ∧ 0 ≤ t₀ ∧ ∀ x, w x = ∑ i, t i * s i x + t₀

/-- **Farkas' lemma, affine form with equations.** If the affine function `w` is nonnegative on
the nonempty polyhedron cut out of the affine subspace `L` by the inequalities `0 ≤ s i x`, then
on `L` it is a nonnegative combination of the `s i` plus a nonnegative constant. -/
def AffineFarkasOn : Prop :=
  ∀ {𝕜 : Type u} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] {E : Type v}
    [AddCommGroup E] [Module 𝕜 E] {ι : Type w} [Fintype ι] (L : AffineSubspace 𝕜 E)
    (s : ι → E →ᵃ[𝕜] 𝕜) (w : E →ᵃ[𝕜] 𝕜),
    (∃ x ∈ L, ∀ i, 0 ≤ s i x) → (∀ x ∈ L, (∀ i, 0 ≤ s i x) → 0 ≤ w x) →
      ∃ (t : ι → 𝕜) (t₀ : 𝕜), (∀ i, 0 ≤ t i) ∧ 0 ≤ t₀ ∧
        ∀ x ∈ L, w x = ∑ i, t i * s i x + t₀

/-- **Infeasible systems.** A finite system of affine inequalities `0 ≤ s i x` has no solution if
and only if a nonnegative combination of the `s i` is the constant `-1`. -/
def FarkasInfeasible : Prop :=
  ∀ {𝕜 : Type u} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] {E : Type v}
    [AddCommGroup E] [Module 𝕜 E] {ι : Type w} [Fintype ι] (s : ι → E →ᵃ[𝕜] 𝕜),
    (¬∃ x, ∀ i, 0 ≤ s i x) ↔ ∃ t : ι → 𝕜, (∀ i, 0 ≤ t i) ∧ ∀ x, ∑ i, t i * s i x = -1

/-- **Linear programming duality.** If the affine function `w` is bounded below on the nonempty
polyhedron `{x | ∀ i, 0 ≤ s i x}` of a real vector space, then there are a point `x⋆` of the
polyhedron and multipliers `t ≥ 0` with `w x = w x⋆ + ∑ i, t i * s i x` for all `x`. So `x⋆`
minimizes `w` over the polyhedron, and the multipliers certify it. -/
def LPDuality : Prop :=
  ∀ {E : Type u} [AddCommGroup E] [Module ℝ E] {ι : Type v} [Fintype ι] (s : ι → E →ᵃ[ℝ] ℝ)
    (w : E →ᵃ[ℝ] ℝ),
    (∃ x, ∀ i, 0 ≤ s i x) → (∃ β, ∀ x, (∀ i, 0 ≤ s i x) → β ≤ w x) →
      ∃ xStar, (∀ i, 0 ≤ s i xStar) ∧ ∃ t : ι → ℝ, (∀ i, 0 ≤ t i) ∧
        ∀ x, w x = w xStar + ∑ i, t i * s i x

/-! ### Nonnegative rank and LP rank -/

/-- **The nonnegative rank through factorizations.** The nonnegative rank is at most `r` exactly
when there is a nonnegative factorization indexed by `Fin r`, and a nonnegative factorization with
any finite index type bounds it by the number of indices. -/
def NonnegRankSpec : Prop :=
  ∀ {I : Type u} {J : Type v} (M : Matrix I J ℝ),
    (∀ r : ℕ, nonnegRank M ≤ r ↔
      ∃ (T : Matrix I (Fin r) ℝ) (U : Matrix (Fin r) J ℝ), IsNonnegFactorization M T U) ∧
    ∀ {κ : Type w} [Fintype κ] (T : Matrix I κ ℝ) (U : Matrix κ J ℝ),
      IsNonnegFactorization M T U → nonnegRank M ≤ Fintype.card κ

/-- **The LP rank through factorizations.** The LP rank is at most `r` exactly when there is an LP
factorization indexed by `Fin r`, and an LP factorization with any finite index type bounds it by
the number of indices. -/
def LPRankSpec : Prop :=
  ∀ {I : Type u} {J : Type v} (M : Matrix I J ℝ),
    (∀ r : ℕ, lpRank M ≤ r ↔
      ∃ (T : Matrix I (Fin r) ℝ) (U : Matrix (Fin r) J ℝ) (μ : I → ℝ),
        IsLPFactorization M T U μ) ∧
    ∀ {κ : Type w} [Fintype κ] (T : Matrix I κ ℝ) (U : Matrix κ J ℝ) (μ : I → ℝ),
      IsLPFactorization M T U μ → lpRank M ≤ Fintype.card κ

/-- **LP rank and nonnegative rank differ by at most one.** -/
def LPRankBounds : Prop :=
  ∀ {I : Type u} {J : Type v} (M : Matrix I J ℝ),
    lpRank M ≤ nonnegRank M ∧ nonnegRank M ≤ lpRank M + 1

/-- **Absorbing the shift.** Let `(T, U, μ)` be an LP factorization of `M`. If two rows of `M`
have a zero entry each and add up to a positive constant `c`, then
`T i k + μ i * (T i₁ k + T i₂ k) / c` and `U` form a nonnegative factorization of `M`, of the
same size. -/
def AbsorbShift : Prop :=
  ∀ {I : Type u} {J : Type v} {κ : Type w} [Fintype κ] (M : Matrix I J ℝ) (T : Matrix I κ ℝ)
    (U : Matrix κ J ℝ) (μ : I → ℝ), IsLPFactorization M T U μ →
    ∀ (i₁ i₂ : I) (c : ℝ), 0 < c → (∀ j, M i₁ j + M i₂ j = c) → (∃ j, M i₁ j = 0) →
      (∃ j, M i₂ j = 0) →
      IsNonnegFactorization M (fun i k => T i k + μ i * ((T i₁ k + T i₂ k) / c)) U

/-- **Rows with a constant sum.** If two rows of `M` add up to a constant and one of them is not
constant, the LP rank of `M` is its nonnegative rank. No zero entries are needed. -/
def LPRankEqNonnegRank : Prop :=
  ∀ {I : Type u} {J : Type v} (M : Matrix I J ℝ) (i₁ i₂ : I) (c : ℝ),
    (∀ j, M i₁ j + M i₂ j = c) → (∃ j₁ j₂, M i₁ j₁ ≠ M i₁ j₂) → lpRank M = nonnegRank M

/-- **Submatrices.** Neither rank increases when rows and columns are selected, and possibly
repeated, by arbitrary maps. -/
def RankSubmatrix : Prop :=
  ∀ {I : Type u} {J : Type v} {I' : Type w} {J' : Type x} (M : Matrix I J ℝ) (f : I' → I)
    (g : J' → J),
    nonnegRank (M.submatrix f g) ≤ nonnegRank M ∧ lpRank (M.submatrix f g) ≤ lpRank M

/-- **The nonnegative rank through bundled factorizations.** Let the matrix `M` be given as a
function of a row and a column, and call a family of `k` nonnegative functions on the rows
together with a family of `k` nonnegative functions on the columns whose products add up to `M` a
bundled factorization with `k` summands. The nonnegative rank of `M` is at most `k` exactly when
there is a bundled factorization with `k` summands. A bound that holds for the number of summands
of every bundled factorization is a lower bound on the nonnegative rank. If a bundled
factorization exists, the nonnegative rank is a natural number `r` and there is a bundled
factorization with `r` summands. -/
def BundledRank : Prop :=
  ∀ {I : Type u} {J : Type v} (M : I → J → ℝ),
    (∀ k : ℕ, nonnegRank (M : Matrix I J ℝ) ≤ k ↔ Nonempty (NonnegativeFactorization M k)) ∧
    (∀ x : ℕ∞, (∀ k : ℕ, NonnegativeFactorization M k → x ≤ k) →
      x ≤ nonnegRank (M : Matrix I J ℝ)) ∧
    ∀ k : ℕ, NonnegativeFactorization M k →
      ∃ r : ℕ, nonnegRank (M : Matrix I J ℝ) = r ∧ Nonempty (NonnegativeFactorization M r)

/-! ### LP formulations of a matrix -/

/-- **From a formulation to a factorization.** In an LP formulation of `M`, the rows of `M` are
nonnegative combinations of the constraints plus nonnegative constants: with the slacks
`s k (p j)` of the points as right factor, `M` has an LP factorization. -/
def FormulationFactorization : Prop :=
  ∀ {I : Type u} {J : Type v} {F : Type w} {κ : Type x} [AddCommGroup F] [Module ℝ F]
    [Fintype κ] (M : Matrix I J ℝ) (L : AffineSubspace ℝ F) (s : κ → F →ᵃ[ℝ] ℝ) (p : J → F)
    (w : I → F →ᵃ[ℝ] ℝ),
    IsLPFormulation M L s p w →
      ∃ (T : Matrix I κ ℝ) (μ : I → ℝ), IsLPFactorization M T (fun k j => s k (p j)) μ

/-- **From a factorization to a formulation.** An LP factorization `M = T U + μ 𝟙ᵀ` is an LP
formulation of `M` over the nonnegative orthant of `κ → ℝ`: the points are the columns of `U`,
and the function of row `i` is `x ↦ ∑ k, T i k * x k + μ i`. -/
def FactorizationFormulation : Prop :=
  ∀ {I : Type u} {J : Type v} {κ : Type w} [Fintype κ] (M : Matrix I J ℝ) (T : Matrix I κ ℝ)
    (U : Matrix κ J ℝ) (μ : I → ℝ),
    IsLPFactorization M T U μ →
      IsLPFormulation M ⊤ coord (fun j k => U k j) (fun i => affineForm (T i) (μ i))

/-- **Formulation complexity.** The LP rank of `M` is at most `r` if and only if `M` has an LP
formulation with `r` inequalities in some `ℝ^d`. -/
def FormulationComplexity : Prop :=
  ∀ {I : Type u} {J : Type v} (M : Matrix I J ℝ) (r : ℕ),
    lpRank M ≤ r ↔ ∃ (d : ℕ) (L : AffineSubspace ℝ (Fin d → ℝ))
      (s : Fin r → (Fin d → ℝ) →ᵃ[ℝ] ℝ) (p : J → Fin d → ℝ)
      (w : I → (Fin d → ℝ) →ᵃ[ℝ] ℝ), IsLPFormulation M L s p w

/-! ### Extensions -/

/-- **The extension complexity through extensions.** The extension complexity is at most `r`
exactly when there is an extension with `r` inequalities in some `ℝ^d`, and an extension in any
finite-dimensional space with finitely many inequalities bounds it by their number. -/
def XcSpec : Prop :=
  ∀ {E : Type u} [AddCommGroup E] [Module ℝ E] (P : Set E),
    (∀ r : ℕ, xc P ≤ r ↔ HasExtension P r) ∧
    ∀ {F : Type v} {κ : Type w} [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F]
      [Fintype κ] (L : AffineSubspace ℝ F) (s : κ → F →ᵃ[ℝ] ℝ) (π : F →ᵃ[ℝ] E),
      IsExtension P L s π → xc P ≤ Fintype.card κ

/-- **From an extension to a factorization.** If the set `K` has an extension with inequalities
indexed by `κ`, contains the points `v j`, and the affine functions `h i` are nonnegative on it,
then the slack matrix has an LP factorization indexed by `κ`. -/
def ExtensionFactorization : Prop :=
  ∀ {E : Type u} {F : Type v} {I : Type w} {J : Type x} {κ : Type y} [AddCommGroup E]
    [Module ℝ E] [AddCommGroup F] [Module ℝ F] [Fintype κ] (K : Set E)
    (L : AffineSubspace ℝ F) (s : κ → F →ᵃ[ℝ] ℝ) (π : F →ᵃ[ℝ] E) (h : I → E →ᵃ[ℝ] ℝ)
    (v : J → E),
    IsExtension K L s π → (∀ j, v j ∈ K) → (∀ i, ∀ x ∈ K, 0 ≤ h i x) →
      ∃ (T : Matrix I κ ℝ) (U : Matrix κ J ℝ) (μ : I → ℝ),
        IsLPFactorization (slackMatrix h v) T U μ

/-- **From a factorization to an extension.** An LP factorization `(T, U, μ)` of the slack matrix
of the points `v j` and the functions `h i` defines the set `factorRelaxation h T μ`. It contains
all `v j`, all `h i` are nonnegative on it, and it has an extension with one inequality for each
index of the factorization. -/
def FactorizationExtension : Prop :=
  ∀ {E : Type u} {I : Type v} {J : Type w} {κ : Type x} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] [Fintype κ] (h : I → E →ᵃ[ℝ] ℝ) (v : J → E) (T : Matrix I κ ℝ)
    (U : Matrix κ J ℝ) (μ : I → ℝ),
    IsLPFactorization (slackMatrix h v) T U μ →
      (∀ j, v j ∈ factorRelaxation h T μ) ∧ (∀ x ∈ factorRelaxation h T μ, ∀ i, 0 ≤ h i x) ∧
        HasExtension (factorRelaxation h T μ) (Fintype.card κ)

/-- **The factorization theorem for pairs.** For points `v j` and affine functions `h i` in a
finite-dimensional space, the extension complexity of the pair formed by the convex hull of the
points and the set `{x | ∀ i, 0 ≤ h i x}` is the LP rank of the slack matrix. -/
def SandwichTheorem : Prop :=
  ∀ {E : Type u} {I : Type v} {J : Type w} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (h : I → E →ᵃ[ℝ] ℝ) (v : J → E),
    xcPair (convexHull ℝ (Set.range v)) {x | ∀ i, 0 ≤ h i x} = lpRank (slackMatrix h v)

/-- **The lower bound from a slack matrix, with the LP rank.** If the set `K` contains the points
`v j` and the affine functions `h i` are nonnegative on it, then the LP rank of the slack matrix
is at most the extension complexity of `K`. -/
def SlackLowerBoundLP : Prop :=
  ∀ {E : Type u} {I : Type v} {J : Type w} [AddCommGroup E] [Module ℝ E] (K : Set E)
    (h : I → E →ᵃ[ℝ] ℝ) (v : J → E),
    (∀ j, v j ∈ K) → (∀ i, ∀ x ∈ K, 0 ≤ h i x) → lpRank (slackMatrix h v) ≤ xc K

/-- **The lower bound from a slack matrix.** For finitely many points `v j`, two of them
distinct, and affine functions `h i` that are nonnegative at these points, the nonnegative rank
of the slack matrix is at most the extension complexity of the convex hull of the points. The
functions need not describe the convex hull. -/
def SlackLowerBound : Prop :=
  ∀ {E : Type u} {I : Type v} {J : Type w} [AddCommGroup E] [Module ℝ E] [Finite J]
    (h : I → E →ᵃ[ℝ] ℝ) (v : J → E),
    (∀ i j, 0 ≤ h i (v j)) → (∃ j₁ j₂, v j₁ ≠ v j₂) →
      nonnegRank (slackMatrix h v) ≤ xc (convexHull ℝ (Set.range v))

/-- **Yannakakis' theorem, with the LP rank.** If the convex hull of the points `v j` is the set
`{x | ∀ i, 0 ≤ h i x}`, its extension complexity is the LP rank of the slack matrix. -/
def YannakakisLP : Prop :=
  ∀ {E : Type u} {I : Type v} {J : Type w} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (h : I → E →ᵃ[ℝ] ℝ) (v : J → E),
    convexHull ℝ (Set.range v) = {x | ∀ i, 0 ≤ h i x} →
      xc (convexHull ℝ (Set.range v)) = lpRank (slackMatrix h v)

/-- **Yannakakis' theorem.** If the convex hull of finitely many points `v j`, two of them
distinct, is the set `{x | ∀ i, 0 ≤ h i x}`, its extension complexity is the nonnegative rank of
the slack matrix. -/
def YannakakisPolytope : Prop :=
  ∀ {E : Type u} {I : Type v} {J : Type w} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] [Finite J] (h : I → E →ᵃ[ℝ] ℝ) (v : J → E),
    convexHull ℝ (Set.range v) = {x | ∀ i, 0 ≤ h i x} → (∃ j₁ j₂, v j₁ ≠ v j₂) →
      xc (convexHull ℝ (Set.range v)) = nonnegRank (slackMatrix h v)

/-! ### Rules for the extension complexity -/

/-- **Affine images.** The extension complexity does not increase under affine maps. -/
def XcImage : Prop :=
  ∀ {E : Type u} {E' : Type v} [AddCommGroup E] [Module ℝ E] [AddCommGroup E'] [Module ℝ E']
    (g : E →ᵃ[ℝ] E') (P : Set E), xc (g '' P) ≤ xc P

/-- **Slices.** The extension complexity does not increase when a set is intersected with an
affine subspace. -/
def XcSlice : Prop :=
  ∀ {E : Type u} [AddCommGroup E] [Module ℝ E] (P : Set E) (A : AffineSubspace ℝ E),
    xc (P ∩ A) ≤ xc P

/-- **Faces and projections.** The image under an affine map of the part of a set where an affine
function vanishes has at most the extension complexity of the set. In particular this holds for
a projection of a face. -/
def XcFaceProjection : Prop :=
  ∀ {E : Type u} {E' : Type v} [AddCommGroup E] [Module ℝ E] [AddCommGroup E'] [Module ℝ E']
    (P : Set E) (g : E →ᵃ[ℝ] ℝ) (π : E →ᵃ[ℝ] E'), xc (π '' (P ∩ {x | g x = 0})) ≤ xc P

/-- **Halfspaces.** Intersecting with a halfspace costs at most one inequality. -/
def XcHalfspace : Prop :=
  ∀ {E : Type u} [AddCommGroup E] [Module ℝ E] (P : Set E) (g : E →ᵃ[ℝ] ℝ),
    xc (P ∩ {x | 0 ≤ g x}) ≤ xc P + 1

/-- **Products.** The extension complexity of a product is at most the sum. -/
def XcProduct : Prop :=
  ∀ {E : Type u} {E' : Type v} [AddCommGroup E] [Module ℝ E] [AddCommGroup E'] [Module ℝ E']
    (P : Set E) (Q : Set E'), xc (P ×ˢ Q) ≤ xc P + xc Q

/-- **Intersections.** The extension complexity of an intersection is at most the sum. -/
def XcIntersection : Prop :=
  ∀ {E : Type u} [AddCommGroup E] [Module ℝ E] (P Q : Set E), xc (P ∩ Q) ≤ xc P + xc Q

/-- **Polyhedra.** A polyhedron given by `m` inequalities in a finite-dimensional space has
extension complexity at most `m`. -/
def XcPolyhedron : Prop :=
  ∀ {E : Type u} {I : Type v} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    [Fintype I] (h : I → E →ᵃ[ℝ] ℝ), xc {x | ∀ i, 0 ≤ h i x} ≤ Fintype.card I

/-- **Convex hulls.** The convex hull of `n` points has extension complexity at most `n`. -/
def XcConvexHull : Prop :=
  ∀ {E : Type u} {J : Type v} [AddCommGroup E] [Module ℝ E] [Fintype J] (v : J → E),
    xc (convexHull ℝ (Set.range v)) ≤ Fintype.card J

/-- **Faces of a convex hull.** If the affine function `g` is nonnegative at the points `v j`,
the points of their convex hull where `g` vanishes form the convex hull of those `v j` where `g`
vanishes. -/
def ConvexHullFace : Prop :=
  ∀ {E : Type u} {J : Type v} [AddCommGroup E] [Module ℝ E] (v : J → E) (g : E →ᵃ[ℝ] ℝ),
    (∀ j, 0 ≤ g (v j)) →
      convexHull ℝ (Set.range v) ∩ {x | g x = 0} = convexHull ℝ (v '' {j | g (v j) = 0})

/-- **The convex hull of a union.** For two sets that contain no half-line, the extension
complexity of the convex hull of their union is at most the sum of their extension complexities
plus two. -/
def XcConvexHullUnion : Prop :=
  ∀ {E : Type u} [AddCommGroup E] [Module ℝ E] (P₁ P₂ : Set E),
    (∀ x ∈ P₁, ∀ d : E, (∀ t : ℝ, 0 ≤ t → x + t • d ∈ P₁) → d = 0) →
    (∀ x ∈ P₂, ∀ d : E, (∀ t : ℝ, 0 ≤ t → x + t • d ∈ P₂) → d = 0) →
      xc (convexHull ℝ (P₁ ∪ P₂)) ≤ xc P₁ + xc P₂ + 2

/-- **Polytopes contain no half-line.** If `x + t • d` lies in the convex hull of finitely many
points for all `t ≥ 0`, then `d = 0`. -/
def ConvexHullNoHalfLine : Prop :=
  ∀ {E : Type u} {J : Type v} [AddCommGroup E] [Module ℝ E] [Fintype J] (v : J → E) (x d : E),
    (∀ t : ℝ, 0 ≤ t → x + t • d ∈ convexHull ℝ (Set.range v)) → d = 0

/-- **Rules for pairs.** The extension complexity of a pair `(P, Q)` does not increase when `P`
shrinks or `Q` grows, it is at most the extension complexity of every set between `P` and `Q`,
and it does not increase under affine maps. -/
def XcPairRules : Prop :=
  ∀ {E : Type u} {E' : Type v} [AddCommGroup E] [Module ℝ E] [AddCommGroup E'] [Module ℝ E']
    (P Q : Set E),
    (∀ P' Q' : Set E, P' ⊆ P → Q ⊆ Q' → xcPair P' Q' ≤ xcPair P Q) ∧
    (∀ K : Set E, P ⊆ K → K ⊆ Q → xcPair P Q ≤ xc K) ∧
    ∀ g : E →ᵃ[ℝ] E', xcPair (g '' P) (g '' Q) ≤ xcPair P Q

/-! ### The algebra of the nonnegative rank -/

/-- **Rank.** The rank of a real matrix is at most its nonnegative rank. -/
def RankLeNonnegRank : Prop :=
  ∀ {I : Type u} {J : Type v} [Fintype J] (M : Matrix I J ℝ), (M.rank : ℕ∞) ≤ nonnegRank M

/-- **Rows and columns.** An entrywise nonnegative matrix has nonnegative rank at most its number
of rows and at most its number of columns. -/
def NonnegRankLeCard : Prop :=
  ∀ {I : Type u} {J : Type v} (M : Matrix I J ℝ), (∀ i j, 0 ≤ M i j) →
    (∀ [Fintype I], nonnegRank M ≤ Fintype.card I) ∧
      (∀ [Fintype J], nonnegRank M ≤ Fintype.card J)

/-- **Transposition.** A matrix and its transpose have the same nonnegative rank. -/
def NonnegRankTranspose : Prop :=
  ∀ {I : Type u} {J : Type v} (M : Matrix I J ℝ), nonnegRank Mᵀ = nonnegRank M

/-- **Sums.** The nonnegative rank and the LP rank are subadditive. -/
def RankAdd : Prop :=
  ∀ {I : Type u} {J : Type v} (M N : Matrix I J ℝ),
    nonnegRank (M + N) ≤ nonnegRank M + nonnegRank N ∧ lpRank (M + N) ≤ lpRank M + lpRank N

/-- **Products and the nonnegative rank.** Multiplying by an entrywise nonnegative matrix, from
the left or from the right, does not increase the nonnegative rank. -/
def NonnegRankMul : Prop :=
  ∀ {I : Type u} {J : Type v} {I' : Type w} {J' : Type x} [Fintype I] [Fintype J]
    (A : Matrix I' I ℝ) (M : Matrix I J ℝ) (B : Matrix J J' ℝ),
    (∀ i l, 0 ≤ A i l) → (∀ l j, 0 ≤ B l j) →
      nonnegRank (A * M) ≤ nonnegRank M ∧ nonnegRank (M * B) ≤ nonnegRank M

/-- **Products and the LP rank.** Multiplying from the left by an entrywise nonnegative matrix
does not increase the LP rank, and neither does multiplying from the right by an entrywise
nonnegative matrix whose columns sum to one. -/
def LPRankMul : Prop :=
  ∀ {I : Type u} {J : Type v} {I' : Type w} {J' : Type x} [Fintype I] [Fintype J]
    (A : Matrix I' I ℝ) (M : Matrix I J ℝ) (B : Matrix J J' ℝ),
    (∀ i l, 0 ≤ A i l) → (∀ l j, 0 ≤ B l j) → (∀ j, ∑ l, B l j = 1) →
      lpRank (A * M) ≤ lpRank M ∧ lpRank (M * B) ≤ lpRank M

/-- **Kronecker products.** The nonnegative rank is submultiplicative under the Kronecker
product. -/
def NonnegRankKronecker : Prop :=
  ∀ {I : Type u} {J : Type v} {I' : Type w} {J' : Type x} (M : Matrix I J ℝ)
    (N : Matrix I' J' ℝ), nonnegRank (M ⊗ₖ N) ≤ nonnegRank M * nonnegRank N

/-- **Hadamard products.** The nonnegative rank is submultiplicative under the entrywise
product. -/
def NonnegRankHadamard : Prop :=
  ∀ {I : Type u} {J : Type v} (M N : Matrix I J ℝ),
    nonnegRank (M ⊙ N) ≤ nonnegRank M * nonnegRank N

/-- **Scaling.** Scaling rows and columns by nonnegative numbers does not increase the
nonnegative rank. -/
def NonnegRankScale : Prop :=
  ∀ {I : Type u} {J : Type v} (M : Matrix I J ℝ) (d : I → ℝ) (e : J → ℝ),
    (∀ i, 0 ≤ d i) → (∀ j, 0 ≤ e j) →
      nonnegRank (fun i j => d i * M i j * e j : Matrix I J ℝ) ≤ nonnegRank M

/-- **Rank zero and rank one.** The nonnegative rank is zero exactly for the zero matrix, and at
most one exactly for the outer products of two nonnegative vectors. -/
def NonnegRankSmall : Prop :=
  ∀ {I : Type u} {J : Type v} (M : Matrix I J ℝ),
    (nonnegRank M = 0 ↔ M = 0) ∧
      (nonnegRank M ≤ 1 ↔ ∃ (u : I → ℝ) (v : J → ℝ), (∀ i, 0 ≤ u i) ∧ (∀ j, 0 ≤ v j) ∧
        ∀ i j, M i j = u i * v j)

/-! ### Lower bounds on the nonnegative rank -/

/-- **The rectangle covering number through covers.** The rectangle covering number is at most
`r` exactly when there is a rectangle cover indexed by `Fin r`, and a rectangle cover with any
finite index type bounds it by the number of indices. -/
def RectangleCoverSpec : Prop :=
  ∀ {I : Type u} {J : Type v} (S : Set (I × J)),
    (∀ r : ℕ, rectangleCoverNumber S ≤ r ↔
      ∃ (A : Fin r → Set I) (B : Fin r → Set J), IsRectangleCover S A B) ∧
    ∀ {κ : Type w} [Fintype κ] (A : κ → Set I) (B : κ → Set J),
      IsRectangleCover S A B → rectangleCoverNumber S ≤ Fintype.card κ

/-- **The rectangles of a factorization.** The supports of the rank-one terms of a nonnegative
factorization form a rectangle cover of the support of the matrix. -/
def FactorizationCover : Prop :=
  ∀ {I : Type u} {J : Type v} {κ : Type w} [Fintype κ] (M : Matrix I J ℝ) (T : Matrix I κ ℝ)
    (U : Matrix κ J ℝ), IsNonnegFactorization M T U →
      IsRectangleCover (support M) (fun k => {i | 0 < T i k}) (fun k => {j | 0 < U k j})

/-- **The rectangle covering bound.** The nonnegative rank of a matrix is at least the rectangle
covering number of its support. -/
def RectangleCoverBound : Prop :=
  ∀ {I : Type u} {J : Type v} (M : Matrix I J ℝ),
    rectangleCoverNumber (support M) ≤ nonnegRank M

/-- **The fooling set bound.** The rectangle covering number of a set of positions is at least
the number of elements of a fooling set for it. -/
def FoolingSetBound : Prop :=
  ∀ {I : Type u} {J : Type v} (S F : Set (I × J)),
    IsFoolingSet S F → F.encard ≤ rectangleCoverNumber S

/-- **The weighted covering bound.** Let `w` be nonnegative weights on the positions of a finite
matrix such that every rectangle inside `S` has weight at most `c`. If `S` has a rectangle cover
with `r` rectangles, then the weight of `S` is at most `r * c`. -/
def WeightedCoverBound : Prop :=
  ∀ {I : Type u} {J : Type v} {κ : Type w} [Fintype I] [Fintype J] [Fintype κ]
    (S : Set (I × J)) (A : κ → Set I) (B : κ → Set J) (w : I × J → ℝ) (c : ℝ),
    IsRectangleCover S A B → (∀ p, 0 ≤ w p) →
    (∀ (A : Set I) (B : Set J), A ×ˢ B ⊆ S → ∑ p, (A ×ˢ B).indicator w p ≤ c) →
      ∑ p, S.indicator w p ≤ Fintype.card κ * c

/-- **The hyperplane separation bound.** Let the finite matrix `M` have a nonnegative
factorization of size `r` and entries at most `m`. If the sums of the entries of a real matrix
`W` over all rectangles are at most `α`, then `∑ i j, W i j * M i j ≤ α * m * r`. -/
def HyperplaneSeparation : Prop :=
  ∀ {I : Type u} {J : Type v} {κ : Type w} [Fintype I] [Fintype J] [Fintype κ]
    (M : Matrix I J ℝ) (T : Matrix I κ ℝ) (U : Matrix κ J ℝ) (W : Matrix I J ℝ) (α m : ℝ),
    IsNonnegFactorization M T U → 0 ≤ m → (∀ i j, M i j ≤ m) →
    (∀ (A : Finset I) (B : Finset J), ∑ i ∈ A, ∑ j ∈ B, W i j ≤ α) →
      ∑ i, ∑ j, W i j * M i j ≤ α * m * Fintype.card κ

/-- **The logarithmic bound.** A matrix of LP rank at most `r` has at most `2^r` columns with
pairwise different zero patterns. -/
def LogarithmicBound : Prop :=
  ∀ {I : Type u} {J : Type v} (M : Matrix I J ℝ) (C : Finset J) (r : ℕ),
    (∀ j ∈ C, ∀ j' ∈ C, (∀ i, M i j = 0 ↔ M i j' = 0) → j = j') → lpRank M ≤ r →
    C.card ≤ 2 ^ r

/-- **The number of vertices.** Let the set `K` contain the points `v j`, and let the affine
functions `h i` be nonnegative on `K`. If `K` has an extension with `r` inequalities, then at
most `2^r` of the points have pairwise different sets of tight inequalities `h i`. In particular
a polytope with an extension with `r` inequalities has at most `2^r` vertices. -/
def VertexCountBound : Prop :=
  ∀ {E : Type u} {I : Type v} {J : Type w} [AddCommGroup E] [Module ℝ E] (K : Set E)
    (h : I → E →ᵃ[ℝ] ℝ) (v : J → E) (C : Finset J) (r : ℕ),
    (∀ j, v j ∈ K) → (∀ i, ∀ x ∈ K, 0 ≤ h i x) →
    (∀ j ∈ C, ∀ j' ∈ C, (∀ i, h i (v j) = 0 ↔ h i (v j') = 0) → j = j') → xc K ≤ r →
    C.card ≤ 2 ^ r

/-- **Rectangle covers of a slack matrix.** For finitely many points `v j`, two of them distinct,
and affine functions `h i` that are nonnegative at these points, the support of the slack matrix
has a rectangle cover with at most as many rectangles as the extension complexity of the convex
hull of the points. -/
def SlackCoverBound : Prop :=
  ∀ {E : Type u} {I : Type v} {J : Type w} [AddCommGroup E] [Module ℝ E] [Finite J]
    (h : I → E →ᵃ[ℝ] ℝ) (v : J → E),
    (∀ i j, 0 ≤ h i (v j)) → (∃ j₁ j₂, v j₁ ≠ v j₂) →
      rectangleCoverNumber (support (slackMatrix h v)) ≤ xc (convexHull ℝ (Set.range v))

/-- **The self-scaled bound through decompositions.** A dominated decomposition with any finite
index type bounds the self-scaled bound from above by its total weight, and a lower bound on the
total weights of all dominated decompositions is a lower bound on the self-scaled bound. -/
def SelfScaledSpec : Prop :=
  ∀ {I : Type u} {J : Type v} (M : Matrix I J ℝ),
    (∀ {κ : Type w} [Fintype κ] (w : κ → ℝ) (T : Matrix I κ ℝ) (U : Matrix κ J ℝ),
      IsDominatedDecomposition M w T U → selfScaledBound M ≤ ENNReal.ofReal (∑ k, w k)) ∧
    ∀ b : ℝ, (∀ (r : ℕ) (w : Fin r → ℝ) (T : Matrix I (Fin r) ℝ) (U : Matrix (Fin r) J ℝ),
      IsDominatedDecomposition M w T U → b ≤ ∑ k, w k) → ENNReal.ofReal b ≤ selfScaledBound M

/-- **The self-scaled bound and the nonnegative rank.** The self-scaled bound of a matrix is at
most its nonnegative rank. -/
def SelfScaledLeNonnegRank : Prop :=
  ∀ {I : Type u} {J : Type v} (M : Matrix I J ℝ), selfScaledBound M ≤ (nonnegRank M : ENNReal)

/-- **The weighted bound for the self-scaled bound.** Let finitely many positive entries
`M (row x) (col x)` carry nonnegative weights `w x`, and let the entries in every rectangle on
which `M` is positive carry total weight at most `c`. Then the total weight is at most `c` times
the self-scaled bound. -/
def SelfScaledWeightedBound : Prop :=
  ∀ {I : Type u} {J : Type v} {Ω : Type w} [Fintype Ω] (M : Matrix I J ℝ) (row : Ω → I)
    (col : Ω → J) (w : Ω → ℝ) (c : ℝ), (∀ x, 0 ≤ w x) → (∀ x, 0 < M (row x) (col x)) →
    (∀ (A : Set I) (B : Set J), (∀ i ∈ A, ∀ j ∈ B, 0 < M i j) →
      ∑ x, {x | row x ∈ A ∧ col x ∈ B}.indicator w x ≤ c) →
      ENNReal.ofReal (∑ x, w x) ≤ ENNReal.ofReal c * selfScaledBound M

/-- **The self-scaled bound of a slack matrix.** For finitely many points `v j`, two of them
distinct, and affine functions `h i` that are nonnegative at these points, the self-scaled bound
of the slack matrix is at most the extension complexity of the convex hull of the points. -/
def SelfScaledSlackBound : Prop :=
  ∀ {E : Type u} {I : Type v} {J : Type w} [AddCommGroup E] [Module ℝ E] [Finite J]
    (h : I → E →ᵃ[ℝ] ℝ) (v : J → E),
    (∀ i j, 0 ≤ h i (v j)) → (∃ j₁ j₂, v j₁ ≠ v j₂) →
      selfScaledBound (slackMatrix h v) ≤ (xc (convexHull ℝ (Set.range v)) : ENNReal)

/-! ### Unique disjointness and the correlation polytope -/

/-- **The entries of the matrix of unique disjointness.** They are nonnegative, they are one for
disjoint sets, and they vanish exactly for the sets with one common element. -/
def UdisjEntries : Prop :=
  ∀ {α : Type u} [DecidableEq α] (a b : Finset α),
    0 ≤ udisjMatrix α a b ∧ (Disjoint a b → udisjMatrix α a b = 1) ∧
      (udisjMatrix α a b = 0 ↔ (a ∩ b).card = 1)

/-- **Sets of disjoint pairs.** Let `R` be a set of pairs of disjoint subsets of an `n`-element
set such that for any two pairs `(a, b)` and `(a', b')` of `R` the intersection `a ∩ b'` does not
have exactly one element. Then `R` has at most `2 ^ n` elements. -/
def DisjointPairsBound : Prop :=
  ∀ {α : Type u} [Fintype α] [DecidableEq α] (R : Finset (Finset α × Finset α)),
    (∀ p ∈ R, Disjoint p.1 p.2) → (∀ p ∈ R, ∀ q ∈ R, (p.1 ∩ q.2).card ≠ 1) →
      R.card ≤ 2 ^ Fintype.card α

/-- **Disjoint pairs and rectangles.** An `n`-element set has `3 ^ n` pairs of disjoint subsets,
and a rectangle inside the support of the matrix of unique disjointness contains at most `2 ^ n`
of them. -/
def DisjointPairsCount : Prop :=
  ∀ {α : Type u} [Fintype α] [DecidableEq α],
    (Finset.univ.filter fun p : Finset α × Finset α => Disjoint p.1 p.2).card =
        3 ^ Fintype.card α ∧
      ∀ (A B : Set (Finset α)), A ×ˢ B ⊆ support (udisjMatrix α) →
        ∀ R : Finset (Finset α × Finset α), (∀ p ∈ R, p ∈ A ×ˢ B ∧ Disjoint p.1 p.2) →
          R.card ≤ 2 ^ Fintype.card α

/-- **The nonnegative rank of unique disjointness.** For an `n`-element set, the rectangle
covering number of the support of the matrix of unique disjointness, and hence its nonnegative
rank, is at least `(3/2) ^ n`. -/
def NonnegRankUdisj : Prop :=
  ∀ {α : Type u} [Fintype α] [DecidableEq α] (k : ℕ), (k : ℝ) < (3 / 2) ^ Fintype.card α →
    (k : ℕ∞) < rectangleCoverNumber (support (udisjMatrix α)) ∧
      (k : ℕ∞) < nonnegRank (udisjMatrix α)

/-- **The slack matrix of the correlation polytope.** The slack of the vertex `b bᵀ` in the
inequality `⟨2 diag(a) - a aᵀ, x⟩ ≤ 1` is the entry of the matrix of unique disjointness at
`(a, b)`. In particular the inequalities are valid for the correlation polytope. -/
def CorSlack : Prop :=
  ∀ {α : Type u} [DecidableEq α],
    (∀ a b : Finset α,
      1 - (2 * ∑ i ∈ a, corPoint b i i - ∑ i ∈ a, ∑ j ∈ a, corPoint b i j) =
        udisjMatrix α a b) ∧
    corPolytope α ⊆ corRelaxation α

/-- **The correlation polytope.** For a set with `n ≥ 1` elements, the extension complexity of
the correlation polytope is at least `(3/2) ^ n` and at most `2 ^ n`. -/
def XcCorPolytope : Prop :=
  ∀ {α : Type u} [Fintype α] [DecidableEq α] [Nonempty α],
    (∀ k : ℕ, (k : ℝ) < (3 / 2) ^ Fintype.card α → (k : ℕ∞) < xc (corPolytope α)) ∧
    xc (corPolytope α) ≤ 2 ^ Fintype.card α

/-- **Cut and correlation polytopes are linearly isomorphic.** Let `Option α` be the vertex set,
with one vertex more than `α`. There are linear maps `f` and `g` between the space of the cut
polytope and the space of the correlation polytope with `g ∘ f = id` that map the two polytopes
onto each other. -/
def CutCorrelation : Prop :=
  ∀ {α : Type u} [Fintype α] [DecidableEq α],
    ∃ (f : ({e : Sym2 (Option α) // ¬e.IsDiag} → ℝ) →ₗ[ℝ] Matrix α α ℝ)
      (g : Matrix α α ℝ →ₗ[ℝ] ({e : Sym2 (Option α) // ¬e.IsDiag} → ℝ)),
      (∀ x, g (f x) = x) ∧ f '' cutPolytope (Option α) = corPolytope α ∧
        g '' corPolytope α = cutPolytope (Option α)

/-- **Cut polytopes of smaller graphs.** If the vertex set `V` embeds into `W`, restricting a
function on the edges of the complete graph on `W` to the edges between vertices of `V` maps
the cut polytope on `W` onto the cut polytope on `V`. Hence the extension complexity of the cut
polytope on `V` is at most that of the cut polytope on `W`. -/
def XcCutMono : Prop :=
  ∀ {V : Type u} {W : Type v} [DecidableEq V] [DecidableEq W] (f : V ↪ W),
    (∃ π : (({e : Sym2 W // ¬e.IsDiag} → ℝ) →ₗ[ℝ] ({e : Sym2 V // ¬e.IsDiag} → ℝ)),
      (∀ x u v (h : ¬(s(u, v)).IsDiag) (h' : ¬(s(f u, f v)).IsDiag),
        π x ⟨s(u, v), h⟩ = x ⟨s(f u, f v), h'⟩) ∧ π '' cutPolytope W = cutPolytope V) ∧
    xc (cutPolytope V) ≤ xc (cutPolytope W)

/-- **The cut polytope.** The cut polytope of the complete graph on `n + 1` vertices has the
extension complexity of the correlation polytope of an `n`-element set, and for `n ≥ 2` vertices
the extension complexity of the cut polytope is at least `(3/2) ^ (n - 1)`. -/
def XcCutPolytope : Prop :=
  (∀ {α : Type u} [Fintype α] [DecidableEq α],
    xc (cutPolytope (Option α)) = xc (corPolytope α)) ∧
  ∀ {V : Type u} [Fintype V] [DecidableEq V], 2 ≤ Fintype.card V →
    ∀ k : ℕ, (k : ℝ) < (3 / 2) ^ (Fintype.card V - 1) → (k : ℕ∞) < xc (cutPolytope V)

/-! ### Perfect matchings -/

/-- **Perfect matchings exist.** A finite set with an even number of elements has a perfect
matching. -/
def PerfectMatchingExists : Prop :=
  ∀ {V : Type u} [Fintype V], Even (Fintype.card V) → ∃ μ : V → V, IsPerfectMatching μ

/-- **Parity of the crossing edges.** A set is crossed by an odd number of edges of a perfect
matching exactly when it has an odd number of elements. In particular a set of odd size is
crossed by at least one edge of every perfect matching. -/
def CrossingParity : Prop :=
  ∀ {V : Type u} [DecidableEq V] (μ : V → V), IsPerfectMatching μ → ∀ U : Finset V,
    (Odd (crossing μ U) ↔ Odd U.card) ∧ (Odd U.card → 1 ≤ crossing μ U)

/-- **The edges inside a set.** The edges of a matching inside `U` and its crossing edges account
for the vertices of `U`: `|E[U] ∩ M| = (|U| - |δ(U) ∩ M|) / 2`. Hence a perfect matching has at
most `(|U| - 1) / 2` edges inside a set `U` of odd size. -/
def InsideEdgesSpec : Prop :=
  ∀ {V : Type u} [DecidableEq V] (μ : V → V) (U : Finset V),
    insideEdges μ U = ((U.card : ℝ) - crossing μ U) / 2 ∧
      (IsPerfectMatching μ → Odd U.card → insideEdges μ U ≤ ((U.card : ℝ) - 1) / 2)

/-- **Relabelling.** A perfect matching transported along a bijection of the vertices is a
perfect matching, and the transported matching crosses the image of a set as often as the
matching crosses the set. -/
def MatchingRelabel : Prop :=
  ∀ {V : Type u} {W : Type v} [DecidableEq V] [DecidableEq W] (e : V ≃ W) (μ : V → V),
    (IsPerfectMatching μ → IsPerfectMatching fun w => e (μ (e.symm w))) ∧
      ∀ U : Finset V, crossing (fun w => e (μ (e.symm w))) (U.map e.toEmbedding) = crossing μ U

/-- **Perfect matchings of a set of vertices.** A set with an even number of vertices has a
perfect matching. A perfect matching of `S` and two further vertices `a ≠ b` form a perfect
matching of `S ∪ {a, b}` in which `a` and `b` are partners. A perfect matching of `S` crosses a
subset `U` of `S` an odd number of times exactly if `U` has an odd number of elements. -/
def PerfectMatchingOnSpec : Prop :=
  ∀ {V : Type u} [DecidableEq V] (S : Finset V),
    (Even S.card → ∃ μ : V → V, IsPerfectMatchingOn S μ) ∧
    (∀ (μ : V → V) (a b : V), IsPerfectMatchingOn S μ → a ∉ S → b ∉ S → a ≠ b →
      ∃ ν : V → V, IsPerfectMatchingOn (insert a (insert b S)) ν ∧ ν a = b ∧
        ∀ x ∈ S, ν x = μ x) ∧
    ∀ (μ : V → V) (U : Finset V), IsPerfectMatchingOn S μ → U ⊆ S →
      (Odd (crossing μ U) ↔ Odd U.card)

/-- **Perfect matchings of all vertices.** The perfect matchings of the set of all vertices are
the perfect matchings of the complete graph. -/
def PerfectMatchingOnUniv : Prop :=
  ∀ {V : Type u} [Fintype V] (μ : V → V),
    IsPerfectMatchingOn Finset.univ μ ↔ IsPerfectMatching μ

/-- **The matching problem and its slack matrix.** The slack of the objective function of a set
`U` of odd size at a perfect matching is `(|δ(U) ∩ M| - 1 + ε) / 2`, an entry of the matrix
`S^{+ε}`; and the nonnegative rank of `S^{+ε}` is at most the formulation complexity of
`Matching*_ε` plus one. -/
def MatchingProblemSlack : Prop :=
  ∀ (V : Type u) [DecidableEq V] (ε : ℝ),
    (∀ (μ : {μ : V → V // IsPerfectMatching μ}) (U : {U : Finset V // Odd U.card}),
      ((U.1.card : ℝ) - 1 + ε) / 2 - insideEdges μ.1 U.1 = matchingSlack V ε μ U) ∧
      nonnegRank (matchingSlack V ε) ≤ fcMatchingOddSets V ε + 1

/-! ### Vertex covers and independent sets -/

/-- **Covers and independent sets.** A set of vertices of a finite graph is a vertex cover if and
only if its complement is an independent set. -/
def VertexCoverCompl : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (U : Finset V),
    IsVertexCover G U ↔ IsIndependentSet G Uᶜ

/-- **The optima.** On a finite graph the optimum of a vertex cover instance is the least cost
of a vertex cover, and the optimum of an independent set instance is the largest value of an
independent set. -/
def GraphOptimumSpec : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (W : Finset V),
    ((∀ U : Finset V, IsVertexCover G U → vertexCoverOpt G W ≤ ((U ∩ W).card : ℝ)) ∧
      ∃ U : Finset V, IsVertexCover G U ∧ ((U ∩ W).card : ℝ) = vertexCoverOpt G W) ∧
    ((∀ I : Finset V, IsIndependentSet G I → ((I ∩ W).card : ℝ) ≤ independentSetOpt G W) ∧
      ∃ I : Finset V, IsIndependentSet G I ∧ ((I ∩ W).card : ℝ) = independentSetOpt G W)

/-- **Larger factors are easier.** The formulation complexities of vertex cover and of
independent set do not increase with the approximation factor. -/
def GraphFactorMonotone : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (ρ ρ' : ℝ), ρ ≤ ρ' →
    (0 < ρ → fcVertexCover G ρ' ≤ fcVertexCover G ρ) ∧
      fcIndependentSet G ρ' ≤ fcIndependentSet G ρ

/-! ### Incidence vectors and the spanning tree polytope -/

/-- **The incidence vector.** The incidence vector of a graph has entry `1` at the edges and
entry `0` at all other unordered pairs of vertices, among them the pairs `{a, a}`. -/
def GraphIncidenceSpec : Prop :=
  ∀ {V : Type u} (G : SimpleGraph V) (a b : V),
    (G.Adj a b → graphIncidence G s(a, b) = 1) ∧ (¬G.Adj a b → graphIncidence G s(a, b) = 0)

/-- **The action on the edge space.** A permutation `g` of the vertices sends the vector `x`
to the vector with the entry `x {g⁻¹ a, g⁻¹ b}` at the pair `{a, b}`. -/
def EdgeActionSpec : Prop :=
  ∀ {V : Type u} (g : Equiv.Perm V) (x : Sym2 V → ℝ) (a b : V),
    edgeAction V g x s(a, b) = x s(g⁻¹ a, g⁻¹ b)

/-- **Relabelling.** The incidence vector of the image of a graph under a permutation of the
vertices is the image of the incidence vector under the action on the edge space, and the
spanning tree polytope is invariant under this action. -/
def GraphIncidenceRelabel : Prop :=
  ∀ {V : Type u} (g : Equiv.Perm V),
    (∀ G : SimpleGraph V,
      graphIncidence (G.map g.toEmbedding) = edgeAction V g (graphIncidence G)) ∧
    ∀ x ∈ spanningTreePolytope V, edgeAction V g x ∈ spanningTreePolytope V

/-- **Forests.** A forest has at most `|U| - 1` edges inside a nonempty finite set `U` of
vertices: the sum of the entries of its incidence vector over the pairs inside `U` is at most
`|U| - 1`. -/
def ForestEdgesInside : Prop :=
  ∀ {V : Type u} (G : SimpleGraph V), G.IsAcyclic → ∀ U : Finset V, U.Nonempty →
    ∑ e ∈ U.sym2, graphIncidence G e ≤ (U.card : ℝ) - 1

/-- **The subtour inequalities are valid.** A point of the spanning tree polytope of the
complete graph on a finite set `V` is nonnegative, vanishes at the pairs `{a, a}`, has sum at
most `|U| - 1` over the pairs inside every nonempty set `U` of vertices, and has sum
`|V| - 1`. -/
def SubtourInequalities : Prop :=
  ∀ {V : Type u} [Fintype V] (x : Sym2 V → ℝ), x ∈ spanningTreePolytope V →
    (∀ e, 0 ≤ x e) ∧ (∀ a, x s(a, a) = 0) ∧
      (∀ U : Finset V, U.Nonempty → ∑ e ∈ U.sym2, x e ≤ (U.card : ℝ) - 1) ∧
      ∑ e, x e = (Fintype.card V : ℝ) - 1

/-! ### Farkas' lemma for spectrahedra -/

/-- **Farkas' lemma for spectrahedra.** Let `G` be an affine map into the real matrices indexed by
a finite set and `L` an affine subspace. If the affine function `w` is nonnegative on the nonempty
spectrahedron `{x ∈ L | G x is positive semidefinite}`, then there are a positive semidefinite
matrix `T` and a constant `t₀ ≥ 0` with `w x = tr (T * G x) + t₀` for all points `x` of the
spectrahedron. No strictly feasible point is assumed. -/
def SDPFarkas : Prop :=
  ∀ {F : Type u} {κ : Type v} [AddCommGroup F] [Module ℝ F] [Fintype κ]
    (L : AffineSubspace ℝ F) (G : F →ᵃ[ℝ] Matrix κ κ ℝ) (w : F →ᵃ[ℝ] ℝ),
    (∃ x ∈ L, (G x).PosSemidef) → (∀ x ∈ L, (G x).PosSemidef → 0 ≤ w x) →
      ∃ (T : Matrix κ κ ℝ) (t₀ : ℝ), T.PosSemidef ∧ 0 ≤ t₀ ∧
        ∀ x ∈ L, (G x).PosSemidef → w x = (T * G x).trace + t₀

/-- **The trace of a product.** The trace of a product of two positive semidefinite real matrices
is nonnegative. -/
def TraceMulNonneg : Prop :=
  ∀ {κ : Type u} [Fintype κ] (A B : Matrix κ κ ℝ),
    A.PosSemidef → B.PosSemidef → 0 ≤ (A * B).trace

/-! ### PSD rank and SDP rank -/

/-- **The PSD rank through factorizations.** The PSD rank is at most `r` exactly when there is a
PSD factorization by matrices indexed by `Fin r`, and a PSD factorization by matrices with any
finite index type bounds it by the number of indices. -/
def PSDRankSpec : Prop :=
  ∀ {I : Type u} {J : Type v} (M : Matrix I J ℝ),
    (∀ r : ℕ, psdRank M ≤ r ↔
      ∃ (A : I → Matrix (Fin r) (Fin r) ℝ) (B : J → Matrix (Fin r) (Fin r) ℝ),
        IsPSDFactorization M A B) ∧
    ∀ {κ : Type w} [Fintype κ] (A : I → Matrix κ κ ℝ) (B : J → Matrix κ κ ℝ),
      IsPSDFactorization M A B → psdRank M ≤ Fintype.card κ

/-- **The SDP rank through factorizations.** The SDP rank is at most `r` exactly when there is an
SDP factorization by matrices indexed by `Fin r`, and an SDP factorization by matrices with any
finite index type bounds it by the number of indices. -/
def SDPRankSpec : Prop :=
  ∀ {I : Type u} {J : Type v} (M : Matrix I J ℝ),
    (∀ r : ℕ, sdpRank M ≤ r ↔
      ∃ (A : I → Matrix (Fin r) (Fin r) ℝ) (B : J → Matrix (Fin r) (Fin r) ℝ) (μ : I → ℝ),
        IsSDPFactorization M A B μ) ∧
    ∀ {κ : Type w} [Fintype κ] (A : I → Matrix κ κ ℝ) (B : J → Matrix κ κ ℝ) (μ : I → ℝ),
      IsSDPFactorization M A B μ → sdpRank M ≤ Fintype.card κ

/-- **SDP rank and PSD rank differ by at most one.** -/
def SDPRankBounds : Prop :=
  ∀ {I : Type u} {J : Type v} (M : Matrix I J ℝ),
    sdpRank M ≤ psdRank M ∧ psdRank M ≤ sdpRank M + 1

/-- **Semidefinite and linear ranks.** The PSD rank is at most the nonnegative rank, and the SDP
rank is at most the LP rank: a nonnegative factorization is a factorization by diagonal
matrices. -/
def SemidefiniteLeLinear : Prop :=
  ∀ {I : Type u} {J : Type v} (M : Matrix I J ℝ),
    psdRank M ≤ nonnegRank M ∧ sdpRank M ≤ lpRank M

/-- **Submatrices.** Neither semidefinite rank increases when rows and columns are selected. -/
def PSDRankSubmatrix : Prop :=
  ∀ {I : Type u} {J : Type v} {I' : Type w} {J' : Type x} (M : Matrix I J ℝ) (f : I' → I)
    (g : J' → J),
    psdRank (M.submatrix f g) ≤ psdRank M ∧ sdpRank (M.submatrix f g) ≤ sdpRank M

/-- **Absorbing the shift, semidefinite case.** Let `(A, B, μ)` be an SDP factorization of `M`.
If two rows of `M` have a zero entry each and add up to a positive constant `c`, then the matrices
`A i + (μ i / c) • (A i₁ + A i₂)` and `B` form a PSD factorization of `M`, of the same size. -/
def AbsorbShiftSDP : Prop :=
  ∀ {I : Type u} {J : Type v} {κ : Type w} [Fintype κ] (M : Matrix I J ℝ)
    (A : I → Matrix κ κ ℝ) (B : J → Matrix κ κ ℝ) (μ : I → ℝ), IsSDPFactorization M A B μ →
    ∀ (i₁ i₂ : I) (c : ℝ), 0 < c → (∀ j, M i₁ j + M i₂ j = c) → (∃ j, M i₁ j = 0) →
      (∃ j, M i₂ j = 0) →
      IsPSDFactorization M (fun i => A i + (μ i / c) • (A i₁ + A i₂)) B

/-- **Rows with a constant sum, semidefinite case.** If two rows of `M` add up to a constant and
one of them is not constant, the SDP rank of `M` is its PSD rank. -/
def SDPRankEqPSDRank : Prop :=
  ∀ {I : Type u} {J : Type v} (M : Matrix I J ℝ) (i₁ i₂ : I) (c : ℝ),
    (∀ j, M i₁ j + M i₂ j = c) → (∃ j₁ j₂, M i₁ j₁ ≠ M i₁ j₂) → sdpRank M = psdRank M

/-- **Transposition.** A matrix and its transpose have the same PSD rank. -/
def PSDRankTranspose : Prop :=
  ∀ {I : Type u} {J : Type v} (M : Matrix I J ℝ), psdRank Mᵀ = psdRank M

/-- **Sums.** The PSD rank and the SDP rank are subadditive. -/
def PSDRankAdd : Prop :=
  ∀ {I : Type u} {J : Type v} (M N : Matrix I J ℝ),
    psdRank (M + N) ≤ psdRank M + psdRank N ∧ sdpRank (M + N) ≤ sdpRank M + sdpRank N

/-- **Products and the PSD rank.** Multiplying by an entrywise nonnegative matrix, from the left
or from the right, does not increase the PSD rank. -/
def PSDRankMul : Prop :=
  ∀ {I : Type u} {J : Type v} {I' : Type w} {J' : Type x} [Fintype I] [Fintype J]
    (R : Matrix I' I ℝ) (M : Matrix I J ℝ) (C : Matrix J J' ℝ),
    (∀ i l, 0 ≤ R i l) → (∀ l j, 0 ≤ C l j) →
      psdRank (R * M) ≤ psdRank M ∧ psdRank (M * C) ≤ psdRank M

/-- **Products and the SDP rank.** Multiplying from the left by an entrywise nonnegative matrix
does not increase the SDP rank, and neither does multiplying from the right by an entrywise
nonnegative matrix whose columns sum to one. -/
def SDPRankMul : Prop :=
  ∀ {I : Type u} {J : Type v} {I' : Type w} {J' : Type x} [Fintype I] [Fintype J]
    (R : Matrix I' I ℝ) (M : Matrix I J ℝ) (C : Matrix J J' ℝ),
    (∀ i l, 0 ≤ R i l) → (∀ l j, 0 ≤ C l j) → (∀ j, ∑ l, C l j = 1) →
      sdpRank (R * M) ≤ sdpRank M ∧ sdpRank (M * C) ≤ sdpRank M

/-- **Kronecker products.** The PSD rank is submultiplicative under the Kronecker product. -/
def PSDRankKronecker : Prop :=
  ∀ {I : Type u} {J : Type v} {I' : Type w} {J' : Type x} (M : Matrix I J ℝ)
    (N : Matrix I' J' ℝ), psdRank (M ⊗ₖ N) ≤ psdRank M * psdRank N

/-- **Hadamard products.** The PSD rank is submultiplicative under the entrywise product. -/
def PSDRankHadamard : Prop :=
  ∀ {I : Type u} {J : Type v} (M N : Matrix I J ℝ), psdRank (M ⊙ N) ≤ psdRank M * psdRank N

/-- **Rank and PSD rank.** A matrix of PSD rank at most `r` has rank at most `r (r + 1) / 2`,
the dimension of the space of symmetric matrices of size `r`. -/
def RankLePSDRank : Prop :=
  ∀ {I : Type u} {J : Type v} [Fintype J] (M : Matrix I J ℝ) (r : ℕ),
    psdRank M ≤ r → M.rank ≤ (r + 1).choose 2

/-! ### SDP formulations of a matrix -/

/-- **From an SDP formulation to a factorization.** In an SDP formulation of `M`, the rows of `M`
are traces against positive semidefinite matrices plus nonnegative constants: with the matrices
`G (p j)` of the points as right factor, `M` has an SDP factorization. -/
def SDPFormulationFactorization : Prop :=
  ∀ {I : Type u} {J : Type v} {F : Type w} {κ : Type x} [AddCommGroup F] [Module ℝ F]
    [Fintype κ] (M : Matrix I J ℝ) (L : AffineSubspace ℝ F) (G : F →ᵃ[ℝ] Matrix κ κ ℝ)
    (p : J → F) (w : I → F →ᵃ[ℝ] ℝ),
    IsSDPFormulation M L G p w →
      ∃ (A : I → Matrix κ κ ℝ) (μ : I → ℝ), IsSDPFactorization M A (fun j => G (p j)) μ

/-- **From an SDP factorization to a formulation.** An SDP factorization
`M i j = tr (A i * B j) + μ i` is an SDP formulation of `M` over the cone of positive semidefinite
matrices: the points are the matrices `B j`, and the function of row `i` is
`X ↦ tr (A i * X) + μ i`. -/
def SDPFactorizationFormulation : Prop :=
  ∀ {I : Type u} {J : Type v} {κ : Type w} [Fintype κ] (M : Matrix I J ℝ)
    (A : I → Matrix κ κ ℝ) (B : J → Matrix κ κ ℝ) (μ : I → ℝ),
    IsSDPFactorization M A B μ →
      IsSDPFormulation M ⊤ (AffineMap.id ℝ (Matrix κ κ ℝ)) B (fun i => traceForm (A i) (μ i))

/-- **Formulation complexity, semidefinite case.** The SDP rank of `M` is at most `r` if and only
if `M` has an SDP formulation of size `r` in some `ℝ^d`. -/
def SDPFormulationComplexity : Prop :=
  ∀ {I : Type u} {J : Type v} (M : Matrix I J ℝ) (r : ℕ),
    sdpRank M ≤ r ↔ ∃ (d : ℕ) (L : AffineSubspace ℝ (Fin d → ℝ))
      (G : (Fin d → ℝ) →ᵃ[ℝ] Matrix (Fin r) (Fin r) ℝ) (p : J → Fin d → ℝ)
      (w : I → (Fin d → ℝ) →ᵃ[ℝ] ℝ), IsSDPFormulation M L G p w

/-! ### PSD extensions -/

/-- **The semidefinite extension complexity through extensions.** It is at most `r` exactly when
there is a PSD extension of size `r` in some `ℝ^d`, and a PSD extension in any finite-dimensional
space bounds it by its size. -/
def XcPSDSpec : Prop :=
  ∀ {E : Type u} [AddCommGroup E] [Module ℝ E] (S : Set E),
    (∀ r : ℕ, xcPSD S ≤ r ↔ HasPSDExtension S r) ∧
    ∀ {F : Type v} {κ : Type w} [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F]
      [Fintype κ] (L : AffineSubspace ℝ F) (G : F →ᵃ[ℝ] Matrix κ κ ℝ) (π : F →ᵃ[ℝ] E),
      IsPSDExtension S L G π → xcPSD S ≤ Fintype.card κ

/-- **Linear and semidefinite extensions.** The semidefinite extension complexity is at most the
extension complexity. -/
def XcPSDLeXc : Prop :=
  ∀ {E : Type u} [AddCommGroup E] [Module ℝ E] (S : Set E), xcPSD S ≤ xc S

/-- **From a PSD extension to a factorization.** If the set `K` has a PSD extension of size `κ`,
contains the points `v j`, and the affine functions `h i` are nonnegative on it, then the slack
matrix has an SDP factorization of size `κ`. -/
def PSDExtensionFactorization : Prop :=
  ∀ {E : Type u} {F : Type v} {I : Type w} {J : Type x} {κ : Type y} [AddCommGroup E]
    [Module ℝ E] [AddCommGroup F] [Module ℝ F] [Fintype κ] (K : Set E)
    (L : AffineSubspace ℝ F) (G : F →ᵃ[ℝ] Matrix κ κ ℝ) (π : F →ᵃ[ℝ] E) (h : I → E →ᵃ[ℝ] ℝ)
    (v : J → E),
    IsPSDExtension K L G π → (∀ j, v j ∈ K) → (∀ i, ∀ x ∈ K, 0 ≤ h i x) →
      ∃ (A : I → Matrix κ κ ℝ) (B : J → Matrix κ κ ℝ) (μ : I → ℝ),
        IsSDPFactorization (slackMatrix h v) A B μ

/-- **From a factorization to a PSD extension.** An SDP factorization `(A, B, μ)` of the slack
matrix of the points `v j` and the functions `h i` defines the set `psdRelaxation h A μ`. It
contains all `v j`, all `h i` are nonnegative on it, and it has a PSD extension of the size of
the factorization. -/
def PSDFactorizationExtension : Prop :=
  ∀ {E : Type u} {I : Type v} {J : Type w} {κ : Type x} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] [Fintype κ] (h : I → E →ᵃ[ℝ] ℝ) (v : J → E)
    (A : I → Matrix κ κ ℝ) (B : J → Matrix κ κ ℝ) (μ : I → ℝ),
    IsSDPFactorization (slackMatrix h v) A B μ →
      (∀ j, v j ∈ psdRelaxation h A μ) ∧ (∀ x ∈ psdRelaxation h A μ, ∀ i, 0 ≤ h i x) ∧
        HasPSDExtension (psdRelaxation h A μ) (Fintype.card κ)

/-- **The factorization theorem for pairs, semidefinite case.** For points `v j` and affine
functions `h i` in a finite-dimensional space, the semidefinite extension complexity of the pair
formed by the convex hull of the points and the set `{x | ∀ i, 0 ≤ h i x}` is the SDP rank of the
slack matrix. -/
def PSDSandwichTheorem : Prop :=
  ∀ {E : Type u} {I : Type v} {J : Type w} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (h : I → E →ᵃ[ℝ] ℝ) (v : J → E),
    xcPSDPair (convexHull ℝ (Set.range v)) {x | ∀ i, 0 ≤ h i x} = sdpRank (slackMatrix h v)

/-- **The lower bound from a slack matrix, with the SDP rank.** If the set `K` contains the points
`v j` and the affine functions `h i` are nonnegative on it, then the SDP rank of the slack matrix
is at most the semidefinite extension complexity of `K`. -/
def PSDSlackLowerBoundSDP : Prop :=
  ∀ {E : Type u} {I : Type v} {J : Type w} [AddCommGroup E] [Module ℝ E] (K : Set E)
    (h : I → E →ᵃ[ℝ] ℝ) (v : J → E),
    (∀ j, v j ∈ K) → (∀ i, ∀ x ∈ K, 0 ≤ h i x) → sdpRank (slackMatrix h v) ≤ xcPSD K

/-- **The lower bound from a slack matrix, semidefinite case.** For finitely many points `v j`,
two of them distinct, and affine functions `h i` that are nonnegative at these points, the PSD
rank of the slack matrix is at most the semidefinite extension complexity of the convex hull of
the points. -/
def PSDSlackLowerBound : Prop :=
  ∀ {E : Type u} {I : Type v} {J : Type w} [AddCommGroup E] [Module ℝ E] [Finite J]
    (h : I → E →ᵃ[ℝ] ℝ) (v : J → E),
    (∀ i j, 0 ≤ h i (v j)) → (∃ j₁ j₂, v j₁ ≠ v j₂) →
      psdRank (slackMatrix h v) ≤ xcPSD (convexHull ℝ (Set.range v))

/-- **Yannakakis' theorem, semidefinite case with the SDP rank.** If the convex hull of the points
`v j` is the set `{x | ∀ i, 0 ≤ h i x}`, its semidefinite extension complexity is the SDP rank of
the slack matrix. -/
def YannakakisSDP : Prop :=
  ∀ {E : Type u} {I : Type v} {J : Type w} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (h : I → E →ᵃ[ℝ] ℝ) (v : J → E),
    convexHull ℝ (Set.range v) = {x | ∀ i, 0 ≤ h i x} →
      xcPSD (convexHull ℝ (Set.range v)) = sdpRank (slackMatrix h v)

/-- **Yannakakis' theorem, semidefinite case.** If the convex hull of finitely many points `v j`,
two of them distinct, is the set `{x | ∀ i, 0 ≤ h i x}`, its semidefinite extension complexity is
the PSD rank of the slack matrix. -/
def YannakakisPSD : Prop :=
  ∀ {E : Type u} {I : Type v} {J : Type w} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] [Finite J] (h : I → E →ᵃ[ℝ] ℝ) (v : J → E),
    convexHull ℝ (Set.range v) = {x | ∀ i, 0 ≤ h i x} → (∃ j₁ j₂, v j₁ ≠ v j₂) →
      xcPSD (convexHull ℝ (Set.range v)) = psdRank (slackMatrix h v)

/-- **Affine images.** The semidefinite extension complexity does not increase under affine
maps. -/
def XcPSDImage : Prop :=
  ∀ {E : Type u} {E' : Type v} [AddCommGroup E] [Module ℝ E] [AddCommGroup E'] [Module ℝ E']
    (g : E →ᵃ[ℝ] E') (S : Set E), xcPSD (g '' S) ≤ xcPSD S

/-- **Slices.** The semidefinite extension complexity does not increase when a set is intersected
with an affine subspace. -/
def XcPSDSlice : Prop :=
  ∀ {E : Type u} [AddCommGroup E] [Module ℝ E] (S : Set E) (A : AffineSubspace ℝ E),
    xcPSD (S ∩ A) ≤ xcPSD S

/-- **Products.** The semidefinite extension complexity of a product is at most the sum. -/
def XcPSDProduct : Prop :=
  ∀ {E : Type u} {E' : Type v} [AddCommGroup E] [Module ℝ E] [AddCommGroup E'] [Module ℝ E']
    (S : Set E) (S' : Set E'), xcPSD (S ×ˢ S') ≤ xcPSD S + xcPSD S'

/-- **Intersections.** The semidefinite extension complexity of an intersection is at most the
sum. -/
def XcPSDIntersection : Prop :=
  ∀ {E : Type u} [AddCommGroup E] [Module ℝ E] (S S' : Set E),
    xcPSD (S ∩ S') ≤ xcPSD S + xcPSD S'

/-! ### Entrywise squares -/

/-- **Entrywise squares.** If the entries of `M` are the squares of the entries of a matrix with
a factorization of size `r`, then the PSD rank of `M` is at most `r`. -/
def PSDRankSquare : Prop :=
  ∀ {I : Type u} {J : Type v} {κ : Type w} [Fintype κ] (M : Matrix I J ℝ) (t : I → κ → ℝ)
    (u : J → κ → ℝ),
    (∀ i j, M i j = (∑ k, t i k * u j k) ^ 2) → psdRank M ≤ Fintype.card κ

/-- **Entrywise squares of a matrix of low rank.** If the entries of `M` are the squares of the
entries of `N`, then the PSD rank of `M` is at most the rank of `N`. -/
def PSDRankSquareRank : Prop :=
  ∀ {I : Type u} {J : Type v} [Fintype J] (M N : Matrix I J ℝ),
    (∀ i j, M i j = N i j ^ 2) → psdRank M ≤ N.rank

/-- **Polytopes with a 0/1 slack matrix.** If the convex hull of the points `v j` is the set
`{x | ∀ i, 0 ≤ h i x}` and all slacks `h i (v j)` are zero or one, then the semidefinite
extension complexity of the convex hull is at most its dimension plus one. -/
def XcPSDZeroOne : Prop :=
  ∀ {E : Type u} {I : Type v} {J : Type w} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (h : I → E →ᵃ[ℝ] ℝ) (v : J → E),
    convexHull ℝ (Set.range v) = {x | ∀ i, 0 ≤ h i x} →
    (∀ i j, h i (v j) = 0 ∨ h i (v j) = 1) →
      xcPSD (convexHull ℝ (Set.range v)) ≤ Module.finrank ℝ (vectorSpan ℝ (Set.range v)) + 1

/-- **The PSD rank of unique disjointness.** For an `n`-element set the entries of the matrix of
unique disjointness are the squares of the products of the vectors `(1, -a)` and `(1, b)`, and
its PSD rank is at most `n + 1`. -/
def PSDRankUdisj : Prop :=
  ∀ {α : Type u} [Fintype α] [DecidableEq α],
    (∀ a b : Finset α, udisjMatrix α a b =
      (∑ k : Option α, (k.elim (1 : ℝ) fun i => if i ∈ a then -1 else 0) *
        k.elim (1 : ℝ) fun i => if i ∈ b then 1 else 0) ^ 2) ∧
    psdRank (udisjMatrix α) ≤ Fintype.card α + 1

/-- **Between the correlation polytope and its relaxation.** Every set between the correlation
polytope of an `n`-element set and its relaxation has extension complexity at least
`(3/2) ^ n - 1`, and some set between them has semidefinite extension complexity at most
`n + 1`. -/
def CorSandwich : Prop :=
  ∀ {α : Type u} [Fintype α] [DecidableEq α],
    (∀ k : ℕ, (k : ℝ) + 1 < (3 / 2) ^ Fintype.card α →
      (k : ℕ∞) < xcPair (corPolytope α) (corRelaxation α)) ∧
    xcPSDPair (corPolytope α) (corRelaxation α) ≤ Fintype.card α + 1

/-- **Dilates of the relaxation.** For `ρ > 0` the dilate by `ρ` of the relaxation of the
correlation polytope is the set of the inequalities `⟨2 diag(a) - a aᵀ, x⟩ ≤ ρ`, and the slack of
the vertex `b bᵀ` in the inequality of `a` is the entry at `(a, b)` of the matrix of unique
disjointness plus `ρ - 1`. Hence the extension complexity of the pair of the correlation polytope
and the dilate is the LP rank of the shifted matrix. -/
def CorDilate : Prop :=
  ∀ {α : Type u} [Fintype α] [DecidableEq α] (ρ : ℝ), 0 < ρ →
    ρ • corRelaxation α =
        {x | ∀ a : Finset α, 2 * ∑ i ∈ a, x i i - ∑ i ∈ a, ∑ j ∈ a, x i j ≤ ρ} ∧
      (∀ a b : Finset α,
        ρ - (2 * ∑ i ∈ a, corPoint b i i - ∑ i ∈ a, ∑ j ∈ a, corPoint b i j) =
          udisjMatrix α a b + (ρ - 1)) ∧
      xcPair (corPolytope α) (ρ • corRelaxation α) =
        lpRank (fun a b => udisjMatrix α a b + (ρ - 1) : Matrix (Finset α) (Finset α) ℝ)

/-! ### Problems and reductions -/

/-- **Shifts and row scaling.** Adding a nonnegative number to all entries of each row, and
multiplying each row by a nonnegative number, increase neither the LP rank nor the SDP rank. -/
def RowOperations : Prop :=
  ∀ {I : Type u} {J : Type v} (M : Matrix I J ℝ) (t : I → ℝ), (∀ i, 0 ≤ t i) →
    lpRank (fun i j => M i j + t i : Matrix I J ℝ) ≤ lpRank M ∧
    sdpRank (fun i j => M i j + t i : Matrix I J ℝ) ≤ sdpRank M ∧
    lpRank (fun i j => t i * M i j : Matrix I J ℝ) ≤ lpRank M ∧
    sdpRank (fun i j => t i * M i j : Matrix I J ℝ) ≤ sdpRank M

/-- **Affine reductions, for matrices.** Let every row of `M₁` be a nonnegative combination of
finitely many rows of `M₂` plus a nonnegative shift, and every column a convex combination of
finitely many columns: `M₁ i j = ∑ l ∈ A i, ∑ m ∈ B j, R i l * M₂ l m * C m j + t i`. Then the
LP rank and the SDP rank of `M₁` are at most those of `M₂`. For finite matrices the hypothesis
reads `M₁ = R M₂ C + t 𝟙ᵀ` with entrywise nonnegative `R`, `C`, `t` and unit column sums of
`C`. -/
def AffineReductionRank : Prop :=
  ∀ {I₁ : Type u} {J₁ : Type v} {I₂ : Type w} {J₂ : Type x} (M₁ : Matrix I₁ J₁ ℝ)
    (M₂ : Matrix I₂ J₂ ℝ) (A : I₁ → Finset I₂) (B : J₁ → Finset J₂) (R : Matrix I₁ I₂ ℝ)
    (C : Matrix J₂ J₁ ℝ) (t : I₁ → ℝ),
    (∀ i, ∀ l ∈ A i, 0 ≤ R i l) → (∀ j, ∀ m ∈ B j, 0 ≤ C m j) →
    (∀ j, ∑ m ∈ B j, C m j = 1) → (∀ i, 0 ≤ t i) →
    (∀ i j, M₁ i j = ∑ l ∈ A i, ∑ m ∈ B j, R i l * M₂ l m * C m j + t i) →
      lpRank M₁ ≤ lpRank M₂ ∧ sdpRank M₁ ≤ sdpRank M₂

/-- **Reductions with distortion, for matrices.** Let `M₁` be the entrywise product of the
submatrix of `M₂` along maps `f` and `g` with a matrix `N₁`, plus a matrix `N₂`. Then
`rank_LP M₁ ≤ rank_LP N₂ + rank_LP N₁ + rank₊ N₁ * rank_LP M₂`, and
`rank_SDP M₁ ≤ rank_SDP N₂ + rank_SDP N₁ + rank_psd N₁ * rank_SDP M₂`. -/
def ReductionRank : Prop :=
  ∀ {I₁ : Type u} {J₁ : Type v} {I₂ : Type w} {J₂ : Type x} (M₂ : Matrix I₂ J₂ ℝ)
    (f : I₁ → I₂) (g : J₁ → J₂) (N₁ N₂ : Matrix I₁ J₁ ℝ),
    lpRank ((M₂.submatrix f g) ⊙ N₁ + N₂) ≤
        lpRank N₂ + lpRank N₁ + nonnegRank N₁ * lpRank M₂ ∧
      sdpRank ((M₂.submatrix f g) ⊙ N₁ + N₂) ≤
        sdpRank N₂ + sdpRank N₁ + psdRank N₁ * sdpRank M₂

/-- **The LP formulation complexity through formulations.** For a sign `τ ≠ 0`, the LP
formulation complexity of an optimization problem is at most `r` exactly when the problem has an
LP formulation with `r` inequalities in some `ℝ^d`, and an LP formulation in any space with
finitely many inequalities bounds it by their number. -/
def FcLPSpec : Prop :=
  ∀ {Inst : Type u} {Sol : Type v} (τ : ℝ), τ ≠ 0 → ∀ (val : Inst → Sol → ℝ)
    (C Sd : Inst → ℝ),
    (∀ r : ℕ, fcLP τ val C Sd ≤ r ↔
      ∃ (d : ℕ) (L : AffineSubspace ℝ (Fin d → ℝ)) (s : Fin r → (Fin d → ℝ) →ᵃ[ℝ] ℝ)
        (p : Sol → Fin d → ℝ) (w : Inst → (Fin d → ℝ) →ᵃ[ℝ] ℝ),
        IsLPFormulationOf τ val C Sd L s p w) ∧
    ∀ {V : Type w} {κ : Type x} [AddCommGroup V] [Module ℝ V] [Fintype κ]
      (L : AffineSubspace ℝ V) (s : κ → V →ᵃ[ℝ] ℝ) (p : Sol → V) (w : Inst → V →ᵃ[ℝ] ℝ),
      IsLPFormulationOf τ val C Sd L s p w → fcLP τ val C Sd ≤ Fintype.card κ

/-- **The SDP formulation complexity through formulations.** For a sign `τ ≠ 0`, the SDP
formulation complexity of an optimization problem is at most `r` exactly when the problem has an
SDP formulation of size `r` in some `ℝ^d`, and an SDP formulation in any space bounds it by its
size. -/
def FcSDPSpec : Prop :=
  ∀ {Inst : Type u} {Sol : Type v} (τ : ℝ), τ ≠ 0 → ∀ (val : Inst → Sol → ℝ)
    (C Sd : Inst → ℝ),
    (∀ r : ℕ, fcSDP τ val C Sd ≤ r ↔
      ∃ (d : ℕ) (L : AffineSubspace ℝ (Fin d → ℝ))
        (G : (Fin d → ℝ) →ᵃ[ℝ] Matrix (Fin r) (Fin r) ℝ) (p : Sol → Fin d → ℝ)
        (w : Inst → (Fin d → ℝ) →ᵃ[ℝ] ℝ), IsSDPFormulationOf τ val C Sd L G p w) ∧
    ∀ {V : Type w} {κ : Type x} [AddCommGroup V] [Module ℝ V] [Fintype κ]
      (L : AffineSubspace ℝ V) (G : V →ᵃ[ℝ] Matrix κ κ ℝ) (p : Sol → V)
      (w : Inst → V →ᵃ[ℝ] ℝ),
      IsSDPFormulationOf τ val C Sd L G p w → fcSDP τ val C Sd ≤ Fintype.card κ

/-- **The factorization theorem for formulation complexity.** For a sign `τ ≠ 0`, the LP
formulation complexity of an optimization problem is the LP rank of its slack matrix, and its SDP
formulation complexity is the SDP rank of its slack matrix. -/
def ProblemFactorization : Prop :=
  ∀ {Inst : Type u} {Sol : Type v} (τ : ℝ), τ ≠ 0 → ∀ (val : Inst → Sol → ℝ)
    (C Sd : Inst → ℝ),
    fcLP τ val C Sd = lpRank (problemSlack τ val C Sd) ∧
      fcSDP τ val C Sd = sdpRank (problemSlack τ val C Sd)

/-- **Formulation complexity through an encoding.** Let the solutions of an optimization problem
be encoded as points `p s` of a finite-dimensional space and its instances as affine functions
`w f`, with `w f (p s) = val f s` for the instances that satisfy the soundness guarantee. Then
for a sign `τ ≠ 0` the LP formulation complexity is the extension complexity of the pair formed
by the convex hull of the points and the set on which all completeness guarantees hold, and the
SDP formulation complexity is the semidefinite extension complexity of this pair. -/
def ProblemEncoding : Prop :=
  ∀ {Inst : Type u} {Sol : Type v} {E : Type w} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (τ : ℝ), τ ≠ 0 → ∀ (val : Inst → Sol → ℝ) (C Sd : Inst → ℝ)
    (p : Sol → E) (w : Inst → E →ᵃ[ℝ] ℝ),
    (∀ f, IsSoundInstance τ val Sd f → ∀ s, w f (p s) = val f s) →
      fcLP τ val C Sd =
          xcPair (convexHull ℝ (Set.range p))
            {x | ∀ f, IsSoundInstance τ val Sd f → τ * w f x ≤ τ * C f} ∧
        fcSDP τ val C Sd =
          xcPSDPair (convexHull ℝ (Set.range p))
            {x | ∀ f, IsSoundInstance τ val Sd f → τ * w f x ≤ τ * C f}

/-- **Exact formulations.** If, for an encoding as above, the completeness guarantees describe
the convex hull of the encoded solutions, then the LP formulation complexity of the problem is
the extension complexity of this convex hull, and its SDP formulation complexity is the
semidefinite extension complexity. -/
def ProblemExact : Prop :=
  ∀ {Inst : Type u} {Sol : Type v} {E : Type w} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (τ : ℝ), τ ≠ 0 → ∀ (val : Inst → Sol → ℝ) (C Sd : Inst → ℝ)
    (p : Sol → E) (w : Inst → E →ᵃ[ℝ] ℝ),
    (∀ f, IsSoundInstance τ val Sd f → ∀ s, w f (p s) = val f s) →
    convexHull ℝ (Set.range p) =
        {x | ∀ f, IsSoundInstance τ val Sd f → τ * w f x ≤ τ * C f} →
      fcLP τ val C Sd = xc (convexHull ℝ (Set.range p)) ∧
        fcSDP τ val C Sd = xcPSD (convexHull ℝ (Set.range p))

/-- **Monotonicity in the guarantees.** For a sign `τ ≠ 0`, the formulation complexities do not
increase when `τ * C` is increased and `τ * Sd` is decreased: a weaker completeness guarantee has
to be certified, on fewer instances. -/
def GuaranteeMonotone : Prop :=
  ∀ {Inst : Type u} {Sol : Type v} (τ : ℝ), τ ≠ 0 → ∀ (val : Inst → Sol → ℝ)
    (C₁ Sd₁ C₂ Sd₂ : Inst → ℝ),
    (∀ f, τ * C₂ f ≤ τ * C₁ f) → (∀ f, τ * Sd₁ f ≤ τ * Sd₂ f) →
      fcLP τ val C₁ Sd₁ ≤ fcLP τ val C₂ Sd₂ ∧ fcSDP τ val C₁ Sd₁ ≤ fcSDP τ val C₂ Sd₂

/-- **Affine reductions.** Let two optimization problems have signs `τ₁, τ₂ ≠ 0`. For every
instance `f` of the first problem that satisfies its soundness guarantee, let the objective be a
nonnegative combination, with weights `b f g`, of the objectives of finitely many instances
`g ∈ A f` of the second problem that satisfy the second soundness guarantee, evaluated at convex
combinations, with weights `a s u`, of finitely many solutions `u ∈ B s`, plus a shift `μ f`; and
let the completeness guarantees satisfy the same relation as an inequality. Then the LP and the
SDP formulation complexity of the first problem are at most those of the second. -/
def AffineReduction : Prop :=
  ∀ {Inst₁ : Type u} {Sol₁ : Type v} {Inst₂ : Type w} {Sol₂ : Type x} (τ₁ τ₂ : ℝ),
    τ₁ ≠ 0 → τ₂ ≠ 0 → ∀ (val₁ : Inst₁ → Sol₁ → ℝ) (C₁ Sd₁ : Inst₁ → ℝ)
    (val₂ : Inst₂ → Sol₂ → ℝ) (C₂ Sd₂ : Inst₂ → ℝ) (A : Inst₁ → Finset Inst₂)
    (B : Sol₁ → Finset Sol₂) (b : Inst₁ → Inst₂ → ℝ) (a : Sol₁ → Sol₂ → ℝ) (μ : Inst₁ → ℝ),
    (∀ s, (∀ u ∈ B s, 0 ≤ a s u) ∧ ∑ u ∈ B s, a s u = 1) →
    (∀ f, IsSoundInstance τ₁ val₁ Sd₁ f →
      (∀ g ∈ A f, IsSoundInstance τ₂ val₂ Sd₂ g ∧ 0 ≤ b f g) ∧
      (∀ s, τ₁ * val₁ f s =
        ∑ g ∈ A f, ∑ u ∈ B s, b f g * a s u * (τ₂ * val₂ g u) + μ f) ∧
      ∑ g ∈ A f, b f g * (τ₂ * C₂ g) + μ f ≤ τ₁ * C₁ f) →
      fcLP τ₁ val₁ C₁ Sd₁ ≤ fcLP τ₂ val₂ C₂ Sd₂ ∧
        fcSDP τ₁ val₁ C₁ Sd₁ ≤ fcSDP τ₂ val₂ C₂ Sd₂

/-- **Reductions with distortion.** Let two optimization problems have signs `τ₁, τ₂ ≠ 0`. Let
the instances and the solutions of the first problem be mapped to those of the second, such that
every instance `f` satisfying the first soundness guarantee is mapped to an instance satisfying
the second, with
`τ₁ * (C₁ f - val₁ f s) = τ₂ * (C₂ (inst f) - val₂ (inst f) (sol s)) * N₁ f s + N₂ f s`. Then
`fc_LP 𝒫₁ ≤ rank_LP N₂ + rank_LP N₁ + rank₊ N₁ * fc_LP 𝒫₂` and
`fc_SDP 𝒫₁ ≤ rank_SDP N₂ + rank_SDP N₁ + rank_psd N₁ * fc_SDP 𝒫₂`. -/
def ProblemReduction : Prop :=
  ∀ {Inst₁ : Type u} {Sol₁ : Type v} {Inst₂ : Type w} {Sol₂ : Type x} (τ₁ τ₂ : ℝ),
    τ₁ ≠ 0 → τ₂ ≠ 0 → ∀ (val₁ : Inst₁ → Sol₁ → ℝ) (C₁ Sd₁ : Inst₁ → ℝ)
    (val₂ : Inst₂ → Sol₂ → ℝ) (C₂ Sd₂ : Inst₂ → ℝ) (inst : Inst₁ → Inst₂)
    (sol : Sol₁ → Sol₂) (N₁ N₂ : Matrix Inst₁ Sol₁ ℝ),
    (∀ f, IsSoundInstance τ₁ val₁ Sd₁ f → IsSoundInstance τ₂ val₂ Sd₂ (inst f) ∧
      ∀ s, τ₁ * (C₁ f - val₁ f s) =
        τ₂ * (C₂ (inst f) - val₂ (inst f) (sol s)) * N₁ f s + N₂ f s) →
      fcLP τ₁ val₁ C₁ Sd₁ ≤ lpRank N₂ + lpRank N₁ + nonnegRank N₁ * fcLP τ₂ val₂ C₂ Sd₂ ∧
        fcSDP τ₁ val₁ C₁ Sd₁ ≤
          sdpRank N₂ + sdpRank N₁ + psdRank N₁ * fcSDP τ₂ val₂ C₂ Sd₂

/-- **Reductions by maps.** Let two optimization problems have signs `τ₁, τ₂ ≠ 0`. Let the
instances and the solutions of the first problem be mapped to those of the second, such that
every instance `f` satisfying the first soundness guarantee is mapped to an instance satisfying
the second, with
`τ₁ * (C₁ f - val₁ f s) = ρ f * (τ₂ * (C₂ (inst f) - val₂ (inst f) (sol s))) + σ f` and
`ρ f, σ f ≥ 0`. Then the LP and the SDP formulation complexity of the first problem are at most
those of the second. -/
def MapReduction : Prop :=
  ∀ {Inst₁ : Type u} {Sol₁ : Type v} {Inst₂ : Type w} {Sol₂ : Type x} (τ₁ τ₂ : ℝ),
    τ₁ ≠ 0 → τ₂ ≠ 0 → ∀ (val₁ : Inst₁ → Sol₁ → ℝ) (C₁ Sd₁ : Inst₁ → ℝ)
    (val₂ : Inst₂ → Sol₂ → ℝ) (C₂ Sd₂ : Inst₂ → ℝ) (inst : Inst₁ → Inst₂)
    (sol : Sol₁ → Sol₂) (ρ σ : Inst₁ → ℝ),
    (∀ f, IsSoundInstance τ₁ val₁ Sd₁ f →
      IsSoundInstance τ₂ val₂ Sd₂ (inst f) ∧ 0 ≤ ρ f ∧ 0 ≤ σ f ∧
      ∀ s, τ₁ * (C₁ f - val₁ f s) =
        ρ f * (τ₂ * (C₂ (inst f) - val₂ (inst f) (sol s))) + σ f) →
      fcLP τ₁ val₁ C₁ Sd₁ ≤ fcLP τ₂ val₂ C₂ Sd₂ ∧
        fcSDP τ₁ val₁ C₁ Sd₁ ≤ fcSDP τ₂ val₂ C₂ Sd₂

/-- **Reduction to a minimization problem.** Let the value of a maximization problem be
`μ - ζ f * cost`, where the cost is that of a minimization problem at the image of the instance
`f` and of the solution, with `ζ f ≥ 0`, and let `opt₂` be a lower bound on the costs. Assume
that the reduction is exact: every instance `f` whose values are at most `s` is mapped to an
instance with `ζ f * opt₂ ≥ μ - s`. Then an LP or SDP formulation of the minimization problem
with approximation factor `(μ - s) / (μ - c)` gives one of the same size for the maximization
problem with completeness `c` and soundness `s`. -/
def ReductionToMin : Prop :=
  ∀ {Inst₁ : Type u} {Sol₁ : Type v} {Inst₂ : Type w} {Sol₂ : Type x} (val₁ : Inst₁ → Sol₁ → ℝ)
    (val₂ : Inst₂ → Sol₂ → ℝ) (opt₂ : Inst₂ → ℝ) (inst : Inst₁ → Inst₂) (sol : Sol₁ → Sol₂)
    (μ : ℝ) (ζ : Inst₁ → ℝ) (c s : ℝ), c < μ → s < μ → (∀ f, 0 ≤ ζ f) →
    (∀ g u, opt₂ g ≤ val₂ g u) → (∀ f t, val₁ f t = μ - ζ f * val₂ (inst f) (sol t)) →
    (∀ f, (∀ t, val₁ f t ≤ s) → μ - s ≤ ζ f * opt₂ (inst f)) →
      fcLP 1 val₁ (fun _ => c) (fun _ => s) ≤
          fcLP (-1) val₂ (fun g => opt₂ g / ((μ - s) / (μ - c))) opt₂ ∧
        fcSDP 1 val₁ (fun _ => c) (fun _ => s) ≤
          fcSDP (-1) val₂ (fun g => opt₂ g / ((μ - s) / (μ - c))) opt₂

/-- **Reduction to a maximization problem.** Let the value of a maximization problem be
`ζ f * value - μ`, where the value is that of a second maximization problem at the image of the
instance `f` and of the solution, with `ζ f ≥ 0`, and let `opt₂` be an upper bound on the
values. Assume that the reduction is exact: every instance `f` whose values are at most `s` is
mapped to an instance with `ζ f * opt₂ ≤ μ + s`. Then an LP or SDP formulation of the second
problem with approximation factor `(μ + c) / (μ + s)` gives one of the same size for the first
problem with completeness `c` and soundness `s`. -/
def ReductionToMax : Prop :=
  ∀ {Inst₁ : Type u} {Sol₁ : Type v} {Inst₂ : Type w} {Sol₂ : Type x} (val₁ : Inst₁ → Sol₁ → ℝ)
    (val₂ : Inst₂ → Sol₂ → ℝ) (opt₂ : Inst₂ → ℝ) (inst : Inst₁ → Inst₂) (sol : Sol₁ → Sol₂)
    (μ : ℝ) (ζ : Inst₁ → ℝ) (c s : ℝ), 0 ≤ μ + c → 0 < μ + s → (∀ f, 0 ≤ ζ f) →
    (∀ g u, val₂ g u ≤ opt₂ g) → (∀ f t, val₁ f t = ζ f * val₂ (inst f) (sol t) - μ) →
    (∀ f, (∀ t, val₁ f t ≤ s) → ζ f * opt₂ (inst f) ≤ μ + s) →
      fcLP 1 val₁ (fun _ => c) (fun _ => s) ≤
          fcLP 1 val₂ (fun g => (μ + c) / (μ + s) * opt₂ g) opt₂ ∧
        fcSDP 1 val₁ (fun _ => c) (fun _ => s) ≤
          fcSDP 1 val₂ (fun g => (μ + c) / (μ + s) * opt₂ g) opt₂

/-! ### Finite probability and information -/

/-- **Entropy.** The entropy of a distribution on a finite type lies between zero and the
logarithm of the number of points. -/
def EntropyBounds : Prop :=
  ∀ {α : Type u} [Fintype α] (p : α → ℝ), IsDistribution p →
    0 ≤ entropy p ∧ entropy p ≤ Real.log (Fintype.card α)

/-- **Laws.** The law of a random variable under a distribution is a distribution; a sum against
the law is a sum against the distribution; and the law of a function of a random variable is the
law of the function under the law of the random variable. -/
def LawSpec : Prop :=
  ∀ {Ω : Type u} {α : Type v} {β : Type w} [Fintype Ω] [Fintype α] (P : Ω → ℝ) (X : Ω → α),
    (IsDistribution P → IsDistribution (law P X)) ∧
    (∀ g : α → ℝ, ∑ a, law P X a * g a = ∑ ω, P ω * g (X ω)) ∧
    ∀ f : α → β, law P (f ∘ X) = law (law P X) f

/-- **Gibbs' inequality.** For nonnegative functions `q` and `r` on a finite type, with `q`
vanishing where `r` does, `∑ q * (log r - log q) ≤ ∑ r - ∑ q`, with equality only for `q = r`. -/
def GibbsInequality : Prop :=
  ∀ {S : Type u} [Fintype S] (q r : S → ℝ), (∀ s, 0 ≤ q s) → (∀ s, 0 ≤ r s) →
    (∀ s, r s = 0 → q s = 0) →
      ∑ s, q s * (Real.log (r s) - Real.log (q s)) ≤ ∑ s, r s - ∑ s, q s ∧
      (∑ s, r s - ∑ s, q s ≤ ∑ s, q s * (Real.log (r s) - Real.log (q s)) → q = r)

/-- **The entropy of a function of a random variable.** The entropy of `f ∘ X` is at most the
entropy of `X`, with equality if `X` is a function of `f ∘ X`. -/
def EntropyOfFunction : Prop :=
  ∀ {Ω : Type u} {α : Type v} {β : Type w} [Fintype Ω] [Fintype α] [Fintype β] (P : Ω → ℝ),
    (∀ ω, 0 ≤ P ω) → ∀ (X : Ω → α) (f : α → β),
      entropy (law P (f ∘ X)) ≤ entropy (law P X) ∧
      ∀ g : β → α, (∀ ω, g (f (X ω)) = X ω) → entropy (law P (f ∘ X)) = entropy (law P X)

/-- **Strong subadditivity.** Conditional mutual information is nonnegative, that is,
`H[X, Y, Z] + H[Z] ≤ H[X, Z] + H[Y, Z]`. -/
def StrongSubadditivity : Prop :=
  ∀ {Ω : Type u} {α : Type v} {β : Type w} {γ : Type x} [Fintype Ω] [Fintype α] [Fintype β]
    [Fintype γ] (P : Ω → ℝ), (∀ ω, 0 ≤ P ω) → ∀ (X : Ω → α) (Y : Ω → β) (Z : Ω → γ),
      0 ≤ condMutualInfo P X Y Z

/-- **Bounds on the conditional entropy.** `0 ≤ H[X | Y, Z] ≤ H[X | Z] ≤ H[X] ≤ log |α|`. -/
def CondEntropyBounds : Prop :=
  ∀ {Ω : Type u} {α : Type v} {β : Type w} {γ : Type x} [Fintype Ω] [Fintype α] [Fintype β]
    [Fintype γ] (P : Ω → ℝ), IsDistribution P → ∀ (X : Ω → α) (Y : Ω → β) (Z : Ω → γ),
      0 ≤ condEntropy P X (fun ω => (Y ω, Z ω)) ∧
      condEntropy P X (fun ω => (Y ω, Z ω)) ≤ condEntropy P X Z ∧
      condEntropy P X Z ≤ entropy (law P X) ∧
      entropy (law P X) ≤ Real.log (Fintype.card α)

/-- **Bounds on mutual information.** Conditional mutual information is symmetric and at most
the conditional entropy of its first variable. Given a constant it is the mutual information,
which is nonnegative. -/
def MutualInfoBounds : Prop :=
  ∀ {Ω : Type u} {α : Type v} {β : Type w} {γ : Type x} [Fintype Ω] [Fintype α] [Fintype β]
    [Fintype γ] (P : Ω → ℝ), IsDistribution P → ∀ (X : Ω → α) (Y : Ω → β) (Z : Ω → γ),
      condMutualInfo P X Y Z = condMutualInfo P Y X Z ∧
      condMutualInfo P X Y Z ≤ condEntropy P X Z ∧
      condMutualInfo P X Y (fun _ => ()) = mutualInfo P X Y ∧
      0 ≤ mutualInfo P X Y

/-- **Chain rules.** `H[X, Y | Z] = H[Y | Z] + H[X | Y, Z]`,
`I[X, X'; Y | Z] = I[X; Y | Z] + I[X'; Y | X, Z]` and
`I[Y; X, X' | Z] = I[Y; X | Z] + I[Y; X' | X, Z]`. -/
def ChainRule : Prop :=
  ∀ {Ω : Type u} {α : Type v} {β : Type w} {γ : Type x} {δ : Type y} [Fintype Ω] [Fintype α]
    [Fintype β] [Fintype γ] [Fintype δ] (P : Ω → ℝ), (∀ ω, 0 ≤ P ω) →
    ∀ (X : Ω → α) (X' : Ω → δ) (Y : Ω → β) (Z : Ω → γ),
      condEntropy P (fun ω => (X ω, Y ω)) Z =
        condEntropy P Y Z + condEntropy P X (fun ω => (Y ω, Z ω)) ∧
      condMutualInfo P (fun ω => (X ω, X' ω)) Y Z =
        condMutualInfo P X Y Z + condMutualInfo P X' Y (fun ω => (X ω, Z ω)) ∧
      condMutualInfo P Y (fun ω => (X ω, X' ω)) Z =
        condMutualInfo P Y X Z + condMutualInfo P Y X' (fun ω => (X ω, Z ω))

/-- **Data processing.** A function of a random variable carries less information and has less
conditional entropy. -/
def DataProcessing : Prop :=
  ∀ {Ω : Type u} {α : Type v} {β : Type w} {γ : Type x} {δ : Type y} [Fintype Ω] [Fintype α]
    [Fintype β] [Fintype γ] [Fintype δ] (P : Ω → ℝ), (∀ ω, 0 ≤ P ω) →
    ∀ (X : Ω → α) (f : α → δ) (Y : Ω → β) (Z : Ω → γ),
      condMutualInfo P (f ∘ X) Y Z ≤ condMutualInfo P X Y Z ∧
      condMutualInfo P Y (f ∘ X) Z ≤ condMutualInfo P Y X Z ∧
      condEntropy P (f ∘ X) Z ≤ condEntropy P X Z

/-- **Conditional independence.** `I[X; Y | Z] = 0` if and only if the joint law is the product
of the conditional laws, `P[x, y, z] * P[z] = P[x, z] * P[y, z]`. It suffices that the joint law
is a product of a function of `(x, z)` and a function of `(y, z)`. -/
def ConditionalIndependence : Prop :=
  ∀ {Ω : Type u} {α : Type v} {β : Type w} {γ : Type x} [Fintype Ω] [Fintype α] [Fintype β]
    [Fintype γ] (P : Ω → ℝ), (∀ ω, 0 ≤ P ω) → ∀ (X : Ω → α) (Y : Ω → β) (Z : Ω → γ),
      (condMutualInfo P X Y Z = 0 ↔
        ∀ a b c, law P (fun ω => (X ω, Y ω, Z ω)) (a, b, c) * law P Z c =
          law P (fun ω => (X ω, Z ω)) (a, c) * law P (fun ω => (Y ω, Z ω)) (b, c)) ∧
      ∀ (f : α → γ → ℝ) (g : β → γ → ℝ),
        (∀ a b c, law P (fun ω => (X ω, Y ω, Z ω)) (a, b, c) = f a c * g b c) →
          condMutualInfo P X Y Z = 0

/-- **Conditioning on an independent variable.** If `X` and `C` are conditionally independent
given `Y` and `Z`, then `I[X; Y | C, Z] ≤ I[X; Y | Z]`. -/
def ConditioningMonotone : Prop :=
  ∀ {Ω : Type u} {α : Type v} {β : Type w} {γ : Type x} {δ : Type y} [Fintype Ω] [Fintype α]
    [Fintype β] [Fintype γ] [Fintype δ] (P : Ω → ℝ), (∀ ω, 0 ≤ P ω) →
    ∀ (X : Ω → α) (Y : Ω → β) (C : Ω → δ) (Z : Ω → γ),
      condMutualInfo P X C (fun ω => (Y ω, Z ω)) = 0 →
        condMutualInfo P X Y (fun ω => (C ω, Z ω)) ≤ condMutualInfo P X Y Z

/-- **Direct sum, for two variables.** If `X₁` and `X₂` are conditionally independent given `Z`,
then `I[X₁; Y | Z] + I[X₂; Y | Z] ≤ I[X₁, X₂; Y | Z]`. -/
def DirectSumPair : Prop :=
  ∀ {Ω : Type u} {α : Type v} {β : Type w} {γ : Type x} {δ : Type y} [Fintype Ω] [Fintype α]
    [Fintype β] [Fintype γ] [Fintype δ] (P : Ω → ℝ), (∀ ω, 0 ≤ P ω) →
    ∀ (X₁ : Ω → α) (X₂ : Ω → δ) (Y : Ω → β) (Z : Ω → γ),
      condMutualInfo P X₁ X₂ Z = 0 →
        condMutualInfo P X₁ Y Z + condMutualInfo P X₂ Y Z ≤
          condMutualInfo P (fun ω => (X₁ ω, X₂ ω)) Y Z

/-- **Subadditivity of the conditional entropy.** For a family `X` of random variables,
`H[X | W] ≤ ∑ i, H[X i | W]`, with equality if the joint law of `X` and `W` is the law of `W`
times a product of functions of the single members of the family. -/
def CondEntropySubadditive : Prop :=
  ∀ {Ω : Type u} {α : Type v} {γ : Type w} {ι : Type x} [Fintype Ω] [Fintype α] [Fintype γ]
    [Fintype ι] [DecidableEq ι] (P : Ω → ℝ), (∀ ω, 0 ≤ P ω) → ∀ (X : Ω → ι → α) (W : Ω → γ),
      condEntropy P X W ≤ ∑ i, condEntropy P (fun ω => X ω i) W ∧
      ∀ g : ι → α → γ → ℝ,
        (∀ x c, law P (fun ω => (X ω, W ω)) (x, c) = law P W c * ∏ i, g i (x i) c) →
          condEntropy P X W = ∑ i, condEntropy P (fun ω => X ω i) W

/-- **Direct sum.** Let the joint law of a family `X` and of `Z` be the law of `Z` times a
product of functions of the single members of the family, so that the members are mutually
independent given `Z`. Then `∑ i, I[X i; Y | Z] ≤ I[X; Y | Z]`. -/
def DirectSum : Prop :=
  ∀ {Ω : Type u} {α : Type v} {β : Type w} {γ : Type x} {ι : Type y} [Fintype Ω] [Fintype α]
    [Fintype β] [Fintype γ] [Fintype ι] [DecidableEq ι] (P : Ω → ℝ), (∀ ω, 0 ≤ P ω) →
    ∀ (X : Ω → ι → α) (Y : Ω → β) (Z : Ω → γ) (g : ι → α → γ → ℝ),
      (∀ x c, law P (fun ω => (X ω, Z ω)) (x, c) = law P Z c * ∏ i, g i (x i) c) →
        ∑ i, condMutualInfo P (fun ω => X ω i) Y Z ≤ condMutualInfo P X Y Z

/-- **Conditioning as an average.** Conditioning on an event of nonzero mass gives a
distribution, and `H[X | Z]` and `I[X; Y | Z]` are the averages over the values `c` of `Z` of the
entropy and of the mutual information under the distribution conditioned on `Z = c`. -/
def ConditioningAverage : Prop :=
  ∀ {Ω : Type u} {α : Type v} {β : Type w} {γ : Type x} [Fintype Ω] [Fintype α] [Fintype β]
    [Fintype γ] (P : Ω → ℝ), (∀ ω, 0 ≤ P ω) → ∀ (X : Ω → α) (Y : Ω → β) (Z : Ω → γ),
      (∀ c, law P Z c ≠ 0 → IsDistribution (condOn P (Z ⁻¹' {c}))) ∧
      condEntropy P X Z = ∑ c, law P Z c * entropy (law (condOn P (Z ⁻¹' {c})) X) ∧
      condMutualInfo P X Y Z = ∑ c, law P Z c * mutualInfo (condOn P (Z ⁻¹' {c})) X Y

/-- **Product distributions.** The entropy of a product of two functions with sum one is the sum
of their entropies. -/
def EntropyProduct : Prop :=
  ∀ {α : Type u} {β : Type v} [Fintype α] [Fintype β] (p : α → ℝ) (q : β → ℝ),
    ∑ a, p a = 1 → ∑ b, q b = 1 →
      entropy (fun x : α × β => p x.1 * q x.2) = entropy p + entropy q

/-- **Information depends only on the joint law.** If two triples of random variables, on two
finite probability spaces, have the same joint law, they have the same conditional mutual
information. In particular, the conditional mutual information under the law of a map `Φ` is
that of the random variables composed with `Φ`. -/
def InformationOfLaw : Prop :=
  ∀ {Ω : Type u} {Ω' : Type v} {α : Type w} {β : Type x} {γ : Type y} [Fintype Ω] [Fintype Ω']
    [Fintype α] [Fintype β] [Fintype γ] (P : Ω → ℝ),
    (∀ (P' : Ω' → ℝ) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) (X' : Ω' → α) (Y' : Ω' → β)
      (Z' : Ω' → γ),
      law P (fun ω => (X ω, Y ω, Z ω)) = law P' (fun ω => (X' ω, Y' ω, Z' ω)) →
        condMutualInfo P X Y Z = condMutualInfo P' X' Y' Z') ∧
    ∀ (Φ : Ω → Ω') (A : Ω' → α) (B : Ω' → β) (C : Ω' → γ),
      condMutualInfo (law P Φ) A B C = condMutualInfo P (A ∘ Φ) (B ∘ Φ) (C ∘ Φ)

/-! ### Common information -/

/-- **A seed refines the matrix.** Under the seed distribution of a nonnegative factorization of
`M`, the condition, the row and the column have the distribution proportional to
`ω z a b * M a b`, whatever the factorization. -/
def SeedMarginal : Prop :=
  ∀ {I : Type u} {J : Type v} {K : Type w} {Λ : Type x} [Fintype I] [Fintype J] [Fintype K]
    [Fintype Λ] (M : Matrix I J ℝ) (ω : Λ → Matrix I J ℝ) (T : Matrix I K ℝ)
    (U : Matrix K J ℝ), IsNonnegFactorization M T U → ∀ z a b,
      law (seedLaw ω T U) (fun x => (x.1, x.2.1, x.2.2.1)) (z, a, b) =
        ω z a b * M a b / ∑ z', ∑ a', ∑ b', ω z' a' b' * M a' b'

/-- **Seeds make rows and columns independent.** If the weights of the condition are products
`f z a * g z b`, then under the seed distribution the row and the column are conditionally
independent given the seed and the condition, and the information of the seed is at least the
conditional mutual information of the row and the column given the condition. -/
def SeedIndependence : Prop :=
  ∀ {I : Type u} {J : Type v} {K : Type w} {Λ : Type x} [Fintype I] [Fintype J] [Fintype K]
    [Fintype Λ] (ω : Λ → Matrix I J ℝ) (T : Matrix I K ℝ) (U : Matrix K J ℝ) (f : Λ → I → ℝ)
    (g : Λ → J → ℝ),
    (∀ z a b, 0 ≤ ω z a b) → (∀ a k, 0 ≤ T a k) → (∀ k b, 0 ≤ U k b) →
    (∀ z a b, ω z a b = f z a * g z b) →
      condMutualInfo (seedLaw ω T U) (fun x => x.2.1) (fun x => x.2.2.1)
          (fun x => (x.2.2.2, x.1)) = 0 ∧
        condMutualInfo (seedLaw ω T U) (fun x => x.2.1) (fun x => x.2.2.1) (fun x => x.1) ≤
          seedInfo ω T U

/-- **Bounds on the information of a seed.** The information of a seed is nonnegative and at
most the logarithm of the number of its values. -/
def SeedInfoBounds : Prop :=
  ∀ {I : Type u} {J : Type v} {K : Type w} {Λ : Type x} [Fintype I] [Fintype J] [Fintype K]
    [Fintype Λ] (ω : Λ → Matrix I J ℝ) (T : Matrix I K ℝ) (U : Matrix K J ℝ),
    (∀ z a b, 0 ≤ ω z a b) → (∀ a k, 0 ≤ T a k) → (∀ k b, 0 ≤ U k b) →
      0 ≤ seedInfo ω T U ∧ seedInfo ω T U ≤ Real.log (Fintype.card K)

/-- **The common information through seeds.** The common information given a condition is
nonnegative; it is at most the information of every nonnegative factorization, with any finite
index set; and for an entrywise nonnegative matrix a lower bound on the information of all seeds
is a lower bound on the common information. -/
def CommonInfoSpec : Prop :=
  ∀ {I : Type u} {J : Type v} {Λ : Type w} [Fintype I] [Fintype J] [Fintype Λ]
    (M : Matrix I J ℝ) (ω : Λ → Matrix I J ℝ), (∀ z a b, 0 ≤ ω z a b) →
      0 ≤ commonInfoGiven M ω ∧
      (∀ {K : Type x} [Fintype K] (T : Matrix I K ℝ) (U : Matrix K J ℝ),
        IsNonnegFactorization M T U → commonInfoGiven M ω ≤ seedInfo ω T U) ∧
      ∀ c : ℝ, (∀ a b, 0 ≤ M a b) →
        (∀ (k : ℕ) (T : Matrix I (Fin k) ℝ) (U : Matrix (Fin k) J ℝ),
          IsNonnegFactorization M T U → c ≤ seedInfo ω T U) → c ≤ commonInfoGiven M ω

/-- **Common information and the nonnegative rank.** For every condition, the common information
of a matrix is at most the logarithm of its nonnegative rank. -/
def CommonInfoLeLogRank : Prop :=
  ∀ {I : Type u} {J : Type v} {Λ : Type w} [Fintype I] [Fintype J] [Fintype Λ]
    (M : Matrix I J ℝ) (ω : Λ → Matrix I J ℝ), (∀ z a b, 0 ≤ ω z a b) →
      ∀ r : ℕ, nonnegRank M ≤ r → commonInfoGiven M ω ≤ Real.log r

/-- **Scaling.** The common information does not change when the matrix or the condition is
multiplied by a positive number. -/
def CommonInfoScale : Prop :=
  ∀ {I : Type u} {J : Type v} {Λ : Type w} [Fintype I] [Fintype J] [Fintype Λ]
    (M : Matrix I J ℝ) (ω : Λ → Matrix I J ℝ) (c : ℝ), 0 < c →
      commonInfoGiven (c • M) ω = commonInfoGiven M ω ∧
        commonInfoGiven M (c • ω) = commonInfoGiven M ω

/-- **Bounds on the common information.** For an entrywise nonnegative matrix with random row `A`
and random column `B` of the induced distribution, `I[A; B] ≤ C[M] ≤ min (H[A], H[B])`. -/
def CommonInfoBounds : Prop :=
  ∀ {I : Type u} {J : Type v} [Fintype I] [Fintype J] (M : Matrix I J ℝ),
    (∀ a b, 0 ≤ M a b) →
      mutualInfo (inducedLaw M) Prod.fst Prod.snd ≤ commonInfo M ∧
      commonInfo M ≤ entropy (law (inducedLaw M) Prod.fst) ∧
      commonInfo M ≤ entropy (law (inducedLaw M) Prod.snd)

/-- **The identity matrix.** The common information of the identity matrix on `n ≥ 1` points is
`log n`, the logarithm of its nonnegative rank. -/
def CommonInfoIdentity : Prop :=
  ∀ {I : Type u} [Fintype I] [DecidableEq I] [Nonempty I],
    commonInfo (1 : Matrix I I ℝ) = Real.log (Fintype.card I)

/-- **Relabelling.** The common information of an entrywise nonnegative matrix given a
nonnegative condition does not change when the rows, the columns and the values of the condition
are renamed. In particular the common information of the matrix does not depend on the names of
its rows and columns. -/
def CommonInfoRelabel : Prop :=
  ∀ {I : Type u} {J : Type v} {Λ : Type w} {I' : Type x} {J' : Type y} {Λ' : Type z}
    [Fintype I] [Fintype J] [Fintype Λ] [Fintype I'] [Fintype J'] [Fintype Λ']
    (M : Matrix I J ℝ) (ω : Λ → Matrix I J ℝ), (∀ a b, 0 ≤ M a b) → (∀ z a b, 0 ≤ ω z a b) →
    ∀ (eΛ : Λ' ≃ Λ) (eI : I' ≃ I) (eJ : J' ≃ J),
      commonInfoGiven (M.submatrix eI eJ) (fun z => (ω (eΛ z)).submatrix eI eJ) =
          commonInfoGiven M ω ∧
        commonInfo (M.submatrix eI eJ) = commonInfo M

/-- **The entropy mass.** For a nonnegative vector with positive sum, the entropy mass is the sum
times the entropy of the normalized vector. -/
def EntropyMassSpec : Prop :=
  ∀ {ι : Type u} [Fintype ι] (x : ι → ℝ), (∀ i, 0 ≤ x i) → 0 < ∑ i, x i →
    entropyMass x = (∑ i, x i) * entropy fun i => x i / ∑ j, x j

/-- **The information of a seed.** For a nonnegative factorization `M = T U` of a nonzero
matrix, with column sums `t k = ∑ a, T a k` and row sums `u k = ∑ b, U k b`, the information of
its seed is the entropy of the induced distribution of `M` minus
`(∑ k, (u k * G (T · k) + t k * G (U k ·))) / ∑ M`, where `G` is the entropy mass. The subtracted
term is the conditional entropy of the row and the column given the seed. -/
def SeedInfoFormula : Prop :=
  ∀ {I : Type u} {J : Type v} {K : Type w} [Fintype I] [Fintype J] [Fintype K]
    (M : Matrix I J ℝ) (T : Matrix I K ℝ) (U : Matrix K J ℝ), IsNonnegFactorization M T U →
    0 < ∑ a, ∑ b, M a b →
      seedInfo (trivialCondition (I := I) (J := J)) T U =
        entropy (inducedLaw M) -
          (∑ k, ((∑ b, U k b) * entropyMass (fun a => T a k) +
            (∑ a, T a k) * entropyMass fun b => U k b)) / ∑ a, ∑ b, M a b

/-! ### Symmetric formulations -/

/-- **Averaging.** If a matrix and the right factor of one of its LP factorizations are invariant
under a finite group, then the left factor and the shift can be chosen invariant as well: there
is a symmetric LP factorization with the same right factor. -/
def SymmetricAverage : Prop :=
  ∀ {G : Type u} {I : Type v} {J : Type w} {κ : Type x} [Group G] [Fintype G] [MulAction G I]
    [MulAction G J] [MulAction G κ] [Fintype κ] (M : Matrix I J ℝ) (T : Matrix I κ ℝ)
    (U : Matrix κ J ℝ) (μ : I → ℝ),
    IsLPFactorization M T U μ → IsInvariantMatrix G M → IsInvariantMatrix G U →
      ∃ (T' : Matrix I κ ℝ) (μ' : I → ℝ), IsSymmetricLPFactorization G M T' U μ'

/-- **From a symmetric formulation to a symmetric factorization.** A symmetric LP formulation of
`M` for a finite group gives a symmetric LP factorization of `M` whose right factor consists of
the slacks `s k (p j)` of the points. -/
def SymmetricFormulationFactorization : Prop :=
  ∀ {G : Type u} {I : Type v} {J : Type w} {κ : Type x} {F : Type y} [Group G] [Fintype G]
    [MulAction G I] [MulAction G J] [MulAction G κ] [Fintype κ] [AddCommGroup F] [Module ℝ F]
    (M : Matrix I J ℝ) (L : AffineSubspace ℝ F) (s : κ → F →ᵃ[ℝ] ℝ) (p : J → F)
    (w : I → F →ᵃ[ℝ] ℝ) (ρ : G →* (F ≃ᵃ[ℝ] F)),
    IsSymmetricLPFormulation G M L s p w ρ →
      ∃ (T : Matrix I κ ℝ) (μ : I → ℝ),
        IsSymmetricLPFactorization G M T (fun k j => s k (p j)) μ

/-- **From a symmetric factorization to a symmetric formulation.** A symmetric LP factorization
`M = T U + μ 𝟙ᵀ` is a symmetric LP formulation of `M` over the nonnegative orthant of `κ → ℝ`,
on which the group acts by permuting the coordinates. -/
def SymmetricFactorizationFormulation : Prop :=
  ∀ {G : Type u} {I : Type v} {J : Type w} {κ : Type x} [Group G] [MulAction G I]
    [MulAction G J] [MulAction G κ] [Fintype κ] (M : Matrix I J ℝ) (T : Matrix I κ ℝ)
    (U : Matrix κ J ℝ) (μ : I → ℝ),
    IsSymmetricLPFactorization G M T U μ →
      IsSymmetricLPFormulation G M ⊤ coord (fun j k => U k j)
        (fun i => affineForm (T i) (μ i)) (coordAction G κ)

/-- **Equivariant sections.** Let a finite group act by affine maps on two spaces, let `Q` be a
convex set that is mapped into itself, and let `π` be an affine map that is compatible with the
actions on `Q`. Then every family of points that is permuted by the group and has preimages in
`Q` has a family of preimages in `Q` that is permuted in the same way. -/
def EquivariantSection : Prop :=
  ∀ {G : Type u} {J : Type v} {E : Type w} {F : Type x} [Group G] [Fintype G] [MulAction G J]
    [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F] (Q : Set F),
    Convex ℝ Q → ∀ (ρ : G →* (F ≃ᵃ[ℝ] F)) (η : G →* (E ≃ᵃ[ℝ] E)) (π : F →ᵃ[ℝ] E) (v : J → E),
      (∀ g, ∀ x ∈ Q, ρ g x ∈ Q) → (∀ g, ∀ x ∈ Q, π (ρ g x) = η g (π x)) →
      (∀ (g : G) (j : J), v (g • j) = η g (v j)) → (∀ j, ∃ x ∈ Q, π x = v j) →
        ∃ p : J → F, (∀ j, p j ∈ Q) ∧ (∀ j, π (p j) = v j) ∧
          ∀ (g : G) (j : J), p (g • j) = ρ g (p j)

/-- **From a symmetric extension to a symmetric factorization.** Let the set `P` have a symmetric
extension for a finite group. For points `v j` of `P` and affine functions `h i` that are
nonnegative on `P`, both compatible with the action of the group, the slack matrix has a
symmetric LP factorization indexed by the inequalities of the extension. -/
def SymmetricExtensionFactorization : Prop :=
  ∀ {G : Type u} {I : Type v} {J : Type w} {κ : Type x} {E : Type y} {F : Type z} [Group G]
    [Fintype G] [MulAction G I] [MulAction G J] [MulAction G κ] [Fintype κ] [AddCommGroup E]
    [Module ℝ E] [AddCommGroup F] [Module ℝ F] (P : Set E) (L : AffineSubspace ℝ F)
    (s : κ → F →ᵃ[ℝ] ℝ) (π : F →ᵃ[ℝ] E) (ρ : G →* (F ≃ᵃ[ℝ] F)) (η : G →* (E ≃ᵃ[ℝ] E))
    (h : I → E →ᵃ[ℝ] ℝ) (v : J → E),
    IsSymmetricExtension G P L s π ρ η → (∀ j, v j ∈ P) → (∀ i, ∀ x ∈ P, 0 ≤ h i x) →
    (∀ (g : G) (j : J), v (g • j) = η g (v j)) →
    (∀ (g : G) (i : I), ∀ x ∈ P, h (g • i) (η g x) = h i x) →
      ∃ (T : Matrix I κ ℝ) (U : Matrix κ J ℝ) (μ : I → ℝ),
        IsSymmetricLPFactorization G (slackMatrix h v) T U μ

/-- **From a symmetric factorization to a symmetric extension.** A symmetric LP factorization
`(T, U, μ)` of the slack matrix of points `v j` and affine functions `h i`, where the functions
are compatible with the action of the group, makes the extension of `factorRelaxation h T μ`
symmetric: the group acts on the lifted space by its action on the space of the points and by
permuting the coordinates. -/
def SymmetricFactorizationExtension : Prop :=
  ∀ {G : Type u} {I : Type v} {J : Type w} {κ : Type x} {E : Type y} [Group G] [MulAction G I]
    [MulAction G J] [MulAction G κ] [Fintype κ] [AddCommGroup E] [Module ℝ E]
    (η : G →* (E ≃ᵃ[ℝ] E)) (h : I → E →ᵃ[ℝ] ℝ) (v : J → E) (T : Matrix I κ ℝ)
    (U : Matrix κ J ℝ) (μ : I → ℝ),
    IsSymmetricLPFactorization G (slackMatrix h v) T U μ →
    (∀ (g : G) (i : I) (x : E), h (g • i) (η g x) = h i x) →
      IsSymmetricExtension G (factorRelaxation h T μ) (zeroLocus (liftEq h T μ))
        (fun k => (coord k).comp (AffineMap.snd : (E × (κ → ℝ)) →ᵃ[ℝ] (κ → ℝ)))
        (AffineMap.fst : (E × (κ → ℝ)) →ᵃ[ℝ] E) (prodAction η (coordAction G κ)) η

/-- **Stabilizers.** The row of an index `k` of an invariant matrix is invariant under the
stabilizer of `k`, and in an action on a finite set the stabilizer of `k` has index at most the
number of elements. -/
def StabilizerRows : Prop :=
  ∀ {G : Type u} {J : Type v} {κ : Type w} [Group G] [MulAction G J] [MulAction G κ]
    [Fintype κ] (U : Matrix κ J ℝ) (k : κ),
    (IsInvariantMatrix G U → ∀ g ∈ MulAction.stabilizer G k, ∀ j, U k (g • j) = U k j) ∧
      (MulAction.stabilizer G k).index ≤ Fintype.card κ

/-- **The certificate against symmetric factorizations.** Let `M = T U + μ 𝟙ᵀ` be an LP
factorization whose right factor is invariant under a group. Let `c` be a function on the
columns with sum one, and for every index `k` of the factorization let the columns be partitioned
into blocks that lie in orbits of the stabilizer of `k`, such that the sum of `c` over every
block is nonnegative. Then `M c` is entrywise nonnegative. -/
def SymmetricCertificateMatrix : Prop :=
  ∀ {G : Type u} {I : Type v} {J : Type w} {κ : Type x} {β : Type y} [Group G] [MulAction G J]
    [MulAction G κ] [Fintype κ] [Fintype J] (M : Matrix I J ℝ) (T : Matrix I κ ℝ)
    (U : Matrix κ J ℝ) (μ : I → ℝ) (c : J → ℝ) (blocks : κ → J → β),
    IsLPFactorization M T U μ → IsInvariantMatrix G U → ∑ j, c j = 1 →
    (∀ k j j', blocks k j = blocks k j' → ∃ g ∈ MulAction.stabilizer G k, g • j = j') →
    (∀ k b, 0 ≤ ∑ j, (blocks k ⁻¹' {b}).indicator c j) →
      ∀ i, 0 ≤ ∑ j, M i j * c j

/-- **The certificate against symmetric extensions.** Let the set `P` have a symmetric extension
for a finite group, and let `v j` be finitely many points of `P` that are permuted by the group.
Let `c` be a function on these points with sum one, and for every inequality `k` of the
extension let the points be partitioned into blocks that lie in orbits of the stabilizer of `k`,
such that the sum of `c` over every block is nonnegative. Then `∑ j, c j • v j` lies in `P`. -/
def SymmetricCertificate : Prop :=
  ∀ {G : Type u} {J : Type v} {κ : Type w} {E : Type x} {F : Type y} {β : Type z} [Group G]
    [Fintype G] [MulAction G J] [MulAction G κ] [Fintype J] [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (P : Set E) (L : AffineSubspace ℝ F) (s : κ → F →ᵃ[ℝ] ℝ)
    (π : F →ᵃ[ℝ] E) (ρ : G →* (F ≃ᵃ[ℝ] F)) (η : G →* (E ≃ᵃ[ℝ] E)) (v : J → E) (c : J → ℝ)
    (blocks : κ → J → β),
    IsSymmetricExtension G P L s π ρ η → (∀ j, v j ∈ P) →
    (∀ (g : G) (j : J), v (g • j) = η g (v j)) → ∑ j, c j = 1 →
    (∀ k j j', blocks k j = blocks k j' → ∃ g ∈ MulAction.stabilizer G k, g • j = j') →
    (∀ k b, 0 ≤ ∑ j, (blocks k ⁻¹' {b}).indicator c j) →
      ∑ j, c j • v j ∈ P

/-! ### Symmetric SDP formulations -/

/-- **Sums of squares from an SDP factorization.** Let `M i j = tr (A i * B j) + μ i` be an SDP
factorization of size `|κ|`, and let a group act on the columns and on `κ` such that the matrix
of a moved column is the matrix of the column with rows and columns permuted. Then there are
functions `h k l` of the columns, symmetric in `k` and `l`, with `B j = h(j) * h(j)` as matrices,
which the group permutes like the entries of the matrices `B j`, such that every row of `M` is a
sum of `|κ|²` squares of linear combinations of these functions, plus the constant `μ i`. The
functions are the entries of the positive semidefinite square roots of the matrices `B j`. -/
def SumOfSquaresFactorization : Prop :=
  ∀ {G : Type u} {I : Type v} {J : Type w} {κ : Type x} [Group G] [MulAction G J]
    [MulAction G κ] [Fintype κ] (M : Matrix I J ℝ) (A : I → Matrix κ κ ℝ)
    (B : J → Matrix κ κ ℝ) (μ : I → ℝ), IsSDPFactorization M A B μ →
    (∀ (g : G) (j : J) (k l : κ), B (g • j) (g • k) (g • l) = B j k l) →
    ∃ h : κ → κ → J → ℝ,
      (∀ k l j, h k l j = h l k j) ∧
      (∀ j k l, B j k l = ∑ m, h k m j * h m l j) ∧
      (∀ (g : G) k l j, h (g • k) (g • l) (g • j) = h k l j) ∧
      ∀ i, ∃ c : κ → κ → ℝ, ∀ j, M i j = ∑ k, ∑ l, (∑ m, c k m * h m l j) ^ 2 + μ i

/-- **Sums of squares for a symmetric SDP formulation.** Let an optimization problem have a
symmetric SDP formulation of size `d` for a group `G`. Then there is a set `H` of at most
`(d + 1 choose 2)` functions on the solutions, invariant under the action
`(g • h) s = h (g⁻¹ • s)` of `G`, such that for every instance `f` that satisfies the soundness
guarantee, the slack `τ * (C f - val f s)` is a sum of squares of functions in the span of `H`
plus a nonnegative constant. -/
def SymmetricSDPSumOfSquares : Prop :=
  ∀ {G : Type u} {Inst : Type v} {Sol : Type w} {F : Type x} {κ : Type y} [Group G]
    [MulAction G Inst] [MulAction G Sol] [MulAction G κ] [AddCommGroup F] [Module ℝ F]
    [Fintype κ] (τ : ℝ) (val : Inst → Sol → ℝ) (C Sd : Inst → ℝ) (L : AffineSubspace ℝ F)
    (P : F →ᵃ[ℝ] Matrix κ κ ℝ) (p : Sol → F) (w : Inst → F →ᵃ[ℝ] ℝ) (ρ : G →* (F ≃ᵃ[ℝ] F)),
    IsSymmetricSDPFormulationOf G τ val C Sd L P p w ρ →
    ∃ H : Set (Sol → ℝ), H.Finite ∧ H.ncard ≤ (Fintype.card κ + 1).choose 2 ∧
      (∀ (g : G), ∀ h ∈ H, (fun s => h (g⁻¹ • s)) ∈ H) ∧
      ∀ f, IsSoundInstance τ val Sd f →
        ∃ (q : κ → κ → Sol → ℝ) (μ : ℝ), 0 ≤ μ ∧ (∀ k l, q k l ∈ Submodule.span ℝ H) ∧
          ∀ s, τ * (C f - val f s) = ∑ k, ∑ l, q k l s ^ 2 + μ

end Lemmata.ExtendedFormulations
