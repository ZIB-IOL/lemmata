module

public import Lemmata.AlgebraicSymmetricEF.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

/-!
# An algebraic approach to symmetric extended formulations: the statements

The orbits of the inequalities of a small symmetric extension, the quadratic lower bound, and
its applications to the permutahedron, the cardinality indicating polytope, the spanning tree
polytope and the Birkhoff polytope. The polytope of Section 4, with its symmetric extension and
the logarithmic lower bound. The lower bound for symmetric extensions of the matching polytope,
with the two lemmas on perfect matchings behind it. The quadratic lower bound for matroids.
Weakly symmetric extensions. The semidefinite version of the lower bound through affine
combinations.
-/

namespace Lemmata.AlgebraicSymmetricEF

open Lemmata.ExtendedFormulations
open Equiv Equiv.Perm

universe u v w x y

/-- **Orbits of the inequalities.** Let the alternating group of degree `n ≥ 10` act on a set
with fewer than `n (n - 1) / 2` elements, such as the inequalities of a symmetric extension of
this size. Then the stabilizer of every element is the whole group or the stabilizer of a point,
and every orbit has one element or `n` elements. -/
def FacetOrbits : Prop :=
  ∀ {n : ℕ} {κ : Type u} [Fintype κ] [MulAction (alternatingGroup (Fin n)) κ],
    10 ≤ n → 2 * Fintype.card κ < n * (n - 1) → ∀ k : κ,
      (MulAction.stabilizer (alternatingGroup (Fin n)) k = ⊤ ∨
        ∃ i : Fin n, MulAction.stabilizer (alternatingGroup (Fin n)) k =
          MulAction.stabilizer (alternatingGroup (Fin n)) i) ∧
      ((MulAction.orbit (alternatingGroup (Fin n)) k).ncard = 1 ∨
        (MulAction.orbit (alternatingGroup (Fin n)) k).ncard = n)

/-- **The quadratic lower bound.** Let `P` have a symmetric extension for the alternating group
of degree `n ≥ 10`, and let `J` be a set of numbers `j` with `1 ≤ j < n`. For every `j ∈ J` let
`H j` be a subgroup with the segment orbits for `j`, let `ζ j` be an exchange for `j`, let `B j`
be a convex extreme subset of `P` that `H j` maps into itself, and let `v j` be a point that
lies in all the sets `B i`, `i ∈ J`, while `ζ j` moves `v j` out of `B j`. Then the extension has
at least `n |J| / 2` inequalities. -/
def QuadraticLowerBound : Prop :=
  ∀ {n : ℕ} {E : Type u} {F : Type v} {κ : Type w} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] [Fintype κ] [MulAction (alternatingGroup (Fin n)) κ]
    (P : Set E) (L : AffineSubspace ℝ F) (s : κ → F →ᵃ[ℝ] ℝ) (π : F →ᵃ[ℝ] E)
    (ρ : alternatingGroup (Fin n) →* (F ≃ᵃ[ℝ] F)) (η : alternatingGroup (Fin n) →* (E ≃ᵃ[ℝ] E))
    (J : Finset ℕ) (H : ℕ → Subgroup (alternatingGroup (Fin n)))
    (ζ : ℕ → alternatingGroup (Fin n)) (B : ℕ → Set E) (v : ℕ → E),
    10 ≤ n → IsSymmetricExtension (alternatingGroup (Fin n)) P L s π ρ η →
    (∀ j ∈ J, 1 ≤ j ∧ j < n) → (∀ j ∈ J, HasSegmentOrbits (H j) j) →
    (∀ j ∈ J, IsExchange (ζ j) j) → (∀ j ∈ J, Convex ℝ (B j)) →
    (∀ j ∈ J, IsExtreme ℝ P (B j)) → (∀ j ∈ J, ∀ h ∈ H j, ∀ x ∈ B j, η h x ∈ B j) →
    (∀ j ∈ J, ∀ i ∈ J, v j ∈ B i) → (∀ j ∈ J, η (ζ j) (v j) ∉ B j) →
    n * J.card ≤ 2 * Fintype.card κ

/-- **The quadratic lower bound for faces given by inequalities.** Let `P` have a symmetric
extension for the alternating group of degree `n ≥ 10`, and let `J` be a set of numbers `j` with
`1 ≤ j < n`. For every `j ∈ J` let `H j` be a subgroup with the segment orbits for `j`, let
`ζ j` be an exchange for `j`, let `f j` be an affine function that is nonnegative on `P` and
whose set of zeros in `P` is mapped into itself by `H j`, and let `v j` be a point of `P` at
which all the functions `f i`, `i ∈ J`, vanish, while `f j` does not vanish at `ζ j • v j`. Then
the extension has at least `n |J| / 2` inequalities. -/
def QuadraticLowerBoundFaces : Prop :=
  ∀ {n : ℕ} {E : Type u} {F : Type v} {κ : Type w} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] [Fintype κ] [MulAction (alternatingGroup (Fin n)) κ]
    (P : Set E) (L : AffineSubspace ℝ F) (s : κ → F →ᵃ[ℝ] ℝ) (π : F →ᵃ[ℝ] E)
    (ρ : alternatingGroup (Fin n) →* (F ≃ᵃ[ℝ] F)) (η : alternatingGroup (Fin n) →* (E ≃ᵃ[ℝ] E))
    (J : Finset ℕ) (H : ℕ → Subgroup (alternatingGroup (Fin n)))
    (ζ : ℕ → alternatingGroup (Fin n)) (f : ℕ → E →ᵃ[ℝ] ℝ) (v : ℕ → E),
    10 ≤ n → IsSymmetricExtension (alternatingGroup (Fin n)) P L s π ρ η →
    (∀ j ∈ J, 1 ≤ j ∧ j < n) → (∀ j ∈ J, HasSegmentOrbits (H j) j) →
    (∀ j ∈ J, IsExchange (ζ j) j) → (∀ j ∈ J, ∀ x ∈ P, 0 ≤ f j x) →
    (∀ j ∈ J, ∀ h ∈ H j, ∀ x ∈ P, f j x = 0 → f j (η h x) = 0) → (∀ j ∈ J, v j ∈ P) →
    (∀ j ∈ J, ∀ i ∈ J, f i (v j) = 0) → (∀ j ∈ J, f j (η (ζ j) (v j)) ≠ 0) →
    n * J.card ≤ 2 * Fintype.card κ

/-- **Subgroups and exchanges exist.** For `n ≥ 5`, the segment group for `j` has the segment
orbits for `j`, and for `1 ≤ j < n` there is an exchange for `j`. -/
def SegmentChoices : Prop :=
  ∀ (n j : ℕ), 5 ≤ n → HasSegmentOrbits (segmentGroup n j) j ∧
    (1 ≤ j → j < n → ∃ ζ : alternatingGroup (Fin n), IsExchange ζ j)

/-- **The permutahedron.** For `n ≥ 10`, every symmetric extension of the permutahedron for the
alternating group, which acts by permuting the coordinates, has at least `n (n - 1) / 2`
inequalities. -/
def PermutahedronBound : Prop :=
  ∀ {n : ℕ} {F : Type u} {κ : Type v} [AddCommGroup F] [Module ℝ F] [Fintype κ]
    [MulAction (alternatingGroup (Fin n)) κ] (L : AffineSubspace ℝ F) (s : κ → F →ᵃ[ℝ] ℝ)
    (π : F →ᵃ[ℝ] (Fin n → ℝ)) (ρ : alternatingGroup (Fin n) →* (F ≃ᵃ[ℝ] F)),
    10 ≤ n →
    IsSymmetricExtension (alternatingGroup (Fin n)) (permutahedron n) L s π ρ
      (coordAction (alternatingGroup (Fin n)) (Fin n)) →
    n * (n - 1) ≤ 2 * Fintype.card κ

/-- **The cardinality indicating polytope.** For `n ≥ 10`, every symmetric extension of the
cardinality indicating polytope for the alternating group, which permutes the first `n`
coordinates, has at least `n (n - 1) / 2` inequalities. -/
def CardPolytopeBound : Prop :=
  ∀ {n : ℕ} {F : Type u} {κ : Type v} [AddCommGroup F] [Module ℝ F] [Fintype κ]
    [MulAction (alternatingGroup (Fin n)) κ] (L : AffineSubspace ℝ F) (s : κ → F →ᵃ[ℝ] ℝ)
    (π : F →ᵃ[ℝ] ((Fin n → ℝ) × (Fin (n + 1) → ℝ)))
    (ρ : alternatingGroup (Fin n) →* (F ≃ᵃ[ℝ] F)),
    10 ≤ n →
    IsSymmetricExtension (alternatingGroup (Fin n)) (cardPolytope n) L s π ρ (cardAction n) →
    n * (n - 1) ≤ 2 * Fintype.card κ

/-- **The Birkhoff polytope.** For `n ≥ 10`, every symmetric extension of the Birkhoff polytope
for the alternating group, which permutes the columns, has at least `n (n - 1) / 2`
inequalities. -/
def BirkhoffBound : Prop :=
  ∀ {n : ℕ} {F : Type u} {κ : Type v} [AddCommGroup F] [Module ℝ F] [Fintype κ]
    [MulAction (alternatingGroup (Fin n)) κ] (L : AffineSubspace ℝ F) (s : κ → F →ᵃ[ℝ] ℝ)
    (π : F →ᵃ[ℝ] Matrix (Fin n) (Fin n) ℝ) (ρ : alternatingGroup (Fin n) →* (F ≃ᵃ[ℝ] F)),
    10 ≤ n →
    IsSymmetricExtension (alternatingGroup (Fin n)) (birkhoff n) L s π ρ (colAction n) →
    n * (n - 1) ≤ 2 * Fintype.card κ

/-- **The spanning tree polytope.** For `n ≥ 10`, every symmetric extension of the spanning
tree polytope of the complete graph for the alternating group, which acts on the vertices, has
at least `n (n - 2) / 2` inequalities. -/
def TreePolytopeBound : Prop :=
  ∀ {n : ℕ} {F : Type u} {κ : Type v} [AddCommGroup F] [Module ℝ F] [Fintype κ]
    [MulAction (alternatingGroup (Fin n)) κ] (L : AffineSubspace ℝ F) (s : κ → F →ᵃ[ℝ] ℝ)
    (π : F →ᵃ[ℝ] (Sym2 (Fin n) → ℝ)) (ρ : alternatingGroup (Fin n) →* (F ≃ᵃ[ℝ] F)),
    10 ≤ n →
    IsSymmetricExtension (alternatingGroup (Fin n))
      (spanningTreePolytope (Fin n)) L s π ρ (treeAction n) →
    n * (n - 2) ≤ 2 * Fintype.card κ

/-! ### Matroids -/

/-- **The quadratic lower bound for matroids.** Let the alternating group of degree `n ≥ 10` act
on the ground set of a matroid, and let the independent set polytope of the matroid have a
symmetric extension. Let `J` be a set of numbers `j` with `1 ≤ j < n`, and for every `j ∈ J` let
`H j` be a subgroup with the segment orbits for `j`, let `ζ j` be an exchange for `j`, let `A j`
be a finite set of elements that `H j` maps to itself, and let `S j` be a finite independent set
such that `|S j ∩ A i|` is the rank of `A i` for all `i ∈ J`, while `|ζ j • S j ∩ A j|` is less
than the rank of `A j`. Then the extension has at least `n |J| / 2` inequalities. -/
def MatroidBound : Prop :=
  ∀ {n : ℕ} {α : Type u} {F : Type v} {κ : Type w} [DecidableEq α]
    [MulAction (alternatingGroup (Fin n)) α] [AddCommGroup F] [Module ℝ F] [Fintype κ]
    [MulAction (alternatingGroup (Fin n)) κ] (M : Matroid α) (L : AffineSubspace ℝ F)
    (s : κ → F →ᵃ[ℝ] ℝ) (π : F →ᵃ[ℝ] (α → ℝ)) (ρ : alternatingGroup (Fin n) →* (F ≃ᵃ[ℝ] F))
    (J : Finset ℕ) (H : ℕ → Subgroup (alternatingGroup (Fin n)))
    (ζ : ℕ → alternatingGroup (Fin n)) (A S : ℕ → Finset α),
    10 ≤ n →
    IsSymmetricExtension (alternatingGroup (Fin n)) (matroidPolytope M) L s π ρ
      (coordAction (alternatingGroup (Fin n)) α) →
    (∀ j ∈ J, 1 ≤ j ∧ j < n) → (∀ j ∈ J, HasSegmentOrbits (H j) j) →
    (∀ j ∈ J, IsExchange (ζ j) j) →
    (∀ j ∈ J, ∀ h ∈ H j, ∀ e, h • e ∈ A j ↔ e ∈ A j) →
    (∀ j ∈ J, M.Indep (S j : Set α)) →
    (∀ j ∈ J, ∀ i ∈ J, ((S j ∩ A i).card : ℕ∞) = M.eRk (A i : Set α)) →
    (∀ j ∈ J, ((((S j).image fun e => ζ j • e) ∩ A j).card : ℕ∞) < M.eRk (A j : Set α)) →
    n * J.card ≤ 2 * Fintype.card κ

/-! ### The polytope of Section 4 -/

/-- **The logarithmic bound.** A matrix of LP rank at most `r` has at most `2^r` columns with
pairwise different zero patterns. -/
def LogBound : Prop :=
  ∀ {I : Type u} {J : Type v} (M : Matrix I J ℝ) (C : Finset J) (r : ℕ),
    (∀ j ∈ C, ∀ j' ∈ C, (∀ i, M i j = 0 ↔ M i j' = 0) → j = j') → lpRank M ≤ r →
    C.card ≤ 2 ^ r

/-- **The number of vertices.** Let the set `K` contain the points `v j`, and let the affine
functions `h i` be nonnegative on `K`. If `K` has an extension with `r` inequalities, then at
most `2^r` of the points have pairwise different sets of tight inequalities `h i`. -/
def VertexCount : Prop :=
  ∀ {E : Type u} {I : Type v} {J : Type w} [AddCommGroup E] [Module ℝ E] (K : Set E)
    (h : I → E →ᵃ[ℝ] ℝ) (v : J → E) (C : Finset J) (r : ℕ),
    (∀ j, v j ∈ K) → (∀ i, ∀ x ∈ K, 0 ≤ h i x) →
    (∀ j ∈ C, ∀ j' ∈ C, (∀ i, h i (v j) = 0 ↔ h i (v j') = 0) → j = j') → xc K ≤ r →
    C.card ≤ 2 ^ r

/-- **A symmetric extension of the polytope `𝔸_n`.** For every group that acts on the `n`
coordinates, the polytope `𝔸_n` has a symmetric extension with `3n` inequalities, in the space
of the pairs `(y, z)` of vectors. -/
def PolytopeASymmetric : Prop :=
  ∀ (n : ℕ) (G : Type u) [Group G] [MulAction G (Fin n)],
    ∃ (L : AffineSubspace ℝ ((Fin n → ℝ) × (Fin n → ℝ)))
      (s : (Fin n ⊕ Fin n ⊕ Fin n) → ((Fin n → ℝ) × (Fin n → ℝ)) →ᵃ[ℝ] ℝ)
      (π : ((Fin n → ℝ) × (Fin n → ℝ)) →ᵃ[ℝ] (Fin n → ℝ))
      (ρ : G →* (((Fin n → ℝ) × (Fin n → ℝ)) ≃ᵃ[ℝ] ((Fin n → ℝ) × (Fin n → ℝ)))),
      IsSymmetricExtension G (polytopeA n) L s π ρ (coordAction G (Fin n))

/-- **The extension complexity of the polytope `𝔸_n`.** It is at most `3n`, and an extension
with `r` inequalities has `n 2^(n-1) ≤ 2^r`, that is, `r ≥ n - 1 + log₂ n`. -/
def PolytopeABounds : Prop :=
  ∀ n : ℕ, xc (polytopeA n) ≤ (3 * n : ℕ) ∧
    ∀ r : ℕ, xc (polytopeA n) ≤ r → n * 2 ^ (n - 1) ≤ 2 ^ r

/-! ### The matching polytope -/

/-- **Even permutations between perfect matchings of a set.** Let `μ₁` and `μ₂` be perfect
matchings of a set `U` of vertices in which every vertex of a set `W` has the same partner,
where `2 |W| < |U|`. Then an even permutation of the vertices that fixes `W` pointwise maps
`μ₁` to `μ₂`. -/
def MatchingEvenPermutation : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] (U W : Finset V) (μ₁ μ₂ : V → V),
    IsPerfectMatchingOn U μ₁ → IsPerfectMatchingOn U μ₂ → 2 * W.card < U.card →
    (∀ w ∈ W, μ₁ w = μ₂ w) →
      ∃ σ : Perm V, Perm.sign σ = 1 ∧ (∀ w ∈ W, σ w = w) ∧ ∀ x, σ (μ₁ (σ.symm x)) = μ₂ x

/-- **Perfect matchings with prescribed partners.** Let `A` and `B` be disjoint sets of
vertices, and prescribe the partner `φ w` for every vertex `w` of a set `W`. There are a
constant `K > 0` and a polynomial `P` of degree at most `|W|` with `P(0) ≥ 0` such that for all
`i`, `K` times the number of perfect matchings of `A ∪ B` with `i` edges between `A` and `B` and
the prescribed partners is `P(i)` times the number of all perfect matchings of `A ∪ B` with `i`
edges between `A` and `B`. -/
def PrescribedPartners : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] (A B W : Finset V) (φ : V → V), Disjoint A B →
    ∃ K : ℝ, 0 < K ∧ ∃ P : Polynomial ℝ, P.natDegree ≤ W.card ∧ 0 ≤ P.eval 0 ∧
      ∀ i : ℕ,
        (Nat.card {μ : V → V // IsPerfectMatchingOn (A ∪ B) μ ∧ crossing μ A = i ∧
          ∀ w ∈ W, μ w = φ w} : ℝ) * K =
          (Nat.card {μ : V → V // IsPerfectMatchingOn (A ∪ B) μ ∧ crossing μ A = i} : ℝ) *
            P.eval (i : ℝ)

/-- **The matching polytope.** For `n ≥ 10` and `1 ≤ ℓ ≤ n / 2`, every symmetric extension, for
the alternating group, of the polytope of the matchings with `ℓ` edges of the complete graph on
`n` vertices has at least `C(n, ⌊(ℓ - 1) / 2⌋)` inequalities. -/
def MatchingBound : Prop :=
  ∀ {n : ℕ} {F : Type u} {κ : Type v} [AddCommGroup F] [Module ℝ F] [Fintype κ]
    [MulAction (alternatingGroup (Fin n)) κ] (ℓ : ℕ) (L : AffineSubspace ℝ F)
    (s : κ → F →ᵃ[ℝ] ℝ) (π : F →ᵃ[ℝ] (Sym2 (Fin n) → ℝ))
    (ρ : alternatingGroup (Fin n) →* (F ≃ᵃ[ℝ] F)),
    10 ≤ n → 1 ≤ ℓ → 2 * ℓ ≤ n →
    IsSymmetricExtension (alternatingGroup (Fin n)) (matchingPolytope n ℓ) L s π ρ
      (treeAction n) →
    n.choose ((ℓ - 1) / 2) ≤ Fintype.card κ

/-! ### Weakly symmetric extensions -/

/-- **Weakly symmetric extensions.** Let a set `P`, on whose space the group `G` acts, have a
weakly symmetric extension for a finite group `Gt` with the homomorphism `α` onto `G`. Then the
points of the polyhedron of the extension that are fixed by the kernel of `α` form a symmetric
extension of `P` for `G`, with the same projection: this set is a polyhedron in an affine
subspace of the given one, described by at most as many inequalities, all among the given ones,
and `G` acts on these inequalities and on the space, where an element of `G` acts on the points
of the new polyhedron as its preimages under `α` do. -/
def WeaklySymmetric : Prop :=
  ∀ {Gt : Type u} {G : Type v} {κ : Type w} {E : Type x} {F : Type y} [Group Gt] [Finite Gt]
    [Group G] [MulAction Gt κ] [Fintype κ] [AddCommGroup E] [Module ℝ E] [AddCommGroup F]
    [Module ℝ F] (α : Gt →* G) (P : Set E) (L : AffineSubspace ℝ F) (s : κ → F →ᵃ[ℝ] ℝ)
    (π : F →ᵃ[ℝ] E) (ρ : Gt →* (F ≃ᵃ[ℝ] F)) (η : G →* (E ≃ᵃ[ℝ] E)),
    IsWeaklySymmetricExtension α P L s π ρ η →
      ∃ (κ' : Type w) (_ : Fintype κ') (_ : MulAction G κ') (L' : AffineSubspace ℝ F)
        (s' : κ' → F →ᵃ[ℝ] ℝ) (ρ' : G →* (F ≃ᵃ[ℝ] F)),
        Fintype.card κ' ≤ Fintype.card κ ∧ L' ≤ L ∧ (∀ k', ∃ k, s' k' = s k) ∧
        polyhedron L' s' = {x | x ∈ polyhedron L s ∧ ∀ h ∈ α.ker, ρ h x = x} ∧
        (∀ g, ∀ x ∈ polyhedron L' s', ρ' (α g) x = ρ g x) ∧
        IsSymmetricExtension G P L' s' π ρ' η

/-! ### The semidefinite version -/

/-- **The semidefinite version of the lower bound through affine combinations.** Let the set
`P` have a PSD extension, let `sec j` be finitely many points of the spectrahedron, and let the
coefficients `c j` have sum one. If, for a partition of the indices into blocks, the matrices of
the points, weighted by the coefficients, add up to a positive semidefinite matrix over every
block, then the combination of the images of the points with the coefficients lies in `P`. -/
def SDPCertificate : Prop :=
  ∀ {E : Type u} {F : Type v} {J : Type w} {κ : Type x} {β : Type y} [AddCommGroup E]
    [Module ℝ E] [AddCommGroup F] [Module ℝ F] [Fintype J] [DecidableEq β] (P : Set E)
    (L : AffineSubspace ℝ F) (G : F →ᵃ[ℝ] Matrix κ κ ℝ) (π : F →ᵃ[ℝ] E) (sec : J → F)
    (c : J → ℝ) (blocks : J → β),
    IsPSDExtension P L G π → (∀ j, sec j ∈ spectrahedron L G) → ∑ j, c j = 1 →
    (∀ b, (∑ j ∈ Finset.univ.filter (fun j => blocks j = b), c j • G (sec j)).PosSemidef) →
    ∑ j, c j • π (sec j) ∈ P

end Lemmata.AlgebraicSymmetricEF
