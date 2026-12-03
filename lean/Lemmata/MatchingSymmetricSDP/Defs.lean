module

public import Lemmata.ExtendedFormulations.Main
public import Lemmata.SmallIndex.Main
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.Supported
public import Mathlib.Data.Sym.Sym2
public import Mathlib.GroupTheory.Perm.Support

@[expose] public section

/-!
# The perfect matching problem and its symmetries

The feasible solutions of the perfect matching problem are the perfect matchings of the complete
graph on `V`, the involutions of `V` without fixed points. The objective functions used here are
those of the complete graphs on the sets `U` of odd size, with the value `|E[U] ∩ M|`. The
permutations of `V` act on the perfect matchings by conjugation and on the sets by taking images,
and the alternating group acts as a subgroup.

Functions on the perfect matchings are represented by polynomials in one variable `x_{uv}` for
every edge. The matching constraints are the polynomials `x_{uv} x_{uw}`, `∑_u x_{uv} - 1` and
`x_{uv}² - x_{uv}`; they vanish at the perfect matchings. A derivation of degree `d` writes a
polynomial as a combination `∑ q_p p` of the constraints `p` in which every term has degree at
most `d`. All sub-cliques live in one polynomial ring: the constraints and the derivations are
those of the complete graph on a set `S` of vertices.

For the traveling salesperson problem a tour is a bijection from the vertices to the positions,
and the variable `x_{u,i}` says that the vertex `u` is at the position `i`. The tour constraints
and their derivations are defined in the same way, for a set `S` of vertices and a set `T` of
positions.
-/

namespace Lemmata.MatchingSymmetricSDP

open Lemmata.ExtendedFormulations Equiv

variable {V : Type*}

/-- The permutations of the vertices act on the perfect matchings of the complete graph: the
matching `σ • M` has the edges `{σ u, σ v}` for the edges `{u, v}` of `M`. As a map,
`(σ • μ) v = σ (μ (σ⁻¹ v))`. -/
instance matchingAction : MulAction (Perm V) {μ : V → V // IsPerfectMatching μ} where
  smul σ M := ⟨conjMap σ M.1, M.2.conjMap σ⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- The permutations of the vertices act on the sets of vertices of odd size: `σ • U` is the image
of `U` under `σ`. -/
instance oddSetAction [DecidableEq V] : MulAction (Perm V) {U : Finset V // Odd U.card} where
  smul σ U := ⟨U.1.map σ.toEmbedding, by rw [Finset.card_map]; exact U.2⟩
  one_smul U := Subtype.ext (by
    change U.1.map (Equiv.refl V).toEmbedding = U.1
    ext x
    simp)
  mul_smul σ τ U := Subtype.ext (by
    change U.1.map (σ * τ).toEmbedding = (U.1.map τ.toEmbedding).map σ.toEmbedding
    rw [Finset.map_map]
    rfl)

/-- The matchings `μ₁` and `μ₂` have **the same edges inside** `W`: every vertex of `W` that has
its partner in `W` in one of the two matchings has the same partner in both. In the notation of
the paper, `M₁ ∩ E[W] = M₂ ∩ E[W]`. -/
def AgreeOn (W : Finset V) (μ₁ μ₂ : V → V) : Prop :=
  ∀ v ∈ W, (μ₁ v ∈ W ∨ μ₂ v ∈ W) → μ₁ v = μ₂ v

/-- A function on the perfect matchings is a **junta of size less than** `k`: there is a set `W`
of fewer than `k` vertices such that the function depends only on the edges of the matching
inside `W`. -/
def IsJunta (k : ℕ) (h : {μ : V → V // IsPerfectMatching μ} → ℝ) : Prop :=
  ∃ W : Finset V, W.card < k ∧
    ∀ M₁ M₂ : {μ : V → V // IsPerfectMatching μ}, AgreeOn W M₁.1 M₂.1 → h M₁ = h M₂

/-! ### The matching polynomials -/

section Polynomials

open MvPolynomial

variable [DecidableEq V]

/-- The edges of the complete graph on `V`: the unordered pairs of distinct vertices. -/
abbrev Edge (V : Type*) := {e : Sym2 V // ¬e.IsDiag}

/-- The **variable of the edge** `{u, v}`, and zero if `u = v`. -/
noncomputable def edgeVar (u v : V) : MvPolynomial (Edge V) ℝ :=
  if h : u = v then 0 else X ⟨s(u, v), by simpa using h⟩

/-- The **matching constraints of degree two** of the complete graph on `S`: the polynomials
`x_{uv} x_{uw}` for vertices `u`, `v ≠ w` of `S`, and `x_{uv}² - x_{uv}` for vertices `u`, `v`
of `S`. -/
def quadConstraints (S : Finset V) : Set (MvPolynomial (Edge V) ℝ) :=
  {p | (∃ u ∈ S, ∃ v ∈ S, ∃ w ∈ S, v ≠ w ∧ p = edgeVar u v * edgeVar u w) ∨
    ∃ u ∈ S, ∃ v ∈ S, p = edgeVar u v ^ 2 - edgeVar u v}

/-- The **matching constraints of degree one** of the complete graph on `S`: the polynomials
`∑_{u ∈ S} x_{uv} - 1` for the vertices `v` of `S`. -/
def linConstraints (S : Finset V) : Set (MvPolynomial (Edge V) ℝ) :=
  {p | ∃ v ∈ S, p = ∑ u ∈ S, edgeVar u v - 1}

/-- The polynomials with a **derivation of degree at most** `d` from the matching constraints of
the complete graph on `S`: the linear combinations of products `q * p` of a polynomial `q` and a
matching constraint `p`, where the degree of `q` plus the degree two or one of the constraint is
at most `d`. In the notation of the paper, `F ≃ G` from `𝒫` in degree `d` if `F - G` lies in
this subspace. -/
noncomputable def derivations (S : Finset V) (d : ℕ) :
    Submodule ℝ (MvPolynomial (Edge V) ℝ) :=
  Submodule.span ℝ
    ({f | ∃ q, ∃ p ∈ quadConstraints S, q.totalDegree + 2 ≤ d ∧ f = q * p} ∪
      {f | ∃ q, ∃ p ∈ linConstraints S, q.totalDegree + 1 ≤ d ∧ f = q * p})

/-- The **point of a matching**: the edge `{u, v}` has the coordinate one if `u` and `v` are
partners, and zero otherwise. -/
def edgeIndicator (μ : V → V) : Edge V → ℝ := fun e =>
  Sym2.lift ⟨fun u v => if μ u = v ∧ μ v = u then (1 : ℝ) else 0, fun u v => by
    simp only [and_comm]⟩ e.1

/-- A **perfect matching of the complete graph on** `S`, as a map on all vertices: an involution
that maps `S` to itself without fixed points and fixes the vertices outside `S`. -/
def IsPerfectMatchingOn (S : Finset V) (μ : V → V) : Prop :=
  (∀ v, μ (μ v) = v) ∧ (∀ v ∈ S, μ v ∈ S ∧ μ v ≠ v) ∧ ∀ v, v ∉ S → μ v = v

/-- The edges with both ends in `S`. -/
def edgesIn (S : Finset V) : Set (Edge V) := {e | ∀ x ∈ e.1, x ∈ S}

/-- The action of a permutation of the vertices on the polynomials: the variable of `{u, v}` goes
to the variable of `{σ u, σ v}`. -/
noncomputable def permPoly (σ : Perm V) :
    MvPolynomial (Edge V) ℝ →ₐ[ℝ] MvPolynomial (Edge V) ℝ :=
  rename (edgeMap σ.toEmbedding)

/-- The sum of the images of a polynomial under the permutations of the clique `S`. -/
noncomputable def symm (S : Finset V) :
    MvPolynomial (Edge V) ℝ →ₗ[ℝ] MvPolynomial (Edge V) ℝ :=
  ∑ σ : Perm {v // v ∈ S}, (permPoly (Perm.ofSubtype σ)).toLinearMap

/-- **A lower bound on the degree of sum of squares refutations for odd cliques.** The complete
graph on an odd number `m` of vertices has no perfect matching, so the matching constraints have
no common zero. A sum of squares refutation of degree `D` is an identity that writes a positive
constant plus a sum of squares as a derivation of degree `D` from the matching constraints. The
bound says that every such refutation for `m` vertices has degree at least `lb m`. By a theorem
of Grigoriev it holds for a function `lb` that grows linearly; here it is a hypothesis. -/
def OddCliqueDegreeBound (lb : ℕ → ℕ) : Prop :=
  ∀ m : ℕ, Odd m → ∀ (N : ℕ) (G : Fin N → MvPolynomial (Edge (Fin m)) ℝ) (c : ℝ) (D : ℕ),
    0 < c → C c + ∑ i, G i ^ 2 ∈ derivations (Finset.univ : Finset (Fin m)) D → lb m ≤ D

end Polynomials

/-! ### The tour polynomials -/

section Tours

open MvPolynomial

variable {U P : Type*}

/-- The **cells** of a set `S` of vertices and a set `T` of positions: the pairs `(u, i)` with
`u ∈ S` and `i ∈ T`. The variable `x_{u,i}` of a cell stands for "the vertex `u` is at the
position `i`". -/
def cellsIn (S : Finset U) (T : Finset P) : Set (U × P) := {e | e.1 ∈ S ∧ e.2 ∈ T}

/-- The **tour constraints of degree two** of the vertices `S` and the positions `T`: the
polynomials `x_{u,i} x_{u,j}` for a vertex `u` and positions `i ≠ j`, the polynomials
`x_{u,i} x_{v,i}` for vertices `u ≠ v` and a position `i`, and `x_{u,i}² - x_{u,i}`. -/
def tourQuad (S : Finset U) (T : Finset P) : Set (MvPolynomial (U × P) ℝ) :=
  {p | (∃ u ∈ S, ∃ i ∈ T, ∃ j ∈ T, i ≠ j ∧ p = X (u, i) * X (u, j)) ∨
    (∃ u ∈ S, ∃ v ∈ S, ∃ i ∈ T, u ≠ v ∧ p = X (u, i) * X (v, i)) ∨
    ∃ u ∈ S, ∃ i ∈ T, p = X (u, i) ^ 2 - X (u, i)}

/-- The **tour constraints of degree one** of the vertices `S` and the positions `T`: the
polynomials `∑_{i ∈ T} x_{u,i} - 1` for the vertices `u` of `S`, and `∑_{u ∈ S} x_{u,i} - 1` for
the positions `i` of `T`. -/
def tourLin (S : Finset U) (T : Finset P) : Set (MvPolynomial (U × P) ℝ) :=
  {p | (∃ u ∈ S, p = ∑ i ∈ T, X (u, i) - 1) ∨ ∃ i ∈ T, p = ∑ u ∈ S, X (u, i) - 1}

/-- The polynomials with a **derivation of degree at most** `d` from the tour constraints of the
vertices `S` and the positions `T`: the linear combinations of products `q * p` of a polynomial
`q` and a tour constraint `p`, where the degree of `q` plus the degree two or one of the
constraint is at most `d`. -/
noncomputable def tourDerivations (S : Finset U) (T : Finset P) (d : ℕ) :
    Submodule ℝ (MvPolynomial (U × P) ℝ) :=
  Submodule.span ℝ
    ({f | ∃ q, ∃ p ∈ tourQuad S T, q.totalDegree + 2 ≤ d ∧ f = q * p} ∪
      {f | ∃ q, ∃ p ∈ tourLin S T, q.totalDegree + 1 ≤ d ∧ f = q * p})

/-- The **point of a map** `π` from vertices to positions: the cell `(u, i)` has the coordinate
one if `π u = i`, and zero otherwise. A map that restricts to a bijection from `S` to `T` is a
tour of the vertices `S` through the positions `T`. -/
def tourPoint [DecidableEq P] (π : U → P) : U × P → ℝ := fun e => if π e.1 = e.2 then 1 else 0

/-- The action of a permutation of the vertices on the polynomials: the variable of the cell
`(u, i)` goes to the variable of `(σ u, i)`. The positions are not moved. -/
noncomputable def vertexPerm (σ : Perm U) :
    MvPolynomial (U × P) ℝ →ₐ[ℝ] MvPolynomial (U × P) ℝ :=
  rename (Prod.map σ id)

/-- The sum of the images of a polynomial under the permutations of the vertices in `S`. -/
noncomputable def tourSymm [DecidableEq U] (S : Finset U) :
    MvPolynomial (U × P) ℝ →ₗ[ℝ] MvPolynomial (U × P) ℝ :=
  ∑ σ : Perm {v // v ∈ S}, (vertexPerm (Perm.ofSubtype σ)).toLinearMap

end Tours

variable [Fintype V] [DecidableEq V]

/-- A **symmetric SDP formulation of the perfect matching problem** with the guarantee
`max f + ε / 2`, for the alternating group of the vertices: a symmetric SDP formulation, in the
sense of the entry `extended-formulations-core`, of the problem whose solutions are the perfect
matchings of the complete graph on `V`, whose instances are the sets `U` of odd size with the
value `|E[U] ∩ M|`, with the completeness guarantee `(|U| - 1 + ε) / 2` and the soundness
guarantee `(|U| - 1) / 2`. The alternating group acts on the index set `κ` of the matrices. -/
def IsSymmetricMatchingSDP {F κ : Type*} [AddCommGroup F] [Module ℝ F] [Fintype κ]
    [MulAction (alternatingGroup V) κ] (ε : ℝ) (L : AffineSubspace ℝ F)
    (P : F →ᵃ[ℝ] Matrix κ κ ℝ) (p : {μ : V → V // IsPerfectMatching μ} → F)
    (w : {U : Finset V // Odd U.card} → F →ᵃ[ℝ] ℝ)
    (ρ : alternatingGroup V →* (F ≃ᵃ[ℝ] F)) : Prop :=
  IsSymmetricSDPFormulationOf (alternatingGroup V) 1
    (fun (U : {U : Finset V // Odd U.card}) (M : {μ : V → V // IsPerfectMatching μ}) =>
      insideEdges M.1 U.1)
    (fun U => ((U.1.card : ℝ) - 1 + ε) / 2) (fun U => ((U.1.card : ℝ) - 1) / 2) L P p w ρ

end Lemmata.MatchingSymmetricSDP
