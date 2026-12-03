module

public import Lemmata.MatchingSymmetricSDP.Defs
public import Lemmata.MatchingSymmetricSDP.PerfectMatchingOn
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.Data.Set.Card

@[expose] public section

/-!
# The matching problem has no small symmetric SDP: statements

The statements of the entry, as propositions about perfect matchings, the alternating group and
the symmetric SDP formulations of the entry `extended-formulations-core`.
-/

namespace Lemmata.MatchingSymmetricSDP

open Lemmata.ExtendedFormulations Equiv

universe u v w

/-- **Even permutations between matchings.** Let `M₁` and `M₂` be perfect matchings of the
complete graph on `V` with the same edges inside a set `W` of fewer than half of the vertices.
Then an even permutation that fixes `W` pointwise maps `M₁` to `M₂`. -/
def EvenPermutation : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] (W : Finset V) (μ₁ μ₂ : V → V),
    IsPerfectMatching μ₁ → IsPerfectMatching μ₂ → 2 * W.card < Fintype.card V →
    AgreeOn W μ₁ μ₂ →
      ∃ σ ∈ alternatingGroup V, (∀ w ∈ W, σ w = w) ∧ ∀ x, σ (μ₁ (σ.symm x)) = μ₂ x

/-- **Symmetric functions on matchings are juntas.** Let `n ≥ 10` and `4k ≤ n`, and let `H` be a
set of fewer than `C(n, k)` real functions on the perfect matchings of the complete graph on `n`
vertices that is invariant under the alternating group, acting by
`(g • h) M = h (g⁻¹ • M)`. Then every function of `H` depends only on the edges inside a set of
fewer than `k` vertices. -/
def MatchingJuntas : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] (k : ℕ)
    (H : Set ({μ : V → V // IsPerfectMatching μ} → ℝ)),
    10 ≤ Fintype.card V → 4 * k ≤ Fintype.card V → H.Finite →
    H.ncard < (Fintype.card V).choose k →
    (∀ g : alternatingGroup V, ∀ h ∈ H, (fun M => h (g⁻¹ • M)) ∈ H) →
      ∀ h ∈ H, IsJunta k h

/-- **Sums of squares of juntas.** Let `n ≥ 10` and `4k ≤ n`, and let the perfect matching
problem on `n` vertices with the guarantee `max f + ε / 2` have a symmetric SDP formulation of
size `d` for the alternating group, with `(d + 1 choose 2) < C(n, k)`. Then for every set `U` of
odd size the slack `(|U| - 1 + ε) / 2 - |E[U] ∩ M|` is, as a function of the perfect matching
`M`, a sum of `d²` squares of linear combinations of juntas of size less than `k`, plus a
nonnegative constant. -/
def SymmetricSDPJuntas : Prop :=
  ∀ {V : Type u} {F : Type v} {κ : Type w} [Fintype V] [DecidableEq V] [AddCommGroup F]
    [Module ℝ F] [Fintype κ] [MulAction (alternatingGroup V) κ] (ε : ℝ) (k : ℕ)
    (L : AffineSubspace ℝ F) (P : F →ᵃ[ℝ] Matrix κ κ ℝ)
    (p : {μ : V → V // IsPerfectMatching μ} → F)
    (w : {U : Finset V // Odd U.card} → F →ᵃ[ℝ] ℝ) (ρ : alternatingGroup V →* (F ≃ᵃ[ℝ] F)),
    10 ≤ Fintype.card V → 4 * k ≤ Fintype.card V →
    (Fintype.card κ + 1).choose 2 < (Fintype.card V).choose k →
    IsSymmetricMatchingSDP ε L P p w ρ →
    ∀ U : Finset V, Odd U.card →
      ∃ (q : κ → κ → {μ : V → V // IsPerfectMatching μ} → ℝ) (c : ℝ), 0 ≤ c ∧
        (∀ a b, q a b ∈ Submodule.span ℝ {h | IsJunta k h}) ∧
        ∀ M : {μ : V → V // IsPerfectMatching μ},
          ((U.card : ℝ) - 1 + ε) / 2 - insideEdges M.1 U = ∑ a, ∑ b, q a b M ^ 2 + c

/-! ### The matching polynomials and derivations -/

/-- **Derivations vanish at the perfect matchings.** A polynomial with a derivation from the
matching constraints of the clique `S` is zero at every perfect matching of `S`. -/
def DerivationsVanish : Prop :=
  ∀ {V : Type u} [DecidableEq V] (S : Finset V) (d : ℕ) (μ : V → V)
    (F : MvPolynomial (Edge V) ℝ),
    IsPerfectMatchingOn S μ → F ∈ derivations S d → MvPolynomial.eval (edgeIndicator μ) F = 0

/-- **Rules for derivations.** A derivation of degree `d` is a derivation of every larger degree,
its product with a polynomial of degree at most `e` is a derivation of degree `e + d`, and its
image under a permutation of the vertices that maps the clique into itself is a derivation of
degree `d`. -/
def DerivationRules : Prop :=
  ∀ {V : Type u} [DecidableEq V] (S : Finset V) (d e : ℕ) (F q : MvPolynomial (Edge V) ℝ),
    F ∈ derivations S d →
      (d ≤ e → F ∈ derivations S e) ∧
      (q.totalDegree ≤ e → q * F ∈ derivations S (e + d)) ∧
      ∀ σ : Perm V, (∀ v ∈ S, σ v ∈ S) → permPoly σ F ∈ derivations S d

/-- **A new edge.** A derivation of degree `d` for the clique `S`, multiplied by the variable of
an edge `{a, b}` disjoint from `S`, is a derivation of degree `d + 1` for the clique
`S ∪ {a, b}`. -/
def DegreeIncrease : Prop :=
  ∀ {V : Type u} [DecidableEq V] (S : Finset V) (d : ℕ) (a b : V)
    (F : MvPolynomial (Edge V) ℝ),
    a ∉ S → b ∉ S → a ≠ b → F ∈ derivations S d →
      F * edgeVar a b ∈ derivations (insert a (insert b S)) (d + 1)

/-- **Symmetrized polynomials are constant.** For a polynomial `G` of degree at most `d` in the
variables of the clique `S`, the sum of the images of `G` under the permutations of `S` is
congruent to a constant, by a derivation of degree `d`. -/
def SymmetrizationConstant : Prop :=
  ∀ {V : Type u} [DecidableEq V] (S : Finset V) (d : ℕ) (G : MvPolynomial (Edge V) ℝ),
    G ∈ MvPolynomial.supported ℝ (edgesIn S) → G.totalDegree ≤ d →
      ∃ c : ℝ, symm S G - MvPolynomial.C c ∈ derivations S d

/-- **Low-degree derivations, for a clique.** Let `S` be a set with an even number of vertices,
and let `F` be a polynomial in the variables of the edges inside `S` that is zero at all perfect
matchings of the clique `S`. Then `F` has a derivation of degree `2 deg F - 1` from the matching
constraints of `S`. -/
def DerivationTheoremClique : Prop :=
  ∀ {V : Type u} [DecidableEq V] (S : Finset V) (F : MvPolynomial (Edge V) ℝ),
    Even S.card → F ∈ MvPolynomial.supported ℝ (edgesIn S) →
    (∀ μ, IsPerfectMatchingOn S μ → MvPolynomial.eval (edgeIndicator μ) F = 0) →
      F ∈ derivations S (2 * F.totalDegree - 1)

/-- **Low-degree derivations.** Let `V` be a set with an even number of vertices, and let `F` be
a polynomial in the edge variables that is zero at all perfect matchings of the complete graph
on `V`. Then `F` has a derivation of degree `2 deg F - 1` from the matching constraints. -/
def DerivationTheorem : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] (F : MvPolynomial (Edge V) ℝ),
    Even (Fintype.card V) →
    (∀ μ : V → V, IsPerfectMatching μ → MvPolynomial.eval (edgeIndicator μ) F = 0) →
      F ∈ derivations Finset.univ (2 * F.totalDegree - 1)

/-- **The two ways to count the degree agree.** For a clique `S` with at least two vertices, the
derivations of degree `d` are the linear combinations of the products `q p` of a polynomial `q`
and a matching constraint `p` of `S` with `deg (q p) ≤ d`, as in the paper. -/
def DerivationsLiteral : Prop :=
  ∀ {V : Type u} [DecidableEq V] (S : Finset V) (d : ℕ), 2 ≤ S.card →
    derivations S d = Submodule.span ℝ {f | ∃ q p,
      (p ∈ quadConstraints S ∨ p ∈ linConstraints S) ∧ (q * p).totalDegree ≤ d ∧ f = q * p}

/-! ### The main theorem -/

/-- **Juntas are polynomials of low degree.** A junta of size less than `k` on the perfect
matchings is the restriction of a polynomial of degree at most `k - 1` in the edge variables. -/
def JuntaPolynomial : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] (k : ℕ)
    (h : {μ : V → V // IsPerfectMatching μ} → ℝ), IsJunta k h →
    ∃ H : MvPolynomial (Edge V) ℝ, H.totalDegree ≤ k - 1 ∧
      ∀ M : {μ : V → V // IsPerfectMatching μ}, MvPolynomial.eval (edgeIndicator M.1) H = h M

/-- **From a small symmetric SDP to a refutation for odd cliques.** Let `n ≥ 10` be even, let
`2 ≤ k` with `4k ≤ n`, and let the perfect matching problem on `n` vertices with the guarantee
`max f + ε / 2`, `ε < 1`, have a symmetric SDP formulation of size `d` for the alternating group
with `(d + 1 choose 2) < C(n, k)`. Then for every odd `m` with `2m ≤ n` there are polynomials
`G_1, …, G_N` in the edge variables of the complete graph on `m` vertices and a constant `c > 0`
such that `c + ∑ G_i²` has a derivation of degree `4k - 5` from the matching constraints of this
graph. -/
def SymmetricSDPRefutation : Prop :=
  ∀ {V : Type u} {F : Type v} {κ : Type w} [Fintype V] [DecidableEq V] [AddCommGroup F]
    [Module ℝ F] [Fintype κ] [MulAction (alternatingGroup V) κ] (ε : ℝ) (k m : ℕ)
    (L : AffineSubspace ℝ F) (P : F →ᵃ[ℝ] Matrix κ κ ℝ)
    (p : {μ : V → V // IsPerfectMatching μ} → F)
    (w : {U : Finset V // Odd U.card} → F →ᵃ[ℝ] ℝ) (ρ : alternatingGroup V →* (F ≃ᵃ[ℝ] F)),
    ε < 1 → 10 ≤ Fintype.card V → Even (Fintype.card V) → Odd m → 2 * m ≤ Fintype.card V →
    2 ≤ k → 4 * k ≤ Fintype.card V →
    (Fintype.card κ + 1).choose 2 < (Fintype.card V).choose k →
    IsSymmetricMatchingSDP ε L P p w ρ →
      ∃ (N : ℕ) (G : Fin N → MvPolynomial (Edge (Fin m)) ℝ) (c : ℝ), 0 < c ∧
        MvPolynomial.C c + ∑ i, G i ^ 2 ∈ derivations (Finset.univ : Finset (Fin m)) (4 * k - 5)

/-- **The matching problem has no small symmetric SDP, given a degree bound for odd cliques.**
Assume that every sum of squares refutation of the matching constraints of the odd clique on `m`
vertices has degree at least `lb m`. Let `n ≥ 10` be even, `m` odd with `2m ≤ n`, and `2 ≤ k`
with `4k ≤ n` and `4k - 5 < lb m`. Then every symmetric SDP formulation, for the alternating
group, of the perfect matching problem on `n` vertices with the guarantee `max f + ε / 2`,
`ε < 1`, has a size `d` with `C(n, k) ≤ (d + 1 choose 2)`. -/
def SymmetricSDPBound : Prop :=
  ∀ (lb : ℕ → ℕ), OddCliqueDegreeBound lb →
    ∀ {V : Type u} {F : Type v} {κ : Type w} [Fintype V] [DecidableEq V] [AddCommGroup F]
      [Module ℝ F] [Fintype κ] [MulAction (alternatingGroup V) κ] (ε : ℝ) (k m : ℕ)
      (L : AffineSubspace ℝ F) (P : F →ᵃ[ℝ] Matrix κ κ ℝ)
      (p : {μ : V → V // IsPerfectMatching μ} → F)
      (w : {U : Finset V // Odd U.card} → F →ᵃ[ℝ] ℝ) (ρ : alternatingGroup V →* (F ≃ᵃ[ℝ] F)),
      ε < 1 → 10 ≤ Fintype.card V → Even (Fintype.card V) → Odd m →
      2 * m ≤ Fintype.card V → 2 ≤ k → 4 * k ≤ Fintype.card V → 4 * k - 5 < lb m →
      IsSymmetricMatchingSDP ε L P p w ρ →
        (Fintype.card V).choose k ≤ (Fintype.card κ + 1).choose 2

/-- **Exponential size.** Assume that every sum of squares refutation of the matching constraints
of the odd clique on `m` vertices has degree at least `m / t`, for a fixed `t ≥ 1`. Then for
even `n ≥ max (10, 8t + 2)`, every symmetric SDP formulation, for the alternating group, of the
perfect matching problem on `n` vertices with the guarantee `max f + ε / 2`, `ε < 1`, has a size
`d` with `2 ^ (n / (8t)) ≤ (d + 1)²`. -/
def SymmetricSDPExponential : Prop :=
  ∀ (t : ℕ), 1 ≤ t → OddCliqueDegreeBound (fun m => m / t) →
    ∀ {V : Type u} {F : Type v} {κ : Type w} [Fintype V] [DecidableEq V] [AddCommGroup F]
      [Module ℝ F] [Fintype κ] [MulAction (alternatingGroup V) κ] (ε : ℝ)
      (L : AffineSubspace ℝ F) (P : F →ᵃ[ℝ] Matrix κ κ ℝ)
      (p : {μ : V → V // IsPerfectMatching μ} → F)
      (w : {U : Finset V // Odd U.card} → F →ᵃ[ℝ] ℝ) (ρ : alternatingGroup V →* (F ≃ᵃ[ℝ] F)),
      ε < 1 → 10 ≤ Fintype.card V → Even (Fintype.card V) → 8 * t + 2 ≤ Fintype.card V →
      IsSymmetricMatchingSDP ε L P p w ρ →
        2 ^ (Fintype.card V / (8 * t)) ≤ (Fintype.card κ + 1) ^ 2

/-! ### The tour polynomials and derivations -/

/-- **Derivations vanish at the tours.** A polynomial with a derivation from the tour constraints
of the vertices `S` and the positions `T` is zero at the point of every map that restricts to a
bijection from `S` to `T`. -/
def TourDerivationsVanish : Prop :=
  ∀ {U : Type u} {P : Type v} [DecidableEq P] (S : Finset U) (T : Finset P) (d : ℕ)
    (π : U → P) (F : MvPolynomial (U × P) ℝ),
    Set.BijOn π S T → F ∈ tourDerivations S T d → MvPolynomial.eval (tourPoint π) F = 0

/-- **Rules for derivations from the tour constraints.** A derivation of degree `d` is a
derivation of every larger degree, its product with a polynomial of degree at most `e` is a
derivation of degree `e + d`, and its image under a permutation of the vertices that maps `S`
into itself is a derivation of degree `d`. -/
def TourDerivationRules : Prop :=
  ∀ {U : Type u} {P : Type v} (S : Finset U) (T : Finset P) (d e : ℕ)
    (F q : MvPolynomial (U × P) ℝ), F ∈ tourDerivations S T d →
      (d ≤ e → F ∈ tourDerivations S T e) ∧
      (q.totalDegree ≤ e → q * F ∈ tourDerivations S T (e + d)) ∧
      ∀ σ : Perm U, (∀ v ∈ S, σ v ∈ S) → vertexPerm σ F ∈ tourDerivations S T d

/-- **A new cell.** A derivation of degree `d` for the vertices `S` and the positions `T`,
multiplied by the variable of a cell `(a, b)` with `a ∉ S` and `b ∉ T`, is a derivation of degree
`d + 1` for `S ∪ {a}` and `T ∪ {b}`. -/
def TourDegreeIncrease : Prop :=
  ∀ {U : Type u} {P : Type v} [DecidableEq U] [DecidableEq P] (S : Finset U) (T : Finset P)
    (d : ℕ) (a : U) (b : P) (F : MvPolynomial (U × P) ℝ),
    a ∉ S → b ∉ T → F ∈ tourDerivations S T d →
      F * MvPolynomial.X (a, b) ∈ tourDerivations (insert a S) (insert b T) (d + 1)

/-- **Symmetrized tour polynomials are constant.** For a polynomial `G` of degree at most `d` in
the variables of the cells of `S` and `T`, the sum of the images of `G` under the permutations of
the vertices in `S` is congruent to a constant, by a derivation of degree `d`. -/
def TourSymmetrizationConstant : Prop :=
  ∀ {U : Type u} {P : Type v} [DecidableEq U] (S : Finset U) (T : Finset P) (d : ℕ)
    (G : MvPolynomial (U × P) ℝ),
    G ∈ MvPolynomial.supported ℝ (cellsIn S T) → G.totalDegree ≤ d →
      ∃ c : ℝ, tourSymm S G - MvPolynomial.C c ∈ tourDerivations S T d

/-- **Low-degree derivations, for sets of vertices and positions.** Let `S` be a set of vertices
and `T` a set of positions of the same size, in a nonempty type of positions, and let `F` be a
polynomial in the variables of the cells of `S` and `T` that is zero at the point of every map
that restricts to a bijection from `S` to `T`. Then `F` has a derivation of degree
`2 deg F - 1` from the tour constraints of `S` and `T`. -/
def TourDerivationTheoremSets : Prop :=
  ∀ {U : Type u} {P : Type v} [DecidableEq P] [Nonempty P] (S : Finset U) (T : Finset P)
    (F : MvPolynomial (U × P) ℝ),
    S.card = T.card → F ∈ MvPolynomial.supported ℝ (cellsIn S T) →
    (∀ π : U → P, Set.BijOn π S T → MvPolynomial.eval (tourPoint π) F = 0) →
      F ∈ tourDerivations S T (2 * F.totalDegree - 1)

/-- **Low-degree derivations for tours.** Let there be as many vertices as positions, and let
`F` be a polynomial in the variables `x_{u,i}` that is zero at the points of all bijections from
the vertices to the positions. Then `F` has a derivation of degree `2 deg F - 1` from the tour
constraints. -/
def TourDerivationTheorem : Prop :=
  ∀ {U : Type u} {P : Type v} [Fintype U] [Fintype P] [DecidableEq P]
    (F : MvPolynomial (U × P) ℝ), Fintype.card U = Fintype.card P →
    (∀ σ : U ≃ P, MvPolynomial.eval (tourPoint σ) F = 0) →
      F ∈ tourDerivations Finset.univ Finset.univ (2 * F.totalDegree - 1)

/-- **The two ways to count the degree agree, for tours.** For a set of vertices and a set of
positions of the same size, the derivations of degree `d` are the linear combinations of the
products `q p` of a polynomial `q` and a tour constraint `p` with `deg (q p) ≤ d`, as in the
paper. -/
def TourDerivationsLiteral : Prop :=
  ∀ {U : Type u} {P : Type v} (S : Finset U) (T : Finset P) (d : ℕ), S.card = T.card →
    tourDerivations S T d = Submodule.span ℝ {f | ∃ q p,
      (p ∈ tourQuad S T ∨ p ∈ tourLin S T) ∧ (q * p).totalDegree ≤ d ∧ f = q * p}

/-! ### The traveling salesperson problem -/

/-- **The optimum.** The optimum of the distances `d` is at most the value of every tour, and it
is the value of a tour if there is a tour. -/
def TourOptSpec : Prop :=
  ∀ {V : Type u} (n : ℕ) (d : V → V → ℝ),
    (∀ σ : V ≃ Fin n, tourOpt n d ≤ tourValue d σ) ∧
    (Nonempty (V ≃ Fin n) → ∃ σ : V ≃ Fin n, tourValue d σ = tourOpt n d)

/-- **Symmetric functions on tours are juntas.** Let `H` be a set of fewer than `C(N, k)` real
functions on the tours of `N ≥ 10` vertices, where `4k ≤ N`, that is invariant under the
alternating group of the vertices: with `h` it contains `σ ↦ h (σ ∘ g)` for every even
permutation `g`. Then every function of `H` depends only on the positions of fewer than `k`
vertices and on the parity of the tour. -/
def TourJuntas : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] (n k : ℕ) (H : Set ((V ≃ Fin n) → ℝ)),
    10 ≤ Fintype.card V → 4 * k ≤ Fintype.card V → H.Finite →
    H.ncard < (Fintype.card V).choose k →
    (∀ g : alternatingGroup V, ∀ h ∈ H, (fun σ => h ((g : Perm V).trans σ)) ∈ H) →
      ∀ h ∈ H, IsTourJunta k h

/-- **Tours of the doubled instance.** Let `d` be a metric instance. The doubled instance is
metric; the map from the tours to the doubled tours is injective; the doubled tour has the value
of the tour; every tour of the doubled instance is at least as long as some doubled tour; and
any two doubled tours differ by an even permutation of the vertices. -/
def EvenTours : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] (n : ℕ) (d : V → V → ℝ), IsMetric d →
    IsMetric (doubleMetric d) ∧
    Function.Injective (doubleTour (V := V) (n := n)) ∧
    (∀ σ : V ≃ Fin n, tourValue (doubleMetric d) (doubleTour σ) = tourValue d σ) ∧
    (∀ τ : V × Fin 2 ≃ Fin (n * 2), ∃ σ : V ≃ Fin n,
      tourValue (doubleMetric d) (doubleTour σ) ≤ tourValue (doubleMetric d) τ) ∧
    ∀ σ₁ σ₂ : V ≃ Fin n, Perm.sign ((doubleTour σ₁).trans (doubleTour σ₂).symm) = 1

/-- **The doubled instance has the same optimum.** -/
def TourOptDouble : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] (n : ℕ) (d : V → V → ℝ), IsMetric d →
    tourOpt (n * 2) (doubleMetric d) = tourOpt n d

/-- **The polynomial of the value.** At the point of a tour, the polynomial
`∑ d(u, v) x_{u,i} x_{v,i+1}` is the value of the tour. -/
def TourPolyValue : Prop :=
  ∀ {V : Type u} [Fintype V] (n : ℕ) (d : V → V → ℝ) (σ : V ≃ Fin n),
    MvPolynomial.eval (tourPoint σ) (tourPoly n d) = tourValue d σ

/-- **Bounds from the sum of squares relaxation are valid.** If the sum of squares relaxation of
some level proves the lower bound `c` for the distances `d`, then every tour has value at least
`c`. -/
def LasserreBoundSound : Prop :=
  ∀ {V : Type u} [Fintype V] (n D : ℕ) (d : V → V → ℝ) (c : ℝ),
    IsLasserreBound n D d c → ∀ σ : V ≃ Fin n, c ≤ tourValue d σ

/-- **Functions of the positions of few vertices are polynomials of low degree.** A function on
the tours that takes the same value on any two tours in which the vertices of `W` have the same
positions is the restriction of a polynomial of degree at most `|W|` in the variables
`x_{u,i}`. -/
def PositionsPolynomial : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] (n : ℕ) (W : Finset V) (g : (V ≃ Fin n) → ℝ),
    (∀ σ₁ σ₂ : V ≃ Fin n, (∀ w ∈ W, σ₁ w = σ₂ w) → g σ₁ = g σ₂) →
    ∃ Q : MvPolynomial (V × Fin n) ℝ, Q.totalDegree ≤ W.card ∧
      ∀ σ : V ≃ Fin n, MvPolynomial.eval (tourPoint σ) Q = g σ

/-- **Sum of squares relaxations are optimal among symmetric SDPs.** Let `V` be a set of `n ≥ 5`
vertices and `2 ≤ k` with `2k ≤ n`. Suppose that the traveling salesperson problem on the `2n`
vertices `V × {0, 1}` has a symmetric SDP formulation within the factor `ρ`, for the alternating
group, of size `r` with `(r + 1 choose 2) < C(2n, k)`. Then for every metric instance `d` on
`V` the sum of squares relaxation of level `4k - 5` proves the lower bound `min / ρ`: it is
within the factor `ρ` on `n` vertices. -/
def LasserreOptimal : Prop :=
  ∀ {V : Type u} {F : Type v} {κ : Type w} [Fintype V] [DecidableEq V] [AddCommGroup F]
    [Module ℝ F] [Fintype κ] [MulAction (alternatingGroup (V × Fin 2)) κ] (n k : ℕ) (ρ : ℝ)
    (L : AffineSubspace ℝ F) (P : F →ᵃ[ℝ] Matrix κ κ ℝ) (p : (V × Fin 2 ≃ Fin (n * 2)) → F)
    (w : {d : V × Fin 2 → V × Fin 2 → ℝ // IsMetric d} → F →ᵃ[ℝ] ℝ)
    (r : alternatingGroup (V × Fin 2) →* (F ≃ᵃ[ℝ] F)),
    Fintype.card V = n → 5 ≤ n → 2 ≤ k → 2 * k ≤ n →
    (Fintype.card κ + 1).choose 2 < (n * 2).choose k →
    IsSymmetricTourSDP (n * 2) ρ L P p w r →
    ∀ d : V → V → ℝ, IsMetric d → IsLasserreBound n (4 * k - 5) d (tourOpt n d / ρ)

end Lemmata.MatchingSymmetricSDP
