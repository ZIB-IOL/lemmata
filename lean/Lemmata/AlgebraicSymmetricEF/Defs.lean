module

public import Lemmata.ExtendedFormulations.Main
public import Lemmata.SmallIndex.Main
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Algebra.Group.Action.Sum
public import Mathlib.Combinatorics.Matroid.Rank.ENat

@[expose] public section

/-!
# Subgroups and permutations for the quadratic lower bounds

The points are `0, …, n - 1`. For `1 ≤ j < n`, the first `j` points are those below `j`. The
quadratic lower bounds for symmetric extensions use, for every `j`, a subgroup of the alternating
group whose orbits are the first `j` points and the remaining points, and an even permutation
that exchanges the last of the first `j` points for the next point. The file also has the
polytopes of the paper: the permutahedron, the cardinality indicating polytope, the Birkhoff
polytope, the polytope of Section 4 and the polytope of the matchings with a given number of
edges.
-/

namespace Lemmata.AlgebraicSymmetricEF

open Equiv Equiv.Perm

variable {n : ℕ}

/-- The subgroup `H` of the alternating group **has the segment orbits** for `j`: its elements
map the first `j` points to the first `j` points, and `H` is transitive on the first `j` points
and on the remaining points. -/
def HasSegmentOrbits (H : Subgroup (alternatingGroup (Fin n))) (j : ℕ) : Prop :=
  (∀ h ∈ H, ∀ i : Fin n, (((h : Perm (Fin n)) i : Fin n) : ℕ) < j ↔ (i : ℕ) < j) ∧
    (∀ i i' : Fin n, (i : ℕ) < j → (i' : ℕ) < j → ∃ h ∈ H, (h : Perm (Fin n)) i = i') ∧
    ∀ i i' : Fin n, j ≤ (i : ℕ) → j ≤ (i' : ℕ) → ∃ h ∈ H, (h : Perm (Fin n)) i = i'

/-- The **segment group** for `j`: the even permutations that map the first `j` points to the
first `j` points. -/
def segmentGroup (n j : ℕ) : Subgroup (alternatingGroup (Fin n)) where
  carrier := {g | ∀ i : Fin n, (((g : Perm (Fin n)) i : Fin n) : ℕ) < j ↔ (i : ℕ) < j}
  one_mem' := fun i => Iff.rfl
  mul_mem' := by
    intro a b ha hb i
    rw [Subgroup.coe_mul, Perm.mul_apply, ha, hb]
  inv_mem' := by
    intro a ha i
    have h1 := ha (((a⁻¹ : alternatingGroup (Fin n)) : Perm (Fin n)) i)
    have h2 : (a : Perm (Fin n)) (((a⁻¹ : alternatingGroup (Fin n)) : Perm (Fin n)) i) = i := by
      simp
    rw [h2] at h1
    exact h1.symm

/-- The even permutation `ζ` is an **exchange** for `j`: the points that `ζ` maps to the first
`j` points are the first `j - 1` points and the point `j`. In the numbering `1, …, n` of the
paper this is `ζ⁻¹ [j] = [j - 1] ∪ {j + 1}`. -/
def IsExchange (ζ : alternatingGroup (Fin n)) (j : ℕ) : Prop :=
  ∀ i : Fin n, (((ζ : Perm (Fin n)) i : Fin n) : ℕ) < j ↔ ((i : ℕ) + 1 < j ∨ (i : ℕ) = j)

/-- The vertex of the permutahedron that belongs to the permutation `σ`: its coordinate `i` is
`σ i + 1`, for the points `0, …, n - 1`. -/
def permVertex (σ : Perm (Fin n)) : Fin n → ℝ := fun i => ((σ i : ℕ) : ℝ) + 1

/-- The **permutahedron**: the convex hull of the vectors that arise from `(1, 2, …, n)` by
permuting the coordinates. -/
def permutahedron (n : ℕ) : Set (Fin n → ℝ) := convexHull ℝ (Set.range (permVertex (n := n)))

/-- The **permutation matrix** of `σ`: the entry in row `r` and column `c` is one if
`σ r = c`, and zero otherwise. -/
def permMatrix (σ : Perm (Fin n)) : Matrix (Fin n) (Fin n) ℝ := fun r c =>
  if σ r = c then 1 else 0

/-- The **Birkhoff polytope**: the convex hull of the permutation matrices. -/
def birkhoff (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  convexHull ℝ (Set.range (permMatrix (n := n)))

/-- The action of the alternating group on matrices by permuting the columns:
`(g • x) r c = x r (g⁻¹ c)`. -/
def colAction (n : ℕ) :
    alternatingGroup (Fin n) →* (Matrix (Fin n) (Fin n) ℝ ≃ᵃ[ℝ] Matrix (Fin n) (Fin n) ℝ) where
  toFun g := (Matrix.reindexLinearEquiv ℝ ℝ (Equiv.refl (Fin n))
    (g : Perm (Fin n))).toAffineEquiv
  map_one' := by
    ext x r c
    rfl
  map_mul' g h := by
    ext x r c
    rfl

/-- The vertex of the cardinality indicating polytope that belongs to the set `S`: the
indicator vector of `S`, followed by the unit vector for the number of elements of `S`. -/
def cardVertex (S : Finset (Fin n)) : (Fin n → ℝ) × (Fin (n + 1) → ℝ) :=
  (fun i => if i ∈ S then 1 else 0, fun m => if (m : ℕ) = S.card then 1 else 0)

/-- The **cardinality indicating polytope**: the convex hull of the vectors `(x, e_{|x|})` for
the 0/1 vectors `x`, where `e_0, …, e_n` are the unit vectors and `|x|` is the number of ones of
`x`. -/
def cardPolytope (n : ℕ) : Set ((Fin n → ℝ) × (Fin (n + 1) → ℝ)) :=
  convexHull ℝ (Set.range (cardVertex (n := n)))

/-- The action on the space of the cardinality indicating polytope: the alternating group
permutes the first `n` coordinates and fixes the remaining ones. -/
def cardAction (n : ℕ) : alternatingGroup (Fin n) →*
    (((Fin n → ℝ) × (Fin (n + 1) → ℝ)) ≃ᵃ[ℝ] ((Fin n → ℝ) × (Fin (n + 1) → ℝ))) :=
  Lemmata.ExtendedFormulations.prodAction
    (Lemmata.ExtendedFormulations.coordAction (alternatingGroup (Fin n)) (Fin n)) 1

/-- The action of the alternating group on the vectors indexed by the pairs of points, through
its action on the points: `(g • x) {a, b} = x {g⁻¹ a, g⁻¹ b}`. This is the action on the space
of the spanning tree polytope. -/
def treeAction (n : ℕ) :
    alternatingGroup (Fin n) →* ((Sym2 (Fin n) → ℝ) ≃ᵃ[ℝ] (Sym2 (Fin n) → ℝ)) :=
  (Lemmata.ExtendedFormulations.edgeAction (Fin n)).comp (alternatingGroup (Fin n)).subtype

/-- The map `μ` is a **matching with** `ℓ` **edges** of the complete graph: an involution with
exactly `2ℓ` points that are not fixed. The edges are the pairs `{v, μ v}` of these points. -/
def IsMatchingOfSize {V : Type*} [Fintype V] [DecidableEq V] (ℓ : ℕ) (μ : V → V) : Prop :=
  (∀ v, μ (μ v) = v) ∧ (Finset.univ.filter fun v => μ v ≠ v).card = 2 * ℓ

/-- The **incidence vector of a matching** given by the map `μ`: the entry of the pair `{u, v}`
is one if `u ≠ v` are partners, and zero otherwise. -/
def matchingVector {V : Type*} [DecidableEq V] (μ : V → V) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun u v => if u ≠ v ∧ μ u = v ∧ μ v = u then (1 : ℝ) else 0, fun u v => by
    have h : (u ≠ v ∧ μ u = v ∧ μ v = u) ↔ (v ≠ u ∧ μ v = u ∧ μ u = v) :=
      ⟨fun h => ⟨h.1.symm, h.2.2, h.2.1⟩, fun h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
    simp only [h]⟩

/-- The `ℓ`**-matching polytope** of the complete graph on `n` vertices: the convex hull of the
incidence vectors of the matchings with exactly `ℓ` edges. -/
def matchingPolytope (n ℓ : ℕ) : Set (Sym2 (Fin n) → ℝ) :=
  convexHull ℝ (matchingVector '' {μ : Fin n → Fin n | IsMatchingOfSize ℓ μ})

/-- The **independent set polytope** of a matroid, by its inequalities: the vectors `x ≥ 0` with
`∑_{e ∈ A} x e ≤ r(A)` for all finite sets `A`, where `r` is the rank function. -/
def matroidPolytope {α : Type*} (M : Matroid α) : Set (α → ℝ) :=
  {x | (∀ e, 0 ≤ x e) ∧ ∀ A : Finset α, ∑ e ∈ A, x e ≤ ((M.eRk (A : Set α)).toNat : ℝ)}

/-- A **weakly symmetric extension** of the set `P`, on whose space the group `G` acts by the
affine maps `η g`: a symmetric extension of `P` for a second group `Gt`, which acts on the space
of `P` through a surjective homomorphism `α` from `Gt` to `G`. -/
def IsWeaklySymmetricExtension {Gt G κ E F : Type*} [Group Gt] [Group G] [MulAction Gt κ]
    [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F] (α : Gt →* G) (P : Set E)
    (L : AffineSubspace ℝ F) (s : κ → F →ᵃ[ℝ] ℝ) (π : F →ᵃ[ℝ] E) (ρ : Gt →* (F ≃ᵃ[ℝ] F))
    (η : G →* (E ≃ᵃ[ℝ] E)) : Prop :=
  Function.Surjective α ∧
    Lemmata.ExtendedFormulations.IsSymmetricExtension Gt P L s π ρ (η.comp α)

/-- The polytope `𝔸_n` of Section 4: the points `x` of the unit cube with
`∑_{i ∈ S} x i + ∑_{i ∉ S} (1 - x i) ≥ 1/2` for all sets `S` of coordinates. -/
def polytopeA (n : ℕ) : Set (Fin n → ℝ) :=
  {x | (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧
    ∀ S : Finset (Fin n), 1 / 2 ≤ ∑ i ∈ S, x i + ∑ i ∈ Sᶜ, (1 - x i)}

end Lemmata.AlgebraicSymmetricEF
