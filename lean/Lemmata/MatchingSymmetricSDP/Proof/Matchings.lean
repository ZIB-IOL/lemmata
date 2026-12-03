module

public import Lemmata.MatchingSymmetricSDP.Proof.Derivations

@[expose] public section

/-!
# Perfect matchings of a clique

Perfect matchings of the complete graph on a set `S` of vertices, as maps on all vertices. A
perfect matching of `S` and an edge outside `S` form a perfect matching of the larger clique, a
clique with an even number of vertices has a perfect matching, and the permutations of the clique
permute its perfect matchings. The value of a polynomial at a matching depends only on the
variables that occur in it.
-/

namespace Lemmata.MatchingSymmetricSDP

open Lemmata.ExtendedFormulations MvPolynomial Equiv

variable {V : Type*} [DecidableEq V]

/-- On the edges inside `S`, the point of a matching does not change when an edge outside `S`
is added. -/
theorem edgeIndicator_addEdge {S : Finset V} {a b : V} (ha : a ∉ S) (hb : b ∉ S) (ν : V → V)
    {e : Edge V} (he : e ∈ edgesIn S) :
    edgeIndicator (addEdge a b ν) e = edgeIndicator ν e := by
  obtain ⟨x, y, hxy, rfl⟩ := Edge.exists_eq e
  have hx : x ∈ S := he x (Sym2.mem_mk_left x y)
  have hy : y ∈ S := he y (Sym2.mem_mk_right x y)
  change (if addEdge a b ν x = y ∧ addEdge a b ν y = x then (1 : ℝ) else 0) =
    if ν x = y ∧ ν y = x then 1 else 0
  have hxa : x ≠ a := fun e => ha (e ▸ hx)
  have hxb : x ≠ b := fun e => hb (e ▸ hx)
  have hya : y ≠ a := fun e => ha (e ▸ hy)
  have hyb : y ≠ b := fun e => hb (e ▸ hy)
  rw [addEdge_of_ne ν hxa hxb, addEdge_of_ne ν hya hyb]

/-- The value of a polynomial in the variables of `S` at a matching with an added edge outside
`S`. -/
theorem eval_addEdge {S : Finset V} {a b : V} (ha : a ∉ S) (hb : b ∉ S) (ν : V → V)
    {p : MvPolynomial (Edge V) ℝ} (hp : p ∈ supported ℝ (edgesIn S)) :
    eval (edgeIndicator (addEdge a b ν)) p = eval (edgeIndicator ν) p :=
  eval_congr_of_supported hp fun _ he => edgeIndicator_addEdge ha hb ν he

/-! ### Permutations of the clique -/

/-- The value of a moved polynomial at a matching is the value of the polynomial at the moved
matching. -/
theorem eval_permPoly (σ : Perm V) (μ : V → V) (F : MvPolynomial (Edge V) ℝ) :
    eval (edgeIndicator μ) (permPoly σ F) =
      eval (edgeIndicator fun v => σ.symm (μ (σ v))) F := by
  rw [permPoly, eval_rename]
  refine congrArg (fun g => eval g F) (funext fun e => ?_)
  obtain ⟨x, y, hxy, rfl⟩ := Edge.exists_eq e
  change (if μ (σ x) = σ y ∧ μ (σ y) = σ x then (1 : ℝ) else 0) =
    if σ.symm (μ (σ x)) = y ∧ σ.symm (μ (σ y)) = x then 1 else 0
  simp only [symm_apply_eq]

omit [DecidableEq V] in
/-- A permutation that preserves `S` maps the polynomials in the variables of `S` to
themselves. -/
theorem permPoly_mem_supported {S : Finset V} {σ : Perm V} (hσ : ∀ v ∈ S, σ v ∈ S)
    {F : MvPolynomial (Edge V) ℝ} (hF : F ∈ supported ℝ (edgesIn S)) :
    permPoly σ F ∈ supported ℝ (edgesIn S) := by
  rw [mem_supported] at hF ⊢
  intro e he
  obtain ⟨e', he', rfl⟩ := mem_vars_rename _ _ he
  intro x hx
  obtain ⟨y, hy, rfl⟩ := Sym2.mem_map.mp hx
  exact hσ y (hF he' y hy)

end Lemmata.MatchingSymmetricSDP
