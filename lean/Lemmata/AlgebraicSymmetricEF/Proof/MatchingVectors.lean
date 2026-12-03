module

public import Lemmata.AlgebraicSymmetricEF.Defs

@[expose] public section

/-!
# Matchings and their incidence vectors

The matchings with `ℓ` edges are permuted by the permutations of the vertices, and their
incidence vectors are permuted accordingly. A perfect matching of a set of `2ℓ` vertices is a
matching with `ℓ` edges, and a matching with `ℓ` edges that fixes the vertices outside such a set
is a perfect matching of the set. Two linear functionals count the edges of a matching between
two sets of vertices and its edges at the vertices outside a set.
-/

namespace Lemmata.AlgebraicSymmetricEF.Proof

open Lemmata.ExtendedFormulations Equiv

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
theorem matchingVector_mk (μ : V → V) (u v : V) :
    matchingVector μ s(u, v) = if u ≠ v ∧ μ u = v ∧ μ v = u then 1 else 0 := rfl

/-- The points moved by a transported map are the images of the moved points. -/
theorem filter_conjMap_ne (σ : Perm V) (μ : V → V) :
    (Finset.univ.filter fun v => conjMap σ μ v ≠ v) =
      (Finset.univ.filter fun v => μ v ≠ v).map σ.toEmbedding := by
  ext x
  rw [Finset.mem_filter, Finset.mem_map]
  constructor
  · rintro ⟨-, h⟩
    refine ⟨σ.symm x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun e => h ?_⟩,
      σ.apply_symm_apply x⟩
    rw [conjMap_apply, e, σ.apply_symm_apply]
  · rintro ⟨y, hy, rfl⟩
    refine ⟨Finset.mem_univ _, fun e => (Finset.mem_filter.mp hy).2 ?_⟩
    have e' : σ (μ (σ.symm (σ y))) = σ y := e
    rw [σ.symm_apply_apply] at e'
    exact σ.injective e'

theorem isMatchingOfSize_conjMap {ℓ : ℕ} {μ : V → V} (h : IsMatchingOfSize ℓ μ) (σ : Perm V) :
    IsMatchingOfSize ℓ (conjMap σ μ) :=
  ⟨fun v => by simp [h.1], by rw [filter_conjMap_ne, Finset.card_map, h.2]⟩

omit [Fintype V] in
/-- The incidence vector of a transported matching. -/
theorem matchingVector_conjMap (σ : Perm V) (μ : V → V) :
    matchingVector (conjMap σ μ) = edgeRelabel σ (matchingVector μ) := by
  funext e
  induction e using Sym2.inductionOn with
  | _ u v =>
    change matchingVector (conjMap σ μ) s(u, v) = matchingVector μ (Sym2.map σ.symm s(u, v))
    rw [Sym2.map_mk, matchingVector_mk, matchingVector_mk]
    have h : (u ≠ v ∧ conjMap σ μ u = v ∧ conjMap σ μ v = u) ↔
        (σ.symm u ≠ σ.symm v ∧ μ (σ.symm u) = σ.symm v ∧ μ (σ.symm v) = σ.symm u) := by
      simp only [conjMap_apply]
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨fun e => h1 (σ.symm.injective e), by rw [← h2, σ.symm_apply_apply],
          by rw [← h3, σ.symm_apply_apply]⟩
      · rintro ⟨h1, h2, h3⟩
        exact ⟨fun e => h1 (by rw [e]), by rw [h2, σ.apply_symm_apply],
          by rw [h3, σ.apply_symm_apply]⟩
    simp only [h]

/-! ### Perfect matchings of a set as matchings with a given number of edges -/

/-- A perfect matching of a set of `2ℓ` vertices is a matching with `ℓ` edges. -/
theorem isMatchingOfSize_of_perfect {U : Finset V} {ℓ : ℕ} {μ : V → V}
    (h : IsPerfectMatchingOn U μ) (hU : U.card = 2 * ℓ) : IsMatchingOfSize ℓ μ := by
  refine ⟨h.1, ?_⟩
  have e : (Finset.univ.filter fun v => μ v ≠ v) = U := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hv => by_contra fun hvU => hv (h.2.2 v hvU), fun hv => (h.2.1 v hv).2⟩
  rw [e, hU]

/-- A matching with `ℓ` edges that fixes the vertices outside a set of `2ℓ` vertices is a
perfect matching of the set. -/
theorem isPerfectMatchingOn_of_fixed {U : Finset V} {ℓ : ℕ} {μ : V → V}
    (h : IsMatchingOfSize ℓ μ) (hU : U.card = 2 * ℓ) (hfix : ∀ v, v ∉ U → μ v = v) :
    IsPerfectMatchingOn U μ := by
  have hsub : (Finset.univ.filter fun v => μ v ≠ v) ⊆ U := by
    intro v hv
    rw [Finset.mem_filter] at hv
    exact by_contra fun hvU => hv.2 (hfix v hvU)
  have e : (Finset.univ.filter fun v => μ v ≠ v) = U :=
    Finset.eq_of_subset_of_card_le hsub (by rw [h.2, hU])
  have hmoved : ∀ v, v ∈ U ↔ μ v ≠ v := fun v => by
    rw [← e]
    simp
  refine ⟨h.1, fun v hv => ⟨?_, (hmoved v).mp hv⟩, hfix⟩
  rw [hmoved (μ v), h.1]
  exact fun e' => (hmoved v).mp hv e'.symm

/-! ### Two linear functionals -/

/-- The sum of the entries of the pairs with one vertex in `A` and the other in `B`. -/
def crossSum (A B : Finset V) (y : Sym2 V → ℝ) : ℝ := ∑ a ∈ A, ∑ b ∈ B, y s(a, b)

/-- The sum of the entries of the pairs `{u, v}` over the vertices `u` outside `U` and all
vertices `v`. -/
def outSum (U : Finset V) (y : Sym2 V → ℝ) : ℝ := ∑ u ∈ Uᶜ, ∑ v, y s(u, v)

omit [Fintype V] in
/-- The partner of `u` is the only vertex `v` with a nonzero entry at `{u, v}`. -/
theorem sum_matchingVector {μ : V → V} (hμ : ∀ v, μ (μ v) = v) (u : V) (S : Finset V) :
    ∑ v ∈ S, matchingVector μ s(u, v) = if μ u ∈ S ∧ μ u ≠ u then 1 else 0 := by
  have hterm : ∀ v ∈ S, matchingVector μ s(u, v) = if μ u = v then (if μ u ≠ u then 1 else 0)
      else 0 := by
    intro v _
    rw [matchingVector_mk]
    by_cases h : μ u = v
    · have h2 : μ v = u := by rw [← h, hμ]
      have h3 : u ≠ v ↔ μ u ≠ u := by rw [h]; exact ne_comm
      simp only [h, h2, h3, and_self, and_true, ↓reduceIte]
    · simp [h]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq]
  by_cases h1 : μ u ∈ S <;> by_cases h2 : μ u = u <;> simp [h1, h2]

omit [Fintype V] in
/-- The edges of a perfect matching of `A ∪ B` between `A` and `B`. -/
theorem crossSum_matchingVector {A B : Finset V} (hAB : Disjoint A B) {μ : V → V}
    (h : IsPerfectMatchingOn (A ∪ B) μ) :
    crossSum A B (matchingVector μ) = crossing μ A := by
  unfold crossSum crossing
  rw [Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [sum_matchingVector h.1 a B]
  have hne : μ a ≠ a := (h.2.1 a (Finset.mem_union_left B ha)).2
  have h1 := (h.2.1 a (Finset.mem_union_left B ha)).1
  rw [Finset.mem_union] at h1
  by_cases hB : μ a ∈ B
  · have hA : μ a ∉ A := fun hA => Finset.disjoint_left.mp hAB hA hB
    simp [hB, hA, hne]
  · have hA : μ a ∈ A := h1.resolve_right hB
    simp [hB, hA]

/-- A perfect matching of `U` has no edges at the vertices outside `U`. -/
theorem outSum_matchingVector {U : Finset V} {μ : V → V} (h : IsPerfectMatchingOn U μ) :
    outSum U (matchingVector μ) = 0 := by
  unfold outSum
  refine Finset.sum_eq_zero fun u hu => ?_
  rw [sum_matchingVector h.1 u Finset.univ]
  have hfix : μ u = u := h.2.2 u (Finset.mem_compl.mp hu)
  simp [hfix]

/-- **A valid inequality.** Let `A` and `B` be disjoint sets of vertices with `|A|` odd and
`|A| + |B| = 2ℓ`. Every matching with `ℓ` edges has an edge between `A` and `B` or an edge at a
vertex outside `A ∪ B`. -/
theorem one_le_crossSum_add_outSum {A B : Finset V} (hAB : Disjoint A B) (hA : Odd A.card)
    {ℓ : ℕ} (hcard : A.card + B.card = 2 * ℓ) {μ : V → V} (h : IsMatchingOfSize ℓ μ) :
    1 ≤ crossSum A B (matchingVector μ) + outSum (A ∪ B) (matchingVector μ) := by
  have hout : 0 ≤ outSum (A ∪ B) (matchingVector μ) := by
    unfold outSum
    refine Finset.sum_nonneg fun u _ => ?_
    rw [sum_matchingVector h.1 u Finset.univ]
    split_ifs <;> norm_num
  have hcross : 0 ≤ crossSum A B (matchingVector μ) := by
    unfold crossSum
    refine Finset.sum_nonneg fun a _ => ?_
    rw [sum_matchingVector h.1 a B]
    split_ifs <;> norm_num
  by_cases hfix : ∀ v, v ∉ A ∪ B → μ v = v
  · have hU : (A ∪ B).card = 2 * ℓ := by rw [Finset.card_union_of_disjoint hAB, hcard]
    have hpm := isPerfectMatchingOn_of_fixed h hU hfix
    rw [crossSum_matchingVector hAB hpm, outSum_matchingVector hpm, add_zero]
    have h1 : 1 ≤ crossing μ A :=
      ((hpm.odd_crossing_iff Finset.subset_union_left).mpr hA).pos
    exact_mod_cast h1
  · push Not at hfix
    obtain ⟨u, hu, hne⟩ := hfix
    have h1 : (1 : ℝ) ≤ outSum (A ∪ B) (matchingVector μ) := by
      unfold outSum
      have h2 : ∑ v, matchingVector μ s(u, v) = 1 := by
        rw [sum_matchingVector h.1 u Finset.univ]
        simp [hne]
      rw [← h2]
      exact Finset.single_le_sum (f := fun u => ∑ v, matchingVector μ s(u, v))
        (fun u _ => by
          rw [sum_matchingVector h.1 u Finset.univ]
          split_ifs <;> norm_num) (Finset.mem_compl.mpr hu)
    linarith

end Lemmata.AlgebraicSymmetricEF.Proof
