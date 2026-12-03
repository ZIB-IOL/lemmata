module

public import Lemmata.ApproxLimitsLP.Proof.Dilate
public import Lemmata.CommonInfoUDISJ.Main

@[expose] public section

/-!
# The linear encoding of the maximum clique problem

The objective function `w^G` of a graph `G` on a vertex set `S` takes the value
`|X| - 2 · (number of non-edges inside X)` at the vertex `b bᵀ` of the correlation polytope, where
`X = S ∩ b`. Removing an end of a non-edge increases this value, so the maximum is the clique
number. The inequalities of the graphs without edges are the inequalities of the relaxation of
the correlation polytope, so the outer polyhedron of the encoding lies in the relaxation, and the
lower bound for the dilates of the relaxation applies. The unit box is an approximate extended
formulation with factor `n`.
-/

namespace Lemmata.ApproxLimitsLP

open Lemmata.ExtendedFormulations
open scoped Pointwise

variable {α : Type*}

open Classical in
/-- The indicator of the ordered pairs of distinct non-adjacent vertices. -/
noncomputable def nonEdge (G : SimpleGraph α) (i j : α) : ℝ :=
  if i ≠ j ∧ ¬G.Adj i j then 1 else 0

theorem nonEdge_nonneg (G : SimpleGraph α) (i j : α) : 0 ≤ nonEdge G i j := by
  unfold nonEdge
  split_ifs <;> norm_num

theorem nonEdge_of_ne {G : SimpleGraph α} {i j : α} (hij : i ≠ j) (h : ¬G.Adj i j) :
    nonEdge G i j = 1 := by
  unfold nonEdge
  simp only [hij, h, ne_eq, not_false_eq_true, and_self, ↓reduceIte]

theorem nonEdge_self (G : SimpleGraph α) (i : α) : nonEdge G i i = 0 := by
  unfold nonEdge
  simp

theorem nonEdge_of_adj {G : SimpleGraph α} {i j : α} (h : G.Adj i j) : nonEdge G i j = 0 := by
  unfold nonEdge
  simp [h]

/-- The objective function through the indicator of the non-edges. -/
theorem cliqueValue_eq (S : Finset α) (G : SimpleGraph α) (x : Matrix α α ℝ) :
    cliqueValue S G x = ∑ i ∈ S, x i i - ∑ i ∈ S, ∑ j ∈ S, nonEdge G i j * x i j := by
  unfold cliqueValue nonEdge
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

theorem cliqueValue_smul (S : Finset α) (G : SimpleGraph α) (c : ℝ) (x : Matrix α α ℝ) :
    cliqueValue S G (c • x) = c * cliqueValue S G x := by
  simp only [cliqueValue_eq, Matrix.smul_apply, smul_eq_mul, mul_sub, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem cliqueValue_add (S : Finset α) (G : SimpleGraph α) (x y : Matrix α α ℝ) :
    cliqueValue S G (x + y) = cliqueValue S G x + cliqueValue S G y := by
  simp only [cliqueValue_eq, Matrix.add_apply, mul_add, Finset.sum_add_distrib]
  ring

/-- The number of ordered pairs of distinct non-adjacent vertices of `X`. -/
noncomputable def nonEdgeCount (G : SimpleGraph α) (X : Finset α) : ℝ :=
  ∑ i ∈ X, ∑ j ∈ X, nonEdge G i j

theorem nonEdgeCount_of_isClique {G : SimpleGraph α} {X : Finset α}
    (h : G.IsClique (X : Set α)) : nonEdgeCount G X = 0 := by
  refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => ?_
  by_cases hij : i = j
  · rw [hij]
    exact nonEdge_self G j
  · exact nonEdge_of_adj (h (Finset.mem_coe.mpr hi) (Finset.mem_coe.mpr hj) hij)

theorem cliqueNumOn_bddAbove (S : Finset α) (G : SimpleGraph α) :
    BddAbove {k | ∃ X : Finset α, X ⊆ S ∧ G.IsClique (X : Set α) ∧ X.card = k} := by
  refine ⟨S.card, ?_⟩
  rintro k ⟨X, hXS, -, rfl⟩
  exact Finset.card_le_card hXS

theorem cliqueNumOn_nonempty (S : Finset α) (G : SimpleGraph α) :
    {k | ∃ X : Finset α, X ⊆ S ∧ G.IsClique (X : Set α) ∧ X.card = k}.Nonempty :=
  ⟨0, ∅, Finset.empty_subset S, by simp, rfl⟩

/-- A clique inside `S` has at most the clique number of elements. -/
theorem card_le_cliqueNumOn {S X : Finset α} {G : SimpleGraph α} (hXS : X ⊆ S)
    (hc : G.IsClique (X : Set α)) : X.card ≤ cliqueNumOn S G :=
  le_csSup (cliqueNumOn_bddAbove S G) ⟨X, hXS, hc, rfl⟩

variable [DecidableEq α]

/-- The value of the objective function at a vertex of the correlation polytope. -/
theorem cliqueValue_corPoint (S b : Finset α) (G : SimpleGraph α) :
    cliqueValue S G (corPoint b) = ((S ∩ b).card : ℝ) - nonEdgeCount G (S ∩ b) := by
  rw [cliqueValue_eq, nonEdgeCount]
  congr 1
  · rw [← sum_ite_mem_eq_card_inter]
    exact Finset.sum_congr rfl fun i _ => by simp [corPoint]
  · rw [← Finset.filter_mem_eq_inter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_filter]
    by_cases hi : i ∈ b
    · simp only [hi, ↓reduceIte]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j ∈ b <;> simp [corPoint, hi, hj]
    · simp only [hi, ↓reduceIte]
      exact Finset.sum_eq_zero fun j _ => by simp [corPoint, hi]

/-- Removing an end of a non-edge does not decrease the value, so the value of a set is at most
the clique number. -/
theorem card_sub_nonEdgeCount_le (G : SimpleGraph α) (S : Finset α) :
    ∀ X : Finset α, X ⊆ S → (X.card : ℝ) - nonEdgeCount G X ≤ cliqueNumOn S G := by
  intro X
  induction X using Finset.strongInduction with
  | H X ih =>
    intro hXS
    by_cases hc : G.IsClique (X : Set α)
    · rw [nonEdgeCount_of_isClique hc, sub_zero]
      exact_mod_cast card_le_cliqueNumOn hXS hc
    · rw [SimpleGraph.isClique_iff, Set.Pairwise] at hc
      push Not at hc
      obtain ⟨i, hi, j, hj, hij, hadj⟩ := hc
      have hi' : i ∈ X := Finset.mem_coe.mp hi
      have hj' : j ∈ X := Finset.mem_coe.mp hj
      have hY := ih (X.erase i) (Finset.erase_ssubset hi') ((Finset.erase_subset i X).trans hXS)
      have hcard : (X.card : ℝ) = (X.erase i).card + 1 := by
        rw [Finset.card_erase_of_mem hi']
        have : 1 ≤ X.card := Finset.card_pos.mpr ⟨i, hi'⟩
        push_cast [Nat.cast_sub this]
        ring
      have h1 : ∑ k ∈ X.erase i, ∑ l ∈ X.erase i, nonEdge G k l ≤
          ∑ k ∈ X.erase i, ∑ l ∈ X, nonEdge G k l :=
        Finset.sum_le_sum fun k _ =>
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset i X)
            fun l _ _ => nonEdge_nonneg G k l
      have h2 : 1 ≤ ∑ l ∈ X, nonEdge G i l := by
        rw [← nonEdge_of_ne hij hadj]
        exact Finset.single_le_sum (f := fun l => nonEdge G i l)
          (fun l _ => nonEdge_nonneg G i l) hj'
      have h3 := Finset.add_sum_erase X (fun k => ∑ l ∈ X, nonEdge G k l) hi'
      unfold nonEdgeCount at hY ⊢
      linarith

namespace Proof

/-- **The encoding of the maximum clique problem.** The objective function of a graph `G` on
the vertex set `S` is at most the clique number at every vertex of the correlation polytope, and
it attains the clique number at the vertex of a clique of `G` inside `S`. -/
theorem clique_encoding (S : Finset α) (G : SimpleGraph α) :
    (∀ b : Finset α, cliqueValue S G (corPoint b) ≤ cliqueNumOn S G) ∧
      ∃ b : Finset α, b ⊆ S ∧ G.IsClique (b : Set α) ∧
        cliqueValue S G (corPoint b) = cliqueNumOn S G := by
  refine ⟨fun b => ?_, ?_⟩
  · rw [cliqueValue_corPoint]
    exact card_sub_nonEdgeCount_le G S _ Finset.inter_subset_left
  · obtain ⟨X, hXS, hXc, hcard⟩ :=
      Nat.sSup_mem (cliqueNumOn_nonempty S G) (cliqueNumOn_bddAbove S G)
    refine ⟨X, hXS, hXc, ?_⟩
    rw [cliqueValue_corPoint, Finset.inter_eq_right.mpr hXS, nonEdgeCount_of_isClique hXc,
      sub_zero, hcard]
    rfl

end Proof

omit [DecidableEq α] in
/-- The outer polyhedron of the encoding is convex. -/
theorem convex_cliqueOuter : Convex ℝ (cliqueOuter α) := by
  intro x hx y hy s t hs ht hst
  refine ⟨fun S G => ?_, fun i j hij => ?_⟩
  · rw [cliqueValue_add, cliqueValue_smul, cliqueValue_smul]
    have h1 := mul_le_mul_of_nonneg_left (hx.1 S G) hs
    have h2 := mul_le_mul_of_nonneg_left (hy.1 S G) ht
    have h3 : s * (cliqueNumOn S G : ℝ) + t * (cliqueNumOn S G : ℝ) = cliqueNumOn S G := by
      rw [← add_mul, hst, one_mul]
    linarith
  · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg hs (hx.2 i j hij)) (mul_nonneg ht (hy.2 i j hij))

/-- The correlation polytope lies in the outer polyhedron of the encoding. -/
theorem corPolytope_subset_cliqueOuter : corPolytope α ⊆ cliqueOuter α := by
  refine convexHull_min ?_ convex_cliqueOuter
  rintro _ ⟨b, rfl⟩
  refine ⟨fun S G => (Proof.clique_encoding S G).1 b, fun i j _ => ?_⟩
  unfold corPoint
  split_ifs <;> norm_num

/-- The objective function of the graph without edges on the vertex set `a`. -/
theorem cliqueValue_bot (a : Finset α) (x : Matrix α α ℝ) :
    cliqueValue a ⊥ x = 2 * ∑ i ∈ a, x i i - ∑ i ∈ a, ∑ j ∈ a, x i j := by
  rw [cliqueValue_eq]
  have e : ∀ i ∈ a, ∑ j ∈ a, nonEdge (⊥ : SimpleGraph α) i j * x i j =
      ∑ j ∈ a, x i j - x i i := by
    intro i hi
    rw [← Finset.add_sum_erase a _ hi, ← Finset.add_sum_erase a (fun j => x i j) hi,
      nonEdge_self, zero_mul, zero_add, add_sub_cancel_left]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [nonEdge_of_ne (Finset.ne_of_mem_erase hj).symm (by simp), one_mul]
  rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib]
  ring

omit [DecidableEq α] in
/-- A graph without edges has clique number at most one. -/
theorem cliqueNumOn_bot_le (a : Finset α) : cliqueNumOn a (⊥ : SimpleGraph α) ≤ 1 := by
  refine csSup_le (cliqueNumOn_nonempty a ⊥) ?_
  rintro k ⟨X, -, hX, rfl⟩
  rw [SimpleGraph.isClique_bot_iff] at hX
  exact Finset.card_le_one.mpr fun i hi j hj => hX (Finset.mem_coe.mpr hi) (Finset.mem_coe.mpr hj)

namespace Proof

/-- **The outer polyhedron lies in the relaxation of the correlation polytope.** -/
theorem cliqueOuter_subset : cliqueOuter α ⊆ corRelaxation α := by
  intro x hx a
  have h1 := hx.1 a ⊥
  rw [cliqueValue_bot] at h1
  have h2 : (cliqueNumOn a (⊥ : SimpleGraph α) : ℝ) ≤ 1 := by
    exact_mod_cast cliqueNumOn_bot_le a
  linarith

variable [Fintype α]

/-- The lower bound of the entry `common-information-unique-disjointness` for the dilates of the
relaxation of the correlation polytope, in the form with a size `r`: if a polyhedron between the
correlation polytope and the dilate by `ρ ≥ 1` of its relaxation has an extension with `r`
inequalities, then `2 ^ (n / (8 ρ)) ≤ r + 1`. -/
theorem xcPair_cor_dilate (ρ : ℝ) (hρ : 1 ≤ ρ) (r : ℕ)
    (h : xcPair (corPolytope α) (ρ • corRelaxation α) ≤ r) :
    (2 : ℝ) ^ ((Fintype.card α : ℝ) / (8 * ρ)) ≤ r + 1 :=
  le_of_not_gt fun hlt =>
    absurd h (not_le.mpr (Lemmata.CommonInfoUDISJ.xc_cor_dilate ρ hρ r hlt))

/-- **Lower bound for the maximum clique problem.** For `ρ ≥ 1`, every polyhedron between the
correlation polytope and the dilate by `ρ` of the outer polyhedron of the encoding has extension
complexity at least `2 ^ (n / (8 ρ)) - 1`. -/
theorem xcPair_clique (ρ : ℝ) (hρ : 1 ≤ ρ) (r : ℕ)
    (h : xcPair (corPolytope α) (ρ • cliqueOuter α) ≤ r) :
    (2 : ℝ) ^ ((Fintype.card α : ℝ) / (8 * ρ)) ≤ r + 1 :=
  xcPair_cor_dilate ρ hρ r
    ((xcPair_mono_right (Set.smul_set_mono cliqueOuter_subset)).trans h)

end Proof

section Box

omit [DecidableEq α] in
/-- The unit box is convex. -/
theorem convex_unitBox : Convex ℝ (unitBox α) := by
  intro x hx y hy s t hs ht hst i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  refine ⟨add_nonneg (mul_nonneg hs (hx i j).1) (mul_nonneg ht (hy i j).1), ?_⟩
  have h1 := mul_le_mul_of_nonneg_left (hx i j).2 hs
  have h2 := mul_le_mul_of_nonneg_left (hy i j).2 ht
  linarith

/-- The correlation polytope lies in the unit box. -/
theorem corPolytope_subset_unitBox : corPolytope α ⊆ unitBox α := by
  refine convexHull_min ?_ convex_unitBox
  rintro _ ⟨b, rfl⟩ i j
  unfold corPoint
  split_ifs <;> norm_num

/-- The slack functions of the inequalities `0 ≤ x i j` and `x i j ≤ 1` of the unit box. -/
def boxSlack (p : (α × α) ⊕ (α × α)) : Matrix α α ℝ →ᵃ[ℝ] ℝ :=
  p.elim (fun q => (Matrix.entryLinearMap ℝ ℝ q.1 q.2).toAffineMap)
    fun q => AffineMap.const ℝ (Matrix α α ℝ) 1 - (Matrix.entryLinearMap ℝ ℝ q.1 q.2).toAffineMap

omit [DecidableEq α] in
theorem unitBox_eq : unitBox α = {x | ∀ p, 0 ≤ boxSlack p x} := by
  ext x
  simp only [unitBox, Set.mem_ofPred_eq, boxSlack, Sum.forall, Prod.forall, Sum.elim_inl,
    Sum.elim_inr, LinearMap.coe_toAffineMap, Matrix.entryLinearMap_apply, AffineMap.coe_sub,
    Pi.sub_apply, AffineMap.const_apply, sub_nonneg]
  exact ⟨fun h => ⟨fun i j => (h i j).1, fun i j => (h i j).2⟩,
    fun h i j => ⟨h.1 i j, h.2 i j⟩⟩

variable [Fintype α]

omit [DecidableEq α] in
/-- The unit box has `2 n²` inequalities. -/
theorem xc_unitBox : xc (unitBox α) ≤ 2 * (Fintype.card α : ℕ∞) ^ 2 := by
  rw [unitBox_eq]
  have h := xc_polyhedron (boxSlack (α := α))
  rw [Fintype.card_sum, Fintype.card_prod] at h
  have e : ((Fintype.card α * Fintype.card α + Fintype.card α * Fintype.card α : ℕ) : ℕ∞) =
      2 * (Fintype.card α : ℕ∞) ^ 2 := by
    push_cast
    ring
  rwa [e] at h

omit [DecidableEq α] in
/-- The unit box lies in the dilate by `n` of the outer polyhedron of the encoding. -/
theorem unitBox_subset_smul_cliqueOuter [Nonempty α] :
    unitBox α ⊆ (Fintype.card α : ℝ) • cliqueOuter α := by
  classical
  intro x hx
  have hn : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hn.ne']
  refine ⟨fun S G => ?_, fun i j _ => ?_⟩
  · rw [cliqueValue_smul, inv_mul_le_iff₀ hn]
    have h1 : cliqueValue S G x ≤ S.card := by
      rw [cliqueValue_eq]
      have h2 : ∑ i ∈ S, x i i ≤ S.card := by
        have := Finset.sum_le_sum fun i (_ : i ∈ S) => (hx i i).2
        simpa using this
      have h3 : 0 ≤ ∑ i ∈ S, ∑ j ∈ S, nonEdge G i j * x i j :=
        Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
          mul_nonneg (nonEdge_nonneg G i j) (hx i j).1
      linarith
    have h4 : (S.card : ℝ) ≤ Fintype.card α * cliqueNumOn S G := by
      rcases S.eq_empty_or_nonempty with hS | ⟨i, hi⟩
      · rw [hS, Finset.card_empty, Nat.cast_zero]
        positivity
      · have h5 : 1 ≤ cliqueNumOn S G := by
          have := card_le_cliqueNumOn (G := G) (Finset.singleton_subset_iff.mpr hi) (by simp)
          simpa using this
        have h6 : (S.card : ℝ) ≤ Fintype.card α := by exact_mod_cast Finset.card_le_univ S
        have h7 : (1 : ℝ) ≤ cliqueNumOn S G := by exact_mod_cast h5
        nlinarith
    linarith
  · simp only [Matrix.smul_apply, smul_eq_mul]
    exact mul_nonneg (inv_pos.mpr hn).le (hx i j).1

end Box

end Lemmata.ApproxLimitsLP
