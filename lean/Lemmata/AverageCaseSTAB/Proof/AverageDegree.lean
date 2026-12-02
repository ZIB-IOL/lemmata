module

public import Lemmata.AverageCaseSTAB.Proof.Gadget
public import Lemmata.AverageCaseSTAB.Proof.RandomGraph
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

@[expose] public section

/-!
# The average degree of the induced subgraphs of the gadget

Every edge of the gadget distributes the weight `2 ℓ + 2` to its two ends in such a way that no
vertex receives more than `2 ℓ + 3`: on a path `i = x₀, x₁, …, x_{2ℓ+3} = j` the edge between
`x_m` and `x_{m+1}` gives `m` to `x_m` and `2 ℓ + 2 - m` to `x_{m+1}`. Summing over the edges
inside a set `S` of vertices gives `(2 ℓ + 2) |E(S)| ≤ (2 ℓ + 3) |S|`.
-/

namespace Lemmata.AverageCaseSTAB

open Finset

/-- A sum of one value over the elements with a property that at most one element has. -/
theorem sum_ite_le_of_unique {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P] (v : ℕ)
    (h : ∀ a b, P a → P b → a = b) : ∑ a, (if P a then v else 0) ≤ v := by
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  have h1 : (Finset.univ.filter P).card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb =>
    h a b (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
  calc (Finset.univ.filter P).card * v ≤ 1 * v := Nat.mul_le_mul_right v h1
    _ = v := one_mul v

/-- A sum over the elements with a property that no element has. -/
theorem sum_ite_eq_zero {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P] (v : ℕ)
    (h : ∀ a, ¬P a) : ∑ a, (if P a then v else 0) = 0 :=
  Finset.sum_eq_zero fun a _ => by simp only [h a, ↓reduceIte]

/-- **Charging.** If every edge distributes the weight `a` to its two ends and no vertex
receives more than `b` in total, then `a |E(S)| ≤ b |S|` for every set `S` of vertices. -/
theorem mul_edges_le_of_charge {W : Type*} [Fintype W] (H : SimpleGraph W)
    (c : W → W → ℕ) (a b : ℕ) (hsym : ∀ x y, H.Adj x y → c x y + c y x = a)
    (hrow : ∀ x, ∑ y, c x y ≤ b) (S : Finset W) :
    a * (H.induce (S : Set W)).edgeSet.ncard ≤ b * S.card := by
  classical
  have : Fintype ↥(S : Set W) := Fintype.ofFinite _
  have hcard : Fintype.card ↥(S : Set W) = S.card := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  have h1 := SimpleGraph.sum_degrees_eq_twice_card_edges (H.induce (S : Set W))
  rw [← ncard_edgeSet_eq] at h1
  have hdeg : ∀ x : ↥(S : Set W), (H.induce (S : Set W)).degree x =
      ∑ y : ↥(S : Set W), if H.Adj x y then 1 else 0 := by
    intro x
    rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter,
      Finset.card_filter]
    rfl
  have hT : ∑ x : ↥(S : Set W), ∑ y : ↥(S : Set W), (if H.Adj x y then c x y else 0) =
      ∑ x : ↥(S : Set W), ∑ y : ↥(S : Set W), if H.Adj x y then c y x else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    simp only [H.adj_comm y.1 x.1]
  have h2 : (∑ x : ↥(S : Set W), ∑ y : ↥(S : Set W), if H.Adj x y then c x y else 0) +
      (∑ x : ↥(S : Set W), ∑ y : ↥(S : Set W), if H.Adj x y then c x y else 0) =
      a * (2 * (H.induce (S : Set W)).edgeSet.ncard) := by
    rw [← h1, Finset.mul_sum]
    nth_rewrite 2 [hT]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hdeg, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hxy : H.Adj x y
    · simp only [hxy, ↓reduceIte, mul_one]
      exact hsym x y hxy
    · simp only [hxy, ↓reduceIte, mul_zero, add_zero]
  have h3 : (∑ x : ↥(S : Set W), ∑ y : ↥(S : Set W), if H.Adj x y then c x y else 0) ≤
      b * S.card := by
    calc (∑ x : ↥(S : Set W), ∑ y : ↥(S : Set W), if H.Adj x y then c x y else 0)
        ≤ ∑ x : ↥(S : Set W), ∑ y : ↥(S : Set W), c x y :=
          Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => by
            split_ifs
            · exact le_rfl
            · exact Nat.zero_le _
      _ ≤ ∑ x : ↥(S : Set W), ∑ y : W, c x y := Finset.sum_le_sum fun x _ => by
          have hm : ∑ y ∈ (Finset.univ : Finset ↥(S : Set W)).map
              (Function.Embedding.subtype _), c x y = ∑ y : ↥(S : Set W), c x y :=
            Finset.sum_map _ _ _
          rw [← hm]
          exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      _ ≤ ∑ _x : ↥(S : Set W), b := Finset.sum_le_sum fun x _ => hrow x
      _ = b * S.card := by
          rw [Finset.sum_const, Finset.card_univ, hcard, smul_eq_mul, Nat.mul_comm]
  have h4 : 2 * (a * (H.induce (S : Set W)).edgeSet.ncard) ≤ 2 * (b * S.card) := by
    calc 2 * (a * (H.induce (S : Set W)).edgeSet.ncard)
        = a * (2 * (H.induce (S : Set W)).edgeSet.ncard) := by ring
      _ = _ := h2.symm
      _ ≤ b * S.card + b * S.card := Nat.add_le_add h3 h3
      _ = 2 * (b * S.card) := by ring
  exact Nat.le_of_mul_le_mul_left h4 (by norm_num)

variable {t ℓ : ℕ}

/-- The weight that the vertex `x` receives from the edge between `x` and `y`. A vertex of the
complete graph receives nothing; the vertex at position `s` of a half path receives
`2 ℓ + 2 - s` from the edge towards the start of the half path and `s + 1` from the edge
towards the middle of the path. -/
def charge (t ℓ : ℕ) : GadgetVertex t ℓ → GadgetVertex t ℓ → ℕ
  | .inl _, _ => 0
  | .inr (p, s), .inl i => if p.1.1 = i ∧ (s : ℕ) = 0 then 2 * ℓ + 2 else 0
  | .inr (p, s), .inr (q, r) =>
      (if p = q ∧ (r : ℕ) + 1 = s then 2 * ℓ + 2 - (s : ℕ) else 0) +
        (if p = q ∧ (s : ℕ) + 1 = r then (s : ℕ) + 1 else 0) +
        (if p.swap = q ∧ (s : ℕ) = ℓ ∧ (r : ℕ) = ℓ then ℓ + 1 else 0)

/-- An edge of the gadget distributes the weight `2 ℓ + 2`, for a step along a path. -/
theorem charge_step (x y : GadgetVertex t ℓ) (h : gadgetStep t ℓ x y) :
    charge t ℓ x y + charge t ℓ y x = 2 * ℓ + 2 := by
  rcases x with i | ⟨p, s⟩ <;> rcases y with j | ⟨q, r⟩
  · exact h.elim
  · obtain ⟨h1, h2⟩ : q.1.1 = i ∧ (r : ℕ) = 0 := h
    simp only [charge, h1, h2, and_self, ↓reduceIte, zero_add]
  · exact h.elim
  · have hs := s.2
    have hr := r.2
    rcases (h : (p = q ∧ (s : ℕ) + 1 = r) ∨
      (p.1.1 = q.1.2 ∧ p.1.2 = q.1.1 ∧ (s : ℕ) = ℓ ∧ (r : ℕ) = ℓ)) with ⟨rfl, h1⟩ | ⟨h1, h2, h3, h4⟩
    · have e1 : ¬((r : ℕ) + 1 = s) := by omega
      have e2 : p.swap ≠ p := p.swap_ne
      simp only [charge, true_and, e1, h1, e2, false_and, ↓reduceIte, add_zero, zero_add]
      omega
    · have e1 : p.swap = q := Subtype.ext (Prod.ext h2 h1)
      have e2 : q.swap = p := by rw [← e1, OrdPair.swap_swap]
      have e3 : p ≠ q := fun e => p.swap_ne (e1.trans e.symm)
      have e4 : q ≠ p := fun e => e3 e.symm
      simp only [charge, e1, e2, e3, e4, h3, h4, false_and, and_self, ↓reduceIte,
        add_zero, zero_add]
      omega

/-- An edge of the gadget distributes the weight `2 ℓ + 2`. -/
theorem charge_adj (x y : GadgetVertex t ℓ) (h : (gadget t ℓ).Adj x y) :
    charge t ℓ x y + charge t ℓ y x = 2 * ℓ + 2 := by
  rw [gadget, SimpleGraph.fromRel_adj] at h
  rcases h.2 with h' | h'
  · exact charge_step x y h'
  · rw [Nat.add_comm]
    exact charge_step y x h'

/-- No vertex of the gadget receives more than `2 ℓ + 3`. -/
theorem charge_row (x : GadgetVertex t ℓ) : ∑ y, charge t ℓ x y ≤ 2 * ℓ + 3 := by
  rcases x with i | ⟨p, s⟩
  · simp [charge]
  · have hs := s.2
    rw [Fintype.sum_sum_type]
    simp only [charge, Finset.sum_add_distrib]
    have hF := sum_ite_le_of_unique (fun i : Fin t => p.1.1 = i ∧ (s : ℕ) = 0) (2 * ℓ + 2)
      fun a b ha hb => ha.1.symm.trans hb.1
    have hF' : (s : ℕ) ≠ 0 → ∑ i : Fin t, (if p.1.1 = i ∧ (s : ℕ) = 0 then 2 * ℓ + 2 else 0) = 0 :=
      fun h0 => sum_ite_eq_zero _ _ fun i hi => h0 hi.2
    have hB1 := sum_ite_le_of_unique
      (fun y : OrdPair t × Fin (ℓ + 1) => p = y.1 ∧ (y.2 : ℕ) + 1 = s) (2 * ℓ + 2 - (s : ℕ))
      fun a b ha hb => Prod.ext (ha.1.symm.trans hb.1) (Fin.ext (by omega))
    have hB1' : (s : ℕ) = 0 → ∑ y : OrdPair t × Fin (ℓ + 1),
        (if p = y.1 ∧ (y.2 : ℕ) + 1 = s then 2 * ℓ + 2 - (s : ℕ) else 0) = 0 :=
      fun h0 => sum_ite_eq_zero _ _ fun y hy => by omega
    have hB2 := sum_ite_le_of_unique
      (fun y : OrdPair t × Fin (ℓ + 1) => p = y.1 ∧ (s : ℕ) + 1 = y.2) ((s : ℕ) + 1)
      fun a b ha hb => Prod.ext (ha.1.symm.trans hb.1) (Fin.ext (by omega))
    have hB2' : (s : ℕ) = ℓ → ∑ y : OrdPair t × Fin (ℓ + 1),
        (if p = y.1 ∧ (s : ℕ) + 1 = y.2 then (s : ℕ) + 1 else 0) = 0 :=
      fun h0 => sum_ite_eq_zero _ _ fun y hy => by
        have := y.2.2
        omega
    have hB3 := sum_ite_le_of_unique
      (fun y : OrdPair t × Fin (ℓ + 1) => p.swap = y.1 ∧ (s : ℕ) = ℓ ∧ (y.2 : ℕ) = ℓ) (ℓ + 1)
      fun a b ha hb => Prod.ext (ha.1.symm.trans hb.1) (Fin.ext (by omega))
    have hB3' : (s : ℕ) ≠ ℓ → ∑ y : OrdPair t × Fin (ℓ + 1),
        (if p.swap = y.1 ∧ (s : ℕ) = ℓ ∧ (y.2 : ℕ) = ℓ then ℓ + 1 else 0) = 0 :=
      fun h0 => sum_ite_eq_zero _ _ fun y hy => h0 hy.2.1
    omega

namespace Proof

/-- **Lemma 4.1.** Every induced subgraph of the gadget has average degree at most
`2 + 1 / (ℓ + 1)`. -/
theorem gadget_avgDegree (t ℓ : ℕ) : AvgDegreeLE (gadget t ℓ) (2 + 1 / ((ℓ : ℝ) + 1)) := by
  intro S
  have h := mul_edges_le_of_charge (gadget t ℓ) (charge t ℓ) (2 * ℓ + 2) (2 * ℓ + 3)
    charge_adj charge_row S
  have h' : (2 * (ℓ : ℝ) + 2) *
      (((gadget t ℓ).induce (S : Set (GadgetVertex t ℓ))).edgeSet.ncard : ℝ) ≤
      (2 * (ℓ : ℝ) + 3) * S.card := by exact_mod_cast h
  have hℓ : (0 : ℝ) < (ℓ : ℝ) + 1 := by positivity
  have e : (2 + 1 / ((ℓ : ℝ) + 1)) * S.card = (2 * (ℓ : ℝ) + 3) * S.card / ((ℓ : ℝ) + 1) := by
    field_simp
    ring
  rw [e, le_div_iff₀ hℓ]
  linarith

end Proof

end Lemmata.AverageCaseSTAB
