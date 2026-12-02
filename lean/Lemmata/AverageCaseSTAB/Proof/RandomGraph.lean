module

public import Lemmata.AverageCaseSTAB.Defs
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs

@[expose] public section

/-!
# The binomial random graph as a finite sum

For a finite vertex set, the binomial random graph gives the graph `G` the probability
`p ^ |E(G)| * (1 - p) ^ (C(n, 2) - |E(G)|)`. This file works with these weights directly. The
main tool is the probability of a cylinder: the graphs that contain a given graph `P` and are
edge-disjoint from a given graph `Q` have total weight `p ^ |E(P)| * (1 - p) ^ |E(Q)|`.
-/

namespace Lemmata.AverageCaseSTAB

open Finset

variable {V : Type*} [Fintype V]

/-- The probability of a graph in the binomial random graph with edge probability `p`. -/
noncomputable def graphWeight (p : ℝ) (G : SimpleGraph V) : ℝ :=
  p ^ G.edgeSet.ncard * (1 - p) ^ ((Fintype.card V).choose 2 - G.edgeSet.ncard)

theorem graphWeight_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (G : SimpleGraph V) :
    0 ≤ graphWeight p G :=
  mul_nonneg (pow_nonneg h0 _) (pow_nonneg (sub_nonneg.mpr h1) _)

/-! ### Numbers of edges -/

/-- The number of edges of the union of two edge-disjoint graphs. -/
theorem ncard_edgeSet_sup {G₁ G₂ : SimpleGraph V} (h : Disjoint G₁ G₂) :
    (G₁ ⊔ G₂).edgeSet.ncard = G₁.edgeSet.ncard + G₂.edgeSet.ncard := by
  rw [SimpleGraph.edgeSet_sup]
  exact Set.ncard_union_eq (SimpleGraph.disjoint_edgeSet.mpr h) (Set.toFinite _) (Set.toFinite _)

/-- A subgraph has at most as many edges. -/
theorem ncard_edgeSet_mono {G₁ G₂ : SimpleGraph V} (h : G₁ ≤ G₂) :
    G₁.edgeSet.ncard ≤ G₂.edgeSet.ncard :=
  Set.ncard_le_ncard (SimpleGraph.edgeSet_subset_edgeSet.mpr h) (Set.toFinite _)

omit [Fintype V] in
/-- The number of edges, with the finite set of edges. -/
theorem ncard_edgeSet_eq (G : SimpleGraph V) [Fintype G.edgeSet] :
    G.edgeSet.ncard = G.edgeFinset.card :=
  Set.ncard_eq_toFinset_card' _

omit [Fintype V] in
/-- Membership in the finite set of edges, for any way of enumerating the edges. -/
theorem mem_edgeFinset_of (G : SimpleGraph V) (inst : Fintype G.edgeSet) (x : Sym2 V) :
    x ∈ @SimpleGraph.edgeFinset V G inst ↔ x ∈ G.edgeSet :=
  @Set.mem_toFinset _ _ inst _

variable [DecidableEq V]

/-- The number of edges of the complete graph. -/
theorem ncard_edgeSet_top :
    (⊤ : SimpleGraph V).edgeSet.ncard = (Fintype.card V).choose 2 := by
  rw [ncard_edgeSet_eq]
  exact SimpleGraph.card_edgeFinset_top_eq_card_choose_two

/-- A graph and its complement have `C(n, 2)` edges together. -/
theorem ncard_edgeSet_add_compl (G : SimpleGraph V) :
    G.edgeSet.ncard + Gᶜ.edgeSet.ncard = (Fintype.card V).choose 2 := by
  rw [← ncard_edgeSet_sup disjoint_compl_right, sup_compl_eq_top, ncard_edgeSet_top]

/-- A graph has at most `C(n, 2)` edges. -/
theorem ncard_edgeSet_le (G : SimpleGraph V) :
    G.edgeSet.ncard ≤ (Fintype.card V).choose 2 := by
  rw [← ncard_edgeSet_top (V := V)]
  exact ncard_edgeSet_mono le_top

/-! ### Sums over graphs -/

open Classical in
/-- The binomial theorem for the subgraphs of a graph. -/
theorem sum_subgraphs (R : SimpleGraph V) (a b : ℝ) :
    ∑ F with F ≤ R, a ^ F.edgeSet.ncard * b ^ (R.edgeSet.ncard - F.edgeSet.ncard) =
      (a + b) ^ R.edgeSet.ncard := by
  have h := Finset.sum_pow_mul_eq_add_pow a b R.edgeFinset
  rw [← ncard_edgeSet_eq R] at h
  rw [← h]
  refine Finset.sum_bij' (fun F _ => F.edgeFinset)
    (fun s _ => SimpleGraph.fromEdgeSet (s : Set (Sym2 V))) (fun F hF => ?_) (fun s hs => ?_)
    (fun F _ => ?_) (fun s hs => ?_) (fun F _ => ?_)
  · rw [Finset.mem_powerset]
    exact SimpleGraph.edgeFinset_subset_edgeFinset.mpr (Finset.mem_filter.mp hF).2
  · rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun u w huw => ?_⟩
    rw [SimpleGraph.fromEdgeSet_adj] at huw
    have := Finset.mem_powerset.mp hs huw.1
    rwa [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at this
  · simp only [SimpleGraph.coe_edgeFinset]
    exact SimpleGraph.fromEdgeSet_edgeSet F
  · have hsub := Finset.mem_powerset.mp hs
    ext x
    refine (mem_edgeFinset_of _ _ _).trans ?_
    rw [SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff]
    refine ⟨fun hx => hx.1, fun hx => ⟨hx, fun hd => ?_⟩⟩
    have := hsub hx
    rw [SimpleGraph.mem_edgeFinset] at this
    exact SimpleGraph.not_isDiag_of_mem_edgeSet _ this hd
  · rw [ncard_edgeSet_eq F]

open Classical in
/-- **The probability of a cylinder.** The graphs that contain `P` and are edge-disjoint from
`Q` have total weight `p ^ |E(P)| * (1 - p) ^ |E(Q)|`. -/
theorem sum_cylinder (p : ℝ) {P Q : SimpleGraph V} (h : Disjoint P Q) :
    ∑ G with P ≤ G ∧ Disjoint Q G, graphWeight p G =
      p ^ P.edgeSet.ncard * (1 - p) ^ Q.edgeSet.ncard := by
  have hR := sum_subgraphs (P ⊔ Q)ᶜ p (1 - p)
  rw [add_sub_cancel, one_pow] at hR
  have hN : P.edgeSet.ncard + Q.edgeSet.ncard + (P ⊔ Q)ᶜ.edgeSet.ncard =
      (Fintype.card V).choose 2 := by
    rw [← ncard_edgeSet_sup h]
    exact ncard_edgeSet_add_compl _
  refine Eq.trans ?_ ((Finset.mul_sum _ _ _).symm.trans
    (by rw [hR, mul_one] : p ^ P.edgeSet.ncard * (1 - p) ^ Q.edgeSet.ncard *
      ∑ F with F ≤ (P ⊔ Q)ᶜ, p ^ F.edgeSet.ncard *
        (1 - p) ^ ((P ⊔ Q)ᶜ.edgeSet.ncard - F.edgeSet.ncard) =
      p ^ P.edgeSet.ncard * (1 - p) ^ Q.edgeSet.ncard))
  refine Finset.sum_bij' (fun G _ => G \ P) (fun F _ => F ⊔ P) (fun G hG => ?_) (fun F hF => ?_)
    (fun G hG => ?_) (fun F hF => ?_) (fun G hG => ?_)
  · obtain ⟨-, -, hQG⟩ := Finset.mem_filter.mp hG
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, le_compl_iff_disjoint_right.mpr ?_⟩
    exact Disjoint.sup_right disjoint_sdiff_self_left (hQG.symm.mono_left sdiff_le)
  · have hF' := le_compl_iff_disjoint_right.mp (Finset.mem_filter.mp hF).2
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, le_sup_right,
      Disjoint.sup_right (hF'.mono_right le_sup_right).symm h.symm⟩
  · exact sdiff_sup_cancel (Finset.mem_filter.mp hG).2.1
  · have hF' := le_compl_iff_disjoint_right.mp (Finset.mem_filter.mp hF).2
    exact (hF'.mono_right le_sup_left).sup_sdiff_cancel_right
  · obtain ⟨-, hPG, hQG⟩ := Finset.mem_filter.mp hG
    have hle : G \ P ≤ (P ⊔ Q)ᶜ := le_compl_iff_disjoint_right.mpr
      (Disjoint.sup_right disjoint_sdiff_self_left (hQG.symm.mono_left sdiff_le))
    have h1 : G.edgeSet.ncard = (G \ P).edgeSet.ncard + P.edgeSet.ncard := by
      rw [← ncard_edgeSet_sup disjoint_sdiff_self_left, sdiff_sup_cancel hPG]
    have h2 := ncard_edgeSet_mono hle
    have h3 : (Fintype.card V).choose 2 - G.edgeSet.ncard =
        Q.edgeSet.ncard + ((P ⊔ Q)ᶜ.edgeSet.ncard - (G \ P).edgeSet.ncard) := by omega
    rw [graphWeight, h3, h1, pow_add, pow_add]
    ring

/-- The weights of all graphs sum to one. -/
theorem sum_graphWeight (p : ℝ) : ∑ G : SimpleGraph V, graphWeight p G = 1 := by
  classical
  have h := sum_cylinder p (disjoint_bot_left (a := (⊥ : SimpleGraph V)))
  rw [SimpleGraph.edgeSet_bot, Set.ncard_empty, pow_zero, pow_zero, mul_one] at h
  rw [← h]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext G
  simp

/-! ### The measure -/

omit [DecidableEq V] in
/-- The probability of a single graph. -/
theorem binomialRandom_real_singleton (p : unitInterval) (G : SimpleGraph V) :
    (SimpleGraph.binomialRandom V p).real {G} = graphWeight (p : ℝ) G := by
  rw [MeasureTheory.measureReal_def, SimpleGraph.binomialRandom_singleton,
    Nat.card_eq_fintype_card]
  simp [graphWeight]

open Classical in
/-- The probability of a set of graphs is at most the sum of the weights of its elements. -/
theorem binomialRandom_real_le (p : unitInterval) (S : Set (SimpleGraph V)) :
    (SimpleGraph.binomialRandom V p).real S ≤ ∑ G with G ∈ S, graphWeight (p : ℝ) G := by
  have hS : S = ⋃ G ∈ (Finset.univ.filter fun G => G ∈ S), {G} := by
    ext G
    simp
  conv_lhs => rw [hS]
  refine (MeasureTheory.measureReal_biUnion_finset_le _ _).trans (le_of_eq ?_)
  exact Finset.sum_congr rfl fun G _ => binomialRandom_real_singleton p G

end Lemmata.AverageCaseSTAB
