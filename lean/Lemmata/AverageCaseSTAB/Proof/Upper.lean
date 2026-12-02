module

public import Lemmata.AverageCaseSTAB.Proof.Embedding
public import Lemmata.AverageCaseSTAB.Proof.Extras
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.Data.Nat.Choose.Sum

@[expose] public section

/-!
# The upper bound for the random graph

A set of `r` vertices is stable in the binomial random graph with probability
`(1 - p) ^ C(r, 2)`, so the random graph has a stable set with `r` vertices with probability at
most `C(n, r) (1 - p) ^ C(r, 2) ≤ (n e ^ (-p (r - 1) / 2)) ^ r`. A graph without a stable set
with more than `r` vertices has at most `(n + 1) ^ r` stable sets, and the formulation
complexity of the stable set problem is at most the number of stable sets.
-/

namespace Lemmata.AverageCaseSTAB

open Finset Lemmata.ExtendedFormulations

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The complete graph on a set of vertices, as a graph on all vertices. -/
def cliqueOn (I : Finset V) : SimpleGraph V :=
  (⊤ : SimpleGraph ↥I).map (Function.Embedding.subtype _)

omit [Fintype V] in
/-- The complete graph on `r` vertices has `C(r, 2)` edges. -/
theorem ncard_edgeSet_cliqueOn (I : Finset V) :
    (cliqueOn I).edgeSet.ncard = I.card.choose 2 := by
  rw [cliqueOn, ncard_edgeSet_map, ncard_edgeSet_top, Fintype.card_coe]

omit [Fintype V] [DecidableEq V] in
/-- A set is stable if the graph is edge-disjoint from the complete graph on it. -/
theorem isIndependentSet_iff_disjoint (G : SimpleGraph V) (I : Finset V) :
    IsIndependentSet G I ↔ Disjoint (cliqueOn I) G := by
  rw [disjoint_iff_adj]
  constructor
  · intro h a b hab
    obtain ⟨x, y, -, rfl, rfl⟩ := (SimpleGraph.map_adj _ _ _ _).mp hab
    exact h x.1 x.2 y.1 y.2
  · intro h a ha b hb hG
    exact h a b ((SimpleGraph.map_adj _ _ _ _).mpr ⟨⟨a, ha⟩, ⟨b, hb⟩,
      fun e => G.ne_of_adj hG (congrArg Subtype.val e), rfl, rfl⟩) hG

open Classical in
/-- **The probability that a set is stable.** -/
theorem sum_isIndependentSet (p : ℝ) (I : Finset V) :
    ∑ G with IsIndependentSet G I, graphWeight p G = (1 - p) ^ I.card.choose 2 := by
  have h := sum_cylinder p (disjoint_bot_left (a := cliqueOn I))
  rw [SimpleGraph.edgeSet_bot, Set.ncard_empty, pow_zero, one_mul, ncard_edgeSet_cliqueOn] at h
  rw [← h]
  refine Finset.sum_congr (Finset.filter_congr fun G _ => ?_) fun _ _ => rfl
  rw [isIndependentSet_iff_disjoint]
  simp

open Classical in
/-- **The first moment bound for stable sets**, as a finite sum. -/
theorem sum_exists_independent_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (r : ℕ) :
    ∑ G : SimpleGraph V with ∃ I : Finset V, IsIndependentSet G I ∧ r ≤ I.card,
        graphWeight p G ≤
      ((Fintype.card V).choose r : ℝ) * (1 - p) ^ r.choose 2 := by
  have hnn : ∀ (G : SimpleGraph V) (J : Finset V),
      0 ≤ (if IsIndependentSet G J then graphWeight p G else 0) := fun G J => by
    split_ifs
    · exact graphWeight_nonneg hp0 hp1 G
    · exact le_rfl
  calc ∑ G : SimpleGraph V with ∃ I : Finset V, IsIndependentSet G I ∧ r ≤ I.card,
        graphWeight p G
      ≤ ∑ G : SimpleGraph V, ∑ J : Finset V with J.card = r,
          (if IsIndependentSet G J then graphWeight p G else 0) := by
        rw [Finset.sum_filter]
        refine Finset.sum_le_sum fun G _ => ?_
        split_ifs with hG
        · obtain ⟨I, hI, hr⟩ := hG
          obtain ⟨J, hJI, hJ⟩ := Finset.exists_subset_card_eq hr
          have hJind : IsIndependentSet G J := fun a ha b hb => hI a (hJI ha) b (hJI hb)
          have hmem : J ∈ univ.filter fun J : Finset V => J.card = r :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ J, hJ⟩
          have h1 := Finset.single_le_sum (fun J' _ => hnn G J') hmem
          simpa [hJind] using h1
        · exact Finset.sum_nonneg fun J _ => hnn G J
    _ = ∑ J : Finset V with J.card = r,
          ∑ G : SimpleGraph V with IsIndependentSet G J, graphWeight p G := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun J _ => ?_
        rw [Finset.sum_filter]
    _ = ∑ J : Finset V with J.card = r, (1 - p) ^ r.choose 2 := by
        refine Finset.sum_congr rfl fun J hJ => ?_
        rw [sum_isIndependentSet, (Finset.mem_filter.mp hJ).2]
    _ = ((Fintype.card V).choose r : ℝ) * (1 - p) ^ r.choose 2 := by
        rw [Finset.sum_const, nsmul_eq_mul, ← Finset.powerset_univ,
          ← Finset.powersetCard_eq_filter, Finset.card_powersetCard, Finset.card_univ]

/-- The number of sets with at most `r` elements. -/
theorem sum_choose_le (n r : ℕ) : ∑ i ∈ range (r + 1), n.choose i ≤ (n + 1) ^ r := by
  rw [add_pow]
  refine Finset.sum_le_sum fun i hi => ?_
  have hi' : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  calc n.choose i ≤ n ^ i := Nat.choose_le_pow n i
    _ = n ^ i * 1 ^ (r - i) * 1 := by simp
    _ ≤ n ^ i * 1 ^ (r - i) * r.choose i := Nat.mul_le_mul_left _ (Nat.choose_pos hi')

namespace Proof

/-- **Few stable sets, by the stability number.** If no stable set of a graph on `n` vertices
has more than `r` vertices, then the formulation complexity of its stable set problem is at
most `(n + 1) ^ r`. -/
theorem fcIndependentSet_le_pow (G : SimpleGraph V) (r : ℕ)
    (h : ∀ I : Finset V, IsIndependentSet G I → I.card ≤ r) :
    fcIndependentSet G 1 ≤ (((Fintype.card V + 1) ^ r : ℕ) : ℕ∞) := by
  classical
  refine (Proof.fcIndependentSet_le_card G).trans ?_
  have : Fintype {I : Finset V // IsIndependentSet G I} := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have h1 : (univ.filter fun I : Finset V => IsIndependentSet G I).card ≤
      (univ.filter fun I : Finset V => I.card ≤ r).card :=
    Finset.card_le_card fun I hI =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, h I (Finset.mem_filter.mp hI).2⟩
  have h2 : (univ.filter fun I : Finset V => I.card ≤ r).card =
      ∑ i ∈ range (r + 1), (Fintype.card V).choose i := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Finset.card) (t := range (r + 1))
      fun I hI => Finset.mem_coe.mpr (Finset.mem_range.mpr
        (Nat.lt_succ_iff.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hI)).2))]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [Finset.filter_filter, ← Finset.card_univ (α := V), ← Finset.card_powersetCard,
      Finset.powersetCard_eq_filter, Finset.powerset_univ]
    congr 1
    refine Finset.filter_congr fun I _ => ⟨fun hI => hI.2, fun hI => ⟨hI ▸ hi', hI⟩⟩
  exact_mod_cast h1.trans (h2.le.trans (sum_choose_le _ _))

/-- **The stability number of the random graph.** The binomial random graph on `n` vertices has
a stable set with at least `r` vertices with probability at most
`(n e ^ (-p (r - 1) / 2)) ^ r`. -/
theorem stability_tail (p : unitInterval) (r : ℕ) :
    (SimpleGraph.binomialRandom V p).real
        {G | ∃ I : Finset V, IsIndependentSet G I ∧ r ≤ I.card} ≤
      ((Fintype.card V : ℝ) * Real.exp (-((p : ℝ) * ((r : ℝ) - 1) / 2))) ^ r := by
  classical
  have hp0 : 0 ≤ (p : ℝ) := p.2.1
  have hp1 : (p : ℝ) ≤ 1 := p.2.2
  refine (binomialRandom_real_le p _).trans ?_
  have h1 : ((Fintype.card V).choose r : ℝ) ≤ (Fintype.card V : ℝ) ^ r := by
    exact_mod_cast Nat.choose_le_pow (Fintype.card V) r
  have h2 : (1 - (p : ℝ)) ^ r.choose 2 ≤ Real.exp (-(p : ℝ)) ^ r.choose 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-(p : ℝ))]) _
  have h3 : Real.exp (-(p : ℝ)) ^ r.choose 2 =
      Real.exp (-((p : ℝ) * ((r : ℝ) - 1) / 2)) ^ r := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, Nat.cast_choose_two]
    congr 1
    ring
  have h4 : ((Fintype.card V).choose r : ℝ) * (1 - (p : ℝ)) ^ r.choose 2 ≤
      ((Fintype.card V : ℝ) * Real.exp (-((p : ℝ) * ((r : ℝ) - 1) / 2))) ^ r := by
    rw [mul_pow, ← h3]
    exact mul_le_mul h1 h2 (pow_nonneg (by linarith) _) (pow_nonneg (Nat.cast_nonneg _) _)
  have h := (sum_exists_independent_le (V := V) hp0 hp1 r).trans h4
  refine le_of_eq_of_le (Finset.sum_congr (Finset.ext fun G => ?_) fun _ _ => rfl) h
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]

/-- **Theorem 4.6, with the exponential.** The formulation complexity of the stable set problem
of the binomial random graph on `n` vertices exceeds `(n + 1) ^ r` with probability at most
`(n e ^ (-p r / 2)) ^ (r + 1)`. -/
theorem upper_bound_exp (p : unitInterval) (r : ℕ) :
    (SimpleGraph.binomialRandom V p).real
        {G | (((Fintype.card V + 1) ^ r : ℕ) : ℕ∞) < fcIndependentSet G 1} ≤
      ((Fintype.card V : ℝ) * Real.exp (-((p : ℝ) * r / 2))) ^ (r + 1) := by
  have h := stability_tail (V := V) p (r + 1)
  have e : ((r + 1 : ℕ) : ℝ) - 1 = r := by
    push_cast
    ring
  rw [e] at h
  refine le_trans (MeasureTheory.measureReal_mono (fun G hG => ?_)) h
  rw [Set.mem_ofPred_eq] at hG ⊢
  by_contra hne
  refine absurd (fcIndependentSet_le_pow G r fun I hI => ?_) (not_le.mpr hG)
  by_contra hc
  exact hne ⟨I, hI, by omega⟩

/-- **Theorem 4.6.** If `r ≥ 4 ln n / p`, then the formulation complexity of the stable set
problem of the binomial random graph on `n` vertices exceeds `(n + 1) ^ r` with probability at
most `n ^ (-(r + 1))`. -/
theorem upper_bound (p : unitInterval) (r : ℕ)
    (hr : 4 * Real.log (Fintype.card V) ≤ (p : ℝ) * r) :
    (SimpleGraph.binomialRandom V p).real
        {G | (((Fintype.card V + 1) ^ r : ℕ) : ℕ∞) < fcIndependentSet G 1} ≤
      1 / (Fintype.card V : ℝ) ^ (r + 1) := by
  refine (upper_bound_exp p r).trans ?_
  rcases Nat.eq_zero_or_pos (Fintype.card V) with h0 | hpos
  · rw [h0]
    simp
  · have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast hpos
    rw [← one_div_pow]
    refine pow_le_pow_left₀ (mul_nonneg hn.le (Real.exp_pos _).le) ?_ _
    have h1 : Real.exp (-((p : ℝ) * r / 2)) ≤
        Real.exp (-(Real.log (Fintype.card V) + Real.log (Fintype.card V))) :=
      Real.exp_le_exp.mpr (by linarith)
    have h2 : Real.exp (-(Real.log (Fintype.card V) + Real.log (Fintype.card V))) =
        1 / ((Fintype.card V : ℝ) * (Fintype.card V : ℝ)) := by
      rw [Real.exp_neg, Real.exp_add, Real.exp_log hn, one_div]
    calc (Fintype.card V : ℝ) * Real.exp (-((p : ℝ) * r / 2))
        ≤ (Fintype.card V : ℝ) * (1 / ((Fintype.card V : ℝ) * (Fintype.card V : ℝ))) :=
          mul_le_mul_of_nonneg_left (h1.trans_eq h2) hn.le
      _ = 1 / (Fintype.card V : ℝ) := by
          field_simp

end Proof

end Lemmata.AverageCaseSTAB
