module

public import Lemmata.LPHardnessInP.Joins.Main
public import Lemmata.MatchingSchemes.Main

@[expose] public section

/-!
# Unconditional bounds for matching, T-joins and odd cuts

The lower bounds for minimum-cost perfect matching, minimum-cost `V`-joins and minimum odd cuts
of this entry take two inputs as hypotheses: a lower bound on the nonnegative rank of the
shifted matching matrix, and nonnegative certificates for the objective bounds of the linear
program. Both are theorems of other entries of the archive. The rank bound is the theorem of
Braun and Pokutta proved in `matching-relaxation-schemes`, for perfect matchings given by
involutions; this file carries it over to the matchings of this entry. The certificates exist by
the affine form of Farkas' lemma of `extended-formulations-core`.
-/

namespace Lemmata.LPHardnessInP.Unconditional

open Lemmata.SpanningTreeMinSplit Lemmata.ExtendedFormulations
open Lemmata.LPHardnessInP.Matching Lemmata.LPHardnessInP.Formulation Lemmata.LPHardnessInP.Joins

universe u v

section Graph

variable {V : Type*}

/-- The graph of a perfect matching that is given by an involution without fixed points: `v` is
adjacent to its partner. -/
def matchingGraph (μ : V → V) (hμ : ExtendedFormulations.IsPerfectMatching μ) : SimpleGraph V where
  Adj v w := μ v = w
  symm := ⟨fun v w h => by rw [← h, hμ.1]⟩
  loopless := ⟨fun v h => hμ.2 v h⟩

variable [Fintype V]

/-- Every vertex of the graph of a perfect matching has degree one. -/
theorem degree_matchingGraph (μ : V → V) (hμ : ExtendedFormulations.IsPerfectMatching μ) (v : V) :
    Graph.degree (matchingGraph μ hμ) v = 1 := by
  classical
  unfold Graph.degree
  rw [SimpleGraph.degree_eq_one_iff_existsUnique_adj]
  exact ⟨μ v, rfl, fun w (hw : μ v = w) => hw.symm⟩

/-- The matching of this entry that is given by an involution without fixed points. -/
def ofInvolution (μ : {μ : V → V // ExtendedFormulations.IsPerfectMatching μ}) : PerfectMatching V :=
  ⟨matchingGraph μ.1 μ.2, degree_matchingGraph μ.1 μ.2⟩

/-- A set of odd size, as an odd cut of this entry. -/
def toOddCut (U : {U : Finset V // Odd U.card}) : OddCut V := U

variable [DecidableEq V]

/-- The number of edges of the graph of a perfect matching that cross a set is the number of
vertices of the set whose partner lies outside. -/
theorem cutCount_matchingGraph (μ : V → V) (hμ : ExtendedFormulations.IsPerfectMatching μ)
    (U : Finset V) : Graph.cutCount (matchingGraph μ hμ) U = ExtendedFormulations.crossing μ U := by
  classical
  unfold Graph.cutCount ExtendedFormulations.crossing
  symm
  refine Finset.card_bij (fun v _ => s(v, μ v)) ?_ ?_ ?_
  · intro v hv
    rw [Finset.mem_filter] at hv
    refine Finset.mem_filter.mpr ⟨?_, Or.inl hv⟩
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    rfl
  · intro v hv w hw h
    rw [Finset.mem_filter] at hv hw
    rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact h1
    · exact absurd (h1 ▸ hv.1) hw.2
  · intro e he
    rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he
    obtain ⟨he1, he2⟩ := he
    induction e using Sym2.ind with
    | _ a b =>
      rw [SimpleGraph.mem_edgeSet] at he1
      have hab : μ a = b := he1
      rcases he2 with ⟨ha, hb⟩ | ⟨hb, ha⟩
      · exact ⟨a, Finset.mem_filter.mpr ⟨ha, hab ▸ hb⟩, by rw [hab]⟩
      · have hba : μ b = a := by rw [← hab, hμ.1]
        exact ⟨b, Finset.mem_filter.mpr ⟨hb, hba ▸ ha⟩, by rw [hba, Sym2.eq_swap]⟩

/-- The crossing number of this entry at the matching of an involution. -/
theorem crossing_ofInvolution (U : OddCut V)
    (μ : {μ : V → V // ExtendedFormulations.IsPerfectMatching μ}) :
    Matching.crossing U (ofInvolution μ) = (ExtendedFormulations.crossing μ.1 U.1 : ℝ) := by
  unfold Matching.crossing ofInvolution
  rw [cutCount_matchingGraph]

end Graph

/-- **The rank of the shifted matching matrix.** For every shift `0 < r ≤ 1` there are a constant
`c > 0` and a number `n₀` such that for every set of vertices with an even number `n ≥ n₀` of
elements the matrix `crossing U M - r`, with a row for every set `U` of odd size and a column for
every perfect matching `M`, has nonnegative rank at least `2 ^ (c n)`. -/
theorem shifted_crossing_rank (r : ℝ) (hr0 : 0 < r) (hr1 : r ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ,
      ∀ (V : Type u) [Fintype V] [DecidableEq V], Even (Fintype.card V) → n₀ ≤ Fintype.card V →
        ∀ k : ℕ, (k : ℝ) < 2 ^ (c * Fintype.card V) →
          (k : ℕ∞) < nonnegativeRank
            (fun (U : OddCut V) (M : PerfectMatching V) => crossing U M - r) := by
  obtain ⟨c, hc, n₀, h⟩ := MatchingSchemes.matchingSlack_rank (1 - r) (by linarith) (by linarith)
  refine ⟨c, hc, n₀, fun V _ _ hV hn k hk => lt_of_lt_of_le (h V hV hn k hk) ?_⟩
  set S : Matrix (OddCut V) (PerfectMatching V) ℝ := fun U M => crossing U M - r with hS
  -- the slack matrix of the matching problem is half of a transposed submatrix
  have e : ExtendedFormulations.matchingSlack V (1 - r) =
      (fun μ U => (fun _ => (1 / 2 : ℝ)) μ *
        (S.submatrix toOddCut ofInvolution).transpose μ U * (fun _ => (1 : ℝ)) U :
        Matrix {μ : V → V // ExtendedFormulations.IsPerfectMatching μ} {U : Finset V // Odd U.card}
          ℝ) := by
    funext μ U
    have h1 : (S.submatrix toOddCut ofInvolution).transpose μ U =
        (ExtendedFormulations.crossing μ.1 U.1 : ℝ) - r := by
      change crossing (toOddCut U) (ofInvolution μ) - r = _
      rw [crossing_ofInvolution]
      rfl
    change _ = (1 / 2 : ℝ) * (S.submatrix toOddCut ofInvolution).transpose μ U * 1
    rw [h1]
    simp only [ExtendedFormulations.matchingSlack]
    ring
  change nonnegRank (ExtendedFormulations.matchingSlack V (1 - r)) ≤ _
  rw [e]
  refine (nonnegRank_scale _ _ _ (fun _ => by norm_num) fun _ => zero_le_one).trans ?_
  rw [nonnegRank_transpose]
  exact (rank_submatrix _ _ _).1

/-- **Certificates exist.** An affine linear program whose objective functions are bounded from
below by `bound` on the feasible region, which contains the realizations of the solutions, has
nonnegative certificates for these bounds: it is a certified linear program. This is the affine
form of Farkas' lemma. -/
theorem exists_certifiedLP {I J E : Type*} [AddCommGroup E] [Module ℝ E] [Nonempty J]
    (value : I → J → ℝ) (bound : I → ℝ) {m : ℕ} (constraintSlack : Fin m → E →ᵃ[ℝ] ℝ)
    (realization : J → E) (feasible : ∀ l j, 0 ≤ constraintSlack l (realization j))
    (objective : I → E →ᵃ[ℝ] ℝ) (realizes : ∀ i j, objective i (realization j) = value i j)
    (valid : ∀ i z, (∀ l, 0 ≤ constraintSlack l z) → bound i ≤ objective i z) :
    Nonempty (CertifiedLP (V := E) value bound m) := by
  have j₀ : J := Classical.arbitrary J
  have key : ∀ i, ∃ (t : Fin m → ℝ) (t₀ : ℝ), (∀ l, 0 ≤ t l) ∧ 0 ≤ t₀ ∧
      ∀ z, (objective i - AffineMap.const ℝ E (bound i)) z =
        ∑ l, t l * constraintSlack l z + t₀ := fun i =>
    affine_farkas constraintSlack (objective i - AffineMap.const ℝ E (bound i))
      ⟨realization j₀, fun l => feasible l j₀⟩
      (fun z hz => by simpa using valid i z hz)
  choose t t₀ ht ht₀ hcert using key
  exact ⟨{
    constraintSlack := constraintSlack
    realization := realization
    feasible := feasible
    objective := objective
    realizes := realizes
    multiplier := fun l i => t i l
    multiplier_nonneg := fun l i => ht i l
    offset := t₀
    offset_nonneg := ht₀
    certificate := fun i z => by simpa using hcert i z }⟩

section Bounds

/-- **Minimum-cost perfect matching.** For every approximation factor `α > 1` there are a
constant `c > 0` and a number `n₀` such that for every set of vertices with an even number
`n ≥ n₀` of elements, every certified linear program for metric minimum-cost perfect matching
with approximation factor `α` has at least `2 ^ (c n) - 1` inequalities: every natural number
`k < 2 ^ (c n)` is at most the number `m` of inequalities. -/
theorem matching_lp_exponential (α : ℝ) (hα : 1 < α) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ,
      ∀ (V : Type u) [Fintype V] [DecidableEq V] [Nonempty V], Even (Fintype.card V) →
        n₀ ≤ Fintype.card V → ∀ {E : Type v} [AddCommGroup E] [Module ℝ E] {m : ℕ},
          CertifiedLP (V := E) (matchingValue (V := V) α)
            (fun _ => (halfOrder V + penalty V α) / α) m →
          ∀ k : ℕ, (k : ℝ) < 2 ^ (c * Fintype.card V) → k ≤ m := by
  have hα0 : 0 < α := by linarith
  obtain ⟨c, hc, n₀, h⟩ := shifted_crossing_rank.{u} (1 / (2 * α)) (by positivity)
    (by rw [div_le_one (by positivity)]; linarith)
  refine ⟨c, hc, n₀, fun V _ _ _ hV hn E _ _ m C k hk => ?_⟩
  have h1 : ((k + 1 : ℕ) : ℕ∞) ≤ nonnegativeRank
      (fun (U : OddCut V) (M : PerfectMatching V) => crossing U M - 1 / (2 * α)) := by
    rw [Nat.cast_add, Nat.cast_one]
    exact Order.add_one_le_of_lt (h V hV hn k hk)
  have h2 := matching_lp_lower_bound α hα C h1
  omega

/-- **Minimum-cost `V`-joins.** The bound of `matching_lp_exponential` for every certified
linear program for minimum-cost `V`-joins with approximation factor `α > 1`. -/
theorem vjoin_lp_exponential (α : ℝ) (hα : 1 < α) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ,
      ∀ (V : Type u) [Fintype V] [DecidableEq V] [Nonempty V], Even (Fintype.card V) →
        n₀ ≤ Fintype.card V → ∀ {E : Type v} [AddCommGroup E] [Module ℝ E] {m : ℕ},
          CertifiedLP (V := E) (joinValue (V := V) α)
            (fun _ => (halfOrder V + penalty V α) / α) m →
          ∀ k : ℕ, (k : ℝ) < 2 ^ (c * Fintype.card V) → k ≤ m := by
  obtain ⟨c, hc, n₀, h⟩ := matching_lp_exponential.{u, v} α hα
  exact ⟨c, hc, n₀, fun V _ _ _ hV hn E _ _ m C k hk =>
    h V hV hn (C.pullback id ofMatching) k hk⟩

/-- **Minimum odd cut.** For every approximation factor `α ≥ 1` there are a constant `c > 0` and
a number `n₀` such that for every set of vertices with an even number `n ≥ n₀` of elements,
every certified linear program for the minimum odd cut problem with approximation factor `α`
has at least `2 ^ (c n) - 1` inequalities. -/
theorem oddCut_lp_exponential (α : ℝ) (hα : 1 ≤ α) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ,
      ∀ (V : Type u) [Fintype V] [DecidableEq V], Even (Fintype.card V) →
        n₀ ≤ Fintype.card V → ∀ {E : Type v} [AddCommGroup E] [Module ℝ E] {m : ℕ},
          CertifiedLP (V := E) (oddCutValue (V := V)) (fun _ => 1 / α) m →
          ∀ k : ℕ, (k : ℝ) < 2 ^ (c * Fintype.card V) → k ≤ m := by
  have hα0 : 0 < α := by linarith
  obtain ⟨c, hc, n₀, h⟩ := shifted_crossing_rank.{u} (1 / α) (by positivity)
    (by rw [div_le_one hα0]; exact hα)
  refine ⟨c, hc, n₀, fun V _ _ hV hn E _ _ m C k hk => ?_⟩
  have h1 : ((k + 1 : ℕ) : ℕ∞) ≤ nonnegativeRank
      (fun (U : OddCut V) (M : PerfectMatching V) => crossing U M - 1 / α) := by
    rw [Nat.cast_add, Nat.cast_one]
    exact Order.add_one_le_of_lt (h V hV hn k hk)
  have h2 := oddCut_lp_lower_bound α C h1
  omega

end Bounds

end Lemmata.LPHardnessInP.Unconditional
