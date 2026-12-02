module

public import Lemmata.AverageCaseSTAB.Proof.Counting
public import Lemmata.AverageCaseSTAB.Proof.Embedding
public import Mathlib.Analysis.SpecialFunctions.Exponential

@[expose] public section

/-!
# The second moment method for induced copies

Let `H` be a graph on `v` vertices all of whose induced subgraphs have average degree at most
`d`. The number `X` of injective maps that are induced copies of `H` in the random graph has
`E[X] = N π`, with `N` the number of injective maps and `π` the probability of one copy. For two
maps whose images share `k` vertices the joint probability is at most `π² ρ ^ k`, with
`ρ = p ^ (-d/2) (1 - p) ^ (-v/2)`, and it is `π²` if `k ≤ 1`. Counting the maps `f'` that send a
given set `T` of vertices of `H` into the image of `f` gives
`P[X = 0] ≤ ∑_{j ≥ 2} C(v, j) (ρ v / n) ^ j ≤ g² e ^ g / 2` with `g = v² ρ / n`.
-/

namespace Lemmata.AverageCaseSTAB

open Finset

/-! ### The second moment method -/

/-- **The second moment method**, for finitely many events of the same probability `π` in a
finite probability space: the probability that none of them occurs, times the square of the
expected number of events, is at most the sum of the covariances. -/
theorem second_moment_abstract {Ω ι : Type*} [Fintype Ω] [Fintype ι] (w : Ω → ℝ)
    (hw : ∀ ω, 0 ≤ w ω) (hsum : ∑ ω, w ω = 1) (E : ι → Ω → Prop) [∀ i, DecidablePred (E i)]
    [DecidablePred fun ω => ∀ i, ¬E i ω] (π : ℝ) (h1 : ∀ i, ∑ ω with E i ω, w ω = π) :
    (∑ ω with ∀ i, ¬E i ω, w ω) * ((Fintype.card ι : ℝ) * π) ^ 2 ≤
      ∑ i, ∑ j, ((∑ ω with E i ω ∧ E j ω, w ω) - π ^ 2) := by
  let X : Ω → ℝ := fun ω => ∑ i, if E i ω then (1 : ℝ) else 0
  have hX1 : ∑ ω, w ω * X ω = (Fintype.card ι : ℝ) * π := by
    simp only [X, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [mul_ite, mul_one, mul_zero, ← Finset.sum_filter, h1, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
  have hX2 : ∑ ω, w ω * X ω ^ 2 = ∑ i, ∑ j, ∑ ω with E i ω ∧ E j ω, w ω := by
    have h : ∀ ω, w ω * X ω ^ 2 = ∑ i, ∑ j, if E i ω ∧ E j ω then w ω else 0 := by
      intro ω
      have hsq : X ω ^ 2 =
          ∑ i, ∑ j, (if E i ω then (1 : ℝ) else 0) * (if E j ω then (1 : ℝ) else 0) := by
        rw [sq]
        exact Finset.sum_mul_sum ..
      rw [hsq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hi : E i ω <;> by_cases hj : E j ω <;> simp [hi, hj]
    simp only [h]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_filter]
  have hvar : ∑ ω, w ω * (X ω - (Fintype.card ι : ℝ) * π) ^ 2 =
      (∑ i, ∑ j, ∑ ω with E i ω ∧ E j ω, w ω) - ((Fintype.card ι : ℝ) * π) ^ 2 := by
    have h : ∀ ω, w ω * (X ω - (Fintype.card ι : ℝ) * π) ^ 2 = w ω * X ω ^ 2 -
        2 * ((Fintype.card ι : ℝ) * π) * (w ω * X ω) + ((Fintype.card ι : ℝ) * π) ^ 2 * w ω :=
      fun ω => by ring
    simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hX1, hX2,
      hsum]
    ring
  have hrhs : ∑ i, ∑ j, ((∑ ω with E i ω ∧ E j ω, w ω) - π ^ 2) =
      (∑ i, ∑ j, ∑ ω with E i ω ∧ E j ω, w ω) - ((Fintype.card ι : ℝ) * π) ^ 2 := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  rw [hrhs, ← hvar, Finset.sum_mul]
  calc ∑ ω with ∀ i, ¬E i ω, w ω * ((Fintype.card ι : ℝ) * π) ^ 2
      = ∑ ω with ∀ i, ¬E i ω, w ω * (X ω - (Fintype.card ι : ℝ) * π) ^ 2 := by
        refine Finset.sum_congr rfl fun ω hω => ?_
        have h0 : X ω = 0 := Finset.sum_eq_zero fun i _ => by
          simp only [(Finset.mem_filter.mp hω).2 i, ↓reduceIte]
        rw [h0, zero_sub, neg_sq]
    _ ≤ ∑ ω, w ω * (X ω - (Fintype.card ι : ℝ) * π) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun ω _ _ =>
          mul_nonneg (hw ω) (sq_nonneg _)

/-! ### The tail of the exponential series -/

/-- The exponential series from the second term on. -/
theorem sum_tail_le {g : ℝ} (hg : 0 ≤ g) (m : ℕ) :
    ∑ j ∈ range m, (if 2 ≤ j then g ^ j / j.factorial else 0) ≤ g ^ 2 * Real.exp g / 2 := by
  have h : ∑ j ∈ range m, (if 2 ≤ j then g ^ j / j.factorial else 0) ≤
      g ^ 2 / 2 * ∑ i ∈ range (m - 2), g ^ i / i.factorial := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      by_cases hm : 2 ≤ m
      · have e : m + 1 - 2 = m - 2 + 1 := by omega
        rw [e, Finset.sum_range_succ, mul_add]
        refine add_le_add ih ?_
        simp only [hm, ↓reduceIte]
        obtain ⟨i, rfl⟩ : ∃ i, m = i + 2 := ⟨m - 2, by omega⟩
        have hf : (2 : ℝ) * (i.factorial : ℝ) ≤ ((i + 2).factorial : ℝ) := by
          have h2 : 2 ≤ (i + 1 + 1) * (i + 1) := by nlinarith
          have : 2 * i.factorial ≤ (i + 2).factorial := by
            rw [Nat.factorial_succ, Nat.factorial_succ]
            calc 2 * i.factorial ≤ (i + 1 + 1) * (i + 1) * i.factorial :=
                  Nat.mul_le_mul_right _ h2
              _ = (i + 1 + 1) * ((i + 1) * i.factorial) := by ring
          exact_mod_cast this
        have hi : (0 : ℝ) < i.factorial := by exact_mod_cast Nat.factorial_pos i
        rw [Nat.add_sub_cancel, pow_add, div_le_iff₀ (by positivity)]
        have hgi : 0 ≤ g ^ i * g ^ 2 := by positivity
        calc g ^ i * g ^ 2 = g ^ i * g ^ 2 / (2 * i.factorial) * (2 * i.factorial) := by
              field_simp
          _ ≤ g ^ i * g ^ 2 / (2 * i.factorial) * ((i + 2).factorial : ℝ) :=
              mul_le_mul_of_nonneg_left hf (by positivity)
          _ = g ^ 2 / 2 * (g ^ i / i.factorial) * ((i + 2).factorial : ℝ) := by
              field_simp
      · have e : m + 1 - 2 = m - 2 := by omega
        rw [e]
        simp only [hm, ↓reduceIte, add_zero]
        exact ih
  refine h.trans ?_
  have h2 := Real.sum_le_exp_of_nonneg hg (m - 2)
  calc g ^ 2 / 2 * ∑ i ∈ range (m - 2), g ^ i / i.factorial ≤ g ^ 2 / 2 * Real.exp g :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = g ^ 2 * Real.exp g / 2 := by ring

end Lemmata.AverageCaseSTAB
