module

public import Lemmata.SpanningTreeXcLowerBound.Cap.Plant
public import Lemmata.SpanningTreeXcLowerBound.Proof.RankTransfer
-- As in `SpanningTreeSymmetricEF.GraphBridge`: supplemental import that permits kernel-checked
-- unfolding of `subtourSlack`/`edgeValue`; the public dependencies are the modules above.
import all Lemmata.SpanningTreeMinSplit.Trees

@[expose] public section
namespace Lemmata.SpanningTreeXcLowerBound.Cap
open Lemmata.SpanningTreeMinSplit Lemmata.SpanningTreeXcLowerBound
open Lemmata.ExtendedFormulations (NonnegativeFactorization nonnegativeRank nonnegativeRank_le le_nonnegativeRank)
open scoped Classical
noncomputable section

abbrev Triple (n : ℕ) := Fin 3 ↪ Fin n
abbrev Draw (n : ℕ) := Triple n × Finset (Fin n) × Finset (Fin n)
def spine {n : ℕ} (u : Triple n) : Spine n :=
  ⟨u 0,u 1,u 2,u.injective.ne (by decide),u.injective.ne (by decide),u.injective.ne (by decide)⟩

def row {n : ℕ} (d : Draw n) := plantRow (spine d.1) d.2.1
def col {n : ℕ} (d : Draw n) := plantCol (spine d.1) d.2.1 d.2.2

theorem unit_entry {n : ℕ} (d : Draw n) : subtourSlack (col d) (row d).val = 1 := plant_unit ..

def trueWeight {n : ℕ} (p : ℝ) (d : Draw n) :=
  ((Fintype.card (Triple n) : ℝ)⁻¹ * bias p d.2.1) * bias (theta p) d.2.2

theorem triple_card (n : ℕ) : Fintype.card (Triple n) = n*(n-1)*(n-2) := by
  simp [Triple, Nat.descFactorial_succ, mul_comm]

theorem trueWeight_sum {n : ℕ} (hn : 3 ≤ n) (p : ℝ) : ∑ d : Draw n, trueWeight p d = 1 := by
  have hn' : 0 < Fintype.card (Triple n) := by rw [triple_card]; exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  simp only [trueWeight, Fintype.sum_prod_type, ← Finset.mul_sum, bias_sum, mul_one,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_inv_cancel₀ (by exact_mod_cast hn'.ne')

theorem trueWeight_nonneg {n : ℕ} {p : ℝ} (hp : 0 < p) (h1 : p ≤ 1/16) (d : Draw n) : 0 ≤ trueWeight p d := by
  obtain ⟨ht,ht',_⟩ := theta_spec hp h1
  exact mul_nonneg (mul_nonneg (by positivity) (bias_nonneg hp.le (by linarith) _)) (bias_nonneg ht.le ht'.le _)

/-- The probability of passing in the two-independent-mask experiment, at fixed spine
and marked mask, retaining the two deterministic row tests. -/
def twoGiven {n : ℕ} (p : ℝ) (s : Spine n) (A : Set (Subtour n)) (M : Finset (Fin n)) :=
  if basePass s A M then (∑ R, if smallPass s A M R then bias (theta p) R else 0) *
    ∑ R, if bigPass s A M R then bias (theta p) R else 0 else 0

def twoProb {n : ℕ} (p : ℝ) (A : Set (Subtour n)) :=
  ∑ u : Triple n, ∑ M, ((Fintype.card (Triple n) : ℝ)⁻¹ * bias p M) * twoGiven p (spine u) A M

/-- Decoupling starts from an actual positive rectangle and needs no hypotheses
on the shape of the rows or the membership rule for the columns. -/
theorem rectangle_le_two {n : ℕ} {p : ℝ} (hp : 0 < p) (h1 : p ≤ 1/16)
    (A : Set (Subtour n)) (B : Set (Tree n)) (pos : ∀ i ∈ A, ∀ j ∈ B, 0 < subtourSlack j i.val) :
    mass (trueWeight p) (fun d => row d ∈ A ∧ col d ∈ B) ≤ twoProb p A := by
  obtain ⟨ht,ht',_⟩ := theta_spec hp h1
  simp only [mass, twoProb, Fintype.sum_prod_type]
  gcongr with u _ M _
  let s := spine u
  let k := (Fintype.card (Triple n) : ℝ)⁻¹ * bias p M
  have hk : 0 ≤ k := mul_nonneg (by positivity) (bias_nonneg hp.le (by linarith) _)
  have cap (R) (h : row (u,M,R) ∈ A ∧ col (u,M,R) ∈ B) := positive_capture s A B pos M R h.1 h.2
  change (∑ R, @ite ℝ (row (u,M,R) ∈ A ∧ col (u,M,R) ∈ B) (Classical.propDecidable _) (k * bias (theta p) R) 0) ≤ k * twoGiven p s A M
  by_cases hb : basePass s A M
  · calc
      _ ≤ ∑ R, k * (if smallPass s A M R ∧ bigPass s A M R then bias (theta p) R else 0) := by
        apply Finset.sum_le_sum; intro R _; split_ifs with h h' h'
        · rfl
        · exact (h' (cap R h).2).elim
        · exact mul_nonneg hk (bias_nonneg ht.le ht'.le _)
        · simp
      _ ≤ _ := by rw [← Finset.mul_sum, twoGiven, ite_eq_left_iff.mpr (fun hn => (hn hb).elim)]; exact mul_le_mul_of_nonneg_left (decouple_mask s hp h1 A M) hk
  · have noHit (R) : ¬ (row (u,M,R) ∈ A ∧ col (u,M,R) ∈ B) := fun h => hb (cap R h).1
    simp [noHit, twoGiven, hb]

end
end Lemmata.SpanningTreeXcLowerBound.Cap
