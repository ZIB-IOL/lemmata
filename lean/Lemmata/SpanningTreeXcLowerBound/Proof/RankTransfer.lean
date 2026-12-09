module

public import Lemmata.SpanningTreeMinSplit.FullSlack
public import Mathlib.Tactic
-- As in `SpanningTreeSymmetricEF.GraphBridge`: the published API of `spanning-tree-min-split`
-- hides the bodies of `subtourSlack` and `edgeValue`; this supplemental import permits
-- kernel-checked unfolding. The public dependencies are the modules imported above.
import all Lemmata.SpanningTreeMinSplit.Trees

@[expose] public section
/-! Weighted positive-rectangle certificates, indexed by plant descriptions (not distinct cells).
Specialized below to the genuine full graph slack and the ENat nonnegative rank in Lemmata. -/
namespace Lemmata.SpanningTreeXcLowerBound
open Lemmata.SpanningTreeMinSplit
open Lemmata.ExtendedFormulations (NonnegativeFactorization nonnegativeRank nonnegativeRank_le le_nonnegativeRank)
open scoped BigOperators Classical
noncomputable section

variable {I J Ω : Type*} [Fintype Ω]

/-- The probability sample space can map many descriptions to one slack entry. -/
def mass (w : Ω → ℝ) (P : Ω → Prop) : ℝ := ∑ x, if P x then w x else 0

theorem total_le_size_mul_cap {M : I → J → ℝ} {k : ℕ}
    (F : NonnegativeFactorization M k) (row : Ω → I) (col : Ω → J) (w : Ω → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hpos : ∀ x, 0 < M (row x) (col x)) (C : ℝ)
    (cap : ∀ (A : Set I) (B : Set J), (∀ i ∈ A, ∀ j ∈ B, 0 < M i j) →
      mass w (fun x => row x ∈ A ∧ col x ∈ B) ≤ C) : (∑ x, w x) ≤ k * C := by
  classical
  let P (l : Fin k) (x : Ω) := 0 < F.left l (row x) ∧ 0 < F.right l (col x)
  have hit (x : Ω) : ∃ l, P l x := by
    by_contra! h
    have hz : ∀ l, F.left l (row x) * F.right l (col x) ≤ 0 := by
      intro l
      by_contra! hlt
      rcases (mul_pos_iff.mp hlt) with hgood | hbad
      · exact h l hgood
      · exact (F.left_nonneg l (row x)).not_gt hbad.1
    exact (hpos x).not_ge ((F.reconstruct ..) ▸ Finset.sum_nonpos (fun l _ => hz l))
  have one (l : Fin k) : mass w (P l) ≤ C := by
    apply cap {i | 0 < F.left l i} {j | 0 < F.right l j}
    intro i hi j hj
    rw [F.reconstruct]
    exact lt_of_lt_of_le (mul_pos hi hj) (Finset.single_le_sum
      (fun z _ => mul_nonneg (F.left_nonneg z i) (F.right_nonneg z j)) (Finset.mem_univ l))
  calc
    ∑ x, w x ≤ ∑ x, ∑ l, if P l x then w x else 0 := by
      apply Finset.sum_le_sum; intro x _
      obtain ⟨l,hl⟩ := hit x
      calc
        w x = (if P l x then w x else 0) := by simp [hl]
        _ ≤ _ := Finset.single_le_sum (f := fun z => if P z x then w x else 0)
          (fun z _ => by split_ifs <;> positivity [hw x]) (Finset.mem_univ l)
    _ = ∑ l, mass w (P l) := by
      unfold mass; rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro l _; apply Finset.sum_congr rfl; intro x _
      by_cases h : P l x <;> simp [h]
    _ ≤ ∑ _l : Fin k, C := Finset.sum_le_sum (fun l _ => one l)
    _ = _ := by simp

/-- A certificate for subtour rows lower bounds rank of the *full* matrix. -/
theorem full_rank_of_witness {n b : ℕ} (row : Ω → Subtour n) (col : Ω → Tree n)
    (w : Ω → ℝ) (hw : ∀ x, 0 ≤ w x) (hpos : ∀ x, 0 < subtourSlack (col x) (row x).val)
    (C : ℝ) (hC : 0 < C) (htotal : (b : ℝ) * C ≤ ∑ x, w x)
    (cap : ∀ (A : Set (Subtour n)) (B : Set (Tree n)),
      (∀ i ∈ A, ∀ j ∈ B, 0 < subtourSlack j i.val) →
      mass w (fun x => row x ∈ A ∧ col x ∈ B) ≤ C) :
    (b : ℕ∞) ≤ nonnegativeRank (fullSlack n) := by
  apply le_nonnegativeRank
  intro k F
  let G : NonnegativeFactorization (fun (i : Subtour n) (j : Tree n) => subtourSlack j i.val) k :=
    ⟨fun l i => F.left l (.inl i), F.right, fun l i => F.left_nonneg l (.inl i),
      F.right_nonneg, fun i j => F.reconstruct (.inl i) j⟩
  have hk := htotal.trans (total_le_size_mul_cap G row col w hw hpos C cap)
  have hbk : (b : ℝ) ≤ k := le_of_mul_le_mul_right hk hC
  exact_mod_cast hbk

end
end Lemmata.SpanningTreeXcLowerBound
