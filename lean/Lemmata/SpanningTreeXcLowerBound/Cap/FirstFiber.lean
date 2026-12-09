module

public import Lemmata.SpanningTreeXcLowerBound.Cap.OnePin
-- As in `SpanningTreeSymmetricEF.GraphBridge`: supplemental import that permits kernel-checked
-- unfolding of `subtourSlack`/`edgeValue`; the public dependencies are the modules above.
import all Lemmata.SpanningTreeMinSplit.Trees

@[expose] public section
namespace Lemmata.SpanningTreeXcLowerBound.Cap
open Lemmata.SpanningTreeMinSplit Lemmata.SpanningTreeXcLowerBound Finset
open Lemmata.ExtendedFormulations (NonnegativeFactorization nonnegativeRank nonnegativeRank_le le_nonnegativeRank)
open scoped Classical
noncomputable section

variable {n : ℕ}

def middlePool (A : Set (Subtour n)) (b : Fin n) (o : Fin n → GX) :=
  forbidden A (groundX o) b ∩ (groundG o ∩ groundX o)

def firstGood (p : ℝ) (A : Set (Subtour n)) (a : Fin n) (x g : Fin n → Bool) :=
  univ.filter fun u : Triple n => (spine u).a = a ∧ legal A (spine u) x ∧
    fits (spine u) (fun i => (g i,x i)) ∧ 3*q p < delta (q p) A a (spine u).b (onSet g) (onSet x)

/-- At fixed first hub and both observations there is at most one dense second hub.
The remaining summation parameter is the middle tag in a *common* forbidden pool. -/
theorem first_fiber {p : ℝ} (hp : 0 < p) (h1 : p ≤ 1/16) (A : Set (Subtour n)) (a : Fin n) (x g : Fin n → Bool) :
    (∑ u ∈ firstGood p A a x g, capturedMass p A (spine u) (fun i => (g i,x i))) ≤
      singlePin p a (fun i => (g i,x i)) / (2*q p) := by
  let S := firstGood p A a x g; let o (i : Fin n) : GX := (g i,x i)
  have qp := q_bounds hp h1; have q₀ : 0 < q p := by linarith
  have q₁ : q p ≤ 1/4 := by linarith
  have W₀ := singlePin_nonneg hp h1 a o
  change (∑ u ∈ S, capturedMass p A (spine u) o) ≤ singlePin p a o / (2*q p)
  by_cases ne : S.Nonempty
  · obtain ⟨v,hv⟩ := ne
    let b := (spine v).b; let Z := middlePool A b o
    have B (u) (hu : u ∈ S) : (spine u).b = b := by
      apply dense_unique q₀ q₁ A a _ _ (onSet g) (onSet x) (mem_filter.mp hu).2.2.2.2 (mem_filter.mp hv).2.2.2.2
    have T (u) (hu : u ∈ S) : (spine u).t ∈ Z := by
      obtain ⟨_,_,hl,hf,_⟩ := mem_filter.mp hu
      have H := hf (spine u).t (by simp [tags]); have I := hl.2.2.1
      rw [B u hu] at I; refine mem_inter.mpr ⟨I,?_⟩
      have fit : o (spine u).t = (true,true) := by simpa [o,pinned,(spine u).at'.symm] using H
      simp [groundG,groundX,onSet,fit]
    have count : S.card ≤ Z.card := by
      apply card_le_card_of_injOn (fun (u : Triple n) => (spine u).t) (fun u hu => T u hu)
      intro u hu v' hv' e; apply DFunLike.ext; intro i; fin_cases i
      · exact (mem_filter.mp hu).2.1.trans (mem_filter.mp hv').2.1.symm
      · exact (B u hu).trans (B v' hv').symm
      · exact e
    have per (u) (hu : u ∈ S) : capturedMass p A (spine u) o ≤ singlePin p a o * (1-q p)^(Z.card-1) := by
      obtain ⟨_,ha,hl,hf,_⟩ := mem_filter.mp hu
      have H := capture_at_ground hp h1 A (spine u) o hf hl.2.2.1
      have cost : forbidden A (groundX o) (spine u).b ∩ enabled (spine u) o = Z.erase (spine u).t := by
        have forbiddenEq := hl.2.2.2.2
        change forbidden A (groundX o) (spine u).b \ tags (spine u) = _ at forbiddenEq
        ext i; simp only [enabled_eq,mem_inter,mem_sdiff,mem_erase,middlePool,Z,← B u hu]
        have e := Iff.of_eq (congrArg (fun F : Finset (Fin n) => i ∈ F) forbiddenEq)
        simp only [mem_sdiff,mem_erase] at e; tauto
      have den : delta (q p) A (spine u).a (spine u).b (groundG o) (groundX o) ≤ 1 := by
        rw [← bias_sum (V := Fin n) (q p)]; apply sum_le_sum; intro R _; split_ifs
        · rfl
        · exact bias_nonneg q₀.le (by linarith) R
      rw [cost,card_erase_of_mem (T u hu),view_singlePin hp h1 _ o hf,ha] at H
      rw [ha] at den
      exact H.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (pow_nonneg (by linarith) _) den) W₀)
    have peak := peak_bound q₀ q₁ Z.card (card_pos.mpr ⟨_,T v hv⟩)
    calc
      _ ≤ ∑ _u ∈ S, singlePin p a o * (1-q p)^(Z.card-1) := sum_le_sum per
      _ = (S.card:ℝ)*(singlePin p a o * (1-q p)^(Z.card-1)) := by simp
      _ ≤ (Z.card:ℝ)*(singlePin p a o * (1-q p)^(Z.card-1)) := mul_le_mul_of_nonneg_right (by exact_mod_cast count) (mul_nonneg W₀ (pow_nonneg (by linarith) _))
      _ ≤ _ := by simpa [div_eq_mul_inv,mul_left_comm,mul_comm,mul_assoc] using mul_le_mul_of_nonneg_left peak W₀
  · rw [not_nonempty_iff_eq_empty.mp ne,sum_empty]; positivity

end
end Lemmata.SpanningTreeXcLowerBound.Cap
