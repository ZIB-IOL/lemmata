module

public import Lemmata.SpanningTreeXcLowerBound.Cap.Levels

@[expose] public section
namespace Lemmata.SpanningTreeXcLowerBound.Cap
open scoped Classical
noncomputable section

/-- Lower tangent bound for a natural power without calculus. -/
private theorem pow_gap (k : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (k+1 : ℝ) * a^k * (b-a) ≤ b^(k+1) - a^(k+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hb := ha.trans hab
    have H := mul_le_mul_of_nonneg_right ih ha
    have G := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha hab (k+1)) (sub_nonneg.mpr hab)
    push_cast; simp only [pow_succ] at H G ⊢; nlinarith only [H,G]

def kernel (e : ℕ) (y : ℝ) := e*y*(1-y)^(e-1)

theorem kernel_step (e : ℕ) {y : ℝ} (hy : 0 ≤ y) (hy' : y ≤ 1) :
    kernel e y ≤ 2*((1-y/2)^e-(1-y)^e) := by
  cases e with
  | zero => simp [kernel]
  | succ k =>
    have H := pow_gap k (a := 1-y) (b := 1-y/2) (by linarith) (by linarith)
    simp [kernel]; nlinarith only [H]

theorem kernel_nonneg (e : ℕ) {y : ℝ} (hy : 0 ≤ y) (hy' : y ≤ 1) : 0 ≤ kernel e y := by unfold kernel; positivity

/-- Finite telescoping on exactly the shifted dyadic arguments, for every fixed e. -/
theorem dyadic_kernel_prefix (e m : ℕ) :
    (∑ j ∈ Finset.range m, kernel e (prob j)) ≤ 2*((1-prob m)^e - (1-prob 0)^e) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hm : 0 ≤ prob m := by unfold prob; positivity
    have hm' : prob m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have H := kernel_step e hm hm'
    have hstep : prob (m+1) = prob m / 2 := by simp [prob,pow_succ,div_eq_mul_inv]
    rw [Finset.sum_range_succ, hstep]; linarith

theorem dyadic_kernel_levels (n e : ℕ) : (∑ j ∈ levels n, kernel e (2*prob j)) ≤ 2 := by
  let m := Nat.log 2 n / 4
  have pos (j : ℕ) : 0 ≤ kernel e (prob j) := kernel_nonneg _ (by unfold prob; positivity) (pow_le_one₀ (by norm_num) (by norm_num))
  have sub : levels n ⊆ (Finset.range m).image Nat.succ := by
    intro j hj; have h := Finset.mem_Icc.mp hj
    exact Finset.mem_image.mpr ⟨j-1, Finset.mem_range.mpr (by dsimp [m]; omega), by omega⟩
  have eq (j : ℕ) : 2*prob (j+1) = prob j := by unfold prob; rw [pow_succ]; ring
  calc
    _ ≤ ∑ j ∈ (Finset.range m).image Nat.succ, kernel e (2*prob j) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg sub; intro j hj _
      obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hj; rw [eq]; exact pos z
    _ = ∑ j ∈ Finset.range m, kernel e (prob j) := by rw [Finset.sum_image (fun _ _ _ _ h => Nat.succ.inj h)]; simp only [eq]
    _ ≤ _ := dyadic_kernel_prefix e m
    _ ≤ 2 := by
      have hm : 0 ≤ prob m := by unfold prob; positivity
      have hm' : prob m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have H := pow_le_one₀ (sub_nonneg.mpr hm') (show 1-prob m ≤ 1 by linarith) (n := e)
      have h₀ : 0 ≤ (1-prob 0)^e := by simp [prob]
      linarith
end
end Lemmata.SpanningTreeXcLowerBound.Cap
