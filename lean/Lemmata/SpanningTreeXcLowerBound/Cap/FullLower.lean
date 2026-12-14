module

public import Lemmata.SpanningTreeXcLowerBound.Cap.Charges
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
private theorem rare_total (u : Triple n) : (∑ x, rareTerm n u x) = 1/(n:ℝ)^7 := by
  let s := spine u; let P (i : Fin n) (b : Bool) := i ∈ tags s → b = true
  have num : (∑ x : Fin n → Bool, if admissible s x then (1:ℝ) else 0) = 2^(n-3) := by
    have H := cylinder (fun (_ : Fin n) (_ : Bool) => (1:ℝ)) P
    have law (i : Fin n) : (∑ b, if P i b then (1:ℝ) else 0) = if i ∈ (tags s)ᶜ then 2 else 1 := by
      by_cases h : i ∈ tags s <;> simp [P,h]
    have hc : (tags s)ᶜ.card = n-3 := by simp [tags,card_compl,s.ab,s.at',s.bt]; omega
    calc
      _ = ∑ z : Fin n → Bool, if ∀ i, P i (z i) then ∏ _i : Fin n, (1:ℝ) else 0 := by
        apply sum_congr rfl; intro z _; simp only [prod_const_one]; congr 2
      _ = ∏ i, ∑ b, if P i b then (1:ℝ) else 0 := by
        convert H using 1
        · apply sum_congr (Finset.ext fun i => by simp); intro z _; split_ifs <;> rfl
        · apply prod_congr rfl; intro i _; apply sum_congr rfl; intro b _; split_ifs <;> rfl
      _ = _ := by simp_rw [law]; rw [Fintype.prod_ite_mem,prod_const,hc]
  calc
    _ = ∑ x, (if admissible s x then (1:ℝ) else 0) * ((1/2)^(n-3)*(1/(n:ℝ)^7)) := by
      apply sum_congr rfl; intro x _; simp [rareTerm,s,ite_mul]
    _ = _ := by rw [← sum_mul,num]; simp

private theorem twice_pow_cancel (n k : ℕ) (hk : k ≤ n) : (2:ℝ)^n * (1/2:ℝ)^(n-k) = 2^k := by
  conv_lhs => lhs; rw [show n = k + (n-k) by omega,pow_add]
  simp

theorem exception_target {n : ℕ} (hn : 2^20 ≤ n) (A : Set (Subtour n)) : exceptionTarget n A := by
  intro j hj; obtain ⟨hp,h1⟩ := level_bounds hj
  let p := prob j; let N := (Fintype.card (Triple n) : ℝ)
  have big : 3 ≤ n := by omega
  have HN : 0 < N := by
    dsimp [N]; rw [triple_card]; exact_mod_cast Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  have NE : N = (n:ℝ)*(n-1)*(n-2) := by
    dsimp only [N]; rw [triple_card]; push_cast [Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_sub (by omega : 2 ≤ n)]; ring
  have Hlog : 1 ≤ Real.log n := by
    have H : (4:ℝ) ≤ n := by exact_mod_cast (show 4 ≤ n by omega)
    have L := Real.log_le_log (by norm_num : (0:ℝ)<4) H
    rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow] at L
    norm_num at L; linarith [Real.log_two_gt_d9]
  have e3 := twice_pow_cancel n 3 big; have e1 := twice_pow_cancel n 1 (by omega)
  have den := (q_bounds hp h1).1
  have scalar := exceptional_scalar hp h1 den Hlog
  have prec : (2:ℝ)^n * endpointCost p n ≤ 75*Real.log n / p^2 := by
    refine le_trans (le_of_eq ?_) scalar
    unfold endpointCost threshold; change _ = (8/(2*p)+32/q p)*(3+8*Real.log n/(2*p))
    linear_combination (2*(3+8*Real.log n/(2*p))/(2*(2*p)))*e3 + (32*(3+8*Real.log n/(2*p))/(2*q p))*e1
  have allX := sum_le_sum (s := (univ : Finset (Fin n → Bool))) (fun x _ => exceptional_ground hp h1 (by omega) A x)
  rw [sum_add_distrib,sum_comm] at allX
  simp only [rare_total,sum_const,card_univ,nsmul_eq_mul,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat] at allX
  have D : (1:ℝ)/p^2 = 4^j := by
    simp only [p,prob,one_div, inv_pow, inv_inv, ← pow_mul]
    rw [Nat.mul_comm j 2,pow_mul]; norm_num
  unfold exceptionProb; simp_rw [pool_sum]; change N⁻¹ * _ ≤ _
  calc
    _ ≤ N⁻¹ * (N*(1/(n:ℝ)^7) + (2:ℝ)^n * endpointCost p n) := mul_le_mul_of_nonneg_left allX (by positivity)
    _ ≤ N⁻¹ * (N*(1/(n:ℝ)^7) + 75*Real.log n / p^2) := by gcongr
    _ = _ := by rw [← NE, ← D]; field_simp [HN.ne']

/-- Uniform loss bound for the actual decoupled witness, without a cap premise. -/
theorem uniform_cap {n : ℕ} (hn : 2^20 ≤ n) (A : Set (Subtour n)) : budget n A < 25 :=
  cap_of_exception hn A (exception_target hn A)

theorem full_rank_lower {n : ℕ} (hn : 2^20 ≤ n) :
    ((n.choose 2 * (Nat.log 2 n / 4 - 3) / 25 : ℕ) : ℕ∞) ≤ nonnegativeRank (fullSlack n) :=
  rank_of_exception hn (exception_target hn)

end
end Lemmata.SpanningTreeXcLowerBound.Cap
