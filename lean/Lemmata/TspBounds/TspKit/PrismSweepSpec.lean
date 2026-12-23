module

public import Lemmata.TspBounds.TspKit.PrismSweepSum
public import Lemmata.TspBounds.TspKit.DigitWord

@[expose] public section

namespace Lemmata.TspBounds

/-! The recursive integer traversal enumerates every ordered
internal word with its prescribed histogram exactly once. -/
namespace Prism.Tensor.Pack
open TspKit Finset Radix
open scoped BigOperators
set_option maxHeartbeats 1300000
variable {n : ℕ}

lemma one_eq (i : A) : one i = 8^i.val := by
  change (1:ℕ) <<< (3*i.val) = _
  rw [Nat.shiftLeft_eq,one_mul,pow_mul]
  rfl

lemma absent_zero {m : ℕ} {i : A} (h : absent m i = true) :
    digit 8 i.val m = 0 := by
  rw [absent,Nat.beq_eq] at h
  change m &&& (7 * one i) = 0 at h
  have he := congrArg (· >>> (3*i.val)) h
  have hh : (7 * one i) >>> (3*i.val) = 7 := by
    change (7*(1 <<< (3*i.val))) >>> (3*i.val) = 7
    rw [Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,one_mul,Nat.mul_div_cancel _ (by positivity)]
  rw [Nat.shiftRight_and_distrib,hh,show (7:ℕ) = 2^3-1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow,pow_mul] at he
  rw [Nat.zero_shiftRight] at he
  exact he

lemma eight_eq (f) : eight f = ∑ i, f i := by
  simp only [eight,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  change ((f 0+f 1)+(f 2+f 3))+((f 4+f 5)+(f 6+f 7)) =
    f 0+(f 1+(f 2+(f 3+(f 4+(f 5+(f 6+f 7))))))
  simp only [add_assoc]

lemma skip_zero (n v : ℕ) :
    (bif Nat.beq n 0 then 0 else Nat.mul n v) = n * v := by
  cases h : Nat.beq n 0 with
  | false => rfl
  | true => rw [Nat.beq_eq.mp h,zero_mul];rfl

lemma finish_eq (x v) : finish x v = votes x * Mirror.columns v :=
  skip_zero _ _

lemma sweep_eq (Z : WordT 6 → ℕ → ℕ) (hn : n ≤ 6) (m v : ℕ) (F : WordT n → WordT 6) :
    sweep Z n m v F = ∑ x : WordT n,
      if DigitWord.code 8 x = m then Z (F x) (run n x v) else 0 := by
  induction n generalizing m v with
  | zero =>
    rw [sweep,Fintype.sum_unique]
    have he (x : WordT 0) : DigitWord.code 8 x = 0 := by simp [DigitWord.code]
    by_cases h : m = 0
    · rw [he,h,run]; simp only [ite_true, Nat.beq_refl,Bool.cond_true]
      exact congrArg (fun x => Z (F x) v) (Subsingleton.elim _ _)
    have hh : Nat.beq m 0 = false := Bool.eq_false_iff.mpr (fun hc => h (Nat.beq_eq.mp hc))
    simp only [he,Ne.symm h,hh,ite_false,Bool.cond_false]
  | succ n ih =>
    rw [sweep,eight_eq,← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => A)),
      Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => ?_
    have he (x : WordT n) : run (n+1) (Fin.cons i x) v = run n x (mix n i v) := by
      rw [run,Fin.cons_zero]
      rfl
    simp only [Fin.consEquiv,Equiv.coe_fn_mk,he]
    cases ha : absent m i with
    | true =>
      simp only [Bool.cond_true]
      refine (sum_eq_zero fun x _ => ite_eq_right ?_).symm
      intro hx
      have hh := absent_zero ha
      rw [← hx] at hh
      exact (DigitWord.used (by omega : n+1 < 8) i x).ne' hh
    | false =>
      simp only [Bool.cond_false,ih (by omega)]
      have hm : one i ≤ m := by
        by_contra! h
        have h1 : m &&& (7*one i) = 0 := by
          have hp : m < 2^(3*i.val) := by rw [pow_mul];rw [one_eq] at h;exact h
          rw [← Nat.mod_eq_of_lt hp,← Nat.and_two_pow_sub_one_eq_mod,
            Nat.and_assoc,Nat.and_comm ((2:ℕ)^(3*i.val)-1),Nat.and_two_pow_sub_one_eq_mod,
            one_eq,show (8:ℕ)^i.val = 2^(3*i.val) by rw [pow_mul];rfl]
          simp
        exact Bool.noConfusion (ha.symm.trans (Nat.beq_eq.mpr h1))
      refine sum_congr rfl fun x _ => ?_
      rw [DigitWord.at_cons,← one_eq]
      exact if_congr (show DigitWord.code 8 x = m-one i ↔ one i+DigitWord.code 8 x = m by omega)
        rfl rfl

end Prism.Tensor.Pack
