module

public import Lemmata.TspBounds.TspKit.PrismEliminate
public import Lemmata.TspBounds.TspKit.PrismSpinTest

@[expose] public section

namespace Lemmata.TspBounds

/-! A true upper bound on the packet before the exterior spins.
Collapse the exact upward integer table by the six exponents. -/
noncomputable section
namespace Prism.Tensor.Pack
open TspKit Real Finset Radix
open scoped BigOperators
set_option maxHeartbeats 500000
abbrev Powers := Tri 6
def expo (q k : Word) : Powers := fun i =>
  if q i then 1 else if k i then 2 else 0
def amount (d : Signs) (q k : Word) := ∑ p, integer q (shift (action k) d) p
def coeff (d : Signs) (s : Powers) :=
  ∑ q, ∑ k, if expo q k = s then amount d q k else 0

lemma mon_eq (x : WordT 6) (q k) : mon x (expo q k) =
    monomial q k (T ∘ x) / denominator (T ∘ x) := by
  rw [mon,monomial,denominator,← prod_div_distrib]
  exact prod_congr rfl fun i _ => by
    cases hq : q i <;> cases hk : k i <;> norm_num [times,expo,hq,hk]

lemma single_sum (f : Powers → ℝ) (s : Powers) (v : ℝ) :
    (∑ j, f j * (if s = j then v else 0)) = f s * v := by
  simp only [mul_ite,mul_zero,sum_ite_eq,mem_univ,ite_true]

lemma rescale (a b c d : ℝ) (hc : 0 < c) (hd : 0 < d) :
    c * (16/d * (a * (b/c))) = 16*(a/d*b) := by field_simp

lemma regroup (d) (f : Powers → ℝ) :
    (∑ s, f s * coeff d s) =
      ∑ q, ∑ k, f (expo q k) * amount d q k := by
  simp only [coeff,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun q _ => by
    rw [sum_comm]
    exact sum_congr rfl fun k _ => single_sum f _ _

lemma summed (x : WordT 6) (d) :
    (units:ℝ) * total (T ∘ x) d ≤ 16*(∑ s, mon x s * coeff d s) := by
  rw [regroup]
  have hi (p : Mask) := (integer_bound (y := T ∘ x) (fun i => (T_ok _).1) d p).1
  let y := T ∘ x
  have he (p : Mask) : (units:ℝ)*entry y d p ≤
      16*(∑ q, ∑ k, mon x (expo q k) * integer q (shift (action k) d) p) := by
    refine (mul_le_mul_of_nonneg_left (hi p) Tensor.scale_pos.le).trans_eq ?_
    simp only [recover,realTable,mul_sum]
    refine sum_congr rfl fun q _ => sum_congr rfl fun k _ => ?_
    rw [mon_eq]
    exact rescale _ _ _ _ Tensor.scale_pos (denominator_pos _)
  rw [total,mul_sum]
  refine (sum_le_sum (s := univ) (fun p _ => he p)).trans_eq ?_
  simp only [← mul_sum,amount,Nat.cast_sum]
  rw [sum_comm]
  refine congrArg ((16:ℝ) * ·) (sum_congr rfl fun q _ => ?_)
  rw [sum_comm]
  simp only [mul_sum]

lemma mon_total (x : WordT 6) : 1 ≤ ∑ s, mon x s := by
  have he := Fintype.prod_sum (fun (i : Fin 6) (j : Fin 3) => times j (T (x i)))
  rw [show (∑ s, mon x s) = _ from he.symm]
  apply one_le_prod₀
  intro i _
  rw [Fin.sum_univ_three]
  norm_num [times]
  have := (T_ok (x i)).1
  field_simp
  linarith

end Prism.Tensor.Pack
