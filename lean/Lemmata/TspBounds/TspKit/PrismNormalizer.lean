module

public import Lemmata.TspBounds.TspKit.PrismCriteria

@[expose] public section

namespace Lemmata.TspBounds

/-! Regularize the logarithm by exp(-1000). For each sign word,
its local contribution divided by the regularized mass is at most
1/4^5. There are exactly 2^5 sign words. -/
noncomputable section
namespace Prism.LocalTest
open TspKit Finset TspCount Real
open scoped BigOperators
open Typical (Bits)
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096
variable {l : ℕ}

def tiny : ℝ := exp (-1000)
def slice (a : Core (Kind l)) (b : Rim (Kind l)) (u : Face) (t : Core Bool) (s : Core Bits) :=
  outerLaw b u * (innerLaw a s * best t s u)
def Z (a : Core (Kind l)) (b : Rim (Kind l)) (d : Signs) :=
  4^5 * (∑ u, 𝔼 t, ∑ s, if stamp t u = d then slice a b u t s else 0)
def probe : Question (Kind l) := fun a b d => log (tiny + Z a b d)

lemma tiny_pos : 0 < tiny := exp_pos _
lemma tiny_one : tiny ≤ 1 := exp_le_one_iff.mpr (by norm_num)
lemma prod_unit {I : Type} [Fintype I] {f : I → ℝ} (h : ∀ i ∈ univ, 0 ≤ f i)
    (hu : ∀ i ∈ univ, f i ≤ 1) : ∏ i, f i ≤ 1 := (prod_le_prod₀ h hu).trans_eq prod_const_one
lemma mul_unit {x y : ℝ} (h : x ≤ 1) (hg : 0 ≤ y) (hu : y ≤ 1) : x*y ≤ 1 :=
  (mul_le_of_le_one_left hg h).trans hu

lemma best_one (t s u) : best t s u ≤ 1 := by
  refine sup'_le _ _ (fun p _ => ?_)
  unfold candidate
  split
  · exact prod_unit (fun _ _ => weight_nn _ _ _) fun i _ => by
      unfold weight; split
      · exact exp_le_one_iff.mpr (by exact neg_nonpos.mpr (by positivity))
      exact zero_le_one
  exact zero_le_one

lemma innerLaw_one (a : Core (Kind l)) (s : Core Bits) : innerLaw a s ≤ 1 := by
  refine prod_unit (fun _ _ => coef_nn _ _) fun i _ => ?_
  have h (e) : bitRate (a i).x e ≤ 1 := by
    unfold bitRate;split; exact Kind.y_le _;exact le_rfl
  rw [coef,div_le_one (divisor_pos _)]
  exact (mul_unit (h _) (bitRate_nn (Kind.limit _).1 _) (h _)).trans (by unfold divisor;nlinarith)

lemma outerLaw_one (a : Rim (Kind l)) (s : Face) : outerLaw a s ≤ 1 := by
  refine prod_unit (fun _ _ => Kind.law_nn _ _) fun i _ => ?_
  exact (single_le_sum (f := (a i).law) (fun _ _ => Kind.law_nn _ _)
    (mem_univ (s i))).trans_eq (Kind.law_sum _)

lemma slice_nn (a : Core (Kind l)) (b u t s) : 0 ≤ slice a b u t s :=
  mul_nonneg (outerLaw_nn _ _) (mul_nonneg (innerLaw_nn _ _) (best_nn _ _ _))
lemma slice_one (a : Core (Kind l)) (b u t s) : slice a b u t s ≤ 1 :=
  mul_unit (outerLaw_one _ _) (mul_nonneg (innerLaw_nn _ _) (best_nn _ _ _))
    (mul_unit (innerLaw_one _ _) (best_nn _ _ _) (best_one _ _ _))

lemma Z_nn (a : Core (Kind l)) (b d) : 0 ≤ Z a b d :=
  mul_nonneg (by norm_num) (sum_nonneg fun _ _ => expect_nonneg fun _ _ =>
    sum_nonneg fun _ _ => by split;exact slice_nn _ _ _ _ _;exact le_rfl)
lemma Z_upper (a : Core (Kind l)) (b d) : Z a b d ≤ 268435456 := by
  have he : Z a b d ≤ 4^5 * (∑ _u : Face, 𝔼 _t : Core Bool, ∑ _s : Core Bits, (1:ℝ)) := by
    exact mul_le_mul_of_nonneg_left (sum_le_sum fun _ _ => expect_le_expect fun _ _ =>
      sum_le_sum fun _ _ => by split; exact slice_one _ _ _ _ _;exact zero_le_one) (by norm_num)
  exact he.trans_eq (by norm_num [Face,Rim,Core,Letter,Bits,Weave.Color])

lemma bounded : Test.bounded (probe (l := l)) := by
  intro a b d
  have hz : 0 < tiny + Z a b d := add_pos_of_pos_of_nonneg tiny_pos (Z_nn _ _ _)
  rw [probe,abs_le,RowTest.height]
  constructor
  · exact le_trans (by norm_num : (-1000000:ℝ) ≤ -1000)
      ((le_log_iff_exp_le hz).mpr (le_add_of_nonneg_right (Z_nn _ _ _)))
  refine (log_le_iff_le_exp hz).mpr ?_
  have he : exp 1000000 = exp 500000 * exp 500000 := by rw [← exp_add]; norm_num
  rw [he]
  nlinarith only [tiny_one,Z_upper a b d,add_one_le_exp 500000]

lemma rebate (a : Core (Kind l)) (b d) :
    Z a b d * exp (-probe a b d) ≤ 1 := by
  have hz : 0 < tiny + Z a b d := add_pos_of_pos_of_nonneg tiny_pos (Z_nn _ _ _)
  rw [probe,exp_neg,exp_log hz,← div_eq_mul_inv,div_le_one hz]
  exact le_add_of_nonneg_left tiny_pos.le

lemma normalized (a : Core (Kind l)) (b : Rim (Kind l)) :
    4^5*(∑ u, outerLaw b u * paid probe a b u) =
      ∑ d, Z a b d * exp (-probe a b d) := by
  have he (u t s) : (∑ d, (if stamp t u = d then slice a b u t s else 0) *
        exp (-probe a b d)) = outerLaw b u * (innerLaw a s * reduced probe a b t s u) := by
    simp [ite_mul,slice,reduced,mul_assoc]
  simp only [Z,mul_assoc,← mul_sum]
  congr 1
  simp only [sum_mul,expect_mul]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [← expect_sum_comm,paid,mul_expect]
  refine expect_congr rfl fun t _ => ?_
  rw [sum_comm,mul_sum]
  exact sum_congr rfl fun s _ => (he u t s).symm

theorem sound : Sound (probe (l := l)) := by
  refine ⟨bounded,fun a b => ?_⟩
  have he := (normalized a b).trans_le (sum_le_sum (fun d _ => rebate a b d))
  norm_num [Signs] at he
  linarith

end Prism.LocalTest
