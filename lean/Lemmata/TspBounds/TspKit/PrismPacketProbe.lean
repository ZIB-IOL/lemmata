module

public import Lemmata.TspBounds.TspKit.PrismPacketPrice

@[expose] public section

namespace Lemmata.TspBounds

/-! A bounded log normalizer for the tilted count, uniform over the
finite kind alphabet and all plans. -/
noncomputable section
namespace Prism.Strata.Plan
open TspKit Tensor Real Finset LocalTest
open scoped BigOperators
set_option maxHeartbeats 1300000
variable {l n : ℕ} (p : Plan)

def heat (a : Core (Kind l)) (b : Rim (Kind l)) (d : Signs) :=
  p.tilt (Scalar.label ∘ a) (Scalar.label ∘ b) d
def ask : Question (Kind l) := fun a b d => p.logPay (Scalar.label ∘ a) (Scalar.label ∘ b) d
def weight (a : Core (Kind l)) (b : Rim (Kind l)) (d : Signs) (x : Tensor.Short) :=
  Tilt.multiplier (p.heat a b d) x
def volume (a : Core (Kind l)) (b : Rim (Kind l)) (d : Signs) :=
  Tilt.shifted (p.heat a b d) (freq (Scalar.label ∘ a)) (Scalar.label ∘ b) d

lemma volume_nn (a : Core (Kind l)) (b d) : 0 ≤ p.volume a b d :=
  Tilt.shifted_nn (freq_ok _) _ _ _
lemma weight_pos (a : Core (Kind l)) (b d x) : 0 < p.weight a b d x := exp_pos _

lemma volume_eq (a : Core (Kind l)) (b d) :
    p.volume a b d = 4^5*(∑ u, 𝔼 t, ∑ x, if stamp t u = d then
      LocalTest.slice a b u t x * p.weight a b d x else 0) := by
  rw [volume,Tilt.expand_shifted]
  simp only [Function.comp_apply,Scalar.v_label,Scalar.u_label,weight,LocalTest.slice,outerLaw,innerLaw]
  refine congrArg ((4:ℝ)^5 * ·) (sum_congr rfl fun u _ => expect_congr rfl fun t _ =>
    sum_congr rfl fun x _ => ?_)
  split <;> ring

lemma volume_le (a : Core (Kind l)) (b d) :
    p.volume a b d ≤ LocalTest.Z a b d * exp 1 := by
  rw [volume_eq,LocalTest.Z,mul_assoc]
  simp only [sum_mul,expect_mul]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun u _ => expect_le_expect fun t _ =>
    sum_le_sum fun x _ => ?_) (by norm_num)
  split
  · exact mul_le_mul_of_nonneg_left (Tilt.extra (p.tilt_abs _ _ _) _) (slice_nn _ _ _ _ _)
  simp

lemma ask_eq (a : Core (Kind l)) (b d) :
    p.ask a b d = log (tiny*exp (-1)+p.volume a b d) := rfl
lemma positive (a : Core (Kind l)) (b d) : 0 < tiny*exp (-1)+p.volume a b d :=
  add_pos_of_pos_of_nonneg (mul_pos tiny_pos (exp_pos _)) (p.volume_nn _ _ _)

lemma ask_bound (a : Core (Kind l)) (b d) : |p.ask a b d| ≤ 1001 := by
  rw [ask_eq,abs_le]
  constructor
  · rw [le_log_iff_exp_le (p.positive _ _ _),tiny,← exp_add]
    norm_num
    exact p.volume_nn _ _ _
  rw [log_le_iff_le_exp (p.positive _ _ _)]
  have he := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 1000) 5
  norm_num [Finset.sum_range_succ,Nat.factorial] at he
  have hh : tiny + LocalTest.Z a b d ≤ exp 1000 := by
    linarith only [he,tiny_one,Z_upper a b d]
  have hv := mul_le_mul_of_nonneg_right hh (exp_pos 1).le
  rw [← exp_add,show (1000:ℝ)+1 = 1001 by norm_num,add_mul] at hv
  exact le_trans (add_le_add (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (by norm_num : (-1:ℝ) ≤ 1)) tiny_pos.le) (p.volume_le _ _ _)) hv

lemma rebate (a : Core (Kind l)) (b d) :
    p.volume a b d * exp (-p.ask a b d) ≤ 1 := by
  rw [ask_eq,exp_neg,exp_log (p.positive _ _ _),← div_eq_mul_inv,div_le_one (p.positive _ _ _)]
  exact le_add_of_nonneg_left (mul_nonneg tiny_pos.le (exp_pos _).le)

lemma Ready.saving {p : Plan} [NeZero n] {z : Kinds l n} (h : p.Ready (Scalar.label ∘ z)) :
    (𝔼 k, localTerm (z k)) + 2/15*Test.center p.ask z +
     (𝔼 k, p.activity (Scalar.label (z k))) + (𝔼 k, p.junction (Scalar.label (z k)))/2 ≤ target := by
  have he := h.price
  simp only [Function.comp_apply,Scalar.fee_label] at he
  exact he

end Prism.Strata.Plan
