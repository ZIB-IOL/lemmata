module

public import Lemmata.TspBounds.TspKit.PrismPacketChange

@[expose] public section

namespace Lemmata.TspBounds

/-! Real weights of the individual short words under the fair exterior
law. The signed mass is the difference of the two zero-price packets. -/
noncomputable section
namespace Prism.Strata.Tilt
open Tensor Real Finset
open Typical (halfspin)
open scoped BigOperators
set_option maxHeartbeats 1300000

def retain (B : Rim ℝ) (d : Signs) (u : Tensor.Short) :=
  16 * (∑ h, lawH B h * ∑ p, ∑ t, Tensor.base t u (shift (offset h) d) p)
def kernel (y : Core ℝ) (B : Rim ℝ) (d : Signs) (u : Tensor.Short) :=
  Tensor.scale y u * retain B d u

lemma kernel_nn {y : Core ℝ} {B : Rim ℝ} (hy : ∀ i, allowed (y i)) (hb : ∀ j, bounded (B j))
    (d u) : 0 ≤ kernel y B d u :=
  mul_nonneg (scale_nn (fun j => (hy j).1) _)
    (mul_nonneg (by norm_num) (sum_nonneg fun _ _ => mul_nonneg (lawH_nn hb _)
      (sum_nonneg fun _ _ => sum_nonneg fun _ _ => base_nn _ _ _ _)))

lemma kernel_sum (y B d) : ∑ u, kernel y B d u = fair y B d := by
  simp only [kernel,retain,fair,total,entry,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun h _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun t _ => sum_congr rfl fun u _ => by ring

lemma retain_flip (i B d u) :
    retain B (shift (delta i) d) (Tensor.flip i u) = retain B d u := by
  unfold retain
  refine congrArg ((16:ℝ)*·) (sum_congr rfl fun h _ => congrArg (lawH B h * ·)
    (sum_congr rfl fun p _ => ?_))
  rw [← Equiv.sum_comp (twist i),shift_comm (offset h)]
  simp only [base_flip]

lemma kernel_move (y B d r) :
    ∑ u, kernel y B d u * multiplier r u = prefactor y r * fair (move y r) B d := by
  rw [← kernel_sum,mul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [kernel,kernel,mul_right_comm,moved,mul_assoc]

lemma kernel_signed (i y B d) :
    ∑ u, kernel y B d u * halfspin (u i) =
      (fair (Function.update y i 0) B d -
        fair (Function.update y i 0) B (shift (delta i) d)*y i^2)/(1+y i^2) := by
  rw [← kernel_sum,← kernel_sum,← Equiv.sum_comp (Tensor.flip i)
    (kernel (Function.update y i 0) B (shift (delta i) d)),sum_mul,← sum_sub_distrib,sum_div]
  refine sum_congr rfl fun u _ => ?_
  simp only [kernel,retain_flip]
  rw [mul_right_comm,scale_spin]
  ring

lemma signed_eq (i y B d) :
    LocalTest.tiny * Walsh.Z (y i) + (∑ u, kernel y B d u * halfspin (u i)) =
      Prediction.signed i y B d := by
  rw [kernel_signed,Prediction.signed,Tensor.sample,Tensor.sample,Walsh.Z]
  ring

lemma direct (y B d r) :
    LocalTest.tiny * tax r (Walsh.Z ∘ y) + (∑ u, kernel y B d u * tax r (halfspin ∘ u)) =
      ∑ i, r i * Prediction.signed i y B d := by
  simp only [tax,mul_sum,Function.comp_apply]
  rw [sum_comm (f := fun u i => kernel y B d u * (r i * halfspin (u i))),← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← signed_eq,mul_add,mul_sum,mul_left_comm]
  exact congrArg (_+·) (sum_congr rfl fun _ _ => by ring)

end Prism.Strata.Tilt
