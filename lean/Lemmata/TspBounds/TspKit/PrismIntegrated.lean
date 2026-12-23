module

public import Lemmata.TspBounds.TspKit.PrismRaisedBlocks

@[expose] public section

namespace Lemmata.TspBounds

/-! Expectations of the three ordered sums. The factors 90, 18
and 36 count the possible ordered positions. -/
noncomputable section
namespace Prism.Tensor.Pack.Quad
open TspKit Finset Bernstein
open scoped BigOperators
set_option maxHeartbeats 1800000
variable (D : Data) (p : Law A) (q : Law C)

lemma liftedA_mean (i j) :
    Bernstein.mean x5 y2 p q (fun x y => liftedA D x y i j) =
    Bernstein.mean x4 y2 p q (rawA D i j) := by
  rw [liftedA_eq,mean_mul,elevateT xe5_ok]
  push_cast
  ring
lemma liftedC_mean (i j) :
    Bernstein.mean x5 y2 p q (fun x y => liftedC D x y i j) =
    Bernstein.mean x5 y1 p q (rawC D i j) := by
  rw [liftedC_eq,mean_mul,elevateC ye2_ok]
  push_cast
  ring

lemma integralA :
    Bernstein.mean x6 y3 p q (pullA D) =
      90 * Bernstein.mean x5 y2 p q (fun x y => p.bilinear p (liftedA D x y)) := by
  rw [pullA,markT xe6_ok,mean_bilinear]
  simp only [markT xe5_ok,elevateC ye3_ok,liftedA_mean,Law.bilinear,Law.integrate,mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  push_cast
  ring

lemma integralB :
    Bernstein.mean x6 y3 p q (pullB D) =
      18 * Bernstein.mean x5 y2 p q (fun x y => p.bilinear q (liftedB D x y)) := by
  rw [pullB,markT xe6_ok,mean_bilinear]
  simp only [markC ye3_ok,liftedB_eq,Law.bilinear,Law.integrate,mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  push_cast
  ring

lemma integralC :
    Bernstein.mean x6 y3 p q (pullC D) =
      36 * Bernstein.mean x5 y2 p q (fun x y => q.bilinear q (liftedC D x y)) := by
  rw [pullC,markC ye3_ok,mean_bilinear]
  simp only [markC ye2_ok,elevateT xe6_ok,liftedC_mean,Law.bilinear,Law.integrate,mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  push_cast
  ring

def correction (D : Data) (x : I) (y : J) :=
  (1/180)*pullA D x y + (1/18)*pullB D x y + (1/72)*pullC D x y

lemma correction_eq (k : PairLaw) :
    Bernstein.mean x6 y3 k.left k.right (correction D) =
    (1/2)*Bernstein.mean x5 y2 k.left k.right (form D k) := by
  unfold correction form
  simp only [mean_add,mean_mul,integralA,integralB,integralC]
  ring

lemma correction_le (k : PairLaw) (h : Valid D) (u : UnitMass x6 y3 k.left k.right) :
    Bernstein.mean x6 y3 k.left k.right (correction D) ≤
    dueMean k + adjustment + 2*matrixError := by
  have he := mean_le x5 y2 k.left k.right (matrix_le h k)
  rw [((u.lowerT xe6_ok).lowerC ye3_ok).const] at he
  rw [correction_eq]
  linarith only [he]

end Prism.Tensor.Pack.Quad
