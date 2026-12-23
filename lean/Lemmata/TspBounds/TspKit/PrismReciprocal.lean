module

public import Lemmata.TspBounds.TspKit.PrismFlip
public import Lemmata.TspBounds.TspKit.PairSeries

@[expose] public section

namespace Lemmata.TspBounds

/-! Pairing an internal switch on the exact minimum-toll tensor. -/
noncomputable section
namespace Prism.Tensor
open TspKit Real Finset TspCount LocalTest LogChord
open scoped BigOperators
open Typical (Bits spin)
open Weave (Color)
set_option maxHeartbeats 1300000
variable {y : Core ℝ}

lemma factor_pair (s : Bits) : Reciprocal (fun x => factor x s) (fun x => factor x (mirror s)) := by
  rcases s with ⟨a,b⟩
  cases a <;> cases b
  · exact ⟨1,0,0,by norm_num,le_rfl,le_rfl,fun x => by simp [factor,mirror,sq]⟩
  · exact ⟨0,1,0,le_rfl,by norm_num,le_rfl,fun x => by simp [factor,mirror]⟩
  · exact ⟨0,1,0,le_rfl,by norm_num,le_rfl,fun x => by simp [factor,mirror]⟩
  exact ⟨0,0,1,le_rfl,le_rfl,by norm_num,fun x => by simp [factor,mirror,sq]⟩

def rest (i : Fin 6) (y : Core ℝ) (s : Short) := ∏ j ∈ univ.erase i, factor (y j) (s j)

lemma remove (i : Fin 6) (y : Core ℝ) (s : Short) (x : ℝ) :
    scale (Function.update y i x) s = factor x (s i) * rest i y s := by
  rw [scale,← mul_prod_erase _ _ (mem_univ i),Function.update_self]
  exact congrArg (factor x (s i) * ·) (prod_congr rfl fun j hj => by
    rw [Function.update_of_ne (mem_erase.mp hj).1])

lemma rest_flip (i : Fin 6) (y : Core ℝ) (s : Short) : rest i y (flip i s) = rest i y s := by
  refine prod_congr rfl fun j hj => ?_
  change factor _ (if i = j then _ else _) = _
  rw [ite_eq_right (Ne.symm (mem_erase.mp hj).1)]

lemma term_pair (hy : ∀ i, 0 ≤ y i) (i : Fin 6) (t : Signals) (s : Short) (d : Signs) (p : Mask) :
    Reciprocal
      (fun x => scale (Function.update y i x) s * base t s d p)
      (fun x => scale (Function.update y i x) (flip i s) *
        base (twist i t) (flip i s) (shift (delta i) d) p) := by
  have he : flip i s i = mirror (s i) := by
    change (if i = i then _ else _) = _
    rw [ite_eq_left rfl]
  have hr : 0 ≤ rest i y s := prod_nonneg fun _ _ => factor_nn (hy _) _
  simp only [remove,base_flip,rest_flip,he,mul_assoc]
  simp_rw [mul_comm (factor _ _)]
  exact Reciprocal.mul (mul_nonneg hr (base_nn _ _ _ _)) (factor_pair _)

lemma entry_pair (hy : ∀ i, 0 ≤ y i) (i : Fin 6) (d : Signs) (p : Mask) :
    Reciprocal (fun x => entry (Function.update y i x) d p)
      (fun x => entry (Function.update y i x) (shift (delta i) d) p) := by
  have he (x : ℝ) : entry (Function.update y i x) (shift (delta i) d) p =
      16*(∑ t, ∑ s, scale (Function.update y i x) (flip i s) *
        base (twist i t) (flip i s) (shift (delta i) d) p) := by
    unfold entry
    rw [← Equiv.sum_comp (twist i)]
    refine congrArg ((16:ℝ) * ·) (sum_congr rfl fun t _ => ?_)
    exact (Equiv.sum_comp (flip i) _).symm
  simp only [he]
  refine Reciprocal.mul (by norm_num : (0:ℝ) ≤ 16) ?_
  apply Reciprocal.sum
  intro t
  apply Reciprocal.sum
  exact fun s => term_pair hy i t s d p

end Prism.Tensor
