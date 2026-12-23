module

public import Lemmata.TspBounds.TspKit.PrismColumns
public import Lemmata.TspBounds.TspKit.PrismDeduct
public import Lemmata.TspBounds.TspKit.PrismMoments

@[expose] public section

namespace Lemmata.TspBounds

/-! The two unnormalized masses at a physical position. The
integer certificate pays a relative error of one in 100 million
on the unfavorable side of each inequality. -/
noncomputable section
namespace Prism.Tensor.Cube
open TspKit Finset Radix
open scoped BigOperators
open Typical (spin)
open Weave (Color)
set_option maxHeartbeats 1300000
def side {R : Type} [AddCommMonoid R] (f : Mask → R) (i : Color) (b : Bool) :=
  ∑ p, if p i = b then f p else 0
def limit (i : Color) (b : Bool) : ℕ := if b then (if i = 2 then 67 else 10) else 67
def favorable (i : Color) (b : Bool) := 1000+limit i b
def adverse (i : Color) (b : Bool) := 1000-limit i b
def Better (W : Mask → ℝ) (i : Color) (b : Bool) :=
  (adverse i b:ℝ)*side W i (!b) ≤ (favorable i b:ℝ)*side W i b

lemma balanced_of (W : Mask → ℝ) (h : ∀ i b, Better W i b) : Balanced W := by
  intro i
  have he : sums W = side W i false + side W i true := by
    rw [sums,side,side,← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    cases p i <;> simp
  have hg : moment W i = side W i false - side W i true := by
    rw [moment,side,side,← sum_sub_distrib]
    refine sum_congr rfl fun p _ => ?_
    cases p i <;> simp [spin]
  rw [he,hg]
  have hr := h i false
  have ht := h i true
  by_cases hu : i = 2 <;> norm_num [D,E,Better,adverse,favorable,limit,hu] at hr ht ⊢ <;>
    constructor <;> linarith

variable {y : Core ℝ}

lemma scale_pos (y) : 0 < scaleFactor y :=
  div_pos (mul_pos (denominator_pos _) Tensor.scale_pos) (by norm_num)
lemma scaled_entry (hy : ∀ i, allowed (y i)) (d : Signs) (p : Mask) :
    scaleFactor y * entry y d p ≤ expanded y d p ∧
    100000000 * expanded y d p ≤ 100000001 * (scaleFactor y * entry y d p) := by
  obtain ⟨hl,hu⟩ := integer_bound (fun i => (hy i).1) d p
  have he : scaleFactor y * (16/denominator y * recover realTable y d p) = expanded y d p := by
    rw [← mul_assoc,expanded]
    have hc : scaleFactor y * (16/denominator y) = (units:ℝ) := by
      have := denominator_pos y
      unfold scaleFactor
      field_simp
    rw [hc]
  rw [← he]
  refine ⟨mul_le_mul_of_nonneg_left hl (scale_pos _).le,?_⟩
  have hm := mul_le_mul_of_nonneg_left hu (scale_pos y).le
  rw [mul_left_comm _ excess] at hm
  have hh : 100000000 * excess ≤ 100000001 := by norm_num [excess,extra]
  have hn := mul_nonneg (scale_pos y).le (entry_nn (fun i => (hy i).1) d p)
  exact (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 100000000)).trans
    (by rw [← mul_assoc];exact mul_le_mul_of_nonneg_right hh hn)

lemma scaled_side (hy : ∀ i, allowed (y i)) (d : Signs) (i : Color) (b : Bool) :
    scaleFactor y * side (entry y d) i b ≤ side (expanded y d) i b ∧
    100000000 * side (expanded y d) i b ≤ 100000001 * (scaleFactor y * side (entry y d) i b) := by
  simp only [side,mul_sum]
  constructor
  · exact sum_le_sum fun p _ => by split;exact (scaled_entry hy d p).1;simp
  exact sum_le_sum fun p _ => by split;exact (scaled_entry hy d p).2;simp

lemma enough (hy : ∀ j, allowed (y j)) (d : Signs) (i : Color) (b : Bool)
    (h : (100000001*(adverse i b):ℝ)*side (expanded y d) i (!b) ≤
      (100000000*(favorable i b):ℝ)*side (expanded y d) i b) : Better (entry y d) i b := by
  have hh := mul_le_mul_of_nonneg_left (scaled_side hy d i (!b)).1
    (show (0:ℝ) ≤ 100000001*adverse i b by positivity)
  have he := mul_le_mul_of_nonneg_left (scaled_side hy d i b).2
    (show (0:ℝ) ≤ favorable i b by positivity)
  unfold Better
  apply le_of_mul_le_mul_left _ (mul_pos (by norm_num : (0:ℝ) < 100000001) (scale_pos y))
  linear_combination hh+h+he

end Prism.Tensor.Cube
