module

public import Lemmata.TspBounds.Mesh.Matrix

@[expose] public section

namespace Lemmata.TspBounds

/-! A direct certificate for a symmetric four-vector contraction.
Positivity on pairs gives two applications of the arithmetic mean
inequality, so only a diagonal quartic remains. Signs are unrestricted. -/
noncomputable section
namespace TspKit
open TspWeighted (Vec)

lemma quadratic {a b c : ℝ} (ha : 0 < a) (hd : b^2 ≤ a*c) (x y : ℝ) :
    0 ≤ a*x^2 + 2*b*x*y + c*y^2 := by
  apply nonneg_of_mul_nonneg_right _ ha
  linear_combination sq_nonneg (a*x + b*y) + y^2 * hd

namespace Quartic

def dot (x y : Vec) := x false*y false + x true*y true
def mixed (x y : Vec) := x false*y true + x true*y false

def value (a b c : ℝ) (x y z t : Vec) :=
  a * (x false*y false) * (z false*t false) +
  b * (x true*y true * (z false*t false) + x false*y false * (z true*t true) +
    mixed x y * mixed z t) +
  c * (x true*y true) * (z true*t true)

structure Certificate (a b c U : ℝ) : Prop where
  positive : 0 < a
  pair : b^2 ≤ a*c
  middle : 0 ≤ b
  strict : a < U
  diagonal : (U-3*b)^2 ≤ (U-a)*(U-c)

variable {a b c U : ℝ} (h : Certificate a b c U)

include h in
lemma twice (x y z t : Vec) :
    2*value a b c x y z t ≤ value a b c x x y y + value a b c z z t t := by
  have hp := quadratic h.positive h.pair (x false*y false - z false*t false)
    (x true*y true - z true*t true)
  have he := mul_nonneg h.middle (sq_nonneg (mixed x y - mixed z t))
  unfold value mixed
  unfold mixed at he
  linear_combination hp + he

include h in
lemma diag {x : Vec} (hx : dot x x = 2) : value a b c x x x x ≤ 4*U := by
  have hh := quadratic (sub_pos.mpr h.strict) h.diagonal (x false^2) (x true^2)
  have he := congrArg (fun q => q^2) hx
  unfold dot at he
  unfold value mixed
  linear_combination hh + U * he

lemma dot_bound {x y : Vec} (hx : dot x x = 2) (hy : dot y y = 2) : |dot x y| ≤ 2 := by
  unfold dot at *
  rw [abs_le]
  constructor
  · linear_combination (hx + hy + sq_nonneg (x false+y false) + sq_nonneg (x true+y true))/2
  · linear_combination (hx + hy + sq_nonneg (x false-y false) + sq_nonneg (x true-y true))/2

lemma product {x y z t : Vec} (hx : dot x x = 2) (hy : dot y y = 2)
    (hz : dot z z = 2) (ht : dot t t = 2) : dot x y * dot z t ≤ 4 := by
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact (mul_le_mul (dot_bound hx hy) (dot_bound hz ht) (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)

include h in
theorem bound {x y z t : Vec} (hx : dot x x = 2) (hy : dot y y = 2)
    (hz : dot z z = 2) (ht : dot t t = 2) : value a b c x y z t ≤ 4*U := by
  linarith only [twice h x y z t,twice h x x y y,twice h z z t t,
    diag h hx,diag h hy,diag h hz,diag h ht]

end Quartic
end TspKit
