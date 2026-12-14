module

/-
MIT License

Copyright (c) 2026 Greg Partin

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.

Adapted from https://github.com/gpartin/LeanEinsteinDerivation/blob/e30a7ca6ec72e5f1f3bb55879993af4def112fe8/LeanEinstein/Stage2/C19GreenSlices.lean
-/
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

public section
namespace Lemmata.C19GreenSlice
noncomputable section

def c19SliceDiagonal (x y : ℝ) : ℝ :=
  (2/3)*(6-Real.cos x-Real.cos y-Real.cos x*Real.cos y)

def c19SliceAdjacent (x y : ℝ) : ℝ :=
  (2/3)*(1+Real.cos x+Real.cos y)

def latticeSliceDiscriminant (a b : ℝ) : ℝ := Real.sqrt (a^2-b^2)

private theorem c19_one_sub_cos_bound {x : ℝ} (hx : |x| ≤ Real.pi) :
    2*(x/Real.pi)^2 ≤ 1-Real.cos x := by
  have h : |x/2| ≤ Real.pi/2 := by rw [abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith
  have hs := Real.mul_abs_le_abs_sin h
  rw [abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)] at hs
  have he : 2/Real.pi*(|x|/2) = |x/Real.pi| := by
    rw [abs_div,abs_of_pos Real.pi_pos]
    ring
  rw [he] at hs
  have hSq := pow_le_pow_left₀ (abs_nonneg _) hs 2
  rw [sq_abs,sq_abs] at hSq
  have hCos : Real.cos x = Real.cos (x/2)^2-Real.sin (x/2)^2 := by
    conv_lhs => rw [show x = 2*(x/2) by ring, Real.cos_two_mul']
  rw [hCos]
  linarith only [hSq,Real.sin_sq_add_cos_sq (x/2)]

-- DOCS_BEGIN_MAIN
theorem c19_slice_discriminant_lower (x y : ℝ) (hx : |x| ≤ Real.pi) (hy : |y| ≤ Real.pi) :
    max |x| |y| / Real.pi ≤
      latticeSliceDiscriminant (c19SliceDiagonal x y) (c19SliceAdjacent x y) := by
  let a := c19SliceDiagonal x y
  let b := c19SliceAdjacent x y
  let d := latticeSliceDiscriminant a b
  have hPlus : 4 ≤ a+b := by
    have h := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one y) (abs_nonneg (Real.cos x))
    rw [← abs_mul, mul_one] at h
    have h' := (le_abs_self _).trans (h.trans (Real.abs_cos_le_one x))
    dsimp [a,b,c19SliceDiagonal,c19SliceAdjacent]
    linarith
  have hMinus : (2/3 : ℝ)*((1-Real.cos x)+(1-Real.cos y)) ≤ a-b := by
    have h := mul_nonneg (sub_nonneg.mpr (Real.cos_le_one x))
      (by linarith [Real.neg_one_le_cos y] : 0 ≤ 1+Real.cos y)
    dsimp [a,b,c19SliceDiagonal,c19SliceAdjacent]
    linarith [Real.cos_le_one y]
  have hNonneg : 0 ≤ a-b := le_trans (by
    linarith [Real.cos_le_one x, Real.cos_le_one y]) hMinus
  have hD₂ : 4*(a-b) ≤ a^2-b^2 := by
    nlinarith only [mul_le_mul_of_nonneg_left hPlus hNonneg]
  have hd : d^2 = a^2-b^2 := Real.sq_sqrt ((mul_nonneg (by norm_num) hNonneg).trans hD₂)
  have hd₀ : 0 ≤ d := Real.sqrt_nonneg _
  rw [← max_div_div_right Real.pi_pos.le]
  apply max_le
  · have hh := c19_one_sub_cos_bound hx
    rw [show (x/Real.pi)^2 = (|x|/Real.pi)^2 by
      simp only [div_pow,sq_abs]] at hh
    apply nonneg_le_nonneg_of_sq_le_sq hd₀
    nlinarith only [hd,hD₂,hMinus,hh,Real.cos_le_one y,sq_nonneg (|x|/Real.pi)]
  · have hh := c19_one_sub_cos_bound hy
    rw [show (y/Real.pi)^2 = (|y|/Real.pi)^2 by
      simp only [div_pow,sq_abs]] at hh
    apply nonneg_le_nonneg_of_sq_le_sq hd₀
    nlinarith only [hd,hD₂,hMinus,hh,Real.cos_le_one x,sq_nonneg (|y|/Real.pi)]

-- DOCS_END_MAIN
end
end Lemmata.C19GreenSlice
