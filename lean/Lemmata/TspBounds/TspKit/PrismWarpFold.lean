module

public import Lemmata.TspBounds.TspKit.PrismWarpBasis

@[expose] public section

namespace Lemmata.TspBounds

/-! Exterior fields at the positive corner. After clearing a common
factor each of the three letters has weights 16 and 1. -/
noncomputable section
namespace Prism.Warp.Basis
open TspKit Tensor Finset Radix
open Tensor.Cube (Index rank slot B digit_pow)
open scoped BigOperators
set_option maxHeartbeats 1300000
variable {y : Core ℝ}

def corner : Rim ℝ := fun _ => 15/17
def letter (b : Bool) : ℕ := if b then 1 else 16
def wt (h : Mask) := letter (h 0)*letter (h 1)*letter (h 2)
def join (f : Signs → ℕ) (d : Signs) :=
  both fun x => both fun y => both fun z =>
    let p : Mask := ![x,y,z]
    wt p * f (shift (offset p) d)
def folded (y : Core ℝ) (d : Signs) :=
  ∑ p, (wt p:ℝ) * total y (shift (offset p) d)
def cap := 8*(4096*volume)
def factor (y : Core ℝ) := 34^3 * Cube.scaleFactor y

lemma join_eq (f d) : join f d = ∑ p, wt p * f (shift (offset p) d) := by
  rw [← Equiv.sum_comp Cube.masks]
  simp only [join,both,Fintype.sum_prod_type,Fintype.sum_bool]
  rfl
lemma wt_le (p : Mask) : wt p ≤ 4096 := by revert p;decide +kernel
lemma wt_eq (p : Mask) : (wt p:ℝ) = 34^3 * lawH corner p := by
  unfold lawH
  rw [Fin.prod_univ_three]
  cases h₀ : p 0 <;> cases h₁ : p 1 <;> cases h₂ : p 2 <;>
    norm_num [wt,letter,density,corner,Typical.spin,h₀,h₁,h₂]

lemma encoded_fold (y d) : Enc y cap (join seed d) (folded y d) := by
  have he (p : Mask) : Enc y (4096*volume) (wt p * seed (shift (offset p) d))
      ((wt p:ℝ)*total y (shift (offset p) d)) :=
    (Rep.mul _ (encoded_seed _ _)).bound (Nat.mul_le_mul_right _ (wt_le p))
  rw [join_eq]
  refine (Rep.sum he).bound ?_
  have hs (c : ℕ) : (∑ _ : Mask, c) = 8*c := by
    rw [sum_const,card_univ,show Fintype.card Mask = 8 by simp [Mask,Rim,Weave.Color],smul_eq_mul]
  exact (hs _).le

lemma total_bounds (hy : ∀ i, allowed (y i)) (d : Signs) :
    Cube.scaleFactor y * Tensor.total y d ≤ total y d ∧
    1000*total y d ≤ 1001 * (Cube.scaleFactor y * Tensor.total y d) := by
  simp only [total,Tensor.total,mul_sum]
  constructor
  · exact sum_le_sum fun p _ => (Cube.scaled_entry hy d p).1
  refine sum_le_sum fun p _ => ?_
  have hh := (Cube.scaled_entry hy d p).2
  have hn := mul_nonneg (Cube.scale_pos y).le (entry_nn (fun j => (hy j).1) d p)
  linarith only [hh,hn]

lemma factor_pos (y) : 0 < factor y := mul_pos (by norm_num) (Cube.scale_pos _)
lemma fold_bounds (hy : ∀ i, allowed (y i)) (d : Signs) :
    factor y * fair y corner d ≤ folded y d ∧
    1000*folded y d ≤ 1001 * (factor y * fair y corner d) := by
  have ht (p : Mask) : factor y * (lawH corner p * Tensor.total y (shift (offset p) d)) =
      wt p * (Cube.scaleFactor y * Tensor.total y (shift (offset p) d)) := by
    rw [factor,wt_eq]
    ring
  simp only [folded,fair,mul_sum,ht]
  constructor
  · exact sum_le_sum fun p _ =>
      mul_le_mul_of_nonneg_left (total_bounds hy _).1 (Nat.cast_nonneg _)
  refine sum_le_sum fun p _ => ?_
  rw [mul_left_comm (1000:ℝ),mul_left_comm (1001:ℝ)]
  exact mul_le_mul_of_nonneg_left (total_bounds hy _).2 (Nat.cast_nonneg _)

lemma factor_double (y : Core ℝ) (i : Fin 6) :
    factor (Function.update y i 1) = 2*factor (Function.update y i 0) := by
  have he (x : ℝ) : denominator (Function.update y i x) =
      (1+x^2)*∏ j ∈ univ.erase i, (1+(y j)^2) := by
    rw [denominator,← mul_prod_erase _ _ (mem_univ i),Function.update_self]
    exact congrArg ((1+x^2) * ·) (prod_congr rfl fun j hj => by
      rw [Function.update_of_ne (mem_erase.mp hj).1])
  simp only [factor,Cube.scaleFactor,he]
  ring

end Prism.Warp.Basis
