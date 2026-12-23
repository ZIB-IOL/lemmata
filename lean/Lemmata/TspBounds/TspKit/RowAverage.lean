module

public import Lemmata.TspBounds.TspKit.TypicalMoment

@[expose] public section

namespace Lemmata.TspBounds

/-! A small exponential moment for a bounded question. The question
may depend jointly on a triple of labels and an independent fair sign. -/
noncomputable section
namespace TspKit.RowTest
open Finset Real TspCount
open scoped BigOperators
open Weave (Color Name name_card)
variable {I : Type} [Fintype I] [Nonempty I]

def tol : ℝ := 0.00001
def heat : ℝ := 1/100000000000000000000
def save : ℝ := heat*tol/2
def height : ℝ := 1000000

lemma save_pos : 0 < save := by norm_num [save,heat,tol]
lemma heat_pos : 0 < heat := by norm_num [heat]
lemma tol_pos : 0 < tol := by norm_num [tol]
lemma quad {x : ℝ} (h : |x| ≤ 1) : exp x ≤ 1+x+x^2 := by
  have ha := (abs_le.mp (Real.exp_bound h (by decide : 0 < 2))).2
  rw [Even.pow_abs (by decide : Even 2)] at ha
  norm_num [sum_range_succ,Nat.factorial] at ha
  linarith [sq_nonneg x]

lemma mean_abs (f : I → ℝ) (h : ∀ i, |f i| ≤ height) : |𝔼 i, f i| ≤ height := by
  rw [abs_le]
  constructor
  · have := expect_le_expect (s := univ) (fun i _ => (abs_le.mp (h i)).1)
    rwa [Fintype.expect_const] at this
  have := expect_le_expect (s := univ) (fun i _ => (abs_le.mp (h i)).2)
  rwa [Fintype.expect_const] at this

lemma linear {x y : ℝ} (hx : |x| ≤ height) (hy : |y| ≤ height) :
    exp (heat*(x-y-tol)) ≤ 1+heat*(x-y)-save := by
  have hz : |heat*(x-y-tol)| ≤ 1/10000000000000 := by
    rw [abs_le]
    norm_num [height,heat,tol,abs_le] at *
    constructor <;> linarith
  have he := quad (hz.trans (by norm_num))
  have hs := pow_le_pow_left₀ (abs_nonneg _) hz 2
  rw [sq_abs] at hs
  have hh : ((1:ℝ)/10000000000000)^2 ≤ heat*tol-save := by norm_num [save,tol,heat]
  linarith only [he,hs,hh]

theorem small (f : I → ℝ) (h : ∀ i, |f i| ≤ height) :
    (𝔼 i, exp (heat*(f i-(𝔼 j, f j)-tol))) ≤ exp (-save) := by
  have he := expect_le_expect (s := univ) (fun i _ => linear (h i) (mean_abs f h))
  rw [expect_sub_distrib,expect_add_distrib,← mul_expect,expect_sub_distrib,
    Fintype.expect_const,Fintype.expect_const,sub_self,mul_zero,add_zero,Fintype.expect_const] at he
  exact he.trans (by linarith only [add_one_le_exp (-save)])

end TspKit.RowTest
