module

public import Lemmata.TspBounds.TspKit.Frequencies
public import Lemmata.TspBounds.Common.Chain

@[expose] public section

namespace Lemmata.TspBounds

/-! Test an empirical distribution by all subsets of a finite alphabet.
One subset witnesses the L¹ distance. The error under products adds. -/
noncomputable section
namespace TspKit.Histogram
open Finset TspCount
open scoped BigOperators
set_option maxHeartbeats 1300000

variable {I J A : Type} [Fintype I] [Fintype J] {x : I → A} {y : J → A} {b t : ℝ}

def Controls (b t : ℝ) (x : I → A) (y : J → A) :=
  ∀ F : A → ℝ, (∀ a, |F a| ≤ b) → (𝔼 i, F (x i)) ≤ (𝔼 j, F (y j)) + t

section
variable [Fintype A] [DecidableEq A]
def atPoint (v : I → A) (a : A) := 𝔼 i, if v i = a then (1:ℝ) else 0
def distance (u : I → A) (v : J → A) := ∑ a, |atPoint u a-atPoint v a|
def testSign (p : A → Bool) (a : A) : ℝ := if p a then -1 else 1
def witness (u : I → A) (v : J → A) (a : A) := decide (atPoint u a < atPoint v a)

lemma averaging (u : I → A) (f : A → ℝ) :
    (𝔼 i, f (u i)) = ∑ a, atPoint u a * f a := by
  simp only [atPoint,expect_mul,← expect_sum_comm,ite_mul,one_mul,zero_mul,sum_ite_eq,mem_univ,
    ite_true]

lemma duality (x : I → A) (y : J → A) :
    (𝔼 i, testSign (witness x y) (x i)) - (𝔼 j, testSign (witness x y) (y j)) =
      distance x y := by
  rw [averaging,averaging,← sum_sub_distrib,distance]
  refine sum_congr rfl fun a _ => ?_
  rw [← sub_mul,testSign,witness]
  simp only [decide_eq_true_eq]
  split
  next h => rw [abs_of_neg (sub_neg.mpr h)];ring
  next h => rw [abs_of_nonneg (sub_nonneg.mpr (not_lt.mp h)),mul_one]

lemma controls (b : ℝ) (x : I → A) (y : J → A) : Controls b (b * distance x y) x y := by
  intro F hf
  rw [← sub_le_iff_le_add',averaging,averaging,← sum_sub_distrib,distance,mul_sum]
  refine sum_le_sum fun a _ => ?_
  rw [← sub_mul,mul_comm b]
  exact (le_abs_self _).trans (by rw [abs_mul];exact mul_le_mul_of_nonneg_left (hf _) (abs_nonneg _))
end

lemma Controls.prod [Nonempty I] [Nonempty J] (h : Controls b t x y) :
    Controls b (2*t) (Prod.map x x) (Prod.map y y) := by
  intro F hf
  have he (a) : |𝔼 i, F (a,x i)| ≤ b := by
    rw [abs_le]
    constructor
    · have h₁ := expect_le_expect (s := univ) (fun i _ => (abs_le.mp (hf (a,x i))).1)
      rwa [Fintype.expect_const] at h₁
    have h₁ := expect_le_expect (s := univ) (fun i _ => (abs_le.mp (hf (a,x i))).2)
    rwa [Fintype.expect_const] at h₁
  have hh := h (fun a => 𝔼 i, F (a,x i)) he
  have hu := expect_le_expect (s := univ) (fun j _ => h (fun a => F (y j,a)) fun _ => hf _)
  rw [expect_add_distrib,Fintype.expect_const] at hu
  rw [mean_pair,mean_pair]
  simp only [Prod.map_apply]
  linarith only [hh,hu]

end TspKit.Histogram
