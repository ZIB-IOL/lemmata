module

public import Lemmata.TspBounds.TspKit.Coupling

@[expose] public section

namespace Lemmata.TspBounds

/-! Elementary operations on finite probability laws. -/
noncomputable section
namespace TspKit.Law
open Finset
open scoped BigOperators
set_option maxHeartbeats 1300000
variable {A C L : Type} [Fintype A] [Fintype C] [Fintype L] (p : Law A) (q : Law C)

lemma integrate_add (f g : A → ℝ) :
    p.integrate (fun i => f i + g i) = p.integrate f + p.integrate g := by
  simp only [integrate,mul_add,sum_add_distrib]
lemma integrate_mul (c : ℝ) (f : A → ℝ) :
    p.integrate (fun i => c * f i) = c * p.integrate f := by
  simp only [integrate,mul_sum]
  exact sum_congr rfl fun _ _ => by ring
lemma integrate_sum (f : L → A → ℝ) :
    p.integrate (fun i => ∑ l, f l i) = ∑ l, p.integrate (f l) := by
  simp only [integrate,mul_sum]
  exact sum_comm
lemma integrate_le {f g : A → ℝ} (h : ∀ i, f i ≤ g i) : p.integrate f ≤ p.integrate g :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (p.nn _)

lemma integrate_sq (f : A → ℝ) :
    p.integrate f ^ 2 ≤ p.integrate (fun i => f i ^ 2) := by
  have hh : ∀ i, 2 * p.integrate f * f i ≤ f i ^ 2 + p.integrate f ^ 2 :=
    fun i => by nlinarith only [sq_nonneg (f i - p.integrate f)]
  have he := p.integrate_le hh
  rw [integrate_mul,integrate_add,const_integrate] at he
  linarith only [he]

def bilinear (p : Law A) (q : Law C) (f : A → C → ℝ) := p.integrate fun i => q.integrate (f i)

lemma bilinear_sum (f : L → A → C → ℝ) :
    p.bilinear q (fun i j => ∑ l, f l i j) = ∑ l, p.bilinear q (f l) := by
  simp only [bilinear,integrate_sum]
lemma bilinear_rank_one (f : A → ℝ) (g : C → ℝ) (c : ℝ) :
    p.bilinear q (fun i j => c*f i*g j) = c*p.integrate f*q.integrate g := by
  rw [bilinear]
  simp only [integrate_mul]
  have hh (i) : c*f i*q.integrate g = (c*q.integrate g)*f i := by ring
  simp only [hh,integrate_mul]
  ring

lemma bilinear_error {f g : A → C → ℝ} {a : ℝ} (h : ∀ i j, f i j ≤ g i j + a) :
    p.bilinear q f ≤ p.bilinear q g + a := by
  have he := p.integrate_le fun i => q.integrate_le (h i)
  simpa only [bilinear,integrate_add,const_integrate] using he

end TspKit.Law
