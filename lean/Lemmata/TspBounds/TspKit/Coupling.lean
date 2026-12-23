module

public import Lemmata.TspBounds.TspKit.GridLaw

@[expose] public section

namespace Lemmata.TspBounds

/-! A joint law is needed only for estimating the quadratic error.
The polynomial itself uses independent draws from the two marginals. -/
noncomputable section
namespace TspKit.Law
open Real Finset
open scoped BigOperators
set_option maxHeartbeats 600000
variable {A C J : Type} [Fintype A] [Fintype C] [Fintype J] [Nonempty J]

def left (k : Law (A × C)) : Law A where
  p i := ∑ j, k.p (i,j)
  nn i := sum_nonneg fun _ _ => k.nn _
  total := by rw [← Fintype.sum_prod_type k.p,k.total]

def right (k : Law (A × C)) : Law C where
  p j := ∑ i, k.p (i,j)
  nn i := sum_nonneg fun _ _ => k.nn _
  total := by rw [sum_comm,← Fintype.sum_prod_type k.p,k.total]

def integrate (k : Law A) (f : A → ℝ) := ∑ i, k.p i * f i

@[ext] theorem ext {k q : Law A} (h : ∀ i, k.p i = q.p i) : k = q := by
  cases k; cases q; congr;funext i; exact h i

lemma left_mix (k : J → Law (A × C)) : (mix k).left = mix (fun j => (k j).left) := by
  ext i
  simp only [mix,left,expect_sum_comm]

lemma right_mix (k : J → Law (A × C)) : (mix k).right = mix (fun j => (k j).right) := by
  ext i
  simp only [mix,right,expect_sum_comm]

lemma integrate_mix (k : J → Law A) (F : A → ℝ) :
    (mix k).integrate F = 𝔼 j, (k j).integrate F := by
  simp only [integrate,mix,expect_sum_comm,← expect_mul]

lemma left_integrate (k : Law (A × C)) (F : A → ℝ) :
    k.left.integrate F = k.integrate (fun z => F z.1) := by
  simp only [integrate,left,Fintype.sum_prod_type,sum_mul]
lemma right_integrate (k : Law (A × C)) (F : C → ℝ) :
    k.right.integrate F = k.integrate (fun z => F z.2) := by
  simp only [integrate,right,Fintype.sum_prod_type,sum_mul]
  rw [sum_comm]

lemma const_integrate (k : Law A) (c : ℝ) : k.integrate (fun _ => c) = c := by
  rw [integrate,← sum_mul,k.total,one_mul]

end TspKit.Law
