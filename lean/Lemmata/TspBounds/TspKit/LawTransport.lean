module

public import Lemmata.TspBounds.TspKit.LawBilinear

@[expose] public section

namespace Lemmata.TspBounds

/-! Composition of finite laws, used first for each corner of a
rectangle and then to mix those corners. -/
noncomputable section
namespace TspKit.Law
open Finset
open scoped BigOperators
set_option maxHeartbeats 800000
variable {A B : Type} [Fintype A] [Fintype B] (p : Law A)

def bind (q : A → Law B) : Law B where
  p j := p.integrate (fun i => (q i).p j)
  nn _ := sum_nonneg fun i _ => mul_nonneg (p.nn i) ((q i).nn _)
  total := by
    simp only [integrate]
    rw [sum_comm]
    simp only [← mul_sum,(q _).total,mul_one,p.total]

lemma integrate_bind (q : A → Law B) (f : B → ℝ) :
    (p.bind q).integrate f = p.integrate (fun i => (q i).integrate f) := by
  simp only [integrate,bind,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

def point [DecidableEq B] (i : B) : Law B where
  p j := if i = j then 1 else 0
  nn _ := by split <;> norm_num
  total := by simp

lemma integrate_point [DecidableEq B] (i : B) (f : B → ℝ) :
    (point i).integrate f = f i := by
  simp [integrate,point]

def map [DecidableEq B] (q : A → B) := p.bind (fun i => point (q i))
lemma integrate_map [DecidableEq B] (q : A → B) (f : B → ℝ) :
    (p.map q).integrate f = p.integrate (fun i => f (q i)) := by
  simp only [map,integrate_bind,integrate_point]

end TspKit.Law
