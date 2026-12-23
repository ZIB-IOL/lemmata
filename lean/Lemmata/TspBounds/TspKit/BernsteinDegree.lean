module

public import Lemmata.TspBounds.TspKit.BernsteinAverage
public import Lemmata.TspBounds.TspKit.LawBilinear

@[expose] public section

namespace Lemmata.TspBounds

/-! Average over histograms before or after evaluating a bilinear
form. Constant mark functions also give degree elevation. -/
noncomputable section
namespace TspKit.Bernstein
open Finset
open scoped BigOperators
set_option maxHeartbeats 1300000
variable {k n k' m B D : ℕ} {X : Level k n B} {Y : Level k' m D}
  {p : Law (Fin k)} {q : Law (Fin k')}
variable {l d : ℕ}

lemma mean_const_rule (c : ℝ) :
    mean X Y p q (fun _ _ => c) = c * mean X Y p q (fun _ _ => 1) := by
  simpa only [mul_one] using (mean_mul X Y p q c (fun _ _ => 1))

lemma elevateT [NeZero k] [NeZero n] [NeZero l] {U : Level k l B} {e : Edge k n l d}
    (h : e.Good X U) (Y : Level k' m D) (p q) (f : Field n m) :
    mean U Y p q (raiseT e (fun _ => f)) = d * mean X Y p q f := by
  rw [markT h,← sum_mul,Law.total,one_mul]

lemma elevateC [NeZero k'] [NeZero m] [NeZero l] {V : Level k' l D} {e : Edge k' m l d}
    (h : e.Good Y V) (X : Level k n B) (p q) (f : Field n m) :
    mean X V p q (raiseC e (fun _ => f)) = d * mean X Y p q f := by
  rw [markC h,← sum_mul,Law.total,one_mul]

lemma UnitMass.lowerT [NeZero k] [NeZero n] [NeZero l] [NeZero d]
    {U : Level k l B} {e : Edge k n l d}
    (hu : UnitMass U Y p q) (h : e.Good X U) : UnitMass X Y p q := by
  have he := elevateT h Y p q (fun _ _ => 1)
  have hc : raiseT e (fun _ => (fun _ _ => (1:ℝ) : Field n m)) =
      (fun _ _ => (d:ℝ)) := by ext;simp [raiseT]
  rw [hc,hu.const] at he
  exact mul_left_cancel₀ (by exact_mod_cast NeZero.ne d : (d:ℝ) ≠ 0) (he.symm.trans (mul_one _).symm)

lemma UnitMass.lowerC [NeZero k'] [NeZero m] [NeZero l] [NeZero d]
    {V : Level k' l D} {e : Edge k' m l d}
    (hu : UnitMass X V p q) (h : e.Good Y V) : UnitMass X Y p q := by
  have he := elevateC h X p q (fun _ _ => 1)
  have hc : raiseC e (fun _ => (fun _ _ => (1:ℝ) : Field n m)) =
      (fun _ _ => (d:ℝ)) := by ext;simp [raiseC]
  rw [hc,hu.const] at he
  exact mul_left_cancel₀ (by exact_mod_cast NeZero.ne d : (d:ℝ) ≠ 0) (he.symm.trans (mul_one _).symm)

variable {I J : Type} [Fintype I] [Fintype J]

lemma mean_integral (a : Law I) (f : Fin n → Fin m → I → ℝ) :
    mean X Y p q (fun x y => a.integrate (f x y)) =
    a.integrate (fun i => mean X Y p q (fun x y => f x y i)) := by
  simp only [Law.integrate,mean_sum,mean_mul]
lemma mean_bilinear (a : Law I) (b : Law J) (f : Fin n → Fin m → I → J → ℝ) :
    mean X Y p q (fun x y => a.bilinear b (f x y)) =
    a.bilinear b (fun i j => mean X Y p q (fun x y => f x y i j)) := by
  simp only [Law.bilinear,mean_integral]

end TspKit.Bernstein
