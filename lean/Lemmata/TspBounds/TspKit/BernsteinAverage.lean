module

public import Lemmata.TspBounds.TspKit.BernsteinRaise

@[expose] public section

namespace Lemmata.TspBounds

/-! Expectations of bivariate homogeneous polynomials and
uniform deletion of a position from either histogram. -/
noncomputable section
namespace TspKit.Bernstein
open Finset
open scoped BigOperators
set_option maxHeartbeats 1300000
variable {k n k' m B D : ℕ} (X : Level k n B) (Y : Level k' m D)
  (p : Law (Fin k)) (q : Law (Fin k'))
abbrev Field (n m : ℕ) := Fin n → Fin m → ℝ
def mean (X : Level k n B) (Y : Level k' m D) (p : Law (Fin k)) (q : Law (Fin k')) (f : Field n m) := ∑ x, ∑ y, X.w p x * Y.w q y * f x y

lemma mean_add (f g : Field n m) :
    mean X Y p q (fun x y => f x y+g x y) = mean X Y p q f + mean X Y p q g := by
  simp only [mean,mul_add,sum_add_distrib]
lemma mean_mul (a : ℝ) (f : Field n m) :
    mean X Y p q (fun x y => a*f x y) = a * mean X Y p q f := by
  simp only [mean,mul_sum]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
lemma mean_sum {ι : Type} [Fintype ι] (f : ι → Field n m) :
    mean X Y p q (fun x y => ∑ i, f i x y) = ∑ i, mean X Y p q (f i) := by
  simp only [mean,mul_sum]
  rw [sum_comm (f := fun i x => ∑ y, X.w p x * Y.w q y * f i x y)]
  exact sum_congr rfl fun x _ => sum_comm
lemma mean_le {f g : Field n m} (h : ∀ x y, f x y ≤ g x y) :
    mean X Y p q f ≤ mean X Y p q g :=
  sum_le_sum fun x _ => sum_le_sum fun y _ =>
    mul_le_mul_of_nonneg_left (h x y) (mul_nonneg (X.w_nn p x) (Y.w_nn q y))

lemma mean_swap (f : Field n m) :
    mean X Y p q f = mean Y X q p (fun y x => f x y) := by
  rw [mean,mean,sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by rw [mul_comm (X.w p x)]

def UnitMass (X : Level k n B) (Y : Level k' m D) (p : Law (Fin k)) (q : Law (Fin k')) : Prop := mean X Y p q (fun _ _ => 1) = 1
variable {X Y p q}
lemma UnitMass.const (h : UnitMass X Y p q) (c : ℝ) :
    mean X Y p q (fun _ _ => c) = c := by
  have he := mean_mul X Y p q c (fun _ _ => 1)
  simpa only [show mean X Y p q _ = 1 from h,mul_one] using he

variable {l d : ℕ}
def raiseT [NeZero k] [NeZero n] (e : Edge k n l d) (f : Fin k → Field n m) : Field l m :=
  fun x y => ∑ j, f (e.atLetter x j) (e.atRow x j) y
def raiseC [NeZero k'] [NeZero m] (e : Edge k' m l d) (f : Fin k' → Field n m) : Field n l :=
  fun x y => ∑ j, f (e.atLetter y j) x (e.atRow y j)
lemma markT [NeZero k] [NeZero n] [NeZero l] {U : Level k l B} {e : Edge k n l d}
    (h : e.Good X U) (Y : Level k' m D) (p q) (f : Fin k → Field n m) :
    mean U Y p q (raiseT e f) = d * ∑ i, p.p i * mean X Y p q (f i) := by
  rw [mean,sum_comm]
  have he (y) :
      ∑ x, U.w p x * Y.w q y * raiseT e f x y =
      (d:ℝ) * ∑ i, p.p i * ∑ a, X.w p a * Y.w q y * f i a y := by
    have hh := h.deletion p (fun a i => f i a y)
    simp only [raiseT,mul_right_comm (U.w p _) (Y.w q y),← sum_mul,hh]
    conv_lhs => arg 1; arg 2; simp only [mul_sum];rw [sum_comm]
    simp only [mul_sum,sum_mul]
    exact sum_congr rfl fun i _ => sum_congr rfl fun x _ => by ring
  simp only [he,← mul_sum]
  rw [sum_comm (f := fun y i => p.p i * ∑ a, X.w p a * Y.w q y * f i a y)]
  simp only [← mul_sum]
  refine congrArg ((d:ℝ) * ·) (sum_congr rfl fun i _ => ?_)
  rw [sum_comm]
  rfl

lemma markC [NeZero k'] [NeZero m] [NeZero l] {V : Level k' l D} {e : Edge k' m l d}
    (h : e.Good Y V) (X : Level k n B) (p q) (f : Fin k' → Field n m) :
    mean X V p q (raiseC e f) = d * ∑ i, q.p i * mean X Y p q (f i) := by
  rw [mean_swap,show (fun y x => raiseC e f x y) =
      raiseT e (fun i y x => f i x y) by rfl,markT h]
  refine congrArg ((d:ℝ)*·) (sum_congr rfl fun i _ => ?_)
  rw [mean_swap]
end TspKit.Bernstein
