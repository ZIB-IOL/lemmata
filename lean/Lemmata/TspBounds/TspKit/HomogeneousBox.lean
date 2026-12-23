module

public import Lemmata.TspBounds.TspKit.HomogeneousFormula

@[expose] public section

namespace Lemmata.TspBounds

/-! A homogeneous inequality with positive arithmetic and interval
constants can be verified by comparing its two extremal polynomials. -/
noncomputable section
namespace TspKit.Homogeneous
set_option maxHeartbeats 1300000

structure Box where
  low : Formula
  high : Formula
  val : Point → ℝ
  nn : ∀ v, UnitBox v → 0 ≤ low.eval v
  below : ∀ v, UnitBox v → low.eval v ≤ val v
  above : ∀ v, UnitBox v → val v ≤ high.eval v

namespace Box
variable {v : Point}
lemma nnv (p : Box) (h : UnitBox v) : 0 ≤ p.val v := (p.nn v h).trans (p.below v h)
lemma nnh (p : Box) (h : UnitBox v) : 0 ≤ p.high.eval v := (p.nnv h).trans (p.above v h)

def scalar (r : ℝ) (l u : ℕ) (hl : (l:ℝ) ≤ r) (hu : r ≤ (u:ℝ)) : Box where
  low := .num l
  high := .num u
  val _ := r
  nn _ _ := Nat.cast_nonneg _
  below _ _ := hl
  above _ _ := hu

def num (n : ℕ) := scalar n n n le_rfl le_rfl
instance (n : ℕ) : OfNat Box n := ⟨num n⟩
def exact (f : Formula) (h : ∀ v, UnitBox v → 0 ≤ f.eval v) : Box where
  low := f
  high := f
  val := fun v => f.eval v
  nn := h
  below _ _ := le_rfl
  above _ _ := le_rfl

def x := exact .x (fun _ h => by rw [Formula.eval_x];exact h.1.1)
def y := exact .y (fun _ h => by rw [Formula.eval_y];exact h.2.1.1)
def z := exact .z (fun _ h => by rw [Formula.eval_z];exact h.2.2.1)
def xc := exact .xc (fun _ h => by rw [Formula.eval_xc];exact sub_nonneg.mpr h.1.2)
def yc := exact .yc (fun _ h => by rw [Formula.eval_yc];exact sub_nonneg.mpr h.2.1.2)
def zc := exact .zc (fun _ h => by rw [Formula.eval_zc];exact sub_nonneg.mpr h.2.2.2)

def plus (a b : Box) : Box where
  low := a.low + b.low
  high := a.high + b.high
  val t := a.val t + b.val t
  nn t h := add_nonneg (a.nn t h) (b.nn t h)
  below t h := add_le_add (a.below t h) (b.below t h)
  above t h := add_le_add (a.above t h) (b.above t h)

def times (a b : Box) : Box where
  low := a.low * b.low
  high := a.high * b.high
  val t := a.val t * b.val t
  nn t h := mul_nonneg (a.nn t h) (b.nn t h)
  below t h := mul_le_mul (a.below t h) (b.below t h) (b.nn t h) (a.nnv h)
  above t h := mul_le_mul (a.above t h) (b.above t h) (b.nnv h) (a.nnh h)

def power (a : Box) (n : ℕ) : Box where
  low := a.low ^ n
  high := a.high ^ n
  val t := a.val t ^ n
  nn t h := by rw [Formula.eval_pow];exact pow_nonneg (a.nn t h) _
  below t h := by rw [Formula.eval_pow];exact pow_le_pow_left₀ (a.nn t h) (a.below t h) _
  above t h := by rw [Formula.eval_pow];exact pow_le_pow_left₀ (a.nnv h) (a.above t h) _

instance : Add Box := ⟨plus⟩
instance : Mul Box := ⟨times⟩
instance : Pow Box ℕ := ⟨power⟩
@[simp] lemma val_num (n : ℕ) : (num n).val v = n := rfl
@[simp] lemma val_literal (n : ℕ) : (OfNat.ofNat n : Box).val v = (n:ℝ) := rfl
@[simp] lemma val_add (a b : Box) : (a+b).val v = a.val v + b.val v := rfl
@[simp] lemma val_mul (a b : Box) : (a*b).val v = a.val v * b.val v := rfl
@[simp] lemma val_pow (a : Box) (n : ℕ) : (a^n).val v = a.val v ^ n := rfl
@[simp] lemma val_x : x.val v = v.1 := Formula.eval_x v
@[simp] lemma val_y : y.val v = v.2.1 := Formula.eval_y v
@[simp] lemma val_z : z.val v = v.2.2 := Formula.eval_z v
@[simp] lemma val_xc : xc.val v = 1-v.1 := Formula.eval_xc v
@[simp] lemma val_yc : yc.val v = 1-v.2.1 := Formula.eval_yc v
@[simp] lemma val_zc : zc.val v = 1-v.2.2 := Formula.eval_zc v

theorem le {p q : Box} (t : p.high.test q.low = true) (h : UnitBox v) :
    p.val v ≤ q.val v :=
  (p.above v h).trans ((Formula.le t h).trans (q.below v h))
end Box
end TspKit.Homogeneous
