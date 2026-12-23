module

public import Lemmata.TspBounds.TspKit.HomogeneousOrder

@[expose] public section

namespace Lemmata.TspBounds

/-! Division-free formulas with up to three homogeneous variables.
A sum is legal when both summands have the same multidegree. -/
namespace TspKit.Homogeneous
set_option maxHeartbeats 1300000
inductive Formula
  | num (k : ℕ)
  | letter (g i : Index)
  | plus (p q : Formula)
  | times (p q : Formula)

namespace Formula
instance : Add Formula := ⟨plus⟩
instance : Mul Formula := ⟨times⟩
instance (n : ℕ) : OfNat Formula n := ⟨num n⟩

def power (p : Formula) : ℕ → Formula
  | 0 => 1
  | n+1 => power p n*p
instance : Pow Formula ℕ := ⟨power⟩

def x := letter (1,0,0) (1,0,0)
def y := letter (0,1,0) (0,1,0)
def z := letter (0,0,1) (0,0,1)
def xc := letter (1,0,0) (0,0,0)
def yc := letter (0,1,0) (0,0,0)
def zc := letter (0,0,1) (0,0,0)

def table : Formula → Table
  | .num k => .const k
  | .letter g i => .atom g i
  | .plus p q => (table p).plus (table q)
  | .times p q => (table p).times (table q)
def ok : Formula → Bool
  | .num _ => true
  | .letter g i => decide (i ≤ g)
  | .plus p q => (ok p && ok q) && decide ((table p).grade = (table q).grade)
  | .times p q => ok p && ok q
def test (p q : Formula) := (ok p && ok q) && ordered p.table q.table

noncomputable section
def eval (v : Point) : Formula → ℝ
  | .num k => k
  | .letter g i => mon v g i
  | .plus p q => eval v p + eval v q
  | .times p q => eval v p * eval v q

@[simp] lemma eval_num (v k) : eval v (num k) = k := rfl
@[simp] lemma eval_literal (v n) : eval v (OfNat.ofNat n) = (n:ℝ) := rfl
@[simp] lemma eval_add (v p q) : eval v (p+q) = eval v p + eval v q := rfl
@[simp] lemma eval_mul (v p q) : eval v (p*q) = eval v p * eval v q := rfl
@[simp] lemma eval_pow (v p) (n : ℕ) : eval v (p^n) = (eval v p)^n := by
  change eval v (power p n) = _
  induction n with
  | zero => change eval v (num 1) = _;simp
  | succ n ih => rw [power,eval_mul,ih,pow_succ]
@[simp] lemma eval_x (v) : eval v x = v.1 := by simp [x,eval,mon,factor]
@[simp] lemma eval_y (v) : eval v y = v.2.1 := by simp [y,eval,mon,factor]
@[simp] lemma eval_z (v) : eval v z = v.2.2 := by simp [z,eval,mon,factor]
@[simp] lemma eval_xc (v) : eval v xc = 1-v.1 := by simp [xc,eval,mon,factor]
@[simp] lemma eval_yc (v) : eval v yc = 1-v.2.1 := by simp [yc,eval,mon,factor]
@[simp] lemma eval_zc (v) : eval v zc = 1-v.2.2 := by simp [zc,eval,mon,factor]

lemma holds (v) {p : Formula} (h : p.ok = true) : Holds v p.table (eval v p) := by
  induction p with
  | num k => exact Holds.const v k
  | letter g i => exact Holds.atom v (of_decide_eq_true h)
  | plus p q hp hq =>
    simp only [ok,Bool.and_eq_true,decide_eq_true_eq] at h
    exact (hp h.1.1).plus (hq h.1.2) h.2
  | times p q hp hq =>
    simp only [ok,Bool.and_eq_true] at h
    exact (hp h.1).times (hq h.2)

theorem le {p q : Formula} {v} (h : p.test q = true) (hv : UnitBox v) : eval v p ≤ eval v q := by
  simp only [test,Bool.and_eq_true] at h
  exact (holds v h.1.1).le (holds v h.1.2) hv h.2

end
end Formula
end TspKit.Homogeneous
