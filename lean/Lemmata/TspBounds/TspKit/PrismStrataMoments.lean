module

public import Lemmata.TspBounds.TspKit.PrismStrataMenu
public import Lemmata.TspBounds.TspKit.PrismWarpKnots

@[expose] public section

namespace Lemmata.TspBounds

/-! The three second moments tested by the new price covers.
The marked case pays a fixed fraction of the squared prediction. -/
noncomputable section
namespace Prism.Strata
open TspKit.Directed TspKit.Directed.Form
open Chart (Input Covers fit_eq)
open Scalar (Label)
open Tensor.Pack.Quad (s)
set_option maxHeartbeats 1300000

def X (v : Label) := Warp.X (Tensor.price v)
def tau (v : Label) := (1-X v^2)/(1+0.13*X v)^2
def nu (j : Bool) (v : Label) := Tensor.Joint.bias s j v ^ 2
def cap (v : Label) := 0.064 * X v^4*(1+0.128*(1-X v^2))

namespace Stage

def charge (v : Label) : Stage → ℝ
  | .plain => 0
  | .internal => 0.0085*(0.405-tau v)
  | .lo j => 0.01*(0.29-nu j v)
  | .hi j => 0.0054*(nu j v-0.46)
  | .marked => -(0.14*cap v^2)

variable {i : Input} {p : Point} {v : Label}

lemma unit405 (p : Point) : (unit 405).Fits p 0.405 := by
  norm_num [unit,Fits,Close,near,lin,wide,Q,abs_le]
lemma unit290 (p : Point) : (unit 290).Fits p 0.29 := by
  norm_num [unit,Fits,Close,near,lin,wide,Q,abs_le]
lemma unit460 (p : Point) : (unit 460).Fits p 0.46 := by
  norm_num [unit,Fits,Close,near,lin,wide,Q,abs_le]

lemma x_ok (h : Covers i p v) : (xForm i).Fits p (X v) := by
  refine fit_eq ((h.y.stretch 2).div h.f h.f0) ?_
  unfold X Warp.X TspKit.LogChord.inside Tensor.price
  push_cast
  ring

lemma projection_ok (h : Covers i p v) (j : Bool) : (projection i j).Fits p (nu j v) := by
  rw [nu,sq]
  exact (h.bias j).mul (h.bias j)

lemma inside_ok (h : Covers i p v) (he : 0 < (den i * den i).lo) :
    (inside i).Fits p (tau v) := by
  have hx := x_ok h
  have ht := (one_ok p).add (hx.times 13 100 (by decide))
  refine fit_eq (((one_ok p).sub (hx.mul hx)).div (ht.mul ht) he) ?_
  unfold tau
  push_cast
  rw [sq,sq]
  congr 2 <;> ring

lemma benefit_ok (h : Covers i p v) : (benefit i).Fits p (-(0.14*cap v^2)) := by
  have hx := x_ok h
  have ht := hx.mul hx
  have hw := ht.mul ht
  have hv := (one_ok p).add (((one_ok p).sub ht).times 128 1000 (by decide))
  refine fit_eq ((((hw.mul hw).mul hv).mul hv).times (-57344) 100000000 (by decide)) ?_
  unfold cap
  push_cast
  ring

lemma valid_base (d : Stage) (h : valid i d = true) : i.valid = true := by
  cases d <;> simp only [valid,Bool.and_eq_true] at h <;> first | exact h | exact h.1

lemma evaluation (d : Stage) (h : Covers i p v) (ok : valid i d = true) :
    (fee i d).Fits p (Tensor.Joint.cost s v + charge v d) := by
  cases d with
  | plain => rw [charge,add_zero];exact h.cost
  | internal =>
    have he := inside_ok h (of_decide_eq_true (Bool.and_eq_true _ _ |>.mp ok).2)
    refine h.cost.add (fit_eq (((unit405 p).sub he).times 85 10000 (by decide)) ?_)
    unfold charge;push_cast;ring
  | lo j =>
    refine h.cost.add (fit_eq (((unit290 p).sub (projection_ok h j)).times 1 100 (by decide)) ?_)
    unfold charge;push_cast;ring
  | hi j =>
    refine h.cost.add (fit_eq (((projection_ok h j).sub (unit460 p)).times 54 10000 (by decide)) ?_)
    unfold charge;push_cast;ring
  | marked => exact h.cost.add (benefit_ok h)

lemma log_ok (h : Covers i p v) :
    Warp.moment (Tensor.price v) ≤ Real.exp ((inLog i).up p/Q) := by
  have he : ((one+(xForm i).stretch 4).times 1 5).Fits p (Warp.moment (Tensor.price v)) := by
    refine fit_eq (((one_ok p).add ((x_ok h).stretch 4)).times 1 5 (by decide)) ?_
    unfold Warp.moment TspKit.Shifted.H X
    push_cast
    ring
  apply he.level
  unfold Warp.moment TspKit.Shifted.H
  linarith only [(Warp.X_range (Tensor.price_ok v)).2]

end Stage
end Prism.Strata
