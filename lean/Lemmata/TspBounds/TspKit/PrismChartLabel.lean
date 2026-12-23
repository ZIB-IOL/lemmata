module

public import Lemmata.TspBounds.TspKit.PrismChartMass

@[expose] public section

namespace Lemmata.TspBounds

/-! Connect the integer formulas to the saddle and to the inverse
of the completed two by two matrix. -/
noncomputable section
namespace Prism.Chart
open TspKit.Directed TspKit.Directed.Form
open Scalar (Label)
open Tensor (a b)
open Tensor.Pack.Quad (s)
set_option maxHeartbeats 1300000

structure Covers (i : Input) (z : Point) (v : Label) : Prop where
  x : i.x.Fits z v.x
  h : i.h.Fits z v.h
  d0 : 0 < i.d.lo
  W0 : 0 < i.W.lo
  f0 : 0 < i.f.lo
  det0 : 0 < i.det.lo
  den0 : 0 < i.den.lo
  cap0 : 0 < i.cap.lo
  total0 : ∀ j, 0 < (i.total j).lo
  charge0 : ∀ j, 0 < (i.charge j).lo

variable {i : Input} {z : Point} {v : Label}

lemma covers_of_valid (hx : i.x.Fits z v.x) (hh : i.h.Fits z v.h) (hi : i.valid = true) :
    Covers i z v := by
  obtain ⟨hd,hw,hf,ha,hb,hc,hu,hu',hv,hv'⟩ := of_decide_eq_true hi
  exact ⟨hx,hh,hd,hw,hf,ha,hb,hc,fun j => by cases j;exact hu;exact hu',
    fun j => by cases j;exact hv;exact hv'⟩

lemma fit_eq {f : Form} {a b : ℝ} (h : f.Fits z a) (e : a = b) : f.Fits z b := e ▸ h

namespace Covers

lemma xx (h : Covers i z v) : i.xx.Fits z (v.x^2) := by
  rw [sq];exact h.x.mul h.x
lemma d (h : Covers i z v) : i.d.Fits z (1+Saddle.c*v.x^2) :=
  (one_ok z).add ((alpha_ok z).mul h.xx)
lemma y (h : Covers i z v) : i.y.Fits z (Saddle.y v.x) :=
  (h.x.mul ((alpha_ok z).add h.xx)).div h.d h.d0
lemma yy (h : Covers i z v) : i.yy.Fits z (Saddle.y v.x^2) := by
  rw [sq];exact h.y.mul h.y
lemma W (h : Covers i z v) : i.W.Fits z (Saddle.W v.x) := by
  refine fit_eq (((one_ok z).add (((alpha_ok z).mul h.xx).stretch 2)).add (h.xx.mul h.xx)) ?_
  unfold Saddle.W;push_cast;ring
lemma f (h : Covers i z v) : i.f.Fits z (1+Saddle.y v.x^2) := (one_ok z).add h.yy
lemma U (h : Covers i z v) : i.U.Fits z (Pair.A v.x) :=
  (one_ok z).add ((sigma_ok z).mul h.yy)
lemma V (h : Covers i z v) : i.V.Fits z (Pair.B v.x) :=
  (sigma_ok z).add h.yy
lemma w (h : Covers i z v) : i.w.Fits z (Pair.C v.x) := (kappa_ok z).mul h.y
lemma p (h : Covers i z v) : i.p.Fits z (1+v.h) := (one_ok z).add h.h
lemma q (h : Covers i z v) : i.q.Fits z (1-v.h) := (one_ok z).sub h.h
lemma det (h : Covers i z v) : i.det.Fits z (Pair.det v.x) := by
  rw [Pair.det,sq]; exact (h.U.mul h.V).sub (h.w.mul h.w)
lemma factor (h : Covers i z v) : i.factor.Fits z (Pair.D v.x / Pair.det v.x) :=
  ((zeta_ok z).mul h.y).div h.det h.det0
lemma g (h : Covers i z v) : i.g.Fits z (b v false) := by
  refine fit_eq (h.factor.mul ((h.U.mul h.q).sub (h.w.mul h.p))) ?_
  simp only [b,Bool.false_eq_true,ite_false,Pair.R];ring
lemma b' (h : Covers i z v) : i.b.Fits z (b v true) := by
  refine fit_eq (h.factor.mul ((h.V.mul h.p).sub (h.w.mul h.q))) ?_
  simp only [b,ite_true,Pair.S];ring
lemma cap (h : Covers i z v) : i.cap.Fits z (Pair.value v.x v.h) := by
  have hd := (((h.V.mul h.p).mul h.p).add ((h.U.mul h.q).mul h.q)).sub
    (((h.w.mul h.p).mul h.q).stretch 2)
  refine fit_eq ((h.det.stretch 4).div hd h.den0) ?_
  rw [Pair.value,Pair.normQ,div_div_eq_mul_div]
  push_cast
  congr 1
  ring
lemma P (h : Covers i z v) (j : Bool) : (i.P j).Fits z (Tensor.Joint.adjusted s j v false) := by
  have hp : i.p.Fits z (a v false) := by simpa [a,Typical.spin] using h.p
  exact adjust_ok hp h.g j
lemma H (h : Covers i z v) (j : Bool) : (i.H j).Fits z (Tensor.Joint.adjusted s j v true) := by
  have hq : i.q.Fits z (a v true) := by simpa [a,Typical.spin,sub_eq_add_neg] using h.q
  exact adjust_ok hq h.b' j
lemma charge (h : Covers i z v) (j : Bool) :
    (i.charge j).Fits z (Tensor.Joint.charge s j v) := by
  refine fit_eq (((h.P j).add (h.H j)).times 1 2 (by decide)) ?_
  simp [Tensor.Joint.charge]
lemma bias (h : Covers i z v) (j : Bool) : (i.bias j).Fits z (Tensor.Joint.bias s j v) := by
  refine fit_eq (((h.P j).sub (h.H j)).div ((h.P j).add (h.H j)) (h.total0 j)) ?_
  rw [Tensor.Joint.bias,Tensor.Joint.charge]
  congr 1
  ring

end Covers
end Prism.Chart
