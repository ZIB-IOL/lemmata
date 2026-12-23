module

public import Lemmata.TspBounds.TspKit.PrismWarpMenu
public import Lemmata.TspBounds.TspKit.PrismMenuBound
public import Lemmata.TspBounds.TspKit.PrismWarpGrid

@[expose] public section

namespace Lemmata.TspBounds

/-! The changed logarithmic moment, both on a knot and over a rectangle. -/
noncomputable section
namespace Prism.Warp
open TspKit TspKit.Directed TspKit.Directed.Form Real
open Chart (Input Menu Covers denom)
open Tensor.Pack (A C T U yy)
open Tensor.Pack.Quad (s PairLaw priceTable)
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

def logX (a : A × C) := log (moment (T a.1))

lemma checkT : ∀ i, (5*(100000^2 + yy i ^ 2))*PacketLog.base denom^128 ≤
    (100000^2 + yy i ^ 2 + 8*100000*yy i)*PacketLog.part denom (prices i)^128 := by
  decide +kernel

lemma tx_le (i) : -(prices i:ℝ) ≤ Q*log (moment (T i)) := by
  have he := Chart.exp_test (by positivity) (by positivity) (checkT i)
  push_cast at he
  rw [show moment (T i) = (100000^2+(yy i:ℝ)^2+8*100000*yy i)/(5*(100000^2+(yy i:ℝ)^2)) by
    unfold moment Shifted.H X LogChord.inside T;field_simp;ring]
  norm_num;exact he

lemma data : Menu.Data menu logX Chart.logY priceTable := by
  refine ⟨fun a => tx_le a.1,fun a => Chart.cx_le a.2,fun a => ?_⟩
  have he : menu.extra = Tensor.Pack.Quad.margin := by
    norm_num [Menu.extra,menu,Tensor.Pack.Quad.margin]
  rw [he]
  exact Chart.bill_le a

lemma enclosure {i : Input} {p : Point} {v : Scalar.Label} (h : Covers i p v) :
    moment (Tensor.price v) ≤ exp ((inLog i).up p/Q) := by
  have he : ((one+(i.y.stretch 8/i.f)).times 1 5).Fits p (moment (Tensor.price v)) := by
    refine Chart.fit_eq (((one_ok p).add ((h.y.stretch 8).div h.f h.f0)).times 1 5 (by decide)) ?_
    unfold moment Shifted.H X LogChord.inside Tensor.price
    push_cast
    ring
  apply he.level
  unfold moment Shifted.H
  linarith only [(X_range (Tensor.price_ok v)).2]

lemma suitable {i : Input} {p : Point} {v : Scalar.Label} {k : PairLaw}
    (m : Menu.Majorant menu logX Chart.logY priceTable i p k) (h : Covers i p v) :
    Suitable menu.bound v k := by
  have ht := Tensor.price_ok v
  have hb := Tensor.Joint.common_ok s v
  refine ⟨⟨(moment_pos ht).le,fun a => moment_pos (Tensor.Pack.T_ok a),?_⟩,
    ⟨?_,fun j => Chart.Y_pos j,?_⟩,?_⟩
  · rw [Law.left_integrate]
    exact (enclosure h).trans (exp_le_exp.mpr ((div_le_iff₀ Qpos).mpr (by rw [mul_comm];exact m.x)))
  · rw [LogChord.outside]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hb.2) (show 0 ≤ 1 + Tensor.Joint.common s v by
      linarith only [hb.1])]
  · rw [Law.right_integrate]
    exact h.exterior m.y
  apply le_of_mul_le_mul_left _ Qpos
  rw [mul_add]
  exact (add_le_add h.cost.below le_rfl).trans m.cost

theorem of_tree (ok : Chart.Divide.Proof menu.accepted Chart.root) :
    PriceBound (-0.045530) := by
  have he : menu.bound = -0.045530 := by norm_num [menu,Menu.bound]
  rw [← he]
  intro v
  obtain ⟨i,p,k,hx,hh,hv,hk⟩ := Menu.on_labels data ok v
  exact ⟨k,suitable hk (Chart.covers_of_valid hx hh hv)⟩

end Prism.Warp
