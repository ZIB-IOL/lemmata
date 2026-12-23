module

public import Lemmata.TspBounds.TspKit.PrismChartRecipe
public import Lemmata.TspBounds.TspKit.PrismChartCost

@[expose] public section

namespace Lemmata.TspBounds

/-! Bilinear interpolation of four corner laws. The same joint
mixture pays all three affine bounds on a rectangle. -/
noncomputable section
namespace Prism.Chart
open TspKit TspKit.Directed Real Finset
open Tensor.Pack.Quad (PairLaw priceTable s)
set_option maxHeartbeats 1400000

def bary (p : Point) : Law Corner where
  p a := (1+sign a.1*p.u)*(1+sign a.2*p.v)/4
  nn a := by
    have hu := abs_le.mp p.hu
    have hv := abs_le.mp p.hv
    apply div_nonneg _ (by norm_num)
    apply mul_nonneg
    · cases a.1 <;> norm_num [sign] <;> linarith
    cases a.2 <;> norm_num [sign] <;> linarith
  total := by
    norm_num [Fintype.sum_prod_type,Fintype.sum_bool,sign]
    ring

def corner (f : Form) (a : Corner) : ℝ := f.upper (sign a.1) (sign a.2)
lemma interpolate (p : Point) (f : Form) :
    (bary p).integrate (corner f) = f.up p := by
  norm_num [bary,Law.integrate,corner,Form.upper,Form.up,Form.near,Form.lin,
    Fintype.sum_prod_type,Fintype.sum_bool,sign]
  ring

structure Majorant (i : Input) (p : Point) (k : PairLaw) : Prop where
  x : i.inLog.up p ≤ Q*k.integrate logX
  y : ∀ j, (i.outLog j).up p ≤ Q*k.integrate logY
  cost : i.cost.up p + Q*k.integrate priceTable ≤ Q*target

variable {i : Input} {p : Point} {k : PairLaw} {v : Scalar.Label}

lemma paid_corner (h : i.accepted = true) (a : Corner) :
    ∃ k, Paid (i.T (sign a.1) (sign a.2)) (i.B (sign a.1) (sign a.2))
      (i.L (sign a.1) (sign a.2)) k := by
  have he : i.test a = true := by
    simp only [Input.accepted,Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨_,h0⟩,h1⟩,h2⟩,h3⟩ := h
    rcases a with ⟨u,v⟩
    cases u <;> cases v <;> assumption
  exact ⟨Recipe.ticket he,Recipe.paid he⟩

lemma mix_corners (h : i.accepted = true) (p : Point) : ∃ k, Majorant i p k := by
  choose law hl using paid_corner h
  refine ⟨(bary p).bind law,?_,?_,?_⟩
  · have hh (a) : corner i.inLog a ≤ Q*(law a).integrate logX := by
      simpa only [corner,Input.T,Int.cast_neg,neg_neg] using (hl a).x
    simpa only [interpolate,Law.integrate_mul,Law.integrate_bind] using (bary p).integrate_le hh
  · intro j
    have hh (a) : corner (i.outLog j) a ≤ Q*(law a).integrate logY := by
      have he := (hl a).y
      simp only [Input.B,Int.cast_neg,neg_neg,Int.cast_max] at he
      cases j
      · exact (le_max_left _ _).trans he
      exact (le_max_right _ _).trans he
    simpa only [interpolate,Law.integrate_mul,Law.integrate_bind] using (bary p).integrate_le hh
  have hh (a) : corner i.cost a + Q*(law a).integrate priceTable ≤ Q*target := (hl a).cost
  have he := (bary p).integrate_le hh
  rw [Law.integrate_add,interpolate,Law.integrate_mul,Law.const_integrate] at he
  rw [Law.integrate_bind]
  exact he

lemma Majorant.suitable (m : Majorant i p k) (h : Covers i p v) :
    Tensor.Pack.Quad.Suitable target v k := by
  have ht := Tensor.price_ok v
  have hb := Tensor.Joint.common_ok s v
  refine ⟨⟨?_,fun a => X_pos a,?_⟩,⟨?_,fun j => Y_pos j,?_⟩,?_⟩
  · exact div_nonneg ht.1 (by positivity)
  · have hx : k.integrate logX = log 2 + k.left.integrate (fun a => log (X a)) := by
      have he (a) : logX a = log 2 + log (X a.1) :=
        log_mul (by norm_num) (X_pos _).ne'
      rw [funext he,Law.left_integrate,Law.integrate_add,Law.const_integrate]
    have hu := h.inLog.trans (exp_le_exp.mpr ((div_le_iff₀ Qpos).mpr (by rw [mul_comm];exact m.x)))
    rw [hx,exp_add,exp_log (by norm_num : (0:ℝ)<2)] at hu
    exact le_of_mul_le_mul_left hu (by norm_num : (0:ℝ)<2)
  · rw [LogChord.outside]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hb.2) (show 0 ≤ 1 + Tensor.Joint.common s v by
      linarith only [hb.1])]
  · rw [Law.right_integrate]
    exact h.exterior m.y
  apply le_of_mul_le_mul_left _ Qpos
  rw [mul_add]
  exact (add_le_add h.cost.below le_rfl).trans m.cost

lemma price_of_accepted (h : i.accepted = true) (hx : i.x.Fits p v.x) (hh : i.h.Fits p v.h) :
    ∃ k, Tensor.Pack.Quad.Suitable target v k := by
  obtain ⟨k,hk⟩ := mix_corners h p
  simp only [Input.accepted,Bool.and_eq_true] at h
  exact ⟨k,hk.suitable (covers_of_valid hx hh h.1.1.1.1)⟩

end Prism.Chart
