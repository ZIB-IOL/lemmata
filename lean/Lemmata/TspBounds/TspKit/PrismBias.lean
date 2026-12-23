module

public import Lemmata.TspBounds.TspKit.PrismAbsorb
public import Lemmata.TspBounds.TspKit.PrismFair

@[expose] public section

namespace Lemmata.TspBounds

/-! The two marginal masses and the corrected shifted bias, including
the case where a marginal is zero. -/
noncomputable section
namespace Prism.Tensor
open Real Finset TspCount LocalTest
open scoped BigOperators
open Typical (spin)
open Weave (Color)
open Scalar (Label)
set_option maxHeartbeats 1300000

def a (v : Label) (h : Bool) := 1+spin h*v.h
def b (v : Label) (h : Bool) := if h then Pair.S v.x (1+v.h) (1-v.h)
  else Pair.R v.x (1+v.h) (1-v.h)
def mu (v : Label) (h : Bool) := b v h / a v h
def adjusted (e : ℝ) (v : Label) (h : Bool) := a v h * correction e (mu v h)
def charge (e : ℝ) (v : Label) := (adjusted e v false + adjusted e v true)/2
def bias (e : ℝ) (v : Label) := (adjusted e v false - adjusted e v true)/(2*charge e v)
def common (v : Label) := min |bias 0.010 v| |bias D v|

lemma a_nn (v : Label) (h) : 0 ≤ a v h := by
  cases h <;> norm_num [a,spin] <;> linarith only [v.valid.h0,v.valid.h1]

lemma v_eq (v : Label) (h p) : Scalar.v v (h,p) = (a v h+spin p*b v h)/4 := by
  cases h <;> simp [Scalar.v,Pair.lawAt,a,b,spin,sub_eq_add_neg]

lemma mu_paid (v : Label) (h) : a v h * mu v h = b v h := by
  by_cases hp : a v h = 0
  · have hh (p) : 0 ≤ Scalar.v v (h,p) := v.valid.nn _
    have hl := hh false
    have hu := hh true
    rw [v_eq,hp] at hl hu
    norm_num [spin] at hl hu
    rw [hp,zero_mul]
    linarith
  rw [mu,mul_div_cancel₀ _ hp]

lemma density_paid (v : Label) (h p) :
    Scalar.v v (h,p) = a v h/4*(1+spin p*mu v h) := by
  rw [v_eq]
  linear_combination -(spin p)/4 * mu_paid v h

variable {e : ℝ}

lemma increased (he : 0 ≤ e) (v : Label) (h) : a v h ≤ adjusted e v h :=
  le_mul_of_one_le_right (a_nn v h) (correction_one he _)
lemma adjusted_nn (he : 0 ≤ e) (v : Label) (h) : 0 ≤ adjusted e v h :=
  (a_nn v h).trans (increased he v h)
lemma charge_one (he : 0 ≤ e) (v : Label) : 1 ≤ charge e v := by
  have hh : a v false+a v true = 2 := by norm_num [a,spin];ring
  rw [charge]
  linarith only [hh,increased he v false,increased he v true]
lemma charge_pos (he : 0 ≤ e) (v : Label) : 0 < charge e v := one_pos.trans_le (charge_one he v)
lemma bias_ok (he : 0 ≤ e) (v : Label) : bounded (bias e v) := by
  have hh : 0 < 2*charge e v := mul_pos (by norm_num) (charge_pos he v)
  rw [bounded,bias,le_div_iff₀ hh,div_le_iff₀ hh,charge]
  constructor <;> linarith only [adjusted_nn he v false,adjusted_nn he v true]
lemma common_le (v : Label) (i : Color) : common v ≤ |bias (E i) v| := by
  unfold common E
  split
  · exact min_le_right _ _
  exact min_le_left _ _
lemma common_nn (v : Label) : 0 ≤ common v := le_min (abs_nonneg _) (abs_nonneg _)
lemma common_ok (v : Label) : bounded (common v) := by
  have ht := bias_ok (nonneg 0) v
  exact ⟨le_trans (by norm_num) (common_nn _),
    (common_le v 0).trans (abs_le.mpr ht)⟩

lemma paid (he : 0 ≤ e) (v : Label) (h) :
    a v h/4 * correction e (mu v h) = charge e v * density (bias e v) h := by
  have hc := charge_pos he v
  have hh : a v h/4 * correction e (mu v h) = adjusted e v h/4 := by rw [adjusted];ring
  rw [hh,density,bias]
  field_simp
  cases h <;> norm_num [spin,charge] <;> ring

end Prism.Tensor
