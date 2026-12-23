module

public import Lemmata.TspBounds.TspKit.PrismReverse

@[expose] public section

namespace Lemmata.TspBounds

/-! The two short matchings may have different empirical densities.
The scalar saddle is chosen at their mean, with an explicit positive
polynomial certificate for the extreme imbalance. -/
noncomputable section
namespace Prism.Saddle
open Real
open Typical (ceiling up taylor)
set_option maxHeartbeats 1300000
variable {x t d r : ℝ}

def a : ℝ := exp (-2.466)
def b : ℝ := exp (-2.761)
def c : ℝ := a+2*b
def W (x : ℝ) := 1+2*c*x^2+x^4
def y (x : ℝ) := x*(c+x^2)/(1+c*x^2)
def p (x : ℝ) := x^2*(c+x^2)/W x
def q (x : ℝ) := (1+c*x^2)/W x
def J (A B C D : ℝ) := (A*B)^2+(C*D)^2+a*((A*D)^2+(B*C)^2)+4*b*A*B*C*D

lemma a_pos : 0 < a := exp_pos _
lemma b_pos : 0 < b := exp_pos _
lemma c_pos : 0 < c := by unfold c; linarith [a_pos,b_pos]
lemma W_pos (x : ℝ) : 0 < W x := by have := c_pos; unfold W; positivity
lemma q_pos (x : ℝ) : 0 < q x := by have := c_pos; have := W_pos x; unfold q; positivity
lemma y_nn (h : 0 ≤ x) : 0 ≤ y x := by have := c_pos; unfold y; positivity
lemma y_le (h : 0 ≤ x) (h' : x ≤ 1) : y x ≤ 1 := by
  have he : c ≤ 1 := by
    have hu : a ≤ 0.1 := ceiling (by norm_num) (by norm_num [up,taylor])
    have hv : b ≤ 0.1 := ceiling (by norm_num) (by norm_num [up,taylor])
    unfold c; linarith
  have := c_pos
  rw [y,div_le_one (by positivity)]
  nlinarith [mul_nonneg (sub_nonneg.mpr h') (show 0 ≤ 1+x^2+x*(1-c) by
    have := sub_nonneg.mpr he; positivity)]

lemma pq (x : ℝ) : p x + q x = 1 := by
  rw [p,q,← add_div,div_eq_iff (W_pos x).ne',W]
  ring

lemma py (x : ℝ) : y x*(x*q x) = p x := by
  have := c_pos
  have := W_pos x
  unfold y p q
  field_simp

lemma cover (h : 0 ≤ t) (h' : t ≤ 1/2) : ∃ x ∈ Set.Icc (0:ℝ) 1, p x = t := by
  have he : Continuous p := by
    exact Continuous.div (by fun_prop) (by unfold W; fun_prop) (fun u => (W_pos u).ne')
  apply intermediate_value_Icc zero_le_one he.continuousOn
  have hp : p 1 = 1/2 := by rw [p,div_eq_iff (W_pos _).ne',W]; ring
  simpa [Set.mem_Icc,hp,show p 0 = 0 by simp [p]] using And.intro h h'

lemma coarse : 0.20 ≤ c ∧ c ≤ 0.22 ∧ a ≤ 0.09 := by
  have ha : a ≤ 0.086 := ceiling (by norm_num) (by norm_num [up,taylor])
  have hb : b ≤ 0.064 := ceiling (by norm_num) (by norm_num [up,taylor])
  have hx : exp 2.466 ≤ 12 := ceiling (by norm_num) (by norm_num [up,taylor])
  have hy : exp 2.761 ≤ 16 := ceiling (by norm_num) (by norm_num [up,taylor])
  have hu : 1/12 ≤ a := by rw [a,exp_neg,one_div]; simpa [one_div] using one_div_le_one_div_of_le (exp_pos _) hx
  have hv : 1/16 ≤ b := by rw [b,exp_neg,one_div]; simpa [one_div] using one_div_le_one_div_of_le (exp_pos _) hy
  unfold c; constructor; linarith
  constructor <;> linarith

lemma certificate (h : 0 ≤ t) (h' : t ≤ 1) :
    ((1-t^2)^2+4*a*t*(1+c*t)^2)*(1+2*c*t+t^2) ≤ (1+c*t)^4 := by
  obtain ⟨hl,hu,ha⟩ := coarse
  have := c_pos
  have := a_pos
  calc
    _ ≤ ((1-t^2)^2+4*0.09*t*(1+0.22*t)^2)*(1+2*0.22*t+t^2) := by gcongr
    _ ≤ (1+0.20*t)^4 := by
      linarith only [pow_le_pow_of_le_one h h' (by decide : 4 ≤ 6),
        pow_le_pow_of_le_one h h' (by decide : 4 ≤ 5),
        pow_le_pow_of_le_one h h' (by decide : 2 ≤ 4),
        sq_nonneg t,show 0 ≤ t^3 by positivity]
    _ ≤ _ := by gcongr

lemma endpoint (hx : 0 ≤ x) (hx' : x ≤ 1) :
    (1-2*p x)^2+4*a*(x*q x)^2 ≤ q x^4*W x := by
  have he := certificate (sq_nonneg x) (by nlinarith : x^2 ≤ 1)
  have hw := W_pos x
  have hp : 1-2*p x = (1-(x^2)^2)/W x := by
    unfold p
    field_simp
    unfold W
    ring
  rw [hp,q]
  field_simp
  unfold W
  convert he using 1 <;> ring



def val (z r d : ℝ) :=
  J (1-z*(r+d)) (1-z*(r-d)) (r+d) (r-d)
def lead (z : ℝ) := 1+z^4+(2*a+4*b)*z^2

lemma interpolate (z r d : ℝ) :
    r^2*(val z r d-val z r 0) =
      d^2*(val z r r-val z r 0)-r^2*d^2*(r^2-d^2)*lead z := by
  unfold val J lead
  ring

lemma endpoints (hx : 0 ≤ x) (hx' : x ≤ 1) :
    val (y x) (x*q x) 0 = q x^4*W x ∧ val (y x) (x*q x) (x*q x) ≤ q x^4*W x := by
  constructor
  · have hh : 1-p x = q x := by linarith [pq x]
    rw [val,add_zero,sub_zero,py,hh]
    unfold J W c; ring
  refine le_trans (le_of_eq ?_) (endpoint hx hx')
  rw [val,sub_self,mul_zero,sub_zero,← two_mul,
    show y x*(2*(x*q x)) = 2*p x by rw [mul_left_comm,py]]
  unfold J
  ring

lemma balanced (hx : 0 ≤ x) (hx' : x ≤ 1) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : u+v = 2*(x*q x)) :
    J (1-y x*u) (1-y x*v) u v ≤ q x^4*W x := by
  let r := x*q x
  let d := u-r
  have he : val (y x) r d = J (1-y x*u) (1-y x*v) u v := by
    rw [val,show r+d=u by unfold d;ring,show r-d=v by unfold d r;linarith]
  obtain ⟨hl,hr⟩ := endpoints hx hx'
  rw [← he,← hl]
  change val _ r d ≤ val _ r 0
  have hs : d^2 ≤ r^2 := by unfold d r; nlinarith
  by_cases hz : r = 0
  · rw [show d = 0 by rw [hz] at hs; nlinarith]
  have hg : 0 ≤ lead (y x) := by have := a_pos; have := b_pos; unfold lead; positivity
  have hc : val (y x) r r ≤ val (y x) r 0 := hr.trans_eq hl.symm
  have ht := sub_nonpos.mpr hc
  apply le_of_mul_le_mul_left _ (sq_pos_of_ne_zero hz)
  rw [← sub_nonpos,← mul_sub,interpolate]
  exact sub_nonpos.mpr ((mul_nonpos_of_nonneg_of_nonpos (sq_nonneg d) ht).trans
    (mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hs)) hg))

end Prism.Saddle
