module

public import Lemmata.TspBounds.TspKit.PrismChartSeed
public import Lemmata.TspBounds.TspKit.PrismMixture

@[expose] public section

namespace Lemmata.TspBounds

/-! No regularity is assumed at a vanishing conditional mass.
The chart encloses the conditional absolute value by the whole
unit interval whenever division cannot be certified. -/
noncomputable section
namespace Prism.Chart
open TspKit.Directed TspKit.Directed.Form
open Scalar (Label)
open Tensor (a b mu a_nn mu_paid)
open Tensor.Pack.Quad (s)
set_option maxHeartbeats 1300000
variable {v : Label} {j : Bool} {p g : Form} {z : Point}

lemma mu_le (v : Label) (j : Bool) : |mu v j| ≤ 1 := by
  by_cases he : a v j = 0
  · simp [mu,he]
  have hp := lt_of_le_of_ne (a_nn v j) (Ne.symm he)
  have hl : 0 ≤ Scalar.v v (j,false) := v.valid.nn _
  have hu : 0 ≤ Scalar.v v (j,true) := v.valid.nn _
  rw [Tensor.v_eq] at hl hu
  norm_num [Typical.spin] at hl hu
  rw [mu,abs_div,abs_of_pos hp,div_le_iff₀ hp,one_mul,abs_le]
  constructor <;> linarith

lemma conditional_ok (hp : p.Fits z (a v j)) (hg : g.Fits z (b v j)) :
    (conditional p g).Fits z |mu v j| := by
  have hh := half_ok z (abs_nonneg _) (mu_le v j)
  unfold conditional
  split
  · exact hh
  next he =>
    dsimp only
    split
    · exact hh
    have hl := lt_of_not_ge he
    rw [mu,abs_div,abs_of_nonneg (a_nn v j)]
    exact hg.magnitude.div hp hl

def coreValue (p g m : ℝ) :=
  p + 67 * max (-g) 0 / 1000 + |g| * |m| * (67/1000+1*|m|/3)
def addValue (p g : ℝ) (e : Bool) :=
  if e then max (67 * max g 0 / 1000 - 172 * p / 100000) 0
  else 8 * max g 0 / 1000 + max (86 * p / 100000 - 72 * max g 0 / 1000) 0

lemma shift_max (x y : ℝ) : max x y = x + max (y-x) 0 := by
  rw [← max_add_add_left,add_zero,add_sub_cancel,max_comm]

lemma price_eq (p m : ℝ) (hp : 0 ≤ p) (e : Bool) :
    coreValue p (p*m) m + addValue p (p*m) e = p * Tensor.Joint.correction s e m := by
  have ht : max (-(p*m)) 0 = p * max (-m) 0 := by
    rw [mul_max_of_nonneg _ _ hp,mul_neg,mul_zero]
  have hu : max (p*m) 0 = p * max m 0 := by rw [mul_max_of_nonneg _ _ hp,mul_zero]
  simp only [coreValue,addValue,ht,hu,abs_mul,abs_of_nonneg hp,Tensor.Joint.correction,
    Tensor.Joint.linear,Tensor.Joint.leftPrice,Tensor.Joint.lastPrice,Tensor.D,s]
  have hh : |m|^2 = m^2 := sq_abs m
  cases e
  · simp only [Bool.false_eq_true,ite_false,shift_max (0.008*max m 0)]
    rw [show 86*p/100000 - 72*(p*max m 0)/1000 =
        p * (86/100000 - 0.064 * max m 0 - 0.008 * max m 0) by ring,
      show max (p * (86/100000 - 0.064 * max m 0 - 0.008 * max m 0)) 0 =
        p * max (86/100000 - 0.064 * max m 0 - 0.008 * max m 0) 0 by
          rw [mul_max_of_nonneg _ _ hp,mul_zero]]
    linear_combination 0.067*p*hh
  simp only [ite_true]
  rw [show 67*(p*max m 0)/1000 - 172*p/100000 =
      p * (0.067 * max m 0 - 2*(86/100000)) by ring,
    show max (p * (0.067 * max m 0 - 2*(86/100000))) 0 =
      p * max 0 (0.067 * max m 0 - 2*(86/100000)) by
        rw [mul_max_of_nonneg _ _ hp,mul_zero,max_comm]]
  linear_combination 0.067*p*hh

lemma common_ok (hp : p.Fits z (a v j)) (hg : g.Fits z (b v j)) :
    (common p g).Fits z (coreValue (a v j) (b v j) (mu v j)) := by
  have ht := conditional_ok hp hg
  have hh := (hp.add (hg.neg.positive.times 67 1000 (by decide))).add
    ((hg.magnitude.mul ht).mul ((rate_ok z).add (ht.times 1 3 (by decide))))
  simpa only [Int.cast_one,Int.cast_ofNat,coreValue,common] using hh

lemma adjust_ok (hp : p.Fits z (a v j)) (hg : g.Fits z (b v j)) (e : Bool) :
    (adjust p g e).Fits z (Tensor.Joint.adjusted s e v j) := by
  have he := price_eq _ (mu v j) (a_nn v j) e
  rw [mu_paid] at he
  rw [Tensor.Joint.adjusted,← he]
  have hh := common_ok hp hg
  have hr := hg.positive
  cases e
  · exact hh.add ((hr.times 8 1000 (by decide)).add
      (((hp.times 86 100000 (by decide)).sub (hr.times 72 1000 (by decide))).positive))
  exact hh.add (((hr.times 67 1000 (by decide)).sub (hp.times 172 100000 (by decide))).positive)

end Prism.Chart
