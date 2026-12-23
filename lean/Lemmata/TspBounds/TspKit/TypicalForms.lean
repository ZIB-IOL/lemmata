module

public import Lemmata.TspBounds.TspKit.TypicalTilt

@[expose] public section

namespace Lemmata.TspBounds

/-! Homogeneous junction and arc polynomials. Arguments a,b are the
two pool weights at the common bit, and d,e those at the other bit. -/
noncomputable section
namespace Typical
open Real TspKit
variable {U V h y a b d e : ℝ}

def duo (t U V a b d e : ℝ) :=
  low t*a*b + high t*d*e + U*a*e + V*d*b
def fork (a b d e : ℝ) :=
  (a*b)^2 + (d*e)^2 + exp (-pairU)*((a*e)^2+(d*b)^2) + 4*exp (-stepW)*(a*b)*(d*e)

lemma duo_bound (p : Pair h U V) (hab : a^2+b^2=2) (hde : d^2+e^2=2)
    (t : ℝ) (hy : 0 ≤ y) :
    exp h * duo t U V a b (d*y) (e*y) ≤ arc t y := by
  let m := (a+b)/2
  let n := (b-a)/2
  let z := (d+e)/2
  let v := (d-e)/2
  have hm : m^2+n^2=1 := by unfold m n; linear_combination hab / 2
  have hz : z^2+v^2=1 := by unfold z v; linear_combination hde / 2
  refine le_trans (mul_le_mul_of_nonneg_left (le_trans ?_ (offset p hm hz t hy))
    (exp_pos h).le) (effective p t hy)
  exact le_of_eq (by unfold duo m n z v; ring)

lemma cross (hab : a^2+b^2=2) (hde : d^2+e^2=2) (x : ℝ) :
    (a*b)^2 + (d*x*(e*x))^2 + exp (-pairU)*((a*(e*x))^2+(d*x*b)^2) ≤
      1+x^4+2*exp (-pairU)*x^2 := by
  have hh : exp (-pairU)^2 ≤ 1*1 := by
    rw [one_mul]
    have hx : exp (-pairU) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num [pairU])
    exact pow_le_one₀ (exp_pos _).le hx
  have ht := quadratic zero_lt_one hh (a^2-1) (x^2*(d^2-1))
  have hb : b^2=2-a^2 := by linarith
  have he : e^2=2-d^2 := by linarith
  simp only [mul_pow,hb,he]
  linear_combination ht

lemma fork_bound (hab : a^2+b^2=2) (hde : d^2+e^2=2) (x : ℝ) :
    fork a b (d*x) (e*x) ≤ pole x := by
  have ha : (a*b)*(d*e) ≤ 1 := by
    have hu : -1 ≤ a*b ∧ a*b ≤ 1 := by
      constructor <;> nlinarith [sq_nonneg (a-b),sq_nonneg (a+b)]
    have hv : -1 ≤ d*e ∧ d*e ≤ 1 := by
      constructor <;> nlinarith [sq_nonneg (d-e),sq_nonneg (d+e)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hu.2) (sub_nonneg.mpr hv.2),
      mul_nonneg (sub_nonneg.mpr hu.1) (sub_nonneg.mpr hv.1)]
  unfold fork pole alpha
  linear_combination cross hab hde x + 4*exp (-stepW)*x^2*ha

end Typical
