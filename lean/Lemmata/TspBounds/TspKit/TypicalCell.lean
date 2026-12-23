module

public import Lemmata.TspBounds.TspKit.TypicalExp

@[expose] public section

namespace Lemmata.TspBounds

/-! The two short-link pools reduce to a single nonnegative direction.
Here are the real inequalities certified on each subinterval. -/
noncomputable section
namespace Typical
open Real

def alpha : ℝ := exp (-pairU) + 2 * exp (-stepW)
def low (t : ℝ) := exp (-t) + exp (t-stepA)
def high (t : ℝ) := exp t + exp (-t-stepA)
def fee (t : ℝ) := exp (t^2 / (2*eta))
def pole (x : ℝ) := 1 + 2*alpha*x^2 + x^4
def arc (t y : ℝ) := low t + 2*X*y + high t*y^2

lemma low_pos (t : ℝ) : 0 < low t := by unfold low; positivity
lemma high_pos (t : ℝ) : 0 < high t := by unfold high; positivity
lemma fee_pos (t : ℝ) : 0 < fee t := exp_pos _
lemma pole_pos (x : ℝ) : 0 < pole x := by unfold pole alpha; positivity
lemma arc_pos (t : ℝ) {y : ℝ} (hy : 0 ≤ y) : 0 < arc t y := by unfold arc low high X; positivity

def Certified (s c t : ℝ) :=
  fee t * pole (c*s) * arc t (s/c)^2 ≤ top*(1+s^2)^4

def Hom (l h c A B C F x y : ℝ) :=
  let v := x+y
  let z := l*x+h*y
  top*(v^2+z^2)^4 - F*(v^4+2*A*(c*z)^2*v^2+(c*z)^4)*
    (B*v^2+2*X*(z/c)*v+C*(z/c)^2)^2

lemma cell {l h c t A B C F : ℝ} (hl : l < h) (hc : 0 < c)
    (ha : alpha ≤ A) (hb : low t ≤ B) (hd : high t ≤ C) (hf : fee t ≤ F)
    (e : ∀ x y, 0 ≤ x → 0 ≤ y → 0 ≤ Hom l h c A B C F x y)
    {s : ℝ} (hs : 0 ≤ s) (h₁ : l ≤ s) (h₂ : s ≤ h) :
    Certified s c t := by
  have hp := sub_pos.mpr hl
  obtain ⟨x,y,hx,hy,hu,hv⟩ : ∃ x y : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ x+y=1 ∧ l*x+h*y=s :=
    ⟨(h-s)/(h-l),(s-l)/(h-l),div_nonneg (by linarith) hp.le,div_nonneg (by linarith) hp.le,
      by field_simp; ring,by field_simp; ring⟩
  have hu' := e x y hx hy
  simp only [Hom,hu,hv,one_pow,mul_one] at hu'
  refine le_trans ?_ (sub_nonneg.mp hu')
  have hpole := pole_pos (c*s)
  have he := fee_pos t
  have ha' := arc_pos t (div_nonneg hs hc.le)
  have hd' : pole (c*s) ≤ 1+2*A*(c*s)^2+(c*s)^4 := by unfold pole; gcongr
  have hb' : arc t (s/c) ≤ B+2*X*(s/c)+C*(s/c)^2 := by unfold arc; gcongr
  exact mul_le_mul (mul_le_mul hf hd' hpole.le (he.le.trans hf))
    (pow_le_pow_left₀ ha'.le hb' 2) (sq_nonneg _)
      (mul_nonneg (he.le.trans hf) (hpole.le.trans hd'))

lemma low_cap {t A B : ℝ} (ha : exp (-t) ≤ A) (hb : exp (t-stepA) ≤ B) :
    low t ≤ A+B := add_le_add ha hb

lemma high_cap {t A B : ℝ} (ha : exp t ≤ A) (hb : exp (-t-stepA) ≤ B) :
    high t ≤ A+B := add_le_add ha hb

lemma alpha_cap : alpha ≤ 0.25437227 := by
  have ha := ceiling (x := -pairU) (y := 0.10774371) (by norm_num [pairU]) (by norm_num [pairU,up,taylor])
  have hb := ceiling (x := -stepW) (y := 0.07331428) (by norm_num [stepW]) (by norm_num [stepW,up,taylor])
  unfold alpha
  linarith

end Typical
