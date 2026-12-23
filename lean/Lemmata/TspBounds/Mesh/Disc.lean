module

public import Lemmata.TspBounds.Mesh.Positive

@[expose] public section

namespace Lemmata.TspBounds

/-! Rational parametrization of the enlarged ordinary matrix in the
Hadamard basis. The interface multipliers l and r scale its second row
and second column. -/
noncomputable section
namespace Mesh

def center : ℝ := (E+A+B+F)/2
def slope : ℝ := (E+A-B-F)/2
def offset : ℝ := (E-A+B-F)/2
def tilt : ℝ := (E-A-B+F)/2

def aa (x : ℝ) := center+U+2*slope*x+(center-U)*x^2
def bb (x : ℝ) := offset+2*tilt*x+offset*x^2
def dd (x : ℝ) := center-U+2*slope*x+(center+U)*x^2

def top (l x : ℝ) := C^2*(1+x^2)^2-(aa x)^2-(l*bb x)^2
def bottom (l r x : ℝ) := C^2*(1+x^2)^2-(r*bb x)^2-(l*r*dd x)^2
def cross (l r x : ℝ) := aa x*(r*bb x)+(l*bb x)*(l*r*dd x)
def det (l r x : ℝ) := top l x * bottom l r x - cross l r x ^ 2

def Disc (l r : ℝ) := ∀ x : ℝ, |x| ≤ 1 → 0 < top l x ∧ 0 < det l r x

lemma vector_estimate {l r : ℝ} (hd : Disc l r) (x v w : ℝ) (hx : |x| ≤ 1) :
    (aa x*v+r*bb x*w)^2+(l*bb x*v+l*r*dd x*w)^2 ≤
      C^2*(1+x^2)^2*(v^2+w^2) := by
  obtain ⟨hl,hm⟩ := hd x hx
  have he : 0 ≤ top l x*v^2 - 2*cross l r x*v*w + bottom l r x*w^2 := by
    apply nonneg_of_mul_nonneg_right _ hl
    unfold det at hm
    linear_combination sq_nonneg (top l x*v-cross l r x*w) + w^2 * hm
  unfold top bottom cross at he
  linear_combination he

lemma param {q v : ℝ} (hq : 0 ≤ q) (hs : q^2+v^2=1) :
    ∃ x : ℝ, |x| ≤ 1 ∧ v*(1+x^2) = 2*x ∧ q*(1+x^2) = 1-x^2 := by
  have hp : 0 < 1+q := by linarith
  refine ⟨v/(1+q),?_,?_,?_⟩
  · rw [abs_div,abs_of_pos hp,div_le_iff₀ hp,one_mul,abs_le]
    constructor <;> nlinarith [sq_nonneg q]
  · field_simp
    linear_combination v*hs
  · field_simp
    linear_combination (1+q)*hs

lemma disc_estimate {l r : ℝ} (hd : Disc l r) {q v : ℝ} (hq : 0 ≤ q)
    (hs : q^2+v^2=1) (a b : ℝ) :
    ((center+slope*v+U*q)*a+r*(offset+tilt*v)*b)^2 +
      (l*(offset+tilt*v)*a+l*r*(center+slope*v-U*q)*b)^2 ≤ C^2*(a^2+b^2) := by
  obtain ⟨x,hx,hv,ht⟩ := param hq hs
  have ha : aa x = (1+x^2)*(center+slope*v+U*q) := by
    unfold aa; linear_combination -slope*hv - U*ht
  have hb : bb x = (1+x^2)*(offset+tilt*v) := by
    unfold bb; linear_combination -tilt*hv
  have hc : dd x = (1+x^2)*(center+slope*v-U*q) := by
    unfold dd; linear_combination -slope*hv + U*ht
  have he := vector_estimate hd x a b hx
  rw [ha,hb,hc] at he
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < (1+x^2)^2 by positivity)
  linear_combination he

end Mesh
