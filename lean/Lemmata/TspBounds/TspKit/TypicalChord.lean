module

public import Lemmata.TspBounds.TspKit.TypicalCell

@[expose] public section

namespace Lemmata.TspBounds

/-! A signed cubic chord changes only the two break weights. An
asymmetric pair of upper bounds is sufficient in either orientation. -/
noncomputable section
namespace Typical
open Real

def left (g : ℝ) := exp (-1.949+g) + exp (-5.089-g)
def right (g : ℝ) := exp (-2.861+g) + exp (-2.507-g)

structure Pair (h U V : ℝ) : Prop where
  pos : 0 < U+V
  small : U+V ≤ 2
  nonpos : h ≤ 0
  price : exp h * ((U+V)/2+(U-V)^2/(4*(U+V))+1) ≤ X+1

lemma Pair.flip {h U V : ℝ} (H : Pair h U V) : Pair h V U := by
  constructor
  · rw [add_comm]; exact H.pos
  · rw [add_comm]; exact H.small
  · exact H.nonpos
  · rw [add_comm V U,show (V-U)^2=(U-V)^2 by ring]
    exact H.price

def Good (g h : ℝ) : Prop :=
  ∃ U V, left g ≤ U ∧ right g ≤ V ∧ Pair h U V

lemma good {g h a b c d f : ℝ} (ha : exp (-1.949+g) ≤ a) (hb : exp (-5.089-g) ≤ b)
    (hc : exp (-2.861+g) ≤ c) (hd : exp (-2.507-g) ≤ d) (he : exp h ≤ f)
    (hp : 0 < a+b+(c+d)) (hs : a+b+(c+d) ≤ 2) (hh : h ≤ 0)
    (hk : f*((a+b+(c+d))/2+(a+b-(c+d))^2/(4*(a+b+(c+d)))+1) ≤ X+1) :
    Good g h := by
  refine ⟨a+b,c+d,add_le_add ha hb,add_le_add hc hd,hp,hs,hh,?_⟩
  exact (mul_le_mul_of_nonneg_right he (by positivity)).trans hk

def slope (l r : ℝ) := l^2 + l*r + r^2
def intercept (l r : ℝ) := -l*r*(l+r)

lemma secant {l r d : ℝ} (hl : 0 ≤ l) (h₁ : l ≤ d) (h₂ : d ≤ r) :
    d^3 ≤ slope l r*d+intercept l r := by
  unfold slope intercept
  have ha := mul_nonneg (mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂))
    (show 0 ≤ d+l+r by linarith)
  linear_combination ha

lemma at_chord {l r d : ℝ} (hl : 0 ≤ l) (h₁ : l ≤ |d|) (h₂ : |d| ≤ r)
    (h₃ : Good (slope l r) (intercept l r))
    (h₄ : Good (-(slope l r)) (intercept l r)) :
    ∃ g h, Good g h ∧ |d|^3 ≤ g*d+h := by
  have hz := secant hl h₁ h₂
  rcases le_total 0 d with hd|hd
  · rw [abs_of_nonneg hd] at hz ⊢
    exact ⟨_,_,h₃,hz⟩
  rw [abs_of_nonpos hd] at hz ⊢
  exact ⟨_,_,h₄,by linarith⟩

end Typical
