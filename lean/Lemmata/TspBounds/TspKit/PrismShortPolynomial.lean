module

public import Lemmata.TspBounds.TspKit.PrismShortWord

@[expose] public section

namespace Lemmata.TspBounds

/-! Interpretation of the positive certificate in the original saddle
coordinates. The common integer scale cancels from the inequality. -/
noncomputable section
namespace Prism.Strata.Short
open Saddle (a b c W J)
open TspKit.Homogeneous
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def D (x : ℝ) := 1+c*x^2
def Y (x : ℝ) := x*(c+x^2)
def first (x d : ℝ) := D x - x*Y x*d
def second (x d : ℝ) := x*(1+d)*D x
def U (s t : ℝ) := s^2+a*t^2
def V (s t : ℝ) := t^2+a*s^2
def T (s t : ℝ) := 2*b*s*t
def G (s t : ℝ) := U s t * V s t - T s t ^ 2
def H (x s t : ℝ) := V s t * D x^2 + U s t * Y x^2 + 2*T s t * D x * Y x
def det (x d : ℝ) := G (first x d) (second x d)
def adj (x d : ℝ) := H x (first x d) (second x d)
def mix (x d : ℝ) := adj x d*det x (-d) + adj x (-d)*det x d
def joint (x d : ℝ) := J (first x d) (first x (-d)) (second x d) (second x (-d))

lemma W_eq (x : ℝ) : W x = D x + x * Y x := by unfold W D Y;ring

namespace Word
variable (w : Point)
lemma lit2 : (2 : Box).val w = (2:ℝ) := by change ((2:ℕ):ℝ) = _;norm_num
lemma lit4 : (4 : Box).val w = (4:ℝ) := by change ((4:ℕ):ℝ) = _;norm_num
lemma lit133 : (133 : Box).val w = (133:ℝ) := by change ((133:ℕ):ℝ) = _;norm_num
lemma lit250 : (250 : Box).val w = (250:ℝ) := by change ((250:ℕ):ℝ) = _;norm_num
lemma lit300 : (300 : Box).val w = (300:ℝ) := by change ((300:ℕ):ℝ) = _;norm_num
def m : ℝ := 1000000
lemma evalA : A.val w = m*a := rfl
lemma evalB : B.val w = m*b := rfl
lemma evalM : M.val w = m := by change ((1000000:ℕ):ℝ) = _;norm_num [m]
lemma evalR : R.val w = m^2*(1+a^2-4*b^2) := by
  change (10:ℝ)^12*(1+a^2-4*b^2) = _
  norm_num [m]
lemma evalI : I.val w = 1 := by simp [I]
lemma evalK : K.val w = 1 := by simp [K]
lemma evalC : C.val w = m*c := by
  simp only [C,Box.val_add,Box.val_mul,lit2,evalA,evalB,c]
  ring
lemma evalD : D.val w = m*Short.D w.1 := by
  simp only [D,Box.val_add,Box.val_mul,Box.val_pow,Box.val_x,evalC,evalI,evalM,Short.D]
  ring
lemma evalY : Y.val w = m*Short.Y w.1 := by
  simp only [Y,Box.val_add,Box.val_mul,Box.val_pow,Box.val_x,evalC,evalI,evalM,Short.Y]
  ring
lemma evalW : W.val w = m*Saddle.W w.1 := by
  simp only [W,Box.val_add,Box.val_mul,Box.val_pow,Box.val_x,evalD,evalY,evalI,W_eq]
  ring
lemma evalp : p.val w = m*first w.1 w.2.1 := by
  simp only [p,Box.val_add,Box.val_mul,Box.val_pow,Box.val_x,Box.val_xc,Box.val_yc,
    evalM,evalI,evalK,evalY,first,Short.D,Short.Y]
  ring
lemma evalq : q.val w = m*second w.1 w.2.1 := by
  simp only [q,Box.val_add,Box.val_mul,Box.val_x,Box.val_y,evalI,evalK,evalD,second]
  ring
lemma evalu : u.val w = m*first w.1 (-w.2.1) := by
  simp only [u,Box.val_add,Box.val_mul,Box.val_pow,Box.val_x,Box.val_y,evalI,evalK,evalD,
    evalY,first]
  ring
lemma evalv : v.val w = m*second w.1 (-w.2.1) := by
  simp only [v,Box.val_mul,Box.val_x,Box.val_yc,evalI,evalD,second]
  ring
lemma evalG {s t : Box} {u v : ℝ} (hs : s.val w = m*u) (ht : t.val w = m*v) :
    (G s t).val w = m^6*Short.G u v := by
  simp only [G,Box.val_add,Box.val_mul,Box.val_pow,hs,ht,evalM,evalA,evalR,Short.G,
    Short.U,Short.V,Short.T]
  ring
lemma evalH {s t : Box} {u v : ℝ} (hs : s.val w = m*u) (ht : t.val w = m*v) :
    (H s t).val w = m^5*Short.H w.1 u v := by
  simp only [H,U,V,T,Box.val_add,Box.val_mul,Box.val_pow,lit2,hs,ht,
    evalM,evalA,evalB,evalD,evalY,evalI,Short.H,Short.U,Short.V,Short.T]
  ring
lemma evalN : N.val w = m^5*joint w.1 w.2.1 := by
  simp only [N,Box.val_add,Box.val_mul,Box.val_pow,lit4,evalM,evalA,evalB,
    evalp,evalq,evalu,evalv,joint,J]
  ring
lemma evalL : L.val w = m^11*mix w.1 w.2.1 := by
  simp only [L,Box.val_add,Box.val_mul,evalG w (evalp w) (evalq w),evalG w (evalu w) (evalv w),
    evalH w (evalp w) (evalq w),evalH w (evalu w) (evalv w),mix,adj,det]
  ring

end Word

theorem certificate {x d : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hd : d ∈ Set.Icc (0:ℝ) 1) :
    250*joint x d*mix x d ≤ 133*W x*D x^4*mix x d + 300*W x^2*D x^2*det x d*det x (-d) := by
  let w : Point := (x,d,0)
  have he := Word.ordered (w := w) ⟨hx,hd,le_rfl,zero_le_one⟩
  simp only [Word.left,Word.right,Box.val_mul,Box.val_pow,Box.val_add,Word.lit250,Word.lit133,Word.lit300,
    Word.evalN,Word.evalL,Word.evalD,Word.evalW,Word.evalI,Word.evalK,
    Word.evalG w (Word.evalp w) (Word.evalq w),Word.evalG w (Word.evalu w) (Word.evalv w)] at he
  dsimp only [w] at he
  have hm : 0 < Word.m^16 := by norm_num [Word.m]
  apply le_of_mul_le_mul_left _ hm
  unfold det
  linarith only [he]

end Prism.Strata.Short
