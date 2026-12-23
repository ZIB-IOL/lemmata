module

public import Lemmata.TspBounds.TspKit.PrismWalshBox

@[expose] public section

namespace Lemmata.TspBounds

/-! Interpretation of the Fourier moment certificate. Coordinates in
the box are the three second moments, rescaled to the unit interval. -/
noncomputable section
namespace Prism.Strata.Walsh
open Finset TspKit.Homogeneous
open scoped BigOperators
set_option maxHeartbeats 1300000
abbrev Five := Bool × Bool × Bool × Bool × Bool
def five : Five ≃ Signs where
  toFun a := ![a.1,a.2.1,a.2.2.1,a.2.2.2.1,a.2.2.2.2]
  invFun d := (d 0,d 1,d 2,d 3,d 4)
  left_inv _ := rfl
  right_inv d := by funext i;fin_cases i <;> rfl

def pick (v : ℝ) (b : Bool) := if b then v else 1
def value (a b c : ℝ) (i : Fin 6) (f : Role → Bool) :=
  (∏ j, if i = j then 1 else pick a (f (.inl j))) *
  (∏ j : Weave.Color, pick (if j = 2 then c else b) (f (.inr j)))
def low (i : Fin 6) (j : Bool) := (lower i j:ℝ)/1000000
def high (i : Fin 6) (s : Signs) := (upper i s:ℝ)/1000000
def P (a b c : ℝ) :=
  𝔼 i : Fin 6, ∑ j : Bool, low i j * value a b c i (active (endpoint i j))
def Q (a b c : ℝ) :=
  𝔼 i : Fin 6, ∑ j : Bool, ∑ s : Signs,
     (high i s ^ 2 * value a b c i (join s (endpoint i j)) +
      high i s * high i (partner i s) * value a b c i (triple i s (endpoint i j)))

namespace Polynomial
variable (w : Point)

def X := 0.405+0.595*w.1
def Y := 0.29+0.17*w.2.1
def Z := 0.29+0.17*w.2.2

lemma sumTwo_eq (f) : (sumTwo f).val w = ∑ j, (f j).val w := by
  rw [sumTwo,Box.val_add,Fintype.sum_bool]
lemma sumSigns_eq (f) : (sumSigns f).val w = ∑ s, (f s).val w := by
  rw [← Equiv.sum_comp five (fun s => (f s).val w)]
  simp only [sumSigns,sumTwo_eq,Fintype.sum_prod_type]
  rfl
lemma sumEdges_eq (f) : (sumEdges f).val w = ∑ i, (f i).val w := by
  simp only [sumEdges,Box.val_add,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,add_assoc]
  rfl

lemma side_eq (u v : Box) (a : ℝ) (b : Bool) (h : u.val w + v.val w = 1)
    (e : a = 0.29 + 0.17*u.val w) :
    (side u v b).val w = 1000*pick a b := by
  have he (k : ℕ) : (OfNat.ofNat k : Box).val w = (k:ℝ) := rfl
  have h1 : (290:Box).val w = (290:ℝ) := by simpa using he 290
  have h2 : (460:Box).val w = (460:ℝ) := by simpa using he 460
  have h3 : (1000:Box).val w = (1000:ℝ) := by simpa using he 1000
  cases b <;> simp only [side,pick,Bool.false_eq_true,ite_true,ite_false,Box.val_add,Box.val_mul,
    h1,h2,h3] <;> linarith only [e,h]

lemma plain_eq (b : Bool) : (plain b).val w = 1000*pick (X w) b := by
  have h1 : (405:Box).val w = (405:ℝ) := by change ((405:ℕ):ℝ) = _;norm_num
  have h2 : (1000:Box).val w = (1000:ℝ) := by change ((1000:ℕ):ℝ) = _;norm_num
  cases b <;> simp only [plain,pick,Bool.false_eq_true,ite_true,ite_false,Box.val_add,Box.val_mul,
    h1,h2,Box.val_x,Box.val_xc,X] <;> ring

lemma item_eq (i f j) :
    (item i f j).val w = (if i = j then 1 else 1000) *
      (if i = j then 1 else pick (X w) (f (.inl j))) := by
  unfold item
  split
  · change ((1:ℕ):ℝ) = _;norm_num
  exact plain_eq _ _

lemma inside_eq (i f) :
    ∏ j, (item i f j).val w = (1000:ℝ)^5 *
      ∏ j, if i = j then 1 else pick (X w) (f (.inl j)) := by
  simp only [item_eq,prod_mul_distrib]
  congr 1
  rw [Tensor.prod6]
  fin_cases i <;> norm_num

lemma monomial_eq (i f) : (monomial i f).val w =
    10^24 * value (X w) (Y w) (Z w) i f := by
  have hy (b) := side_eq w Box.y Box.yc (Y w) b (by simp) (by simp [Y])
  have hz (b) := side_eq w Box.z Box.zc (Z w) b (by simp) (by simp [Z])
  simp only [monomial,Box.val_mul,hy,hz]
  have hi := inside_eq w i f
  rw [Tensor.prod6] at hi
  rw [hi,value,Fin.prod_univ_three]
  simp only [show (0:Weave.Color) ≠ 2 by decide,show (1:Weave.Color) ≠ 2 by decide,
    ite_true,ite_false]
  ring

end Polynomial
end Prism.Strata.Walsh
