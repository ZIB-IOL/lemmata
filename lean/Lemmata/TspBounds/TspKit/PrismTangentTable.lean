module

public import Lemmata.TspBounds.TspKit.PrismIntegrated

@[expose] public section

namespace Lemmata.TspBounds

/-! The affine term in the coefficient comparisons evaluates to
an expectation under the same coupling as the price adjustment. -/
noncomputable section
namespace Prism.Tensor.Pack.Quad
open TspKit Finset Bernstein FiniteCheck
open scoped BigOperators
set_option maxHeartbeats 1300000
def g₀ := -(constantTerm:ℝ)/gamma
def gT (i : A) := (affT i.val:ℝ)/gamma
def gC (j : C) := (affC j.val:ℝ)/gamma
def line (v : A × C) := g₀ + gT v.1 + gC v.2
def affine : Field 1716 35 :=
  fun x y => g₀ +
    (1/6)*raiseT xe6 (fun i _ _ => gT i) x y +
    (1/3)*raiseC ye3 (fun j _ _ => gC j) x y
def coeffError : ℝ := 1/100000000

lemma affine_eq (x : I) (y : J) :
    affine x y = (((linear x y:ℝ)/6)-constantTerm)/gamma := by
  simp only [affine,raiseT,raiseC,Edge.atLetter,g₀,gT,gC,linear,add_eq,Nat.add_eq,Nat.mul_eq,
    Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sum,← sum_div]
  ring

lemma affine_mean (k : PairLaw) (u : UnitMass x6 y3 k.left k.right) :
    Bernstein.mean x6 y3 k.left k.right affine = k.integrate line := by
  unfold affine line
  rw [mean_add,mean_add,u.const,mean_mul,mean_mul,markT xe6_ok,markC ye3_ok,
    Law.integrate_add,Law.integrate_add,Law.const_integrate,
    ← Law.left_integrate,← Law.right_integrate]
  simp only [(u.lowerT xe6_ok).const,(u.lowerC ye3_ok).const,Law.integrate]
  push_cast
  ring

lemma combined_eq (D) (x : I) (y : J) :
    correction D x y = ((rebuilt D x y:ℝ)-720*pad)/(360*Q) := by
  simp only [correction,pullA_eq,pullB_eq,pullC_eq,rebuilt,Nat.add_eq,Nat.mul_eq,
    Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  ring

lemma coefficient_le {D : Data} (h : Valid D) (x : I) (y : J) :
    decode (fee x y) ≤ affine x y + correction D x y + coeffError := by
  have ht : cellTest D x y = true := atFin (TspKit.FiniteCheck.finish h.rows x) y
  have hh : 360*Q*(fee x y + constantTerm) + 720*pad*gamma ≤
      (gamma+reserve)*(360*Q) + 60*Q*linear x y + gamma*rebuilt D x y := Nat.ble_eq.mp ht
  have he := (Nat.cast_le (α := ℝ)).mpr hh
  push_cast only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at he
  rw [decode,affine_eq,combined_eq]
  norm_num only [pad,gamma,reserve,Q,coeffError,Nat.cast_ofNat] at he ⊢
  linarith only [he]

lemma table_le {D : Data} (h : Valid D) (k : PairLaw) (u : UnitMass x6 y3 k.left k.right) :
    tablePoly k.left k.right ≤
      k.integrate line + dueMean k + adjustment + 2*matrixError + coeffError := by
  have he := mean_le x6 y3 k.left k.right (coefficient_le h)
  rw [mean_add,mean_add,affine_mean k u,u.const] at he
  unfold tablePoly
  linarith only [he,correction_le D k h u]

end Prism.Tensor.Pack.Quad
