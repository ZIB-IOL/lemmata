module

public import Lemmata.TspBounds.TspKit.PrismMatrix
public import Lemmata.TspBounds.TspKit.BernsteinDegree

@[expose] public section

namespace Lemmata.TspBounds

/-! The three stored arrays, decoded before and after the
uniform deletion of marked positions. -/
noncomputable section
namespace Prism.Tensor.Pack.Quad
open TspKit Finset Bernstein FiniteCheck
open scoped BigOperators
set_option maxHeartbeats 1800000
def readCoeff (z : ℕ) : ℝ := ((z:ℝ)-pad)/Q
def rawA (D : Data) (i j : A) (x : X4) (y : Y2) := readCoeff (aa D x y i j)
def rawB (D : Data) (i : A) (j : C) (x : X5) (y : Y2) := readCoeff (ab D x y i j)
def rawC (D : Data) (i j : C) (x : X5) (y : Y1) := readCoeff (bb D x y i j)
def pullA (D : Data) : Field 1716 35 :=
  raiseT xe6 fun i => raiseT xe5 fun j => raiseC ye3 fun _ => rawA D i j
def pullB (D : Data) : Field 1716 35 :=
  raiseT xe6 fun i => raiseC ye3 fun j => rawB D i j
def pullC (D : Data) : Field 1716 35 :=
  raiseC ye3 fun i => raiseC ye2 fun j => raiseT xe6 fun _ => rawC D i j

lemma liftedA_eq (D i j) :
    (fun x y => liftedA D x y i j) =
    (fun x y => 1/5 * raiseT xe5 (fun _ => rawA D i j) x y) := by
  funext x y
  simp only [liftedA,decodeBlock,blockT,add_eq,Nat.mul_eq,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sum,
    raiseT,rawA,readCoeff,Edge.atRow,← sum_div,sum_sub_distrib,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  ring

lemma liftedB_eq (D i j) : (fun x y => liftedB D x y i j) = rawB D i j := by
  funext x y
  simp only [liftedB,decodeBlock,blockB,Nat.mul_eq,Nat.cast_mul,Nat.cast_ofNat,rawB,readCoeff]
  ring

lemma liftedC_eq (D i j) :
    (fun x y => liftedC D x y i j) =
    (fun x y => 1/2 * raiseC ye2 (fun _ => rawC D i j) x y) := by
  funext x y
  simp only [liftedC,decodeBlock,blockC,add_eq,Nat.mul_eq,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sum,
    raiseC,rawC,readCoeff,Edge.atRow,← sum_div,sum_sub_distrib,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  ring

lemma pullA_eq (D) (x : I) (y : J) :
    pullA D x y = ((tA D x y:ℝ) - 90*pad)/Q := by
  simp only [pullA,raiseT,raiseC,rawA,readCoeff,Edge.atRow,Edge.atLetter,tA,add_eq,Nat.cast_sum,
    ← sum_div,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  ring
lemma pullB_eq (D) (x : I) (y : J) :
    pullB D x y = ((tB D x y:ℝ) - 18*pad)/Q := by
  simp only [pullB,raiseT,raiseC,rawB,readCoeff,Edge.atRow,Edge.atLetter,tB,add_eq,Nat.cast_sum,
    ← sum_div,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  ring
lemma pullC_eq (D) (x : I) (y : J) :
    pullC D x y = ((tC D x y:ℝ) - 36*pad)/Q := by
  simp only [pullC,raiseT,raiseC,rawC,readCoeff,Edge.atRow,Edge.atLetter,tC,add_eq,Nat.cast_sum,
    ← sum_div,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  ring

end Prism.Tensor.Pack.Quad
