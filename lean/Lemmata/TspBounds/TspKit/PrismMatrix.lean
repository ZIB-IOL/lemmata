module

public import Lemmata.TspBounds.TspKit.PrismSigned

@[expose] public section

namespace Lemmata.TspBounds

/-! Interpretation of one accepted (5,2) coefficient matrix. -/
noncomputable section
namespace Prism.Tensor.Pack.Quad
open TspKit Finset FiniteCheck Bernstein
open scoped BigOperators
set_option maxHeartbeats 1300000
abbrev X4 := Fin 330
abbrev X5 := Fin 792
abbrev Y1 := Fin 5
abbrev Y2 := Fin 15

def liftedA (D : Data) (x : X5) (y : Y2) (i j : A) :=
  decodeBlock (blockT D x y i j)
def liftedB (D : Data) (x : X5) (y : Y2) (i : A) (j : C) :=
  decodeBlock (blockB D x y i j)
def liftedC (D : Data) (x : X5) (y : Y2) (i j : C) :=
  decodeBlock (blockC D x y i j)

def form (D : Data) (k : PairLaw) (x : X5) (y : Y2) :=
  k.left.bilinear k.left (liftedA D x y) +
    2*k.left.bilinear k.right (liftedB D x y) +
    k.right.bilinear k.right (liftedC D x y)

theorem matrix_le {D : Data} (h : Valid D) (k : PairLaw) (x : X5) (y : Y2) :
    form D k x y ≤ 2*(dueMean k + adjustment) + 4*matrixError := by
  let z := D.v x y
  have he : matrixTest D x y = true := atFin (TspKit.FiniteCheck.finish h.grams x) y
  rw [matrixTest] at he
  rw [Bool.and_eq_true,Bool.and_eq_true] at he
  have hA (i j : A) :
      liftedA D x y i j ≤ Tgram z i j + matrixError :=
    entry_le (atFin (atFin he.1.1 i) j)
  have hB (i : A) (j : C) :
      liftedB D x y i j ≤ Bgram z i j + matrixError :=
    entry_le ((Bool.and_eq_true _ _).mp (atFin (atFin he.1.2 i) j)).1
  have hC (i j : C) :
      liftedC D x y i j ≤ Cgram z i j + matrixError :=
    entry_le (atFin (atFin he.2 i) j)
  have hh := signed_bound z k (fun i j =>
    ((Bool.and_eq_true _ _).mp (atFin (atFin he.1.2 i) j)).2)
  rw [form]
  linarith only [hh,k.left.bilinear_error k.left hA,
    k.left.bilinear_error k.right hB,k.right.bilinear_error k.right hC]

end Prism.Tensor.Pack.Quad
