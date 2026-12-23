module

public import Lemmata.TspBounds.TspKit.PrismInteger

@[expose] public section

namespace Lemmata.TspBounds

/-! A direct six-factor computation of each of the four physical
weights. The zero-row flags inspect two internal pins and the
remaining pin of that row. -/
noncomputable section
namespace Prism.Tensor
open Real Finset TspCount LocalTest
open scoped BigOperators
open Typical (Bits spin)
open Weave (Color)
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

def vacant (q X : Word) (p : Mask) : Signs :=
  ![!(p 0 || X 0 || X 1),!(p 1 || (X 0 ^^ !(q 0)) || X 2),
    !(p 2 || X 3 || X 4),!((X 1 ^^ !(q 1)) || (X 3 ^^ !(q 3)) || X 5),
    !((X 2 ^^ !(q 2)) || (X 4 ^^ !(q 4)) || (X 5 ^^ !(q 5)))]

def block (q j X : Word) (p : Mask) :=
  let v := vacant q X p
  step (q 0) (j 0) (X 0) (v 0 && v 1) *
  step (q 1) (j 1) (X 1) (v 0 && v 3) *
  step (q 2) (j 2) (X 2) (v 1 && v 4) *
  step (q 3) (j 3) (X 3) (v 2 && v 3) *
  step (q 4) (j 4) (X 4) (v 2 && v 4) *
  step (q 5) (j 5) (X 5) (v 3 && v 4)
def option (q j : Word) (p : Mask) (r g : Bool) :=
  if passes q p (r,g) then block q j (build q p (r,g)) p else 0
def better (x y : ℕ) := if Nat.ble x y then y else x
def bestNat (q j : Word) (p : Mask) :=
  better (better (option q j p false false) (option q j p false true))
    (better (option q j p true false) (option q j p true true))

lemma empty_three (x : Rim Bool) :
    decide (∀ c, x c = false) = !(x 0 || x 1 || x 2) := by
  revert x;decide +kernel

lemma empty_eq (q X : Word) (p : Mask) (i : Fin 5) :
    LocalTest.empty (complete q X) (face clear p) i = vacant q X p i := by
  rw [LocalTest.empty,empty_three]
  fin_cases i <;> rfl

lemma prod6 {M : Type} [CommMonoid M] (f : Fin 6 → M) :
    (∏ i, f i) = f 0*f 1*f 2*f 3*f 4*f 5 := by
  simp only [Fin.prod_univ_succ,Fin.prod_univ_zero,mul_one,mul_assoc]
  rfl

lemma multi_eq (q j : Word) (p : Mask) (X : Word) :
    multi q j p X = block q j X p := by
  rw [multi,prod6]
  simp only [pointRate,flag,empty_eq]
  rfl

lemma option_eq (q j : Word) (p : Mask) (r g : Bool) :
    option q j p r g = take q j p (r,g) := by rw [option,take,multi_eq]

lemma better_eq (x y : ℕ) : better x y = max x y := by
  unfold better
  split
  next h => exact (max_eq_right (Nat.le_of_ble_eq_true h)).symm
  next h =>
    have : ¬ x ≤ y := fun he => h (Nat.ble_eq.mpr he)
    exact (max_eq_left (le_of_not_ge this)).symm

lemma bestNat_eq (q j : Word) (p : Mask) : bestNat q j p = win q j p := by
  simp only [bestNat,better_eq,option_eq,win]
  apply le_antisymm
  · exact max_le (max_le (le_sup' _ (mem_univ _)) (le_sup' _ (mem_univ _)))
      (max_le (le_sup' _ (mem_univ _)) (le_sup' _ (mem_univ _)))
  refine sup'_le _ _ ?_
  rintro ⟨r,g⟩ _
  cases r <;> cases g
  · exact le_max_of_le_left (le_max_left _ _)
  · exact le_max_of_le_left (le_max_right _ _)
  · exact le_max_of_le_right (le_max_left _ _)
  exact le_max_of_le_right (le_max_right _ _)

end Prism.Tensor
