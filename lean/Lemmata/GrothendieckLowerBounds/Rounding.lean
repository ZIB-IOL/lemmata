module

public import Lemmata.GrothendieckLowerBounds.ChargedSplit
public import Lemmata.GrothendieckLowerBounds.Data3Rounding
public meta import Lemmata.GrothendieckLowerBounds.Data3Rounding
public meta import Lemmata.GrothendieckLowerBounds.ChargedSplit
public meta import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

namespace Lemmata.GrothendieckLowerBounds.Rounding
open scoped BigOperators

def matrixZ := ChargedSplit.splitZ parentZ ChangedParent.perturbZ
noncomputable def matrix : BellMatrix (601+601) 321 := fun i j => (matrixZ i j : ℝ)

theorem data_wellFormed :
    (correctionRows.all rowWellFormed && aliceRows.all rowWellFormed &&
      bobRows.all rowWellFormed && signingRows.all rowWellFormed) = true ∧
    correctionTable.size = 601 ∧ correctionTable.all (·.size == 321) = true ∧
    aliceTable.size = 1202 ∧ aliceTable.all (·.size == 3) = true ∧
    bobTable.size = 321 ∧ bobTable.all (·.size == 3) = true ∧
    signingTable.size = 1 ∧ signingTable.all (·.size == 321) = true := by native_decide

theorem u_ball : ∀ i, (∑ k, u i k ^ 2) ≤ (10 ^ 60 : ℤ)^2 := by native_decide
theorem v_ball : ∀ j, (∑ k, v j k ^ 2) ≤ (10 ^ 60 : ℤ)^2 := by native_decide
theorem objective : (∑ i, ∑ j, matrixZ i j * ∑ k, u i k * v j k) = 5548971338195821267372794912831349224414389011555587833555423002079676440908721893822504777283230173938230168528357868278036298259926597 := by
  native_decide

theorem signed_signs : ∀ j, signed j = 1 ∨ signed j = -1 := by native_decide
theorem signed_score : ∑ i, |∑ j, signed j * matrixZ i j| = 3851751647504592 := by
  native_decide

end Lemmata.GrothendieckLowerBounds.Rounding
