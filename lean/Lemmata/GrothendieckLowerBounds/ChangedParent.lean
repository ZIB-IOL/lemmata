module

public import Lemmata.GrothendieckLowerBounds.ChargedSplit
public import Lemmata.GrothendieckLowerBounds.Data3ChangedParent
public meta import Lemmata.GrothendieckLowerBounds.Data3ChangedParent
public meta import Lemmata.GrothendieckLowerBounds.ChargedSplit
public meta import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

namespace Lemmata.GrothendieckLowerBounds.ChangedParent
open scoped BigOperators

def matrixZ := ChargedSplit.splitZ parentZ perturbZ
noncomputable def matrix : BellMatrix (601+601) 321 := fun i j => (matrixZ i j : ℝ)

theorem data_wellFormed :
    correctionRows.size = 601 ∧ correctionRows.all (fun r => r.all (fun p => p.1 < 321)) = true ∧
    (displacementRows.all rowWellFormed && aliceRows.all rowWellFormed &&
      bobRows.all rowWellFormed && signingRows.all rowWellFormed) = true ∧
    displacementTable.size = 601 ∧ displacementTable.all (·.size == 321) = true ∧
    aliceTable.size = 1202 ∧ aliceTable.all (·.size == 3) = true ∧
    bobTable.size = 321 ∧ bobTable.all (·.size == 3) = true ∧
    signingTable.size = 1 ∧ signingTable.all (·.size == 321) = true := by native_decide

theorem u_ball : ∀ i, (∑ k, u i k ^ 2) ≤ (10 ^ 60 : ℤ)^2 := by native_decide
theorem v_ball : ∀ j, (∑ k, v j k ^ 2) ≤ (10 ^ 60 : ℤ)^2 := by native_decide
theorem objective : (∑ i, ∑ j, matrixZ i j * ∑ k, u i k * v j k) = 5548905820848087469073068733348116820394596953782669403922156402134192725271321393375721224949991044545429119833263491629969441978429672 := by
  native_decide

theorem signed_signs : ∀ j, signed j = 1 ∨ signed j = -1 := by native_decide
theorem signed_score : ∑ i, |∑ j, signed j * matrixZ i j| = 3851709641420152 := by
  native_decide

end Lemmata.GrothendieckLowerBounds.ChangedParent
