module

public import Lemmata.GrothendieckLowerBounds.Data3Charged
public import Lemmata.GrothendieckLowerBounds.Statement
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public meta import Lemmata.GrothendieckLowerBounds.Data3Charged
public meta import Mathlib.Algebra.BigOperators.Fin

/-! The row split and its rank-three vector witness. The classical search uses
the sum of row maxima in `envelope` as its objective. -/

@[expose] public section

namespace Lemmata.GrothendieckLowerBounds.ChargedSplit
open scoped BigOperators

/-- The tangent saving for deleted coordinates in the weighted Gram bound. -/
theorem gram_tangent {A B U t : ℝ} (hB : 0 ≤ B) (hU : 0 < U)
    (ht : t ≤ A) (hcap : A * B ≤ U ^ 2) :
    Real.sqrt ((A-t)*B) ≤ U - t*B / (2*U) := by
  have h := Real.sq_sqrt (mul_nonneg (sub_nonneg.mpr ht) hB)
  have hd : t*B/(2*U) ≤ U - Real.sqrt ((A-t)*B) := by
    apply (div_le_iff₀ (by positivity : 0 < 2*U)).2
    nlinarith [sq_nonneg (Real.sqrt ((A-t)*B) - U)]
  linarith

theorem pair_absolute (h x : ℝ) : |h+x|+|h-x| = 2 * max |h| |x| := by
  simp only [abs_eq_max_neg, max_def]
  split_ifs <;> linarith

def splitZ {n m : ℕ} (M V : Fin n → Fin m → ℤ) : Fin (n+n) → Fin m → ℤ :=
  Fin.addCases (fun i j => M i j + V i j) (fun i j => M i j - V i j)

noncomputable def envelope {n m : ℕ} (M V : Fin n → Fin m → ℤ) (b : Fin m → ℝ) :=
  ∑ i, max |∑ j, b j * (M i j : ℝ)| |∑ j, b j * (V i j : ℝ)|

theorem score_split {n m : ℕ} (M V : Fin n → Fin m → ℤ) (b : Fin m → ℝ) :
    score (fun j i => (splitZ M V i j : ℝ)) b = 2 * envelope M V b := by
  unfold score envelope
  rw [Fin.sum_univ_add]
  simp only [splitZ, Fin.addCases_left, Fin.addCases_right, Int.cast_add, Int.cast_sub,
    mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => pair_absolute _ _

/-- The two row tables and all five integer inputs have the required dimensions. -/
theorem data_wellFormed :
    (parentRows.all rowWellFormed && displacementRows.all rowWellFormed &&
      aliceRows.all rowWellFormed && bobRows.all rowWellFormed && signingRows.all rowWellFormed) = true ∧
    parentTable.size = 601 ∧ parentTable.all (·.size == 321) = true ∧
    displacementTable.size = 601 ∧ displacementTable.all (·.size == 321) = true ∧
    aliceTable.size = 1202 ∧ aliceTable.all (·.size == 3) = true ∧
    bobTable.size = 321 ∧ bobTable.all (·.size == 3) = true ∧
    signingTable.size = 1 ∧ signingTable.all (·.size == 321) = true := by native_decide

def matrixZ := splitZ parentZ perturbZ
noncomputable def matrix : BellMatrix (601+601) 321 := fun i j => (matrixZ i j : ℝ)
theorem u_ball : ∀ i, (∑ k, u i k ^ 2) ≤ (10 ^ 60 : ℤ)^2 := by native_decide
theorem v_ball : ∀ j, (∑ k, v j k ^ 2) ≤ (10 ^ 60 : ℤ)^2 := by native_decide
theorem objective : (∑ i, ∑ j, matrixZ i j * ∑ k, u i k * v j k) = 5548904630808231630930925208648943521511271670314005210566322382126426216120921169540157002177495792111348023118038898134489313269884992 := by
  native_decide

theorem signed_signs : ∀ j, signed j = 1 ∨ signed j = -1 := by native_decide

theorem signed_score : ∑ i, |∑ j, signed j * matrixZ i j| = 3851709641415792 := by
  native_decide

end Lemmata.GrothendieckLowerBounds.ChargedSplit
