module

public import Lemmata.BatchedCrossProduct.Defs
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination

@[expose] public section

set_option autoImplicit false
open scoped BigOperators
open Lemmata.TensorRank

namespace Lemmata.BatchedCrossProduct

/- The nine-term certificate is scaled by 96 = 3*2*4*4.
   All calculations take place in the coefficient ring; there are no
   floating-point calculations, division tactics, or oracle assumptions. -/

-- DOCS_BEGIN_CERT9
def A9 {K : Type*} [CommRing K] (s : K) : Fin 9 → Fin 3 → K :=
  ![![2, 0, 0],
    ![2, 0, 2],
    ![2, 0, -2],
    ![2, 2, 2*s],
    ![2, 3*s - 1, 2*s],
    ![2, -3*s - 1, 2*s],
    ![2, -2, -2*s],
    ![2, 1 - 3*s, -2*s],
    ![2, 3*s + 1, -2*s]]

def B9 {K : Type*} [CommRing K] (s : K) : Fin 9 → Fin 6 → K :=
  ![![0, 0, 4, 0, 0, 4],
    ![0, 6, 4, 0, 0, -2],
    ![0, -6, 4, 0, 0, -2],
    ![4, -6*s, 0, 6*s, -4*s, 2],
    ![-6*s - 2, -6*s, 0, -3*s - 3, 2*s - 2, 2],
    ![6*s - 2, -6*s, 0, 3 - 3*s, 2*s + 2, 2],
    ![-4, 6*s, 0, 6*s, -4*s, 2],
    ![6*s + 2, 6*s, 0, -3*s - 3, 2*s - 2, 2],
    ![2 - 6*s, 6*s, 0, 3 - 3*s, 2*s + 2, 2]]

def C9 {K : Type*} [CommRing K] (s : K) : Fin 9 → Fin 6 → K :=
  ![![0, 0, 0, -4, 4, 0],
    ![6, 0, 0, -4, -2, 0],
    ![-6, 0, 0, -4, -2, 0],
    ![-6*s, -4, 6*s, 0, 2, 4*s],
    ![-6*s, 6*s + 2, -3*s - 3, 0, 2, 2 - 2*s],
    ![-6*s, 2 - 6*s, 3 - 3*s, 0, 2, -2*s - 2],
    ![6*s, 4, 6*s, 0, 2, 4*s],
    ![6*s, -6*s - 2, -3*s - 3, 0, 2, 2 - 2*s],
    ![6*s, 6*s - 2, 3 - 3*s, 0, 2, -2*s - 2]]

def w9 {K : Type*} [CommRing K] : Fin 9 → K := ![2, -1, -1, -1, -1, -1, -1, -1, -1]
-- DOCS_END_CERT9

set_option maxHeartbeats 8000000 in
theorem certificate9 {K : Type*} [CommRing K] (s : K)
    (hs : 3 * s^2 + 1 = 0) (a : Fin 3) (b c : Fin 6) :
    (∑ j, w9 j * A9 s j a * B9 s j b * C9 s j c) =
      96 * tensor K (coord a b c) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    norm_num [w9, A9, B9, C9, tensor_coord, row, col, eps, Fin.sum_univ_succ]
  all_goals
    first
    | solve | ring
    | linear_combination (-144) * hs
    | linear_combination (-48) * hs
    | linear_combination (-48*s) * hs
    | linear_combination (-72) * hs
    | linear_combination (-72*s) * hs
    | linear_combination (-96) * hs
    | linear_combination (32) * hs
    | linear_combination (48) * hs
    | linear_combination (72*s) * hs
    | linear_combination (96) * hs


/-- The explicit nine-term decomposition, valid in every field of characteristic
    different from two with `3 * s^2 + 1 = 0`. -/
theorem rankLE_nine {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (s : K) (hs : 3 * s^2 + 1 = 0) :
    (tensor K).RankLE 9 := by
  have h3 : (3 : K) ≠ 0 := by
    intro h
    rw [h, zero_mul, zero_add] at hs
    exact one_ne_zero hs
  have hd : (96 : K) ≠ 0 := by
    rw [show (96 : K) = 2^5 * 3 by ring]
    exact mul_ne_zero (pow_ne_zero _ h2) h3
  exact rankLE_of_scaled_certificate 96 hd w9 (A9 s) (B9 s) (C9 s) (certificate9 s hs)


def A10 {K : Type*} [CommRing K] : Fin 10 → Fin 3 → K :=
  ![![0, 1, 1],
    ![1, 1, 0],
    ![0, 1, 0],
    ![0, -1, 1],
    ![1, -1, 0],
    ![0, 1, 1],
    ![1, 1, 0],
    ![0, 1, 0],
    ![0, -1, 1],
    ![1, -1, 0]]

def B10 {K : Type*} [CommRing K] : Fin 10 → Fin 6 → K :=
  ![![1, 0, -1, 0, 0, 0],
    ![0, 0, 1, 0, -1, 0],
    ![-1, 0, 0, 0, 1, 0],
    ![1, 0, 1, 0, 0, 0],
    ![0, 0, 1, 0, 1, 0],
    ![0, 1, 0, -1, 0, 0],
    ![0, 0, 0, 1, 0, -1],
    ![0, -1, 0, 0, 0, 1],
    ![0, 1, 0, 1, 0, 0],
    ![0, 0, 0, 1, 0, 1]]

def C10 {K : Type*} [CommRing K] : Fin 10 → Fin 6 → K :=
  ![![1, 0, 1, 0, 0, 0],
    ![0, 0, 1, 0, 1, 0],
    ![1, 0, 0, 0, 1, 0],
    ![-1, 0, 1, 0, 0, 0],
    ![0, 0, -1, 0, 1, 0],
    ![0, 1, 0, 1, 0, 0],
    ![0, 0, 0, 1, 0, 1],
    ![0, 1, 0, 0, 0, 1],
    ![0, -1, 0, 1, 0, 0],
    ![0, 0, 0, -1, 0, 1]]

def w10 {K : Type*} [CommRing K] : Fin 10 → K := ![1, 1, 2, 1, 1, 1, 1, 2, 1, 1]

set_option maxHeartbeats 4000000 in
/-- Two copies of the classical five-term determinant identity, scaled by 2. -/
theorem certificate10 {K : Type*} [CommRing K] (a : Fin 3) (b c : Fin 6) :
    (∑ j, w10 j * A10 j a * B10 j b * C10 j c) =
      2 * tensor K (coord a b c) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    norm_num [w10, A10, B10, C10, tensor_coord, row, col, eps, Fin.sum_univ_succ]

/-- Two copies of Derksen's five-term formula give a ten-term decomposition. -/
theorem rankLE_ten {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    (tensor K).RankLE 10 :=
  rankLE_of_scaled_certificate 2 h2 w10 A10 B10 C10 certificate10

end Lemmata.BatchedCrossProduct
