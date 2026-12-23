module

public import Lemmata.TspBounds.TspKit.PrismDigits

@[expose] public section

namespace Lemmata.TspBounds

/-! The three local rows have homogeneous coefficients (1,2,1),
(0,1,1), and (0,0,1). This works on a single closed cube. -/
noncomputable section
namespace Prism.Tensor.Cube
open TspKit Finset Radix
open scoped BigOperators
set_option maxHeartbeats 1300000
def row (q k : Bool) (j : Fin 3) : ℕ :=
  if q then ![0,1,1] j else if k then ![0,0,1] j else ![1,2,1] j
def localCode (q k : Bool) (t : ℕ) :=
  if q then t+t*t else if k then t*t else 1+2*t+t*t
def encode (q k : Word) := ∏ i, localCode (q i) (k i) (slot i)
def coeff (q k : Word) (s : Index) := ∏ i, row (q i) (k i) (s i)

lemma local_nat (q k) (t : ℕ) :
    (∑ j : Fin 3, row q k j * t^j.val) = localCode q k t := by
  rw [Fin.sum_univ_three]
  cases q <;> cases k <;> norm_num [row,localCode,sq]

lemma local_real (q k : Bool) (x : ℝ) :
    (∑ j : Fin 3, (row q k j:ℝ) * atom x j) = if q then x else if k then x^2 else 1 := by
  rw [Fin.sum_univ_three]
  cases q <;> cases k <;> norm_num [row,atom] <;> ring

lemma coeff_le (q k : Word) (s) : coeff q k s ≤ 64 := by
  have he : ∀ a b j, row a b j ≤ 2 := by decide +kernel
  exact (prod_le_prod (s := univ) (fun i _ => he (q i) (k i) (s i))).trans_eq (by simp)

lemma encoded (q k : Word) (y : Core ℝ) : Enc y 64 (encode q k) (monomial q k y) := by
  refine ⟨coeff q k,coeff_le q k,?_,?_⟩
  · have hh := Fintype.prod_sum (fun (i : Fin 6) (j : Fin 3) =>
        row (q i) (k i) j * slot i^j.val)
    simp only [local_nat,prod_mul_distrib] at hh
    simp only [collect,coeff,digit_pow]
    exact hh.symm
  have hh := Fintype.prod_sum (fun (i : Fin 6) (j : Fin 3) =>
    (row (q i) (k i) j:ℝ) * atom (y i) j)
  simp only [local_real,prod_mul_distrib] at hh
  simp only [coeff,Nat.cast_prod,basis]
  exact hh.symm

def column (d : Signs) (p : Mask) :=
  ∑ q, ∑ k, integer q (shift (action k) d) p * encode q k
def scaleFactor (y : Core ℝ) := denominator y * (units:ℝ) / 16
def expanded (y : Core ℝ) (d : Signs) (p : Mask) :=
  (units:ℝ) * recover realTable y d p
def volume : ℕ := 64*(64*(radix*64))

lemma encoded_column (d : Signs) (p : Mask) (y : Core ℝ) :
    Enc y volume (column d p) (expanded y d p) := by
  have he (q k : Word) : Enc y (radix*64)
      (integer q (shift (action k) d) p * encode q k)
      ((integer q (shift (action k) d) p:ℝ) * monomial q k y) := by
    have hu : integer q (shift (action k) d) p ≤ radix := by
      rw [← packed_eq,Radix.digit]
      exact (Nat.mod_lt _ (by decide : 0 < radix)).le
    exact (Rep.mul _ (encoded q k y)).bound (Nat.mul_le_mul_right _ hu)
  have hh := Rep.sum fun q => Rep.sum (he q)
  simp only [sum_const,card_univ,show Fintype.card Word = 64 by simp [Word,Signals,Core],smul_eq_mul] at hh
  rw [expanded,recover]
  have hg (q k : Word) : (units:ℝ) * (monomial q k y * realTable q (shift (action k) d) p) =
      (integer q (shift (action k) d) p:ℝ) * monomial q k y := by
    rw [realTable,mul_left_comm,mul_div_cancel₀ _ scale_pos.ne',mul_comm]
  simp only [mul_sum,hg]
  exact hh

end Prism.Tensor.Cube
