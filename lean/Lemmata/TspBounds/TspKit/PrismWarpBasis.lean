module

public import Lemmata.TspBounds.TspKit.PrismWarpPair
public import Lemmata.TspBounds.TspKit.PrismRoundingTest

@[expose] public section

namespace Lemmata.TspBounds

/-! A positive basis for the five inactive coordinates. The evaluation
identity is polynomial, so it remains valid at the two test endpoints. -/
noncomputable section
namespace Prism.Warp.Basis
open TspKit Tensor Tensor.Pack Finset Radix
open Tensor.Cube (Index rank slot B digit_pow)
open scoped BigOperators
set_option maxHeartbeats 1300000
variable {x : ℝ} {y : Core ℝ}

def atom (x : ℝ) (j : Fin 3) : ℝ := ![1/27,x-(1+x^2)/27,x^2/27] j
def value (y : Core ℝ) (s : Index) := ∏ i, atom (y i) (s i)
def Enc (y : Core ℝ) := Rep rank (value y) B
def row (q k : Bool) (j : Fin 3) : ℕ :=
  if q then 1 else if k then ![0,0,27] j else ![27,0,0] j
def atSlot (q k : Bool) (t : ℕ) :=
  if q then 1+t+t*t else if k then 27*t*t else 27
def encode (q k : Word) := ∏ i, atSlot (q i) (k i) (slot i)
def coeff (q k : Word) (s : Index) := ∏ i, row (q i) (k i) (s i)

lemma atom_nn (hx : kept x) (j) : 0 ≤ atom x j := by
  have he := mul_nonneg (sub_nonneg.mpr hx.1) (show 0 ≤ 27-x-low by
    linarith only [hx.2,show low ≤ 1 from low_kept.2])
  norm_num [low] at he
  fin_cases j <;> norm_num [atom]
  · linarith only [he]
  positivity

lemma sum_nat (q k) (t : ℕ) :
    (∑ j : Fin 3, row q k j * t^j.val) = atSlot q k t := by
  rw [Fin.sum_univ_three]
  cases q <;> cases k <;> norm_num [row,atSlot,sq,mul_assoc]

lemma sum_real (q k : Bool) (x : ℝ) :
    (∑ j : Fin 3, (row q k j:ℝ) * atom x j) = if q then x else if k then x^2 else 1 := by
  rw [Fin.sum_univ_three]
  cases q <;> cases k <;> norm_num [row,atom] <;> ring

lemma coeff_le (q k : Word) (s) : coeff q k s ≤ 27^6 := by
  have he : ∀ a b j, row a b j ≤ 27 := by decide +kernel
  exact (prod_le_prod (s := univ) (fun i _ => he (q i) (k i) (s i))).trans_eq (by simp)

lemma encoded (q k : Word) (y : Core ℝ) : Enc y (27^6) (encode q k) (monomial q k y) := by
  refine ⟨coeff q k,coeff_le q k,?_,?_⟩
  · have hh := Fintype.prod_sum (fun (i : Fin 6) (j : Fin 3) =>
        row (q i) (k i) j * slot i^j.val)
    simp only [sum_nat,prod_mul_distrib] at hh
    simp only [collect,coeff,digit_pow]
    exact hh.symm
  have hh := Fintype.prod_sum (fun (i : Fin 6) (j : Fin 3) =>
    (row (q i) (k i) j:ℝ) * atom (y i) j)
  simp only [sum_real,prod_mul_distrib] at hh
  simp only [coeff,Nat.cast_prod,value]
  exact hh.symm

def code (q k : Word) :=
  let v := fun i => atSlot (q i) (k i) (slot i)
  v 0*v 1*v 2*v 3*v 4*v 5
def seed (d : Signs) := sum6 fun q => sum6 fun k =>
  let z := basic d q k
  if z == 0 then 0 else z * code q k
def total (y : Core ℝ) (d : Signs) := ∑ p, Cube.expanded y d p
def volume : ℕ := 64*(64*(8*Tensor.radix*27^6))

lemma seed_eq (d : Signs) :
    seed d = ∑ q, ∑ k, amount d q k * encode q k := by
  have he (v b : ℕ) : (if v = 0 then 0 else v*b) = v*b := by
    by_cases h : v = 0 <;> simp [h]
  have hg (q k) : code q k = encode q k := (prod6 (fun i => atSlot (q i) (k i) (slot i))).symm
  simp only [seed,sum6_eq,beq_iff_eq,he,hg,basic_eq]

lemma total_eq (y d) :
    total y d = ∑ q, ∑ k, (amount d q k:ℝ)*monomial q k y := by
  have hg (q k : Word) (p : Mask) : (units:ℝ) *
      (monomial q k y * realTable q (shift (action k) d) p) =
      (integer q (shift (action k) d) p:ℝ)*monomial q k y := by
    rw [realTable,mul_left_comm,mul_div_cancel₀ _ Tensor.scale_pos.ne',mul_comm]
  simp only [total,Cube.expanded,recover,mul_sum,hg,amount,Nat.cast_sum,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun q _ => sum_comm

theorem encoded_seed (y d) : Enc y volume (seed d) (total y d) := by
  have he (q k : Word) : Enc y (8*Tensor.radix*27^6)
      (amount d q k * encode q k) ((amount d q k:ℝ)*monomial q k y) := by
    have hu : amount d q k ≤ 8*Tensor.radix := by
      have hh (p) : integer q (shift (action k) d) p ≤ Tensor.radix := by
        rw [← Store.lookup_eq,Store.lookup,digit]
        exact (Nat.mod_lt _ (by decide : 0 < Tensor.radix)).le
      exact (sum_le_sum (s := univ) (fun p _ => hh p)).trans_eq (by
        rw [sum_const,card_univ,show Fintype.card Mask = 8 by simp [Mask,Rim,Weave.Color],smul_eq_mul])
    exact (Rep.mul _ (encoded q k y)).bound (Nat.mul_le_mul_right _ hu)
  have hh := Rep.sum fun q => Rep.sum (he q)
  rw [seed_eq,total_eq]
  refine hh.bound ?_
  have hs (c : ℕ) : (∑ _ : Word, c) = 64*c := by
    rw [sum_const,card_univ,show Fintype.card Word = 64 by simp [Word,Signals,Core],smul_eq_mul]
  exact le_of_eq (Eq.trans (hs _) (congrArg (64 * ·) (hs _)))

end Prism.Warp.Basis
