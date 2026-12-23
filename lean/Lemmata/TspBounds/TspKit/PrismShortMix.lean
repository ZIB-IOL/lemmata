module

public import Lemmata.TspBounds.TspKit.PrismShortLetters
public import Lemmata.TspBounds.TspKit.PrismPacketTaylor

@[expose] public section

namespace Lemmata.TspBounds

/-! Aggregate the signed and unsigned masses of a marked short pool.
Both colors use the same mark at an ordinary switch. -/
noncomputable section
namespace Prism.Strata.Short
open Finset TspCount Real
open Typical (Bits Arc Inner spin halfspin)
open Saddle (y q)
open scoped BigOperators
set_option maxHeartbeats 1300000
variable {k : ℕ} {x : ℝ} {m : Arc k → ℝ}

def input (x : ℝ) (s : Arc k → Bool) (m : Arc k → ℝ) (i : Arc k) : Weights :=
  fun z => unit (s i) (m i) z / bitRate x (s i)
def average (x : ℝ) (s : Arc k → Bool) (m : Arc k → ℝ) :=
  TspKit.Histogram.column (input x s m)
def point (s : Typical.Short k) (m : Arc k → ℝ) (i : Arc k) :=
  m i * halfspin (s false i,s true i)
def correlation (s : Typical.Short k) (m : Arc k → ℝ) := 𝔼 i, point s m i

lemma y_pos (hx : 0 < x) : 0 < y x := by have := Saddle.c_pos;unfold y;positivity
lemma rate_pos (hx : 0 < x) (i) : 0 < bitRate x i := by
  cases i;exact zero_lt_one;exact y_pos hx
lemma input_nn (hx : 0 ≤ x) (s) (hm : ∀ i, |m i| ≤ 1) (i a) : 0 ≤ input x s m i a :=
  div_nonneg (unit_nn (hm _) _ _) (bitRate_nn hx _)

lemma plain_eq (hx : 0 < x) (s : Arc k → Bool) (m j) :
    bitRate x j * plain (average x s m) j = TspKit.Histogram.freq s j := by
  have he (i) : bitRate x j * plain (input x s m i) j = if s i = j then 1 else 0 := by
    unfold input plain
    rw [← add_div,← plain,unit_plain]
    by_cases h : s i = j
    · rw [h,mul_div_cancel₀ _ (rate_pos hx _).ne']
    simp [h]
  rw [average,plain,TspKit.Histogram.column,TspKit.Histogram.column,← expect_add_distrib,
    mul_expect]
  change (𝔼 i, bitRate x j*plain (input x s m i) j) = _
  simp [he,Fintype.expect_eq_sum_div_card,TspKit.Histogram.freq,TspKit.Histogram.hist]

lemma signed_eq (hx : 0 < x) (s : Arc k → Bool) (m j) :
    bitRate x j * signed (average x s m) j = 𝔼 i, if s i = j then m i else 0 := by
  have he (i) : bitRate x j * signed (input x s m i) j = if s i = j then m i else 0 := by
    unfold input signed
    rw [← sub_div,← signed,unit_signed]
    by_cases h : s i = j
    · rw [h,mul_div_cancel₀ _ (rate_pos hx _).ne']
    simp [h]
  rw [average,signed,TspKit.Histogram.column,TspKit.Histogram.column,← expect_sub_distrib,
    mul_expect]
  exact expect_congr rfl fun i _ => he i

lemma signed_color (hx : 0 < x) (s : Arc k → Bool) (m) :
    signed (average x s m) false - y x*signed (average x s m) true =
      𝔼 i, m i * spin (s i) := by
  have he := signed_eq hx s m false
  have hh := signed_eq hx s m true
  simp only [bitRate,Bool.false_eq_true,ite_true,ite_false,one_mul] at he hh
  rw [he,hh,← expect_sub_distrib]
  exact expect_congr rfl fun i _ => by cases s i <;> simp [spin]

lemma charge_eq (hx : 0 < x) (s : Typical.Short k) (m) :
    charge x (signed (average x (s false) m) false) (signed (average x (s false) m) true)
      (signed (average x (s true) m) false) (signed (average x (s true) m) true) =
      correlation s m := by
  rw [charge,signed_color hx,signed_color hx,← expect_add_distrib,expect_div]
  exact expect_congr rfl fun i _ => by unfold point halfspin;ring

variable [NeZero k]
lemma plain_zero (hx : 0 < x) (s : Arc k → Bool) (m) :
    plain (average x s m) false = 1-y x*plain (average x s m) true := by
  have he := plain_eq hx s m false
  have hh := plain_eq hx s m true
  simp only [bitRate,Bool.false_eq_true,ite_true,ite_false,one_mul] at he hh
  linarith only [he,hh,complement_freq s]

lemma corr_sq (s : Typical.Short k) (hm : ∀ i, |m i| ≤ 1) : correlation s m ^ 2 ≤ 1 := by
  have he (i) : |point s m i| ≤ 1 := by
    rw [point,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Tilt.spin_abs _)).trans (hm _)
  have hc : |correlation s m| ≤ 1 := by
    rw [correlation,abs_le]
    constructor
    · have h := expect_le_expect (s := univ) (fun i _ => (abs_le.mp (he i)).1)
      rwa [Fintype.expect_const] at h
    have h := expect_le_expect (s := univ) (fun i _ => (abs_le.mp (he i)).2)
    rwa [Fintype.expect_const] at h
  simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) hc 2

end Prism.Strata.Short
