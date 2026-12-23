module

public import Lemmata.TspBounds.TspKit.PrismHistogram

@[expose] public section

namespace Lemmata.TspBounds

/-! Scale of the symmetric polynomial. We allow 0.15 millionths
for conversion to upward dyadic contractions and a product logarithm. -/
noncomputable section
namespace Prism.Tensor.Pack
open TspKit Finset
open scoped BigOperators
set_option maxHeartbeats 1300000
abbrev Values := Index → ℕ
def gamma : ℕ := 43200000000000
def extra : ℕ := 6480000
def gap : ℝ := 15/100000000
def decode (a : ℕ) := ((a:ℝ)-gamma)/gamma
def close (r : Checked) (j : J) (a : ℕ) :=
  180 * totalLog r j + gamma * number r j ≤
    (a + extra + 180*bias)*number r j
def Fits (R : Table) (V : Values) := ∀ k, close (R k.1) k.2 (V k)

lemma log_total (r : Checked) (j : J) : (rate:ℝ)*(∑ z ∈ batch r.code j, target z) + number r j*bias ≤
    totalLog r j := by
  have he := batch_sum r.code j (fun z => (rate:ℝ)*target z + bias)
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,← number_eq] at he
  rw [he,totalLog_eq]
  exact Mirror.total_price r.code j

lemma close_le {r j a} (h : close r j a) :
    (∑ z ∈ batch r.code j, target z) ≤ number r j * (decode a + gap) := by
  have hc := (Nat.cast_le (α := ℝ)).mpr (show
    180 * totalLog r j + gamma * number r j ≤ (a + extra + 180*bias)*number r j from h)
  push_cast only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add] at hc
  have he := log_total r j
  rw [rate] at he
  rw [decode,gap]
  norm_num only [gamma,extra,Nat.cast_ofNat] at hc he ⊢
  linarith only [hc,he]

theorem table_estimate {R V} (h : Covers R) (hv : Fits R V) (p q) :
    2/15*polynomial T U p q ≤ expected R p q (decode ∘ V) + gap := by
  rw [identity,h.average]
  conv_rhs => rhs;rw [← h.constant p q gap]
  rw [expected,expected,← sum_add_distrib]
  refine sum_le_sum fun k _ => ?_
  rw [← mul_add,← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (exponent_nn _ _ _)
  rw [fiber_def]
  exact close_le (hv k)

end Prism.Tensor.Pack
