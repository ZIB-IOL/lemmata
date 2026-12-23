module

public import Lemmata.TspBounds.TspKit.TypicalCut

@[expose] public section

namespace Lemmata.TspBounds
open Lemmata.BoundedIndependence

/-! Taking the number of sheets to be a fixed multiple of the
outer size gives a clean linear cutoff for both cut estimates. -/
noncomputable section
namespace Typical
open Finset TspCount TspKit Filter
open scoped BigOperators
open FixedHost.Rank (Draw.choose_bound)
variable {k n d t L m : ℕ}

lemma exposure_up (hd : d ≤ 6*k*n) (t : ℕ) :
    2^t * (𝔼 w : Wiring k n, exposure w d t) ≤
      (4*(k:ℝ)*n+1)*(12*k*n+1)*(d+1)*(↑((12*k*n).choose d):ℝ) := by
  let T := (range (4*k*n+1)).filter fun s => 2*t ≤ s ∧ 2*s ≤ 4*k*n
  let C := (12*(k:ℝ)*n+1)*(d+1)*(↑((12*k*n).choose d):ℝ)
  have he (s) (hs : s ∈ T) : 2^t*(𝔼 w : Wiring k n, sizeRisk w d s) ≤ C := by
    obtain ⟨hl,hu⟩ := (mem_filter.mp hs).2
    have hh : 3*s ≤ 12*k*n := by nlinarith
    refine le_trans (risk_at hl hu hd) ?_
    unfold C
    gcongr (?_ + 1) * _ * _
    exact_mod_cast hh
  unfold exposure
  rw [expect_sum_comm,mul_sum]
  refine le_trans (sum_le_sum he) ?_
  rw [sum_const,nsmul_eq_mul]
  have hc : (T.card:ℝ) ≤ 4*(k:ℝ)*n+1 := by
    exact_mod_cast (card_filter_le _ _).trans_eq (card_range (4*k*n+1))
  refine le_trans (mul_le_mul_of_nonneg_right hc (by unfold C; positivity : 0 ≤ C)) ?_
  unfold C
  exact le_of_eq (by ring)

def factor (k : ℕ) :=
  Packet.multiplier 3 (4*k) + TspCount.multiplier (6*k) + 4
def sheets (k t : ℕ) := factor k * (2*t)

lemma factor_pos (k : ℕ) : 0 < factor k := by unfold factor; omega

lemma scaling (k : ℕ) : ∃ t : ℕ, 0 < t ∧ 2*(48*k*sheets k t) ≤ 2^t := by
  have hh := absorb_poly ((192*k*factor k:ℕ):ℝ) (by positivity) 1 (by norm_num : (1:ℝ) < 2)
  obtain ⟨t,ht,he⟩ := ((eventually_gt_atTop (0:ℕ)).and hh).exists
  rw [pow_one] at he
  refine ⟨t,ht,?_⟩
  have h : 192*k*factor k*t ≤ 2^t := by
    exact_mod_cast (le_add_of_nonneg_right zero_le_one).trans he
  unfold sheets
  exact le_trans (le_of_eq (by ring)) h

lemma binom_census (_hk : 0 < k) (_hl : 0 < L) (hm : 0 < m) (ht : 2*(48*k*L) ≤ 2^t) :
    (2:ℝ)^m*((12*k*(L*m)).choose m:ℝ) ≤ 2^(t*m) := by
  have ha := FixedHost.Rank.Draw.choose_bound (12*k*(L*m)) m
  rw [show 4*(12*k*(L*m))=48*k*L*m by ring,mul_pow] at ha
  have hb := Nat.le_of_mul_le_mul_right ha (by positivity)
  have hh : 2^m * (12*k*(L*m)).choose m ≤ 2^(t*m) := by
    rw [pow_mul]
    exact (Nat.mul_le_mul_left _ hb).trans (by rw [← mul_pow]; exact Nat.pow_le_pow_left ht _)
  exact_mod_cast hh

lemma exposure_eventually (hk : 0 < k) (hl : 0 < L) (ht : 2*(48*k*L) ≤ 2^t) :
    ∀ᶠ m : ℕ in atTop, (𝔼 w : Wiring k (L*m), exposure w m (t*m)) < 1/8 := by
  let A := (12*(k:ℝ)*L+9)
  have hA : 0 ≤ A := by unfold A; positivity
  filter_upwards [absorb_poly A hA 4 (by norm_num : (1:ℝ)<2),eventually_gt_atTop (0:ℕ)]
    with m hp hm
  let n := L*m
  have hd : m ≤ 6*k*n := by
    rw [show 6*k*n=(6*k*L)*m by unfold n; ring]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  let a := (4*(k:ℝ)*n+1)
  let b := (12*(k:ℝ)*n+1)
  let B := ((12*k*n).choose m:ℝ)
  have h₁ : 8 < A*m+1 := by
    have h : (1:ℝ) ≤ m := by exact_mod_cast hm
    unfold A
    nlinarith [show 0 ≤ 12*(k:ℝ)*L*m by positivity]
  have h₂ : a ≤ A*m+1 := by
    unfold a A n; push_cast
    nlinarith [show 0 ≤ (k:ℝ)*L*m by positivity]
  have h₃ : b ≤ A*m+1 := by
    unfold b A n; push_cast; nlinarith
  have h₄ : (m:ℝ)+1 ≤ A*m+1 := by
    unfold A
    nlinarith [show 0 ≤ (k:ℝ)*L*m by positivity]
  have hlim : 8*(a*b*(m+1)) < (2:ℝ)^m := by
    apply lt_of_lt_of_le _ hp
    rw [show (A*m+1)^4=(A*m+1)*((A*m+1)*(A*m+1)*(A*m+1)) by ring]
    have ha : 0 < a := by unfold a; positivity
    have hb : 0 < b := by unfold b; positivity
    exact (mul_lt_mul_of_pos_right h₁ (by positivity : 0 < a*b*(m+1))).trans_le
      (mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul h₂ h₃ hb.le (by linarith))
        h₄ (by positivity) (by positivity)) (by linarith))
  have hB : 0 < B := by unfold B; exact_mod_cast Nat.choose_pos (by nlinarith : m ≤ 12*k*n)
  have he := (mul_lt_mul_of_pos_right hlim hB).trans_le (binom_census hk hl hm ht)
  have hu := exposure_up hd (t*m)
  change 2^(t*m)*_ ≤ a*b*(m+1)*B at hu
  apply lt_of_mul_lt_mul_left _ (show (0:ℝ) ≤ 2^(t*m) by positivity)
  linarith only [hu,he]

end Typical
