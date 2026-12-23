module

public import Lemmata.TspBounds.TspKit.PrismInitial
public import Lemmata.TspBounds.TspKit.PrismPackedValue
public import Lemmata.TspBounds.TspKit.PacketLog

@[expose] public section

namespace Lemmata.TspBounds

/-! A single upper logarithm for a product of all 32 signs.
The integer estimate includes the full regularization. -/
noncomputable section
namespace Prism.Tensor.Pack
open TspKit Real Finset Radix
open scoped BigOperators
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

def prod32 (z : ℕ) :=
  (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.land (Nat.shiftRight z 3968) 340282366920938463463374607431768211455)
    (Nat.land (Nat.shiftRight z 3840) 340282366920938463463374607431768211455))
    (Nat.mul (Nat.land (Nat.shiftRight z 3712) 340282366920938463463374607431768211455)
    (Nat.land (Nat.shiftRight z 3584) 340282366920938463463374607431768211455)))
    (Nat.mul (Nat.mul (Nat.land (Nat.shiftRight z 3456) 340282366920938463463374607431768211455)
    (Nat.land (Nat.shiftRight z 3328) 340282366920938463463374607431768211455))
    (Nat.mul (Nat.land (Nat.shiftRight z 3200) 340282366920938463463374607431768211455)
    (Nat.land (Nat.shiftRight z 3072) 340282366920938463463374607431768211455))))
    (Nat.mul (Nat.mul (Nat.mul (Nat.land (Nat.shiftRight z 2944) 340282366920938463463374607431768211455)
    (Nat.land (Nat.shiftRight z 2816) 340282366920938463463374607431768211455))
    (Nat.mul (Nat.land (Nat.shiftRight z 2688) 340282366920938463463374607431768211455)
    (Nat.land (Nat.shiftRight z 2560) 340282366920938463463374607431768211455)))
    (Nat.mul (Nat.mul (Nat.land (Nat.shiftRight z 2432) 340282366920938463463374607431768211455)
    (Nat.land (Nat.shiftRight z 2304) 340282366920938463463374607431768211455))
    (Nat.mul (Nat.land (Nat.shiftRight z 2176) 340282366920938463463374607431768211455)
    (Nat.land (Nat.shiftRight z 2048) 340282366920938463463374607431768211455)))))
    (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.land (Nat.shiftRight z 1920) 340282366920938463463374607431768211455)
    (Nat.land (Nat.shiftRight z 1792) 340282366920938463463374607431768211455))
    (Nat.mul (Nat.land (Nat.shiftRight z 1664) 340282366920938463463374607431768211455)
    (Nat.land (Nat.shiftRight z 1536) 340282366920938463463374607431768211455)))
    (Nat.mul (Nat.mul (Nat.land (Nat.shiftRight z 1408) 340282366920938463463374607431768211455)
    (Nat.land (Nat.shiftRight z 1280) 340282366920938463463374607431768211455))
    (Nat.mul (Nat.land (Nat.shiftRight z 1152) 340282366920938463463374607431768211455)
    (Nat.land (Nat.shiftRight z 1024) 340282366920938463463374607431768211455))))
    (Nat.mul (Nat.mul (Nat.mul (Nat.land (Nat.shiftRight z 896) 340282366920938463463374607431768211455)
    (Nat.land (Nat.shiftRight z 768) 340282366920938463463374607431768211455))
    (Nat.mul (Nat.land (Nat.shiftRight z 640) 340282366920938463463374607431768211455)
    (Nat.land (Nat.shiftRight z 512) 340282366920938463463374607431768211455)))
    (Nat.mul (Nat.mul (Nat.land (Nat.shiftRight z 384) 340282366920938463463374607431768211455)
    (Nat.land (Nat.shiftRight z 256) 340282366920938463463374607431768211455))
    (Nat.mul (Nat.land (Nat.shiftRight z 128) 340282366920938463463374607431768211455)
    (Nat.land (Nat.shiftRight z 0) 340282366920938463463374607431768211455))))))
def estimate (z : ℕ) := PacketLog.read (prod32 z)
def bias := PacketLog.offset 3424
def rate : ℕ := 240000000000

lemma digit_eq (z i : ℕ) : digit radix i z = (z >>> (128*i)) &&& (2^128-1) := by
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow,pow_mul]
  rfl
lemma prod32_eq (z) :
    prod32 z = ∏ d, digit radix (address d) z := by
  rw [← Equiv.prod_comp signs]
  simp only [Fintype.prod_prod_type,Fintype.prod_bool,digit_eq]
  rfl

lemma prod32_lane (g : Signs → ℕ) (h : ∀ d, g d < 2^122) :
    prod32 (lane g) = ∏ d, g d := by
  rw [prod32_eq]
  refine prod_congr rfl fun d _ => ?_
  rw [lane,unpack (by decide : 0 < radix) _ _ _ (lane_small g h)]
  simp [address_injective.eq_iff]

lemma signs_card : Fintype.card Signs = 32 := by simp [Signs]
lemma lane_log (g : Signs → ℕ) (h : ∀ d, g d < 2^122)
    (p : Signs → ℝ) (hp : ∀ d, 0 < p d) (hg : ∀ d, (2:ℝ)^107*p d ≤ g d) :
    (rate:ℝ)*(2/15*(𝔼 d, log (p d))) + bias ≤ estimate (lane g) := by
  have ht : (∏ d, g d) ≤ 2^4096 := by
    refine le_trans (prod_le_prod (s := univ) (fun d _ => (h d).le)) ?_
    rw [prod_const,card_univ,signs_card]
    decide +kernel
  have hh : (∏ d, p d) ≤ (↑(∏ d, g d):ℝ)/2^3424 := by
    rw [le_div_iff₀' (by positivity),Nat.cast_prod]
    have he := prod_le_prod₀ (s := univ) (fun d _ => mul_nonneg (by positivity : 0 ≤ (2:ℝ)^107)
      (hp d).le) (fun d _ => hg d)
    rw [prod_mul_distrib,prod_const,card_univ,signs_card,← pow_mul] at he
    exact he
  rw [estimate,prod32_lane g h,Fintype.expect_eq_sum_div_card,signs_card,bias]
  have hc := PacketLog.sound _ 3424 (prod_pos (s := univ) (fun d _ => hp d)) hh ht
  rw [Real.log_prod (fun d _ => (hp d).ne')] at hc
  refine le_trans (le_of_eq ?_) hc
  rw [rate,PacketLog.unit]
  push_cast
  ring

theorem estimate_upper (x : WordT 6) (y : WordC) :
    (rate:ℝ)*(2/15*score (T ∘ x) (U ∘ y)) + bias ≤
      estimate (passes y (run 6 x (pack (seed initial)))) := by
  obtain ⟨g,he,hu,hl⟩ := eliminate (by decide) x (seed_raw initial)
  obtain ⟨he',hu'⟩ := passes_eq y g hu
  rw [he,he']
  refine lane_log _ hu' _ (sample_pos (fun _ => T_ok _) (fun _ => U_ok _)) ?_
  apply value_upper
  exact fun d => (internal_bound initial_ok x d).trans
    (mul_le_mul_of_nonneg_left (hl d) (by norm_num))

end Prism.Tensor.Pack
