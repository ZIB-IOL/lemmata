module

public import Lemmata.SpanningTreeXcLowerBound.Sharp.Budget

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound.Sharp
open scoped Classical
noncomputable section

private theorem spine_mono {V : Type} [Fintype V] [DecidableEq V]
    (X : Finset V) (f g : V → V → V → ℝ)
    (hfg : ∀ b a t, Valid X b a t → f b a t ≤ g b a t) :
    spineSum X f ≤ spineSum X g := by
  apply Finset.sum_le_sum
  intro b _
  apply Finset.sum_le_sum
  intro a _
  apply Finset.sum_le_sum
  intro t _
  by_cases hv : Valid X b a t
  · simpa only [ite_eq_left hv] using hfg b a t hv
  · simp only [ite_eq_right hv, le_refl]

private theorem spine_add {V : Type} [Fintype V] [DecidableEq V]
    (X : Finset V) (f g : V → V → V → ℝ) :
    spineSum X (fun b a t => f b a t + g b a t) = spineSum X f + spineSum X g := by
  simp only [spineSum, ite_add_zero, Finset.sum_add_distrib]

private theorem spine_mul {V : Type} [Fintype V] [DecidableEq V]
    (X : Finset V) (c : ℝ) (f : V → V → V → ℝ) :
    spineSum X (fun b a t => c * f b a t) = c * spineSum X f := by
  simp only [spineSum, Finset.mul_sum, mul_ite, mul_zero]

private theorem spine_sum {V I : Type} [Fintype V] [DecidableEq V] [Fintype I]
    (X : Finset V) (f : I → V → V → V → ℝ) :
    spineSum X (fun b a t => ∑ i, f i b a t) = ∑ i, spineSum X (f i) := by
  have hi (b a t : V) :
      (if Valid X b a t then ∑ i, f i b a t else 0) =
        ∑ i, if Valid X b a t then f i b a t else 0 := by
    by_cases hv : Valid X b a t <;> simp [hv]
  simp only [spineSum, hi]
  simp_rw [Finset.sum_comm (s := X) (t := (Finset.univ : Finset I))]

private theorem spine_average {V I : Type} [Fintype V] [DecidableEq V] [Fintype I]
    (X : Finset V) (f g : I → V → V → V → ℝ) (c w : ℝ)
    (hp : ∀ b a t, Valid X b a t →
      c ≤ (∑ i, f i b a t) + w * ∑ i, g i b a t) :
    c * spineSum X (fun _ _ _ => 1) ≤
      (∑ i, spineSum X (f i)) + w * ∑ i, spineSum X (g i) := by
  have hh := spine_mono X (fun _ _ _ => c)
    (fun b a t => (∑ i, f i b a t) + w * ∑ i, g i b a t) hp
  have hc : spineSum X (fun _ _ _ => c) = c * spineSum X (fun _ _ _ => 1) := by
    simpa only [mul_one] using spine_mul X c (fun _ _ _ => 1)
  simpa only [hc, spine_add, spine_mul, spine_sum] using hh

private theorem regime_one {n : ℕ} {L z : ℝ} (h : Regime n 0 L z) : 1 ≤ L := by
  have := h.hL
  norm_num at this ⊢
  linarith

private theorem regime_pos {n : ℕ} {L z : ℝ} (h : Regime n 0 L z) : 0 < L :=
  lt_of_lt_of_le zero_lt_one (regime_one h)

private theorem regime_large {n : ℕ} {L z : ℝ} (h : Regime n 0 L z) :
    8 * (10 : ℝ)^12 ≤ L^2 := by
  have hL := h.hL
  have hpow : L ≤ L^2 := le_self_pow₀ (regime_one h) (by decide)
  norm_num at hL ⊢
  linarith

private theorem regime_twice {n : ℕ} {L z : ℝ} (h : Regime n 0 L z) :
    2 * L ≤ (n : ℝ) := by
  have hL2 : 2 ≤ L := by have := h.hL; norm_num at this ⊢; linarith
  have hpow : L^2 ≤ L^100 := pow_le_pow_right₀ (regime_one h) (by decide)
  have hmul := mul_le_mul_of_nonneg_right hL2 (le_of_lt (regime_pos h))
  nlinarith only [hmul, hpow, h.hn]

private theorem spine_count_lower {n r : ℕ} {L z : ℝ}
    (h : Regime n 0 L z) (A : Fin r → Finset (Fin n) → Prop)
    (X : Finset (Fin n)) (hx : Prepared A X L z)
    (hcount : spineSum X (fun _ _ _ => 1) =
      (X.card : ℝ) * (X.card - 1 : ℝ) * (X.card - 2 : ℝ)) :
    ((3/4 : ℝ)^3 - 9/L) * (n : ℝ)^3 ≤
      (1 - 1/L) * spineSum X (fun _ _ _ => 1) := by
  have hL := regime_pos h
  have hq : 0 ≤ 1/L := le_of_lt (one_div_pos.mpr hL)
  have hq' : 1/L ≤ (1/4 : ℝ) := by
    apply (div_le_iff₀ hL).mpr
    have := h.hL
    norm_num at this
    linarith
  have ha : 0 ≤ (3/4 : ℝ) - 3/L := by
    simp only [div_eq_mul_inv] at hq' ⊢
    linarith
  have ha' : (3/4 : ℝ) - 3/L ≤ 1 := by
    simp only [div_eq_mul_inv] at hq ⊢
    linarith
  have hcub : (3/4 : ℝ)^3 - 6/L ≤ ((3/4 : ℝ) - 3/L)^3 := by
    have hh := mul_nonneg (sq_nonneg (1/L)) (show 0 ≤ (3/4 : ℝ) - 1/L by linarith)
    simp only [div_eq_mul_inv] at hh hq ⊢
    nlinarith only [hh, hq]
  have hcub' : ((3/4 : ℝ) - 3/L)^3 ≤ 1 := by
    simpa using pow_le_pow_left₀ ha ha' 3
  have hscalar : (3/4 : ℝ)^3 - 9/L ≤
      (1 - 1/L) * ((3/4 : ℝ) - 3/L)^3 := by
    have hh := mul_nonneg hq (sub_nonneg.mpr hcub')
    simp only [div_eq_mul_inv] at hcub hh hq ⊢
    nlinarith only [hcub, hh, hq]
  have hN : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hNdiv : 2 ≤ (n : ℝ)/L := (le_div_iff₀ hL).mpr (regime_twice h)
  have hbase : ((3/4 : ℝ) - 3/L) * n ≤ (X.card : ℝ) - 2 := by
    have hsize := hx.size
    simp only [div_eq_mul_inv] at hsize hNdiv ⊢
    nlinarith only [hsize, hNdiv]
  have hbase0 : 0 ≤ ((3/4 : ℝ) - 3/L) * n := mul_nonneg ha hN
  have hx0 : 0 ≤ (X.card : ℝ) := Nat.cast_nonneg _
  have hx1 : 0 ≤ (X.card : ℝ) - 1 := by linarith
  have hprod : (((3/4 : ℝ) - 3/L) * n)^3 ≤
      (X.card : ℝ) * (X.card - 1 : ℝ) * (X.card - 2 : ℝ) := by
    have hh := mul_le_mul
      (mul_le_mul (show ((3/4 : ℝ) - 3/L) * n ≤ (X.card : ℝ) by linarith)
        (show ((3/4 : ℝ) - 3/L) * n ≤ (X.card : ℝ) - 1 by linarith)
        hbase0 hx0)
      hbase hbase0 (mul_nonneg hx0 hx1)
    nlinarith only [hh]
  calc
    ((3/4 : ℝ)^3 - 9/L) * (n : ℝ)^3
        ≤ ((1 - 1/L) * ((3/4 : ℝ) - 3/L)^3) * (n : ℝ)^3 :=
      mul_le_mul_of_nonneg_right hscalar (pow_nonneg hN _)
    _ = (1 - 1/L) * (((3/4 : ℝ) - 3/L) * n)^3 := by ring
    _ ≤ (1 - 1/L) * spineSum X (fun _ _ _ => 1) := by
      rw [hcount]
      exact mul_le_mul_of_nonneg_left hprod (by linarith)

private theorem scale_power {L c : ℝ} (hL : 1 ≤ L) (hc : c ≤ L^2)
    {a b : ℕ} (hab : 2 + a ≤ b) : c * L^a ≤ L^b := by
  calc
    c * L^a ≤ L^2 * L^a := mul_le_mul_of_nonneg_right hc (pow_nonneg (by linarith) _)
    _ = L^(2+a) := (pow_add L 2 a).symm
    _ ≤ L^b := pow_le_pow_right₀ hL hab

private theorem band_pos {n U : ℕ} {L z p : ℝ}
    (h : Regime n 0 L z) (ht : Threshold n U L p) : 0 < p := by
  have hpos : 0 < L^6 := pow_pos (regime_pos h) _
  have hU : 0 ≤ (U : ℝ) := Nat.cast_nonneg U
  by_contra hp
  have hh := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hp) hU
  linarith [ht.hu]

private theorem layer_error {n r k U : ℕ} {L z p : ℝ}
    (h : Regime n 0 L z) (hr : (r : ℝ) ≤ (n : ℝ)^2 * L)
    (hb : Band n k L p) (ht : Threshold n U L p) :
    (L^3/p) * ((r : ℝ) *
      (10^12 * ((n : ℝ) * (U : ℝ) * (p/z)^2 + (U : ℝ)^2 * p / z^4)))
      ≤ (n : ℝ)^3 * (U : ℝ) / L := by
  have hL := regime_pos h
  have hp := band_pos h ht
  have hN : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hU : 0 ≤ (U : ℝ) := Nat.cast_nonneg U
  have hc : 2 * (10 : ℝ)^12 ≤ L^2 := by linarith [regime_large h]
  have hs₁ := scale_power (regime_one h) hc (a := 15) (b := 20) (by decide)
  have hs₂ := scale_power (regime_one h) hc (a := 25) (b := 28) (by decide)
  have hp₁ := (mul_le_mul_of_nonneg_left hs₁ (le_of_lt hp)).trans hb.hpL
  have hu₁ := (mul_le_mul_of_nonneg_left hs₂ hU).trans ht.hU
  have hp₂ : (10 : ℝ)^12 * p * L^15 ≤ 1/2 := by nlinarith only [hp₁]
  have hu₂ : (10 : ℝ)^12 * (U : ℝ) * L^25 ≤ (n : ℝ)/2 := by
    nlinarith only [hu₁]
  have hcoeff : (10 : ℝ)^12 * (n : ℝ) * p * L^15 +
      (10 : ℝ)^12 * (U : ℝ) * L^25 ≤ (n : ℝ) := by
    have hh := mul_le_mul_of_nonneg_left hp₂ hN
    nlinarith only [hh, hu₂]
  have hnorm : (L^3/p) * ((r : ℝ) *
      (10^12 * ((n : ℝ) * (U : ℝ) * (p/z)^2 + (U : ℝ)^2 * p / z^4))) =
      (r : ℝ) * (10^12 * ((n : ℝ) * (U : ℝ) * p * L^13 + (U : ℝ)^2 * L^23)) := by
    rw [h.hz]
    field_simp [ne_of_gt hL, ne_of_gt hp]
  rw [hnorm]
  calc
    (r : ℝ) * (10^12 * ((n : ℝ) * (U : ℝ) * p * L^13 + (U : ℝ)^2 * L^23))
        ≤ ((n : ℝ)^2 * L) *
          (10^12 * ((n : ℝ) * (U : ℝ) * p * L^13 + (U : ℝ)^2 * L^23)) :=
      mul_le_mul_of_nonneg_right hr (by positivity)
    _ ≤ (n : ℝ)^3 * (U : ℝ) / L := by
      apply (le_div_iff₀ hL).mpr
      calc
        ((n : ℝ)^2 * L) *
            (10^12 * ((n : ℝ) * (U : ℝ) * p * L^13 + (U : ℝ)^2 * L^23)) * L =
            ((n : ℝ)^2 * (U : ℝ)) *
              (10^12 * (n : ℝ) * p * L^15 + 10^12 * (U : ℝ) * L^25) := by ring
        _ ≤ ((n : ℝ)^2 * (U : ℝ)) * (n : ℝ) :=
          mul_le_mul_of_nonneg_left hcoeff (by positivity)
        _ = (n : ℝ)^3 * (U : ℝ) := by ring

private theorem global_error {n r k U : ℕ} {L z p m : ℝ}
    (h : Regime n 0 L z) (hm : 0 ≤ m)
    (hr : (r : ℝ) ≤ 2 * m * (n : ℝ)^2 * L)
    (hb : Band n k L p) (ht : Threshold n U L p)
    (hu : p * U ≤ 2 * L^6) (hu' : (U : ℝ) * L^30 ≤ n) :
    (r : ℝ) * (10^12 * ((n : ℝ) * (U : ℝ) * (p/z)^2 + (U : ℝ)^2 * p / z^4))
      ≤ (n : ℝ)^3 * m / L := by
  have hL := regime_pos h
  have hp := band_pos h ht
  have hN : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hU : 0 ≤ (U : ℝ) := Nat.cast_nonneg U
  have hs₁ := scale_power (regime_one h) (regime_large h) (a := 18) (b := 20) (by decide)
  have hs₂ := scale_power (regime_one h) (regime_large h) (a := 28) (b := 30) (by decide)
  have hp₁ := (mul_le_mul_of_nonneg_left hs₁ (le_of_lt hp)).trans hb.hpL
  have hu₁ := (mul_le_mul_of_nonneg_left hs₂ hU).trans hu'
  have hp₂ : 4 * (10 : ℝ)^12 * p * L^18 ≤ 1/2 := by nlinarith only [hp₁]
  have hu₂ : 4 * (10 : ℝ)^12 * (U : ℝ) * L^28 ≤ (n : ℝ)/2 := by
    nlinarith only [hu₁]
  have hcoeff : 4 * (10 : ℝ)^12 * (n : ℝ) * p * L^18 +
      4 * (10 : ℝ)^12 * (U : ℝ) * L^28 ≤ (n : ℝ) := by
    have hh := mul_le_mul_of_nonneg_left hp₂ hN
    nlinarith only [hh, hu₂]
  have hnorm : (10 : ℝ)^12 *
      ((n : ℝ) * (U : ℝ) * (p/z)^2 + (U : ℝ)^2 * p / z^4) =
      10^12 * ((n : ℝ) * (U : ℝ) * p^2 * L^10 + (U : ℝ)^2 * p * L^20) := by
    rw [h.hz]
    field_simp [ne_of_gt hL]
  rw [hnorm]
  calc
    (r : ℝ) * (10^12 * ((n : ℝ) * (U : ℝ) * p^2 * L^10 + (U : ℝ)^2 * p * L^20))
        ≤ (2 * m * (n : ℝ)^2 * L) *
          (10^12 * ((n : ℝ) * (U : ℝ) * p^2 * L^10 + (U : ℝ)^2 * p * L^20)) :=
      mul_le_mul_of_nonneg_right hr (by positivity)
    _ ≤ (n : ℝ)^3 * m / L := by
      apply (le_div_iff₀ hL).mpr
      calc
        (2 * m * (n : ℝ)^2 * L) *
            (10^12 * ((n : ℝ) * (U : ℝ) * p^2 * L^10 + (U : ℝ)^2 * p * L^20)) * L =
            (2 * 10^12 * m * (n : ℝ)^2 * ((n : ℝ) * p * L^12 + (U : ℝ) * L^22)) *
              (p * U) := by ring
        _ ≤ (2 * 10^12 * m * (n : ℝ)^2 * ((n : ℝ) * p * L^12 + (U : ℝ) * L^22)) *
              (2 * L^6) := mul_le_mul_of_nonneg_left hu (by positivity)
        _ = (m * (n : ℝ)^2) *
              (4 * 10^12 * (n : ℝ) * p * L^18 + 4 * 10^12 * (U : ℝ) * L^28) := by ring
        _ ≤ (m * (n : ℝ)^2) * (n : ℝ) :=
          mul_le_mul_of_nonneg_left hcoeff (by positivity)
        _ = (n : ℝ)^3 * m := by ring

private theorem absorb_error (L N m F : ℝ)
    (hh : ((3/4 : ℝ)^3 - 9/L) * N^3 * m ≤ F + N^3 * m / L) :
    ((3/4 : ℝ)^3 - 10/L) * N^3 * m ≤ F := by
  have he : ((3/4 : ℝ)^3 - 10/L) * N^3 * m =
      ((3/4 : ℝ)^3 - 9/L) * N^3 * m - N^3 * m / L := by ring
  rw [he]
  linarith only [hh]

/-- Averaging the layer-wise pointwise inequality over all ordered spines. -/
theorem layer_sum {n r : ℕ} {L z : ℝ} (h : Regime n 0 L z)
    (A : Fin r → Finset (Fin n) → Prop) (X : Finset (Fin n)) (hx : Prepared A X L z)
    {k U : ℕ} {p : ℝ} (hr : (r : ℝ) ≤ (n : ℝ)^2 * L)
    (hb : Band n k L p) (ht : Threshold n U L p)
    (hpoint : ∀ b a t, Valid X b a t →
      (1 - 1/L) * (U : ℝ) ≤ (∑ i, listSize (A i) X z U b a t) +
        (L^3/p) * ∑ i, penalty (A i) X z p U b a t)
    (hcount : spineSum X (fun _ _ _ => 1) =
      (X.card : ℝ) * (X.card - 1 : ℝ) * (X.card - 2 : ℝ))
    (hpen : ∀ i, spineSum X (penalty (A i) X z p U) ≤
      10^12 * ((n : ℝ) * (U : ℝ) * (p/z)^2 + (U : ℝ)^2 * p / z^4)) :
    ((3/4 : ℝ)^3 - 10/L) * (n : ℝ)^3 * (U : ℝ) ≤
      ∑ i, spineSum X (listSize (A i) X z U) := by
  have hL := regime_pos h
  have hp := band_pos h ht
  have havg := spine_average X (fun i => listSize (A i) X z U)
    (fun i => penalty (A i) X z p U) ((1 - 1/L) * (U : ℝ)) (L^3/p) hpoint
  have hs : (∑ i, spineSum X (penalty (A i) X z p U)) ≤
      (r : ℝ) * (10^12 * ((n : ℝ) * (U : ℝ) * (p/z)^2 + (U : ℝ)^2 * p / z^4)) := by
    simpa using (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hpen i))
  have herr : (L^3/p) * (∑ i, spineSum X (penalty (A i) X z p U)) ≤
      (n : ℝ)^3 * (U : ℝ) / L :=
    (mul_le_mul_of_nonneg_left hs (by positivity)).trans (layer_error h hr hb ht)
  have hlower := mul_le_mul_of_nonneg_right (spine_count_lower h A X hx hcount)
    (Nat.cast_nonneg U : (0 : ℝ) ≤ U)
  have hmain : ((3/4 : ℝ)^3 - 9/L) * (n : ℝ)^3 * (U : ℝ) ≤
      (∑ i, spineSum X (listSize (A i) X z U)) + (n : ℝ)^3 * (U : ℝ) / L := by
    calc
      ((3/4 : ℝ)^3 - 9/L) * (n : ℝ)^3 * (U : ℝ)
          ≤ ((1 - 1/L) * (U : ℝ)) * spineSum X (fun _ _ _ => 1) := by
        rw [mul_right_comm (1 - 1/L)] at hlower
        exact hlower
      _ ≤ (∑ i, spineSum X (listSize (A i) X z U)) +
          (L^3/p) * (∑ i, spineSum X (penalty (A i) X z p U)) := havg
      _ ≤ _ := add_le_add le_rfl herr
  exact absorb_error L n U _ hmain

/-- Averaging the global pointwise inequality over all ordered spines. -/
theorem global_sum {n r : ℕ} {L z : ℝ} (h : Regime n 0 L z)
    (A : Fin r → Finset (Fin n) → Prop) (X : Finset (Fin n)) (hx : Prepared A X L z)
    {k U : ℕ} {p m : ℝ} (hm : 1 ≤ m) (hr : (r : ℝ) ≤ 2 * m * (n : ℝ)^2 * L)
    (hb : Band n k L p) (ht : Threshold n U L p)
    (hu : p * U ≤ 2 * L^6) (hu' : (U : ℝ) * L^30 ≤ n)
    (hpoint : ∀ b a t, Valid X b a t →
      (1 - 1/L) * m ≤ (∑ i, kernel (A i) X z p b a t) +
        ∑ i, penalty (A i) X z p U b a t)
    (hcount : spineSum X (fun _ _ _ => 1) =
      (X.card : ℝ) * (X.card - 1 : ℝ) * (X.card - 2 : ℝ))
    (hpen : ∀ i, spineSum X (penalty (A i) X z p U) ≤
      10^12 * ((n : ℝ) * (U : ℝ) * (p/z)^2 + (U : ℝ)^2 * p / z^4)) :
    ((3/4 : ℝ)^3 - 10/L) * (n : ℝ)^3 * m ≤
      ∑ i, spineSum X (kernel (A i) X z p) := by
  have hm0 : 0 ≤ m := by linarith
  have havg := spine_average X (fun i => kernel (A i) X z p)
    (fun i => penalty (A i) X z p U) ((1 - 1/L) * m) 1
    (by simpa only [one_mul] using hpoint)
  simp only [one_mul] at havg
  have hs : (∑ i, spineSum X (penalty (A i) X z p U)) ≤
      (r : ℝ) * (10^12 * ((n : ℝ) * (U : ℝ) * (p/z)^2 + (U : ℝ)^2 * p / z^4)) := by
    simpa using (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hpen i))
  have herr : (∑ i, spineSum X (penalty (A i) X z p U)) ≤ (n : ℝ)^3 * m / L :=
    hs.trans (global_error h hm0 hr hb ht hu hu')
  have hlower := mul_le_mul_of_nonneg_right (spine_count_lower h A X hx hcount) hm0
  have hmain : ((3/4 : ℝ)^3 - 9/L) * (n : ℝ)^3 * m ≤
      (∑ i, spineSum X (kernel (A i) X z p)) + (n : ℝ)^3 * m / L := by
    calc
      ((3/4 : ℝ)^3 - 9/L) * (n : ℝ)^3 * m
          ≤ ((1 - 1/L) * m) * spineSum X (fun _ _ _ => 1) := by
        rw [mul_right_comm (1 - 1/L)] at hlower
        exact hlower
      _ ≤ (∑ i, spineSum X (kernel (A i) X z p)) +
          (∑ i, spineSum X (penalty (A i) X z p U)) := havg
      _ ≤ _ := add_le_add le_rfl herr
  exact absorb_error L n m _ hmain

end
end Lemmata.SpanningTreeXcLowerBound.Sharp
