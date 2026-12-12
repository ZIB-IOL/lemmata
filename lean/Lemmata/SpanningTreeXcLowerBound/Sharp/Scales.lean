module

public import Lemmata.SpanningTreeXcLowerBound.Sharp.Budget

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound.Sharp
open scoped Classical
noncomputable section

private theorem large_L {n : ℕ} {L z : ℝ} (h : Regime n 0 L z) : 100 ≤ L := by
  have := h.hL
  norm_num at this
  linarith

private theorem scale_pow {L a : ℝ} {b c : ℕ} (hL : 1 ≤ L) (ha : a ≤ L)
    (hbc : b + 1 ≤ c) : a * L ^ b ≤ L ^ c := by
  calc
    a * L ^ b ≤ L * L ^ b := mul_le_mul_of_nonneg_right ha (pow_nonneg (by linarith) _)
    _ = L ^ (b + 1) := by rw [pow_succ]; ring
    _ ≤ L ^ c := pow_le_pow_right₀ hL hbc

private theorem regime_pos {n : ℕ} {L z : ℝ} (h : Regime n 0 L z) :
    1 ≤ L ∧ 0 < L ∧ 0 < (n : ℝ) := by
  have hL := large_L h
  have hL1 : 1 ≤ L := by linarith
  have hn := (one_le_pow₀ hL1 : 1 ≤ L ^ 100).trans h.hn
  exact ⟨hL1, by linarith, by linarith⟩

private theorem band_pos {n k : ℕ} {L z p : ℝ} (h : Regime n 0 L z)
    (hb : Band n k L p) : 0 < p ∧ p ≤ 1 := by
  obtain ⟨hL1, hL, hn⟩ := regime_pos h
  have hk : 0 < (k : ℝ) := (pow_pos hL 40).trans_le hb.hk
  have hp : 0 < p := (mul_pos_iff_of_pos_right hn).mp (hb.hp.symm ▸ hk)
  have hpL := hb.hpL
  have := mul_le_mul_of_nonneg_left (one_le_pow₀ hL1 : 1 ≤ L ^ 20) hp.le
  exact ⟨hp, by nlinarith⟩

/-- Rounding both ends costs only an absolute amount in logarithmic length. -/
private theorem rounded_price {x y : ℝ} (hx : 1 ≤ x) (hxy : 4 * x ≤ y) :
    PriceInterval ⌈x⌉₊ ⌊y⌋₊ (Real.log y - Real.log x - 5) := by
  have hx0 : 0 < x := by linarith
  have hy : 0 < y := by linarith
  have hD : (⌈x⌉₊ : ℝ) ≤ 2 * x := by
    have := Nat.ceil_lt_add_one hx0.le
    linarith
  have hW : y / 2 ≤ (⌊y⌋₊ : ℝ) := by
    have := Nat.lt_floor_add_one y
    linarith
  have hD1 : 1 ≤ ⌈x⌉₊ := by
    exact_mod_cast hx.trans (Nat.le_ceil x)
  have hDW : ⌈x⌉₊ ≤ ⌊y⌋₊ := by
    exact_mod_cast (hD.trans (by linarith : 2 * x ≤ (⌊y⌋₊ : ℝ)))
  have hlogW := Real.log_le_log (by positivity : 0 < y / 2) hW
  have hlogD := Real.log_le_log (by exact_mod_cast hD1 : 0 < (⌈x⌉₊ : ℝ)) hD
  rw [Real.log_div hy.ne' (by norm_num : (2 : ℝ) ≠ 0)] at hlogW
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hx0.ne'] at hlogD
  have htwo := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  exact ⟨hD1, hDW, by linarith⟩

/-- The threshold interval for a single layer. -/
theorem layer_interval {n : ℕ} {L z : ℝ} (h : Regime n 0 L z)
    {k : ℕ} {p : ℝ} (hb : Band n k L p) :
    ∃ D W : ℕ, PriceInterval D W (Real.log k - 34 * Real.log L - 5) ∧
      ∀ U ∈ Finset.Icc D W, Threshold n U L p := by
  obtain ⟨hL1, hL, hn⟩ := regime_pos h
  obtain ⟨hp, hp1⟩ := band_pos h hb
  have hx : 1 ≤ L ^ 6 / p := (le_div_iff₀ hp).2 (by
    simpa using hp1.trans (one_le_pow₀ hL1 : 1 ≤ L ^ 6))
  have hxy : 4 * (L ^ 6 / p) ≤ (n : ℝ) / L ^ 28 := by
    apply (le_div_iff₀ (pow_pos hL 28)).2
    apply (mul_le_mul_iff_left₀ hp).mp
    calc
      (4 * (L ^ 6 / p) * L ^ 28) * p = 4 * L ^ 34 := by field_simp
      _ ≤ L ^ 40 := scale_pow hL1 (by have := large_L h; linarith) (by norm_num)
      _ ≤ (k : ℝ) := hb.hk
      _ = (n : ℝ) * p := by linarith [hb.hp]
  have hlog : Real.log ((n : ℝ) / L ^ 28) - Real.log (L ^ 6 / p) =
      Real.log k - 34 * Real.log L := by
    rw [Real.log_div hn.ne' (pow_ne_zero _ hL.ne'),
      Real.log_div (pow_ne_zero _ hL.ne') hp.ne', Real.log_pow, Real.log_pow]
    rw [← hb.hp, Real.log_mul hp.ne' hn.ne']
    ring
  refine ⟨⌈L ^ 6 / p⌉₊, ⌊(n : ℝ) / L ^ 28⌋₊, ?_, ?_⟩
  · simpa only [hlog] using rounded_price hx hxy
  · intro U hU
    obtain ⟨hDU, hUW⟩ := Finset.mem_Icc.mp hU
    constructor
    · have : L ^ 6 / p ≤ (U : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hDU)
      exact (div_le_iff₀ hp).mp this |>.trans_eq (mul_comm _ _)
    · have : (U : ℝ) ≤ (n : ℝ) / L ^ 28 :=
        (by exact_mod_cast hUW : (U : ℝ) ≤ (⌊(n : ℝ) / L ^ 28⌋₊ : ℝ)).trans
          (Nat.floor_le (by positivity))
      exact (le_div_iff₀ (pow_pos hL 28)).mp this

/-- The common interval of admissible layers. -/
theorem global_interval {n : ℕ} {L z : ℝ} (h : Regime n 0 L z) :
    ∃ D W : ℕ, PriceInterval D W (L - 60 * Real.log L - 5) ∧
      ∀ k ∈ Finset.Icc D W, Band n k L ((k : ℝ) / n) := by
  obtain ⟨hL1, hL, hn⟩ := regime_pos h
  have hx : 1 ≤ L ^ 40 := one_le_pow₀ hL1
  have hxy : 4 * L ^ 40 ≤ (n : ℝ) / L ^ 20 := by
    apply (le_div_iff₀ (pow_pos hL 20)).2
    calc
      4 * L ^ 40 * L ^ 20 = 4 * L ^ 60 := by ring
      _ ≤ L ^ 100 := scale_pow hL1 (by have := large_L h; linarith) (by norm_num)
      _ ≤ (n : ℝ) := h.hn
  have hlog : Real.log ((n : ℝ) / L ^ 20) - Real.log (L ^ 40) =
      L - 60 * Real.log L := by
    rw [Real.log_div hn.ne' (pow_ne_zero _ hL.ne'), Real.log_pow, Real.log_pow, h.hlog]
    ring
  refine ⟨⌈L ^ 40⌉₊, ⌊(n : ℝ) / L ^ 20⌋₊, ?_, ?_⟩
  · simpa only [hlog] using rounded_price hx hxy
  · intro k hk
    obtain ⟨hDk, hkW⟩ := Finset.mem_Icc.mp hk
    constructor
    · exact div_mul_cancel₀ _ hn.ne'
    · exact (Nat.le_ceil _).trans (by exact_mod_cast hDk)
    · have hk : (k : ℝ) ≤ (n : ℝ) / L ^ 20 :=
        (by exact_mod_cast hkW : (k : ℝ) ≤ (⌊(n : ℝ) / L ^ 20⌋₊ : ℝ)).trans
          (Nat.floor_le (by positivity))
      have hk' := (le_div_iff₀ (pow_pos hL 20)).mp hk
      rw [div_mul_eq_mul_div]
      exact (div_le_iff₀ hn).2 (by simpa using hk')

/-- The smallest threshold also has the stronger size bound used for fractional covers. -/
theorem fractional_threshold {n : ℕ} {L z : ℝ} (h : Regime n 0 L z)
    {k : ℕ} {p : ℝ} (hb : Band n k L p) :
    ∃ U : ℕ, Threshold n U L p ∧ p * U ≤ 2 * L ^ 6 ∧ (U : ℝ) * L ^ 30 ≤ n := by
  obtain ⟨hL1, hL, hn⟩ := regime_pos h
  obtain ⟨hp, hp1⟩ := band_pos h hb
  have hx : 1 ≤ L ^ 6 / p := (le_div_iff₀ hp).2 (by
    simpa using hp1.trans (one_le_pow₀ hL1 : 1 ≤ L ^ 6))
  have hD : (⌈L ^ 6 / p⌉₊ : ℝ) ≤ 2 * (L ^ 6 / p) := by
    have := Nat.ceil_lt_add_one (by positivity : 0 ≤ L ^ 6 / p)
    linarith
  have hsize : (⌈L ^ 6 / p⌉₊ : ℝ) * L ^ 30 ≤ (n : ℝ) := by
    apply (mul_le_mul_iff_left₀ hp).mp
    calc
      ((⌈L ^ 6 / p⌉₊ : ℝ) * L ^ 30) * p ≤ (2 * (L ^ 6 / p) * L ^ 30) * p :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hD (by positivity)) hp.le
      _ = 2 * L ^ 36 := by field_simp
      _ ≤ L ^ 40 := scale_pow hL1 (by have := large_L h; linarith) (by norm_num)
      _ ≤ (k : ℝ) := hb.hk
      _ = (n : ℝ) * p := by linarith [hb.hp]
  refine ⟨⌈L ^ 6 / p⌉₊, ⟨?_, ?_⟩, ?_, hsize⟩
  · have := (div_le_iff₀ hp).mp (Nat.le_ceil (L ^ 6 / p))
    simpa only [mul_comm] using this
  · exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL1 (by norm_num : 28 ≤ 30))
      (Nat.cast_nonneg _)).trans hsize
  · calc
      p * (⌈L ^ 6 / p⌉₊ : ℝ) ≤ p * (2 * (L ^ 6 / p)) := mul_le_mul_of_nonneg_left hD hp.le
      _ = 2 * L ^ 6 := by field_simp

private theorem paid_coefficient {L u : ℝ} (hL : 100 ≤ L) (hu : u ≤ L) :
    (2 * (3 / 4 : ℝ) ^ 3 + 1 / L) * (1 + 3 / L) * (u - 100) ≤
      2 * ((3 / 4 : ℝ) ^ 3 - 10 / L) * u := by
  have hL0 : 0 < L := by linarith
  apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hL0)).mp
  have haux := mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ (753 / 32 : ℝ) * L + 3)
  field_simp
  nlinarith [sq_nonneg L]

/-- The numerical payment inequality, with an absolute loss of one hundred. -/
theorem paid_lower {n : ℕ} {L z : ℝ} (h : Regime n 0 L z)
    {r : ℕ} {m u c : ℝ} (hm : 1 ≤ m) (hu : u ≤ L) (hc : 0 ≤ c)
    (hr : (r : ℝ) ≤ (1 + 3 / L) * m * c) (hh : Paid n r L m u) :
    (n.choose 2 : ℝ) * (u - 100) ≤ c := by
  by_cases hu100 : u ≤ 100
  · exact (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by linarith)).trans hc
  obtain ⟨_, hL, hn⟩ := regime_pos h
  have hm0 : 0 < m := by linarith
  have hB : 0 < (2 * (3 / 4 : ℝ) ^ 3 + 1 / L) * (1 + 3 / L) := by positivity
  have hscaled : ((3 / 4 : ℝ) ^ 3 - 10 / L) * (n : ℝ) ^ 2 * u ≤
      (2 * (3 / 4 : ℝ) ^ 3 + 1 / L) * (1 + 3 / L) * c := by
    apply (mul_le_mul_iff_right₀ (mul_pos hn hm0)).mp
    calc
      ((n : ℝ) * m) * (((3 / 4 : ℝ) ^ 3 - 10 / L) * (n : ℝ) ^ 2 * u) =
          ((3 / 4 : ℝ) ^ 3 - 10 / L) * (n : ℝ) ^ 3 * m * u := by ring
      _ ≤ (2 * (3 / 4 : ℝ) ^ 3 + 1 / L) * n * r := hh
      _ ≤ (2 * (3 / 4 : ℝ) ^ 3 + 1 / L) * n * ((1 + 3 / L) * m * c) :=
        mul_le_mul_of_nonneg_left hr (by positivity)
      _ = ((n : ℝ) * m) * ((2 * (3 / 4 : ℝ) ^ 3 + 1 / L) * (1 + 3 / L) * c) := by ring
  have hbound : (n : ℝ) ^ 2 / 2 * (u - 100) ≤ c := by
    apply (mul_le_mul_iff_right₀ hB).mp
    calc
      (2 * (3 / 4 : ℝ) ^ 3 + 1 / L) * (1 + 3 / L) * ((n : ℝ) ^ 2 / 2 * (u - 100)) =
          (n : ℝ) ^ 2 / 2 * ((2 * (3 / 4 : ℝ) ^ 3 + 1 / L) * (1 + 3 / L) * (u - 100)) := by ring
      _ ≤ (n : ℝ) ^ 2 / 2 * (2 * ((3 / 4 : ℝ) ^ 3 - 10 / L) * u) :=
        mul_le_mul_of_nonneg_left (paid_coefficient (large_L h) hu) (by positivity)
      _ = ((3 / 4 : ℝ) ^ 3 - 10 / L) * (n : ℝ) ^ 2 * u := by ring
      _ ≤ (2 * (3 / 4 : ℝ) ^ 3 + 1 / L) * (1 + 3 / L) * c := hscaled
  apply le_trans (mul_le_mul_of_nonneg_right ?_ (by linarith : 0 ≤ u - 100)) hbound
  rw [Nat.cast_choose_two]
  nlinarith

/-- The numerical regime holds for all sufficiently large natural sizes. -/
theorem eventually_regime :
    ∀ᶠ n : ℕ in Filter.atTop, Regime n 0 (Real.log n) (1 / (Real.log n) ^ 5) := by
  have hcast : Filter.Tendsto (fun n : ℕ => (n : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop
  have hlog := (Real.tendsto_log_atTop.comp hcast).eventually_ge_atTop ((10 : ℝ) ^ 20)
  have hpow := hcast.eventually (Real.isLittleO_pow_log_id_atTop (n := 100)).eventuallyLE
  filter_upwards [hlog, hpow] with n hL hn
  have hL0 : 0 ≤ Real.log n := by
    change (10 : ℝ) ^ 20 ≤ Real.log n at hL
    exact (by positivity : (0 : ℝ) ≤ 10 ^ 20).trans hL
  refine ⟨hL, ?_, rfl, rfl, ?_⟩
  · simpa only [id_eq, Real.norm_of_nonneg (pow_nonneg hL0 100),
      Real.norm_of_nonneg (Nat.cast_nonneg n)] using hn
  · simp only [Nat.cast_zero]
    positivity

private theorem log_pow_littleO_rpow (d : ℕ) {a : ℝ} (ha : 0 < a) :
    (fun x : ℝ => Real.log x ^ d) =o[Filter.atTop] (fun x : ℝ => x ^ a) := by
  simpa only [Real.rpow_natCast] using isLittleO_log_rpow_rpow_atTop (d : ℝ) ha

/-- Polynomial layers lie in the band, with the expected logarithmic size. -/
theorem poly_layer (α : ℝ) (ha : 0 < α) (ha' : α < 1) :
    ∀ᶠ n : ℕ in Filter.atTop, ∃ k : ℕ,
      k + 2 = ⌊(n : ℝ) ^ α⌋₊ ∧
      Band n k (Real.log n) ((k : ℝ) / n) ∧
      α * Real.log n - 2 ≤ Real.log k := by
  have hcast : Filter.Tendsto (fun n : ℕ => (n : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop
  have hlarge := ((tendsto_rpow_atTop ha).comp hcast).eventually_ge_atTop 6
  have h40 := hcast.eventually ((log_pow_littleO_rpow 40 ha).def (by norm_num : (0 : ℝ) < 1 / 2))
  have h20 := hcast.eventually (log_pow_littleO_rpow 20 (by linarith : 0 < 1 - α)).eventuallyLE
  filter_upwards [hcast.eventually_ge_atTop 1, hlarge, h40, h20] with n hn1 hx h40 h20
  have hn : 0 < (n : ℝ) := by linarith
  have hL : 0 ≤ Real.log n := Real.log_nonneg hn1
  have hx0 : 0 < (n : ℝ) ^ α := Real.rpow_pos_of_pos hn α
  change 6 ≤ (n : ℝ) ^ α at hx
  have h40' : Real.log n ^ 40 ≤ (n : ℝ) ^ α / 2 := by
    simpa only [Real.norm_of_nonneg (pow_nonneg hL 40), Real.norm_of_nonneg hx0.le,
      one_div, inv_mul_eq_div] using h40
  have h20' : Real.log n ^ 20 ≤ (n : ℝ) ^ (1 - α) := by
    simpa only [Real.norm_of_nonneg (pow_nonneg hL 20),
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) (1 - α))] using h20
  have hfloor : 2 ≤ ⌊(n : ℝ) ^ α⌋₊ := Nat.le_floor (by norm_num; linarith)
  let k : ℕ := ⌊(n : ℝ) ^ α⌋₊ - 2
  have hkcast : (k : ℝ) = (⌊(n : ℝ) ^ α⌋₊ : ℝ) - 2 := by
    dsimp [k]
    rw [Nat.cast_sub hfloor]
    norm_num
  have hklower : (n : ℝ) ^ α / 2 ≤ (k : ℝ) := by
    have := Nat.lt_floor_add_one ((n : ℝ) ^ α)
    rw [hkcast]
    linarith
  have hkupper : (k : ℝ) ≤ (n : ℝ) ^ α := by
    have := Nat.floor_le hx0.le
    rw [hkcast]
    linarith
  refine ⟨k, Nat.sub_add_cancel hfloor, ⟨?_, h40'.trans hklower, ?_⟩, ?_⟩
  · exact div_mul_cancel₀ _ hn.ne'
  · rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hn).2
    calc
      (k : ℝ) * Real.log n ^ 20 ≤ ((n : ℝ) ^ α) * (n : ℝ) ^ (1 - α) :=
        mul_le_mul hkupper h20' (by positivity) hx0.le
      _ = (n : ℝ) := by rw [← Real.rpow_add hn]; simp
      _ = 1 * (n : ℝ) := by ring
  · have hlog := Real.log_le_log (by positivity : 0 < (n : ℝ) ^ α / 2) hklower
    rw [Real.log_div hx0.ne' (by norm_num : (2 : ℝ) ≠ 0), Real.log_rpow hn] at hlog
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith

end
end Lemmata.SpanningTreeXcLowerBound.Sharp
