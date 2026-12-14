module

public import Lemmata.LinearOracleStronglyConvex.Proof.TightDefs
public import Mathlib.Tactic

/-! The raised weights `w¹ = max(w^π, C√(2m))/ν₀` and the explicit target `u¹ = A - ρ' w¹` of the
tight lower bound for uniformly convex sets:

* `trunc_baseFacts`: the facts used by the lifted geometry (`BaseFacts`): nonnegativity, the
  normalization `∑ w¹² + 2C₁² = 1`, and the boundary equation `½∑u¹² + ∑w¹u¹ = C₁²`;
* `trunc_stationarity`: `M - u¹ᵢ = λ'(u¹ᵢ + w¹ᵢ)` with `λ' = ρ'/(1-ρ')`, `M = A/(1-ρ')`;
* `truncWeight_of_known`, `truncWeight_of_unknown`: the raised and the untouched ranks;
* the size bounds `truncC_sq_ge`, `tightCz_le`, `tightZeta_sq_le`. -/

@[expose] public section
namespace Lemmata.LinearOracleStronglyConvex.Proof
open Lemmata.DistributionalLowerBounds.Proof

variable {d m : ℕ}

lemma raisedWeight_nonneg (d m : ℕ) : 0 ≤ raisedWeight d m := by
  unfold raisedWeight; have := hardC_pos d; positivity

lemma raisedWeight_sq (d m : ℕ) : raisedWeight d m ^ 2 = hardC d ^ 2 * 2 * m := by
  unfold raisedWeight
  rw [mul_pow, Real.sq_sqrt (by positivity)]; ring

lemma raisedWeight_pos (d : ℕ) (hm : 0 < m) : 0 < raisedWeight d m := by
  unfold raisedWeight
  have := hardC_pos d
  have : (0:ℝ) < m := by exact_mod_cast hm
  positivity

lemma hardWeight_le_raised {i : Fin d} (h : i.val + 1 ≤ m) :
    hardWeight d i ≤ raisedWeight d m := by
  unfold hardWeight raisedWeight
  apply mul_le_mul_of_nonneg_left _ (hardC_pos d).le
  apply Real.sqrt_le_sqrt
  have : ((i.val : ℝ) + 1) ≤ m := by exact_mod_cast h
  linarith

lemma raised_le_hardWeight {i : Fin d} (h : m ≤ i.val + 1) :
    raisedWeight d m ≤ hardWeight d i := by
  unfold hardWeight raisedWeight
  apply mul_le_mul_of_nonneg_left _ (hardC_pos d).le
  apply Real.sqrt_le_sqrt
  have : (m : ℝ) ≤ (i.val : ℝ) + 1 := by exact_mod_cast h
  linarith

lemma raised_le_top (h : m ≤ d) : raisedWeight d m ≤ hardTopWeight d := by
  unfold hardTopWeight raisedWeight
  apply mul_le_mul_of_nonneg_left _ (hardC_pos d).le
  apply Real.sqrt_le_sqrt
  have : (m : ℝ) ≤ d := by exact_mod_cast h
  linarith

/-! ### The normalization `ν₀` -/

lemma truncNorm_sq (d m : ℕ) : truncNorm d m ^ 2 =
    ∑ i : Fin d, max (hardWeight d i) (raisedWeight d m) ^ 2 + 2 * hardC d ^ 2 := by
  unfold truncNorm
  rw [Real.sq_sqrt]
  have : 0 ≤ ∑ i : Fin d, max (hardWeight d i) (raisedWeight d m) ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  positivity

lemma one_le_truncNorm_sq (d m : ℕ) : 1 ≤ truncNorm d m ^ 2 := by
  rw [truncNorm_sq, ← hardWeight_normalization d]
  have : ∑ i : Fin d, hardWeight d i ^ 2 ≤
      ∑ i : Fin d, max (hardWeight d i) (raisedWeight d m) ^ 2 :=
    Finset.sum_le_sum fun i _ =>
      pow_le_pow_left₀ (hardWeight_nonneg d i) (le_max_left _ _) 2
  linarith

lemma truncNorm_pos (d m : ℕ) : 0 < truncNorm d m := by
  have h := one_le_truncNorm_sq d m
  have h0 : 0 ≤ truncNorm d m := Real.sqrt_nonneg _
  rcases h0.lt_or_eq with h' | h'
  · exact h'
  · rw [← h'] at h; norm_num at h

lemma one_le_truncNorm (d m : ℕ) : 1 ≤ truncNorm d m := by
  have h := one_le_truncNorm_sq d m
  have h0 := (truncNorm_pos d m).le
  nlinarith

lemma hardC_sq_le (hd : 0 < d) : hardC d ^ 2 ≤ 1 / (d:ℝ) ^ 2 := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  rw [hardC_sq]
  apply one_div_le_one_div_of_le (by positivity)
  nlinarith

lemma hardC_sq_ge (hd : 2 ≤ d) : 1 / (2 * (d:ℝ) ^ 2) ≤ hardC d ^ 2 := by
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  rw [hardC_sq]
  apply one_div_le_one_div_of_le (by positivity)
  nlinarith

/-- `ν₀² ≤ 2` when at most half of the ranks are raised. -/
lemma truncNorm_sq_le (hd : 0 < d) (hm : 2 * m ≤ d) : truncNorm d m ^ 2 ≤ 2 := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hm' : (2:ℝ) * m ≤ d := by exact_mod_cast hm
  rw [truncNorm_sq]
  have h1 : ∑ i : Fin d, max (hardWeight d i) (raisedWeight d m) ^ 2 ≤
      ∑ i : Fin d, (hardWeight d i ^ 2 + raisedWeight d m ^ 2) := by
    refine Finset.sum_le_sum fun i _ => ?_
    rcases max_cases (hardWeight d i) (raisedWeight d m) with ⟨h, -⟩ | ⟨h, -⟩
    · rw [h]; nlinarith [sq_nonneg (raisedWeight d m)]
    · rw [h]; nlinarith [sq_nonneg (hardWeight d i)]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, raisedWeight_sq] at h1
  have h2 := hardWeight_normalization d
  have hC := hardC_sq_le hd
  have h3 : (d:ℝ) * (hardC d ^ 2 * 2 * m) ≤ 1 := by
    have : (d:ℝ) * (hardC d ^ 2 * 2 * m) = hardC d ^ 2 * ((d:ℝ) * (2 * m)) := by ring
    rw [this]
    calc hardC d ^ 2 * ((d:ℝ) * (2 * m)) ≤ 1 / (d:ℝ) ^ 2 * ((d:ℝ) * d) :=
          mul_le_mul hC (mul_le_mul_of_nonneg_left hm' hd'.le) (by positivity) (by positivity)
      _ = 1 := by field_simp
  linarith

/-! ### The raised weights -/

lemma truncWeight_nonneg (d m : ℕ) (π : Equiv.Perm (Fin d)) (i : Fin d) :
    0 ≤ truncWeight d m π i := by
  unfold truncWeight
  exact div_nonneg (le_max_of_le_right (raisedWeight_nonneg d m)) (truncNorm_pos d m).le

lemma raised_le_truncWeight (d m : ℕ) (π : Equiv.Perm (Fin d)) (i : Fin d) :
    raisedWeight d m / truncNorm d m ≤ truncWeight d m π i := by
  unfold truncWeight
  exact div_le_div_of_nonneg_right (le_max_right _ _) (truncNorm_pos d m).le

/-- A raised rank: `w¹ᵢ = C√(2m)/ν₀`. -/
lemma truncWeight_of_known {π : Equiv.Perm (Fin d)} {i : Fin d} (h : (π i).val + 1 ≤ m) :
    truncWeight d m π i = raisedWeight d m / truncNorm d m := by
  unfold truncWeight permutedHardWeight
  rw [max_eq_right (hardWeight_le_raised h)]

/-- An untouched rank: `w¹ᵢ = w_{π(i)}/ν₀`. -/
lemma truncWeight_of_unknown {π : Equiv.Perm (Fin d)} {i : Fin d} (h : m ≤ (π i).val + 1) :
    truncWeight d m π i = permutedHardWeight d π i / truncNorm d m := by
  unfold truncWeight permutedHardWeight
  rw [max_eq_left (raised_le_hardWeight h)]

lemma truncWeight_le_top (hmd : m ≤ d) (π : Equiv.Perm (Fin d)) (i : Fin d) :
    truncWeight d m π i ≤ hardTopWeight d / truncNorm d m := by
  unfold truncWeight permutedHardWeight
  exact div_le_div_of_nonneg_right (max_le (hardWeight_le_top d (π i)) (raised_le_top hmd))
    (truncNorm_pos d m).le

/-- Sums over the raised weights do not depend on the permutation. -/
lemma sum_trunc_perm (π : Equiv.Perm (Fin d)) (g : ℝ → ℝ) :
    ∑ i, g (truncWeight d m π i) =
      ∑ i : Fin d, g (max (hardWeight d i) (raisedWeight d m) / truncNorm d m) := by
  unfold truncWeight permutedHardWeight
  exact Equiv.sum_comp π (fun i => g (max (hardWeight d i) (raisedWeight d m) / truncNorm d m))

lemma truncC_pos (d m : ℕ) : 0 < truncC d m := div_pos (hardC_pos d) (truncNorm_pos d m)

/-- The normalization `∑ w¹² + 2C₁² = 1`. -/
lemma trunc_normalization (π : Equiv.Perm (Fin d)) :
    ∑ i, truncWeight d m π i ^ 2 + 2 * truncC d m ^ 2 = 1 := by
  have hν := truncNorm_pos d m
  rw [sum_trunc_perm π (fun x => x ^ 2)]
  simp only [div_pow, truncC]
  rw [← Finset.sum_div, ← mul_div_assoc, ← add_div, ← truncNorm_sq, div_self (by positivity)]

lemma sum_trunc_sq (π : Equiv.Perm (Fin d)) :
    ∑ i, truncWeight d m π i ^ 2 = 1 - 2 * truncC d m ^ 2 := by
  linarith [trunc_normalization (m := m) π]

lemma truncC_sq_le_half (d m : ℕ) : 2 * truncC d m ^ 2 ≤ 1 := by
  have h := trunc_normalization (m := m) (1 : Equiv.Perm (Fin d))
  have : 0 ≤ ∑ i, truncWeight d m (1 : Equiv.Perm (Fin d)) i ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  linarith

/-- `C₁² ≥ 1/(4d²)`. -/
lemma truncC_sq_ge (hd : 2 ≤ d) (hm : 2 * m ≤ d) : 1 / (4 * (d:ℝ) ^ 2) ≤ truncC d m ^ 2 := by
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hν := truncNorm_pos d m
  have hν2 := truncNorm_sq_le (by omega : 0 < d) hm
  have hC := hardC_sq_ge hd
  unfold truncC
  rw [div_pow, le_div_iff₀ (by positivity)]
  calc 1 / (4 * (d:ℝ) ^ 2) * truncNorm d m ^ 2 ≤ 1 / (4 * (d:ℝ) ^ 2) * 2 :=
        mul_le_mul_of_nonneg_left hν2 (by positivity)
    _ = 1 / (2 * (d:ℝ) ^ 2) := by field_simp; ring
    _ ≤ hardC d ^ 2 := hC

/-! ### The explicit target -/

lemma truncRho_pos (hd : 0 < d) : 0 < truncRho d := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  unfold truncRho; positivity

lemma truncRho_le (hd : 0 < d) : truncRho d ≤ 1 / 3 := by
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  unfold truncRho
  apply one_div_le_one_div_of_le (by norm_num)
  nlinarith

/-- The quadratic equation defining `A`. -/
lemma truncA_quadratic (hd : 0 < d) :
    (d:ℝ) / 2 * truncA d m ^ 2
      + (1 - truncRho d) * (∑ i : Fin d, max (hardWeight d i) (raisedWeight d m) / truncNorm d m)
        * truncA d m
      = truncRho d * (1 - truncRho d / 2) * (1 - 2 * truncC d m ^ 2) + truncC d m ^ 2 := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  set B := (1 - truncRho d) * ∑ i : Fin d, max (hardWeight d i) (raisedWeight d m) / truncNorm d m
    with hB
  set c0 := truncRho d * (1 - truncRho d / 2) * (1 - 2 * truncC d m ^ 2) + truncC d m ^ 2 with hc0
  have hρ := truncRho_pos hd
  have hρ1 := truncRho_le hd
  have hc0pos : 0 ≤ c0 := by
    have h1 := truncC_sq_le_half d m
    have : 0 ≤ truncRho d * (1 - truncRho d / 2) * (1 - 2 * truncC d m ^ 2) :=
      mul_nonneg (mul_nonneg hρ.le (by linarith)) (by linarith)
    simp only [hc0]; positivity
  have hs : Real.sqrt (B ^ 2 + 2 * d * c0) ^ 2 = B ^ 2 + 2 * d * c0 :=
    Real.sq_sqrt (by positivity)
  have hA : truncA d m = (Real.sqrt (B ^ 2 + 2 * d * c0) - B) / d := rfl
  rw [hA]
  set s := Real.sqrt (B ^ 2 + 2 * d * c0)
  have key : (d:ℝ) / 2 * ((s - B) / d) ^ 2 + B * ((s - B) / d) = (s ^ 2 - B ^ 2) / (2 * d) := by
    field_simp; ring
  rw [key, hs]; field_simp; ring

lemma truncA_nonneg (hd : 0 < d) : 0 ≤ truncA d m := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  set B := (1 - truncRho d) * ∑ i : Fin d, max (hardWeight d i) (raisedWeight d m) / truncNorm d m
    with hB
  set c0 := truncRho d * (1 - truncRho d / 2) * (1 - 2 * truncC d m ^ 2) + truncC d m ^ 2 with hc0
  have hρ := truncRho_pos hd
  have hρ1 := truncRho_le hd
  have hc0pos : 0 ≤ c0 := by
    have h1 := truncC_sq_le_half d m
    have : 0 ≤ truncRho d * (1 - truncRho d / 2) * (1 - 2 * truncC d m ^ 2) :=
      mul_nonneg (mul_nonneg hρ.le (by linarith)) (by linarith)
    simp only [hc0]; positivity
  have hA : truncA d m = (Real.sqrt (B ^ 2 + 2 * d * c0) - B) / d := rfl
  rw [hA]
  apply div_nonneg _ hd'.le
  have : B ≤ Real.sqrt (B ^ 2 + 2 * d * c0) := by
    apply Real.le_sqrt_of_sq_le
    nlinarith [mul_nonneg hd'.le hc0pos]
  linarith

/-- `A ≥ ρ' W¹`, so that the target is nonnegative. -/
lemma truncA_ge (hd : 0 < d) (hmd : m ≤ d) :
    truncRho d * (hardTopWeight d / truncNorm d m) ≤ truncA d m := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hν := truncNorm_pos d m
  set W := hardTopWeight d / truncNorm d m with hW
  set S := ∑ i : Fin d, max (hardWeight d i) (raisedWeight d m) / truncNorm d m with hS
  set ρ := truncRho d with hρdef
  have hρ := truncRho_pos hd
  have hρ1 := truncRho_le hd
  have hW0 : 0 ≤ W := by
    simp only [hW]; unfold hardTopWeight; have := hardC_pos d; positivity
  have hS0 : 0 ≤ S :=
    Finset.sum_nonneg fun i _ => div_nonneg (le_max_of_le_right (raisedWeight_nonneg d m)) hν.le
  have hSW : S ≤ d * W := by
    have : S ≤ ∑ _i : Fin d, W := Finset.sum_le_sum fun i _ =>
      div_le_div_of_nonneg_right (max_le (hardWeight_le_top d i) (raised_le_top hmd)) hν.le
    simpa using this
  have hW2 : W ^ 2 = 2 * d * truncC d m ^ 2 := by
    simp only [hW, truncC, div_pow, hardTopWeight_sq]; ring
  have hquad := truncA_quadratic (m := m) hd
  have hA0 := truncA_nonneg (m := m) hd
  have hC1 := truncC_sq_le_half d m
  by_contra hlt
  push Not at hlt
  -- the left side of the quadratic at `ρW` is at most `C₁²`
  have hρd : ρ * (d:ℝ) ^ 2 = 1 / 3 := by simp only [hρdef, truncRho]; field_simp
  have hbound : (d:ℝ) / 2 * (ρ * W) ^ 2 + (1 - ρ) * S * (ρ * W) ≤ truncC d m ^ 2 := by
    have h1 : (1 - ρ) * S * (ρ * W) ≤ d * ρ * W ^ 2 := by
      have : (1 - ρ) * S ≤ d * W := by nlinarith
      have := mul_le_mul_of_nonneg_right this (mul_nonneg hρ.le hW0)
      calc (1 - ρ) * S * (ρ * W) ≤ d * W * (ρ * W) := this
        _ = d * ρ * W ^ 2 := by ring
    have h2 : (d:ℝ) / 2 * (ρ * W) ^ 2 ≤ (d:ℝ) / 2 * (ρ * W ^ 2) := by
      have : (ρ * W) ^ 2 = ρ * (ρ * W ^ 2) := by ring
      rw [this]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith [mul_nonneg hρ.le (sq_nonneg W)]
    have h3 : (d:ℝ) / 2 * (ρ * W ^ 2) + d * ρ * W ^ 2
        = 3 / 2 * (ρ * (d:ℝ) ^ 2) * (2 * truncC d m ^ 2) := by
      rw [hW2]; ring
    rw [hρd] at h3
    linarith
  have hstrict : (d:ℝ) / 2 * truncA d m ^ 2 + (1 - ρ) * S * truncA d m
      < (d:ℝ) / 2 * (ρ * W) ^ 2 + (1 - ρ) * S * (ρ * W) := by
    have h1 : truncA d m ^ 2 < (ρ * W) ^ 2 := pow_lt_pow_left₀ hlt hA0 two_ne_zero
    have h2 : (1 - ρ) * S * truncA d m ≤ (1 - ρ) * S * (ρ * W) :=
      mul_le_mul_of_nonneg_left hlt.le (mul_nonneg (by linarith) hS0)
    nlinarith
  rw [hquad] at hstrict
  have : 0 ≤ ρ * (1 - ρ / 2) * (1 - 2 * truncC d m ^ 2) :=
    mul_nonneg (mul_nonneg hρ.le (by linarith)) (by linarith)
  linarith

lemma truncTarget_nonneg (hd : 0 < d) (hmd : m ≤ d) (π : Equiv.Perm (Fin d)) (i : Fin d) :
    0 ≤ truncTarget d m π i := by
  unfold truncTarget
  have h1 := truncA_ge (m := m) hd hmd
  have h2 := mul_le_mul_of_nonneg_left (truncWeight_le_top hmd π i) (truncRho_pos hd).le
  linarith

/-- The boundary equation `½∑u¹² + ∑w¹u¹ = C₁²`. -/
lemma trunc_boundary (hd : 0 < d) (π : Equiv.Perm (Fin d)) :
    1 / 2 * ∑ i, truncTarget d m π i ^ 2 + ∑ i, truncWeight d m π i * truncTarget d m π i
      = truncC d m ^ 2 := by
  have hquad := truncA_quadratic (m := m) hd
  have hS1 : ∑ i, truncWeight d m π i =
      ∑ i : Fin d, max (hardWeight d i) (raisedWeight d m) / truncNorm d m :=
    sum_trunc_perm π (fun x => x)
  have hS2 := sum_trunc_sq (m := m) π
  rw [← hS1] at hquad
  set A := truncA d m
  set ρ := truncRho d
  have e1 : ∑ i, truncTarget d m π i ^ 2
      = d * A ^ 2 - 2 * A * ρ * ∑ i, truncWeight d m π i + ρ ^ 2 * ∑ i, truncWeight d m π i ^ 2 := by
    have : ∀ i, truncTarget d m π i ^ 2 = A ^ 2 - 2 * A * ρ * truncWeight d m π i
        + ρ ^ 2 * truncWeight d m π i ^ 2 := fun i => by simp only [truncTarget, A, ρ]; ring
    rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum,
      ← Finset.mul_sum]
  have e2 : ∑ i, truncWeight d m π i * truncTarget d m π i
      = A * ∑ i, truncWeight d m π i - ρ * ∑ i, truncWeight d m π i ^ 2 := by
    have : ∀ i, truncWeight d m π i * truncTarget d m π i = A * truncWeight d m π i
        - ρ * truncWeight d m π i ^ 2 := fun i => by simp only [truncTarget, A, ρ]; ring
    rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum]
  rw [e1, e2, hS2]
  linarith

/-- The facts about the raised family used by the lifted geometry. -/
theorem trunc_baseFacts (hd : 0 < d) (hmd : m ≤ d) (π : Equiv.Perm (Fin d)) :
    BaseFacts (truncWeight d m π) (truncTarget d m π) (truncC d m) :=
  ⟨truncWeight_nonneg d m π, truncTarget_nonneg hd hmd π, trunc_normalization π,
    trunc_boundary hd π⟩

/-- Stationarity: `M - u¹ᵢ = λ'(u¹ᵢ + w¹ᵢ)` with `λ' = ρ'/(1-ρ')` and `M = A/(1-ρ')`. -/
theorem trunc_stationarity (hd : 0 < d) (π : Equiv.Perm (Fin d)) (i : Fin d) :
    truncA d m / (1 - truncRho d) - truncTarget d m π i
      = truncRho d / (1 - truncRho d) * (truncTarget d m π i + truncWeight d m π i) := by
  have hρ1 := truncRho_le hd
  have hne : (1 - truncRho d) ≠ 0 := by linarith
  unfold truncTarget
  field_simp
  ring

/-! ### The weight of `z` and the largest norm -/

lemma tightCz_pos (d : ℕ) (hm : 0 < m) : 0 < tightCz d m := by
  unfold tightCz
  have := raisedWeight_pos d hm
  have := truncNorm_pos d m
  positivity

lemma tightCz_le_weight (π : Equiv.Perm (Fin d)) (i : Fin d) :
    tightCz d m ≤ Real.sqrt 3 / 2 * truncWeight d m π i := by
  unfold tightCz
  exact mul_le_mul_of_nonneg_left (raised_le_truncWeight d m π i) (by positivity)

/-- `c ≤ 1/2` when at most half of the ranks are raised and `d ≥ 4`. -/
lemma tightCz_le_half (hd : 4 ≤ d) (hm : 2 * m ≤ d) : tightCz d m ≤ 1 / 2 := by
  have hd' : (4:ℝ) ≤ d := by exact_mod_cast hd
  have hm' : (2:ℝ) * m ≤ d := by exact_mod_cast hm
  have hν := one_le_truncNorm d m
  have hr0 := raisedWeight_nonneg d m
  have hC := hardC_sq_le (by omega : 0 < d)
  have hr2 : raisedWeight d m ^ 2 ≤ 1 / 4 := by
    rw [raisedWeight_sq]
    calc hardC d ^ 2 * 2 * m = hardC d ^ 2 * (2 * m) := by ring
      _ ≤ 1 / (d:ℝ) ^ 2 * d := mul_le_mul hC hm' (by positivity) (by positivity)
      _ = 1 / d := by field_simp
      _ ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hd'
  have hr : raisedWeight d m ≤ 1 / 2 := by nlinarith
  have h3 : Real.sqrt 3 / 2 ≤ 1 := by
    have : Real.sqrt 3 ≤ 2 := by
      rw [show (2:ℝ) = Real.sqrt (2 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by norm_num)
    linarith
  unfold tightCz
  calc Real.sqrt 3 / 2 * (raisedWeight d m / truncNorm d m)
      ≤ 1 * (raisedWeight d m / 1) :=
        mul_le_mul h3 (div_le_div_of_nonneg_left hr0 one_pos hν) (by positivity) (by norm_num)
    _ ≤ 1 / 2 := by simpa using hr

lemma tightZeta_nonneg (d m : ℕ) : 0 ≤ tightZeta d m := by
  unfold tightZeta
  have : tightCz d m ≤ Real.sqrt (tightCz d m ^ 2 + 2 * (Real.sqrt 3 / 2) ^ 2 * truncC d m ^ 2) := by
    apply Real.le_sqrt_of_sq_le
    nlinarith [sq_nonneg (Real.sqrt 3 / 2 * truncC d m)]
  linarith

/-- `ζ² + 2cζ = 2a²C₁²`. -/
lemma tightZeta_eq (d : ℕ) (hm : 0 < m) :
    tightZeta d m ^ 2 + 2 * tightCz d m * tightZeta d m
      = 2 * (Real.sqrt 3 / 2) ^ 2 * truncC d m ^ 2 := by
  have hc := (tightCz_pos d hm).le
  have hs := Real.sq_sqrt
    (show 0 ≤ tightCz d m ^ 2 + 2 * (Real.sqrt 3 / 2) ^ 2 * truncC d m ^ 2 by positivity)
  unfold tightZeta
  nlinarith

lemma tightZeta_pos (d : ℕ) (hm : 0 < m) : 0 < tightZeta d m := by
  have h := tightZeta_eq d hm
  have h0 := tightZeta_nonneg d m
  have hC := truncC_pos d m
  rcases h0.lt_or_eq with h' | h'
  · exact h'
  · rw [← h'] at h
    have : 0 < 2 * (Real.sqrt 3 / 2) ^ 2 * truncC d m ^ 2 := by positivity
    nlinarith

/-- `ζ² ≤ 3C₁²/(8m)`: the hidden summand has diameter of order `C₁/√m`. -/
lemma tightZeta_sq_le (d : ℕ) (hm : 0 < m) :
    tightZeta d m ^ 2 ≤ 3 * truncC d m ^ 2 / (8 * m) := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hν := truncNorm_pos d m
  have hC := hardC_pos d
  have hC1 := truncC_pos d m
  have hζ := tightZeta_nonneg d m
  have hc := tightCz_pos d hm
  have heq := tightZeta_eq d hm
  have h3 : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [h3] at heq
  -- `c ζ ≤ (3/4) C₁²`
  have h1 : tightCz d m * tightZeta d m ≤ 3 / 4 * truncC d m ^ 2 := by nlinarith [sq_nonneg (tightZeta d m)]
  -- `c² = (3/4) · 2m · C₁²`
  have hc2 : tightCz d m ^ 2 = 3 / 4 * (2 * m * truncC d m ^ 2) := by
    unfold tightCz truncC
    rw [mul_pow, h3, div_pow, raisedWeight_sq, div_pow]; ring
  have h2 : (tightCz d m * tightZeta d m) ^ 2 ≤ (3 / 4 * truncC d m ^ 2) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h1 2
  rw [mul_pow, hc2] at h2
  rw [le_div_iff₀ (by positivity)]
  have hC1sq : 0 < truncC d m ^ 2 := by positivity
  nlinarith

end Lemmata.LinearOracleStronglyConvex.Proof
