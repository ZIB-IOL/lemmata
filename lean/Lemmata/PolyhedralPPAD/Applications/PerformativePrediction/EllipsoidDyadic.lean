module

public import Lemmata.PolyhedralPPAD.Applications.PerformativePrediction.NonexpRound

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# A dyadic implementation of the rounded central-cut method

Manuscript: Appendix `app:algorithms`, "the rational implementation [GLS88] applies".

Coordinates are taken in an orthonormal basis `b` of `W` (dimension `d`). After each exact
central cut the center and the columns `A'b_j` are rounded down to the grid `2^{-n}ℤ` in the
coordinates of `b`, and the matrix is enlarged by `γ = 1 + 4δ/r`.

* `dyad`, `dyad_sub_le`: coordinatewise rounding, error `≤ d·2^{-n}`;
* `dyadMap`, `dyadMap_sub_le`: columnwise rounding of a linear map, operator error `≤ d²·2^{-n}`;
* `dyRun`, `dyRun_isRoundRun`: the dyadic run is a rounded run once `d² ≤ δ·2^n`, so
  `ell_stop_round` applies to it;
* `dyRun_center_bits`, `dyRun_entry_bits`: for `k ≥ 1` every coordinate of the center is `m/2^n`
  with `|m| ≤ 2^n(‖c‖ + R·11^k)`, and every entry `⟨b_i, A_k b_j⟩` is `γm/2^n` with
  `|m| ≤ 2^n R·11^k`; that is, `n + O(k + log(2 + R + ‖c‖))` bits;
* `dyad_prec_spec`: `n = ⌈log₂(d²/δ)⌉` gives `d² ≤ δ·2^n`;
* `nonexp_count_dyadic`: `lem:nonexp` with inexact cuts run on dyadic data with
  `δ = (ν/16)/(20d(d+1))`: some center among the first `2·ellCount d (D₂+ν) (ν/16)` stops and
  `Πq` has residual at most `ν`.
-/

namespace Lemmata.PolyhedralPPAD.Performative

open Set Metric Module
open scoped RealInnerProductSpace

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
variable {ι : Type*} [Fintype ι]

/-- Round every coordinate (in `b`) down to `2^{-n}ℤ`. -/
noncomputable def dyad (b : OrthonormalBasis ι ℝ W) (n : ℕ) (x : W) : W :=
  ∑ i, ((⌊(2 : ℝ) ^ n * ⟪b i, x⟫⌋ : ℝ) / 2 ^ n) • b i

omit [FiniteDimensional ℝ W] in
lemma inner_dyad (b : OrthonormalBasis ι ℝ W) (n : ℕ) (x : W) (i : ι) :
    ⟪b i, dyad b n x⟫ = (⌊(2 : ℝ) ^ n * ⟪b i, x⟫⌋ : ℝ) / 2 ^ n := by
  classical
  simp only [dyad, inner_sum, inner_smul_right, orthonormal_iff_ite.1 b.orthonormal]
  simp

omit [FiniteDimensional ℝ W] in
lemma floor_err (n : ℕ) (t : ℝ) : |(⌊(2 : ℝ) ^ n * t⌋ : ℝ) / 2 ^ n - t| ≤ 1 / 2 ^ n := by
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have h1 := Int.floor_le ((2 : ℝ) ^ n * t)
  have h3 := Int.lt_floor_add_one ((2 : ℝ) ^ n * t)
  have e : (⌊(2 : ℝ) ^ n * t⌋ : ℝ) / 2 ^ n - t = ((⌊(2 : ℝ) ^ n * t⌋ : ℝ) - 2 ^ n * t) / 2 ^ n := by
    field_simp
  rw [e, abs_div, abs_of_pos h2]
  gcongr
  rw [abs_le]; constructor <;> linarith

omit [FiniteDimensional ℝ W] in
/-- `‖dyad x − x‖ ≤ d·2^{-n}`. -/
lemma dyad_sub_le (b : OrthonormalBasis ι ℝ W) (n : ℕ) (x : W) :
    ‖dyad b n x - x‖ ≤ Fintype.card ι / 2 ^ n := by
  have e : dyad b n x - x
      = ∑ i, ((⌊(2 : ℝ) ^ n * ⟪b i, x⟫⌋ : ℝ) / 2 ^ n - ⟪b i, x⟫) • b i := by
    have hx : x = ∑ i, ⟪b i, x⟫ • b i := (b.sum_repr' x).symm
    conv_lhs => enter [2]; rw [hx]
    rw [dyad, ← Finset.sum_sub_distrib]
    simp only [sub_smul]
  rw [e]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i, ‖((⌊(2 : ℝ) ^ n * ⟪b i, x⟫⌋ : ℝ) / 2 ^ n - ⟪b i, x⟫) • b i‖
      ≤ ∑ _i : ι, 1 / (2 : ℝ) ^ n := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_smul, b.orthonormal.1 i, mul_one, Real.norm_eq_abs]
        exact floor_err n _
    _ = Fintype.card ι / 2 ^ n := by simp [div_eq_mul_inv]

/-- Round the columns `A b_j` of a linear map. -/
noncomputable def dyadMap (b : OrthonormalBasis ι ℝ W) (n : ℕ) (A : W →L[ℝ] W) : W →L[ℝ] W :=
  ∑ j, (innerSL ℝ (b j)).smulRight (dyad b n (A (b j)))

omit [FiniteDimensional ℝ W] in
lemma dyadMap_apply (b : OrthonormalBasis ι ℝ W) (n : ℕ) (A : W →L[ℝ] W) (v : W) :
    dyadMap b n A v = ∑ j, ⟪b j, v⟫ • dyad b n (A (b j)) := by
  simp [dyadMap]

omit [FiniteDimensional ℝ W] in
lemma sum_abs_inner_le (b : OrthonormalBasis ι ℝ W) (v : W) :
    ∑ j, |⟪b j, v⟫| ≤ Fintype.card ι * ‖v‖ := by
  calc ∑ j, |⟪b j, v⟫| ≤ ∑ _j : ι, ‖v‖ := Finset.sum_le_sum fun j _ =>
        (abs_real_inner_le_norm _ _).trans (by rw [b.orthonormal.1 j, one_mul])
    _ = Fintype.card ι * ‖v‖ := by simp

omit [FiniteDimensional ℝ W] in
/-- `‖dyadMap A − A‖ ≤ d²·2^{-n}`. -/
lemma dyadMap_sub_le (b : OrthonormalBasis ι ℝ W) (n : ℕ) (A : W →L[ℝ] W) :
    ‖dyadMap b n A - A‖ ≤ (Fintype.card ι : ℝ) ^ 2 / 2 ^ n := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  have e : (dyadMap b n A - A) v = ∑ j, ⟪b j, v⟫ • (dyad b n (A (b j)) - A (b j)) := by
    rw [ContinuousLinearMap.sub_apply, dyadMap_apply]
    conv_lhs => rw [show A v = A (∑ j, ⟪b j, v⟫ • b j) by rw [b.sum_repr' v]]
    rw [map_sum, ← Finset.sum_sub_distrib]
    simp only [map_smul, smul_sub]
  rw [e]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ j, ‖⟪b j, v⟫ • (dyad b n (A (b j)) - A (b j))‖
      ≤ ∑ j, |⟪b j, v⟫| * (Fintype.card ι / 2 ^ n) := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (dyad_sub_le b n _) (abs_nonneg _)
    _ = (∑ j, |⟪b j, v⟫|) * (Fintype.card ι / 2 ^ n) := by rw [Finset.sum_mul]
    _ ≤ (Fintype.card ι * ‖v‖) * (Fintype.card ι / 2 ^ n) :=
        mul_le_mul_of_nonneg_right (sum_abs_inner_le b v) (by positivity)
    _ = (Fintype.card ι : ℝ) ^ 2 / 2 ^ n * ‖v‖ := by ring

omit [FiniteDimensional ℝ W] in
lemma inner_dyadMap (b : OrthonormalBasis ι ℝ W) (n : ℕ) (A : W →L[ℝ] W) (i j : ι) :
    ⟪b i, dyadMap b n A (b j)⟫ = (⌊(2 : ℝ) ^ n * ⟪b i, A (b j)⟫⌋ : ℝ) / 2 ^ n := by
  classical
  rw [dyadMap_apply]
  simp only [orthonormal_iff_ite.1 b.orthonormal, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  exact inner_dyad b n _ i

/-- **The dyadic run**: exact central cut, then rounding of the center and of the columns to
`2^{-n}ℤ` in the basis `b`, then enlargement by `γ = 1 + 4δ/r`. -/
noncomputable def dyRun (b : OrthonormalBasis ι ℝ W) (n : ℕ) (g : W → W) (c : W) (R r δ : ℝ) :
    ℕ → W × (W →L[ℝ] W)
  | 0 => (c, R • ContinuousLinearMap.id ℝ W)
  | k + 1 =>
    (dyad b n (cutStep (dyRun b n g c R r δ k) (g (dyRun b n g c R r δ k).1)).1,
      (1 + 4 * δ / r) • dyadMap b n (cutStep (dyRun b n g c R r δ k) (g (dyRun b n g c R r δ k).1)).2)

/-- The dyadic run is a rounded run when `d² ≤ δ·2^n`. -/
theorem dyRun_isRoundRun (b : OrthonormalBasis ι ℝ W) {n : ℕ} (g : W → W) (c : W)
    (R r : ℝ) {δ : ℝ} (hn : (Fintype.card ι : ℝ) ^ 2 ≤ δ * 2 ^ n) :
    IsRoundRun g c R r δ (dyRun b n g c R r δ) := by
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have hδ : (Fintype.card ι : ℝ) ^ 2 / 2 ^ n ≤ δ := by rw [div_le_iff₀ h2]; exact hn
  have hd : (Fintype.card ι : ℝ) / 2 ^ n ≤ δ := by
    refine le_trans ?_ hδ
    gcongr
    rcases Nat.eq_zero_or_pos (Fintype.card ι) with h | h
    · simp [h]
    · have : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast h
      nlinarith
  refine ⟨rfl, fun k => ⟨_, _, (dyad_sub_le b n _).trans hd,
    (dyadMap_sub_le b n _).trans hδ, rfl⟩⟩

/-- **Bit sizes of the centers.** -/
theorem dyRun_center_bits (hd : 0 < finrank ℝ W) (b : OrthonormalBasis ι ℝ W) {n : ℕ}
    {g : W → W} {c : W} {R r δ : ℝ} (hR : 0 ≤ R) (hr : 0 < r) (hδ : 0 ≤ δ) (hδr : δ ≤ r / 8)
    (hδR : δ ≤ R) (hn : (Fintype.card ι : ℝ) ^ 2 ≤ δ * 2 ^ n) (k : ℕ) (i : ι) :
    ∃ m : ℤ, ⟪b i, (dyRun b n g c R r δ (k + 1)).1⟫ = m / 2 ^ n ∧
      |(m : ℝ)| ≤ 2 ^ n * (‖c‖ + R * 11 ^ (k + 1)) := by
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  refine ⟨⌊(2 : ℝ) ^ n * ⟪b i, (cutStep (dyRun b n g c R r δ k)
    (g (dyRun b n g c R r δ k).1)).1⟫⌋, inner_dyad b n _ i, ?_⟩
  have hp := dyRun_isRoundRun b g c R r hn
  have hb := (roundRun_norm_le hd hR hr hδ hδr hδR hp (k + 1)).2
  have hx : |⟪b i, (dyRun b n g c R r δ (k + 1)).1⟫| ≤ ‖c‖ + R * 11 ^ (k + 1) := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [b.orthonormal.1 i, one_mul]
    have := norm_le_insert' (dyRun b n g c R r δ (k + 1)).1 c
    linarith
  have hdef : (dyRun b n g c R r δ (k + 1)).1 = dyad b n (cutStep (dyRun b n g c R r δ k)
      (g (dyRun b n g c R r δ k).1)).1 := rfl
  rw [hdef, inner_dyad, abs_div, abs_of_pos h2, div_le_iff₀ h2] at hx
  linarith

/-- **Bit sizes of the matrix entries.** -/
theorem dyRun_entry_bits (hd : 0 < finrank ℝ W) (b : OrthonormalBasis ι ℝ W) {n : ℕ}
    {g : W → W} {c : W} {R r δ : ℝ} (hR : 0 ≤ R) (hr : 0 < r) (hδ : 0 ≤ δ) (hδr : δ ≤ r / 8)
    (hδR : δ ≤ R) (hn : (Fintype.card ι : ℝ) ^ 2 ≤ δ * 2 ^ n) (k : ℕ) (i j : ι) :
    ∃ m : ℤ, ⟪b i, (dyRun b n g c R r δ (k + 1)).2 (b j)⟫ = (1 + 4 * δ / r) * (m / 2 ^ n) ∧
      |(m : ℝ)| ≤ 2 ^ n * (R * 11 ^ (k + 1)) := by
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have hγ : 1 ≤ 1 + 4 * δ / r := by have : 0 ≤ 4 * δ / r := by positivity
                                    linarith
  set A := (cutStep (dyRun b n g c R r δ k) (g (dyRun b n g c R r δ k).1)).2
  refine ⟨⌊(2 : ℝ) ^ n * ⟪b i, A (b j)⟫⌋, ?_, ?_⟩
  · change ⟪b i, ((1 + 4 * δ / r) • dyadMap b n A) (b j)⟫ = _
    rw [ContinuousLinearMap.smul_apply, inner_smul_right, inner_dyadMap]
  · have hp := dyRun_isRoundRun b g c R r hn
    have hb := (roundRun_norm_le hd hR hr hδ hδr hδR hp (k + 1)).1
    have hx : |⟪b i, (dyRun b n g c R r δ (k + 1)).2 (b j)⟫| ≤ R * 11 ^ (k + 1) := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [b.orthonormal.1 i, one_mul]
      refine ((dyRun b n g c R r δ (k + 1)).2.le_opNorm _).trans ?_
      rw [b.orthonormal.1 j, mul_one]; exact hb
    change |⟪b i, ((1 + 4 * δ / r) • dyadMap b n A) (b j)⟫| ≤ _ at hx
    rw [ContinuousLinearMap.smul_apply, inner_smul_right, inner_dyadMap, abs_mul,
      abs_of_pos (by linarith), abs_div, abs_of_pos h2] at hx
    have hm : |((⌊(2 : ℝ) ^ n * ⟪b i, A (b j)⟫⌋ : ℤ) : ℝ)| / 2 ^ n ≤ R * 11 ^ (k + 1) := by
      have h0 : 0 ≤ |((⌊(2 : ℝ) ^ n * ⟪b i, A (b j)⟫⌋ : ℤ) : ℝ)| / 2 ^ n := by positivity
      nlinarith
    rw [div_le_iff₀ h2] at hm; linarith

/-- `n = ⌈log₂(d²/δ)⌉` gives `d² ≤ δ·2^n`. -/
lemma dyad_prec_spec (d : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    (d : ℝ) ^ 2 ≤ δ * 2 ^ (⌈Real.logb 2 ((d : ℝ) ^ 2 / δ)⌉₊) := by
  rcases Nat.eq_zero_or_pos d with h | h
  · subst h; simp; positivity
  have hx : 0 < (d : ℝ) ^ 2 / δ := by positivity
  have h1 : (d : ℝ) ^ 2 / δ ≤ 2 ^ (⌈Real.logb 2 ((d : ℝ) ^ 2 / δ)⌉₊) := by
    calc (d : ℝ) ^ 2 / δ = (2 : ℝ) ^ (Real.logb 2 ((d : ℝ) ^ 2 / δ)) :=
          (Real.rpow_logb (by norm_num) (by norm_num) hx).symm
      _ ≤ (2 : ℝ) ^ ((⌈Real.logb 2 ((d : ℝ) ^ 2 / δ)⌉₊ : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
      _ = 2 ^ (⌈Real.logb 2 ((d : ℝ) ^ 2 / δ)⌉₊) := Real.rpow_natCast _ _
  rw [div_le_iff₀ hδ] at h1
  linarith

/-- **`lem:nonexp` on dyadic data.** Inexact cuts, the dyadic run with
`δ = (ν/16)/(20d(d+1))` and `d² ≤ δ·2^n`: within `2·ellCount d (D₂+ν) (ν/16)` steps a center
passes the test `‖ṽ(q)‖ ≤ 3ν/4`, and `Πq` has residual at most `ν`. The data stored after
`k ≥ 1` steps are dyadic with the bounds `dyRun_center_bits`, `dyRun_entry_bits`. -/
theorem nonexp_count_dyadic (hd : 0 < finrank ℝ W) (b : OrthonormalBasis ι ℝ W)
    (hcard : Fintype.card ι = finrank ℝ W) {X : Set W} (hcpt : IsCompact X)
    (hX : Convex ℝ X) {P : W → W} (hP : ∀ a, P a ∈ X ∧ ∀ w ∈ X, ⟪a - P a, w - P a⟫ ≤ 0)
    {c : W} {D₂ : ℝ} (hD : ∀ x ∈ X, ‖x - c‖ ≤ D₂) {S : W → W} (hS : MapsTo S X X)
    (hnx : ∀ x ∈ X, ∀ y ∈ X, ‖S x - S y‖ ≤ ‖x - y‖) {ν : ℝ} (hν : 0 < ν) {vt : W → W}
    (hacc : ∀ q, ‖vt q - (q - S (P q))‖ ≤ ν ^ 2 / (128 * (ν + ‖q - c‖ + D₂))) {n : ℕ}
    (hn : (finrank ℝ W : ℝ) ^ 2
      ≤ ν / 16 / (20 * finrank ℝ W * (finrank ℝ W + 1)) * 2 ^ n) :
    ∃ k < ellCount (finrank ℝ W) (D₂ + ν) (ν / 16) * 2,
      ‖vt (dyRun b n vt c (D₂ + ν) (ν / 16) (ν / 16 / (20 * finrank ℝ W * (finrank ℝ W + 1)))
          k).1‖ ≤ 3 * ν / 4 ∧
      ‖S (P (dyRun b n vt c (D₂ + ν) (ν / 16) (ν / 16 / (20 * finrank ℝ W * (finrank ℝ W + 1)))
          k).1) - P (dyRun b n vt c (D₂ + ν) (ν / 16)
            (ν / 16 / (20 * finrank ℝ W * (finrank ℝ W + 1))) k).1‖ ≤ ν := by
  have hp := dyRun_isRoundRun b vt c (D₂ + ν) (ν / 16) (n := n)
    (δ := ν / 16 / (20 * finrank ℝ W * (finrank ℝ W + 1))) (by rw [hcard]; exact hn)
  exact nonexp_count_round hd hcpt hX hP hD hS hnx hν hacc (by positivity) le_rfl hp

end Lemmata.PolyhedralPPAD.Performative
