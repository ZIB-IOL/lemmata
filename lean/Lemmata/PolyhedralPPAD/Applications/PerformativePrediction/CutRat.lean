module

public import Lemmata.PolyhedralPPAD.Applications.PerformativePrediction.EllipsoidDyadic

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The central cut in exact rational arithmetic

Manuscript: Appendix `app:algorithms`, "the rational implementation [GLS88] applies".

This file costs the arithmetic of one central cut. The center and matrix are stored as rational
coordinates in an orthonormal basis `b`. One step uses only `+`, `−`, `·`, division, `⌊·⌋`
and the integer square root `Nat.sqrt`, all on rationals.

* `qsqrt T L q`: `Nat.sqrt ⌊q·4^{T+L}⌋ / 2^{T+L}`, relative error `2^{-T}` when `q = 0` or
  `4^L q ≥ 1` (`qsqrt_err`). For entries in `2^{-n}ℤ` and oracle answers in `2^{-m}ℤ`,
  `L = n + m` works (`sumsq_dyadic`, `qRun_mat_dyadic`), so no gcd is needed;
* `apxStep`, `apx_close`: a central cut with any normalization `s` and any `β̃` of relative
  error `ε ≤ 1/2` is within `2ε‖A‖` (center) and `28ε‖A‖` (matrix) of the exact cut;
* `qStep`, `qRun`: the rational step. The precision is chosen from the data:
  `T = T₀ + size⌈2^nΣ|M_ij|⌉`, so that `2^{-T}‖A‖ ≤ 2^{-T₀}`. The output is rounded down to
  `2^{-n}ℤ` with the enlargement `γ` folded in before rounding;
* `toW`, `toL`: the interpretation of rational coordinates in `W`; `qStep_eq` identifies the
  interpreted rational step with the rounded approximate cut;
* `qRun_isRoundRun`: for `28·2^{-T₀} + d²2^{-n} ≤ δ` the interpreted rational run is a rounded
  run, so `ell_stop_round` and `roundRun_norm_le` apply to it;
* `nonexp_count_rat`: `lem:nonexp` with the rational run and a rational oracle;
* `qRun_bits`: stored numbers are `m/2^n` with `|m| ≤ 2^n(‖c‖ + R·11^{k+1})`;
* `qRun_prec_le`: the square-root precision is `≤ T₀ + size⌈2^n d²R·11^k⌉`.

Not yet costed: the bit-stack (`Complexity/BitCode`) programs for these rational operations,
the evaluation of `A_x(u)`, and the projection onto the polytope.
-/

namespace Lemmata.PolyhedralPPAD.Performative

open Set Metric Module
open scoped RealInnerProductSpace

/-! ### Rational square roots -/

/-- `√q` to relative error `2^{-T}` when `q = 0` or `q ≥ 4^{-L}`, by the integer square
root at scale `2^{T+L}`. -/
def qsqrt (T L : ℕ) (q : ℚ) : ℚ :=
  if q ≤ 0 then 0 else (Nat.sqrt ⌊q * 4 ^ (T + L)⌋₊ : ℚ) / 2 ^ (T + L)

lemma qsqrt_abs_err {q : ℚ} (hq : 0 ≤ q) (t : ℕ) :
    |((((Nat.sqrt ⌊q * 4 ^ t⌋₊ : ℚ) / 2 ^ t : ℚ)) : ℝ) - Real.sqrt q| ≤ 1 / 2 ^ t := by
  set N := ⌊q * 4 ^ t⌋₊
  set s := Nat.sqrt N
  have h4 : (0 : ℚ) ≤ q * 4 ^ t := by positivity
  have hN1 : (N : ℚ) ≤ q * 4 ^ t := Nat.floor_le h4
  have hN2 : q * 4 ^ t < N + 1 := Nat.lt_floor_add_one _
  have hs1 : s * s ≤ N := Nat.sqrt_le N
  have hs2 : N < (s + 1) * (s + 1) := Nat.lt_succ_sqrt N
  have hN1' : (N : ℝ) ≤ (q : ℝ) * 4 ^ t := by exact_mod_cast hN1
  have hN2' : (q : ℝ) * 4 ^ t < N + 1 := by exact_mod_cast hN2
  have hs1' : (s : ℝ) * s ≤ N := by exact_mod_cast hs1
  have hs2' : (N : ℝ) + 1 ≤ (s + 1) * (s + 1) := by exact_mod_cast hs2
  have h2 : (0 : ℝ) < 2 ^ t := by positivity
  have hq' : (0 : ℝ) ≤ q := by exact_mod_cast hq
  have e4 : Real.sqrt ((q : ℝ) * 4 ^ t) = 2 ^ t * Real.sqrt q := by
    rw [Real.sqrt_mul' _ (by positivity), show (4 : ℝ) ^ t = (2 ^ t) ^ 2 by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num, Real.sqrt_sq h2.le, mul_comm]
  have hlo : (s : ℝ) ≤ 2 ^ t * Real.sqrt q := by
    rw [← e4]; exact Real.le_sqrt_of_sq_le (by nlinarith)
  have hhi : 2 ^ t * Real.sqrt q < s + 1 := by
    rw [← e4, Real.sqrt_lt' (by positivity)]; nlinarith
  push_cast
  rw [show (s : ℝ) / 2 ^ t - Real.sqrt q = ((s : ℝ) - 2 ^ t * Real.sqrt q) / 2 ^ t by
    field_simp, abs_div, abs_of_pos h2]
  gcongr
  rw [abs_le]; constructor <;> linarith

/-- **Relative error of `qsqrt`**: `|qsqrt T L q − √q| ≤ 2^{-T}√q` for `q = 0` or
`4^L q ≥ 1`. -/
theorem qsqrt_err (T L : ℕ) {q : ℚ} (hq : 0 ≤ q) (hL : q = 0 ∨ 1 ≤ q * 4 ^ L) :
    |(qsqrt T L q : ℝ) - Real.sqrt q| ≤ Real.sqrt q / 2 ^ T := by
  rcases eq_or_lt_of_le hq with h | h
  · subst h; simp [qsqrt]
  have hq' : ¬ q ≤ 0 := not_le.2 h
  simp only [qsqrt, hq', ite_false]
  refine (qsqrt_abs_err hq _).trans ?_
  have hL1 : (1 : ℝ) ≤ q * 4 ^ L := by
    rcases hL with h0 | h1
    · exact absurd h0 h.ne'
    · exact_mod_cast h1
  have hL : 1 / (2 : ℝ) ^ L ≤ Real.sqrt q := by
    have hq1 : 1 / ((2 : ℝ) ^ L) ^ 2 ≤ q := by
      rw [← pow_mul, mul_comm, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num,
        div_le_iff₀ (by positivity)]
      exact hL1
    rw [show (1 : ℝ) / 2 ^ L = Real.sqrt (1 / ((2 : ℝ) ^ L) ^ 2) by
      rw [Real.sqrt_div' _ (by positivity), Real.sqrt_one, Real.sqrt_sq (by positivity)]]
    exact Real.sqrt_le_sqrt hq1
  rw [pow_add, show (1 : ℝ) / (2 ^ T * 2 ^ L) = (1 / 2 ^ L) / 2 ^ T by field_simp]
  gcongr

/-! ### An approximate central cut -/

section Apx

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- `β̃ I + (α − β̃) w̃w̃*`: the cut matrix with an approximate `β`. -/
noncomputable def apxM (d : ℕ) (β : ℝ) (w : W) : W →L[ℝ] W :=
  β • ContinuousLinearMap.id ℝ W + (cα d - β) • (innerSL ℝ w).smulRight w

omit [FiniteDimensional ℝ W] in
lemma apxM_apply (d : ℕ) (β : ℝ) (w u : W) :
    apxM d β w u = β • u + ((cα d - β) * ⟪w, u⟫) • w := by
  simp [apxM, mul_smul]

/-- **The approximate cut**: the normal `A*g` is divided by any `s` in place of `‖A*g‖`, and
`β` is replaced by any `β̃`. -/
noncomputable def apxStep (p : W × (W →L[ℝ] W)) (g : W) (s β : ℝ) : W × (W →L[ℝ] W) :=
  (p.1 - (1 / ((finrank ℝ W : ℝ) + 1)) • p.2 (s⁻¹ • ContinuousLinearMap.adjoint p.2 g),
    p.2.comp (apxM (finrank ℝ W) β (s⁻¹ • ContinuousLinearMap.adjoint p.2 g)))

omit [FiniteDimensional ℝ W] in
/-- Normalizing by `s` of relative error `ε ≤ 1/2` moves the unit normal by at most `2ε`. -/
lemma dir_err {h : W} {s ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2) (hs : |s - ‖h‖| ≤ ε * ‖h‖) :
    ‖s⁻¹ • h - ‖h‖⁻¹ • h‖ ≤ 2 * ε := by
  rcases eq_or_ne h 0 with rfl | hh
  · simp; linarith
  have hn : 0 < ‖h‖ := norm_pos_iff.2 hh
  have hs' := abs_le.1 hs
  have hsp : ‖h‖ / 2 ≤ s := by nlinarith
  have hs0 : 0 < s := by linarith
  rw [← sub_smul, norm_smul, Real.norm_eq_abs,
    show s⁻¹ - ‖h‖⁻¹ = (‖h‖ - s) / (s * ‖h‖) by field_simp, abs_div,
    abs_of_pos (mul_pos hs0 hn), abs_sub_comm, div_mul_eq_mul_div, mul_div_mul_right _ _ hn.ne',
    div_le_iff₀ hs0]
  nlinarith

omit [FiniteDimensional ℝ W] in
/-- `‖M̃ − M_w‖ ≤ 28ε` when `‖w̃ − w‖ ≤ 2ε`, `|β̃ − β| ≤ 2ε`, `‖w‖ ≤ 1`, `ε ≤ 1/2`. -/
lemma apxM_sub_le {d : ℕ} (hd : 1 ≤ d) {w w' : W} {β' ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2)
    (hw : ‖w‖ ≤ 1) (hww : ‖w' - w‖ ≤ 2 * ε) (hβ : |β' - cβ d| ≤ 2 * ε) :
    ‖apxM d β' w' - cutM d w‖ ≤ 28 * ε := by
  obtain ⟨hβ0, hβ2⟩ := cbeta_le_two hd
  have hα0 : 0 ≤ cα d := by unfold cα; positivity
  have hα1 : cα d ≤ 1 := by unfold cα; rw [div_le_one (by positivity)]; linarith
  have hw' : ‖w'‖ ≤ 2 := by
    have := norm_le_insert' w' w
    linarith
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
  have e : (apxM d β' w' - cutM d w) u = (β' - cβ d) • (u - ⟪w', u⟫ • w')
      + (cα d - cβ d) • (⟪w' - w, u⟫ • w' + ⟪w, u⟫ • (w' - w)) := by
    rw [sub_apply, apxM_apply, cutM_apply, inner_sub_left]
    simp only [smul_sub, sub_smul, smul_add, mul_smul]
    abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  have h1 : ‖u - ⟪w', u⟫ • w'‖ ≤ 5 * ‖u‖ := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    have := abs_real_inner_le_norm w' u
    have : |⟪w', u⟫| * ‖w'‖ ≤ (‖w'‖ * ‖u‖) * ‖w'‖ :=
      mul_le_mul_of_nonneg_right this (norm_nonneg _)
    have h4 : ‖w'‖ * ‖w'‖ ≤ 4 := by nlinarith [norm_nonneg w']
    have : ‖w'‖ * ‖u‖ * ‖w'‖ ≤ 4 * ‖u‖ := by
      rw [mul_right_comm]; exact mul_le_mul_of_nonneg_right h4 (norm_nonneg _)
    linarith
  have h2 : ‖⟪w' - w, u⟫ • w' + ⟪w, u⟫ • (w' - w)‖ ≤ 6 * ε * ‖u‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    have a1 := abs_real_inner_le_norm (w' - w) u
    have a2 := abs_real_inner_le_norm w u
    have b1 : |⟪w' - w, u⟫| * ‖w'‖ ≤ (2 * ε * ‖u‖) * 2 :=
      mul_le_mul (a1.trans (mul_le_mul_of_nonneg_right hww (norm_nonneg _))) hw'
        (norm_nonneg _) (by positivity)
    have b2 : |⟪w, u⟫| * ‖w' - w‖ ≤ ‖u‖ * (2 * ε) :=
      mul_le_mul (a2.trans (by nlinarith [norm_nonneg u])) hww (norm_nonneg _) (norm_nonneg _)
    nlinarith
  have h3 : |cα d - cβ d| ≤ 3 := by rw [abs_le]; constructor <;> linarith
  have c1 : |β' - cβ d| * ‖u - ⟪w', u⟫ • w'‖ ≤ 2 * ε * (5 * ‖u‖) :=
    mul_le_mul hβ h1 (norm_nonneg _) (by positivity)
  have c2 : |cα d - cβ d| * ‖⟪w' - w, u⟫ • w' + ⟪w, u⟫ • (w' - w)‖ ≤ 3 * (6 * ε * ‖u‖) :=
    mul_le_mul h3 h2 (norm_nonneg _) (by norm_num)
  nlinarith

/-- **Error of the approximate cut.** If `|s − ‖A*g‖| ≤ ε‖A*g‖` and `|β̃ − β| ≤ εβ` with
`0 ≤ ε ≤ 1/2`, the approximate cut is within `2ε‖A‖` (center) and `28ε‖A‖` (matrix) of the
exact central cut. -/
theorem apx_close (hd : 0 < finrank ℝ W) (p : W × (W →L[ℝ] W)) (g : W) {s β' ε : ℝ}
    (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2)
    (hs : |s - ‖ContinuousLinearMap.adjoint p.2 g‖| ≤ ε * ‖ContinuousLinearMap.adjoint p.2 g‖)
    (hβ : |β' - cβ (finrank ℝ W)| ≤ ε * cβ (finrank ℝ W)) :
    ‖(apxStep p g s β').1 - (cutStep p g).1‖ ≤ 2 * ε * ‖p.2‖ ∧
      ‖(apxStep p g s β').2 - (cutStep p g).2‖ ≤ 28 * ε * ‖p.2‖ := by
  set h := ContinuousLinearMap.adjoint p.2 g
  have hdir : ‖s⁻¹ • h - cutDir p.2 g‖ ≤ 2 * ε := dir_err hε0 hε hs
  have hβ2 : |β' - cβ (finrank ℝ W)| ≤ 2 * ε := by
    have := (cbeta_le_two (d := finrank ℝ W) hd).2
    nlinarith [abs_nonneg (β' - cβ (finrank ℝ W))]
  constructor
  · change ‖(p.1 - (1 / ((finrank ℝ W : ℝ) + 1)) • p.2 (s⁻¹ • h))
      - (p.1 - (1 / ((finrank ℝ W : ℝ) + 1)) • p.2 (cutDir p.2 g))‖ ≤ _
    rw [sub_sub_sub_cancel_left, ← smul_sub, ← map_sub, norm_smul]
    have h1 : ‖(1 / ((finrank ℝ W : ℝ) + 1))‖ ≤ 1 := by
      rw [Real.norm_of_nonneg (by positivity), div_le_one (by positivity)]; linarith
    have h2 : ‖p.2 (cutDir p.2 g - s⁻¹ • h)‖ ≤ ‖p.2‖ * (2 * ε) :=
      (p.2.le_opNorm _).trans (mul_le_mul_of_nonneg_left (by rwa [norm_sub_rev]) (norm_nonneg _))
    calc _ ≤ 1 * (‖p.2‖ * (2 * ε)) := mul_le_mul h1 h2 (norm_nonneg _) (by norm_num)
      _ = 2 * ε * ‖p.2‖ := by ring
  · change ‖p.2.comp (apxM (finrank ℝ W) β' (s⁻¹ • h))
      - p.2.comp (cutM (finrank ℝ W) (cutDir p.2 g))‖ ≤ _
    rw [← ContinuousLinearMap.comp_sub]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have := apxM_sub_le hd hε0 hε (norm_cutDir_le p.2 g) hdir hβ2
    calc _ ≤ ‖p.2‖ * (28 * ε) := mul_le_mul_of_nonneg_left this (norm_nonneg _)
      _ = 28 * ε * ‖p.2‖ := by ring

end Apx

/-! ### Rational coordinates -/

section Rat

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
variable {ι : Type*} [Fintype ι]

/-- The vector with rational coordinates `x` in the basis `b`. -/
noncomputable def toW (b : OrthonormalBasis ι ℝ W) (x : ι → ℚ) : W := ∑ i, (x i : ℝ) • b i

/-- The linear map with rational matrix `M` (entries `⟨b_i, A b_j⟩ = M i j`). -/
noncomputable def toL (b : OrthonormalBasis ι ℝ W) (M : ι → ι → ℚ) : W →L[ℝ] W :=
  ∑ j, (innerSL ℝ (b j)).smulRight (toW b (fun i => M i j))

omit [FiniteDimensional ℝ W] in
lemma inner_toW (b : OrthonormalBasis ι ℝ W) (x : ι → ℚ) (i : ι) : ⟪b i, toW b x⟫ = x i := by
  classical
  simp only [toW, inner_sum, inner_smul_right, orthonormal_iff_ite.1 b.orthonormal]
  simp

omit [FiniteDimensional ℝ W] in
lemma eq_toW (b : OrthonormalBasis ι ℝ W) {v : W} {x : ι → ℚ} (h : ∀ i, ⟪b i, v⟫ = x i) :
    v = toW b x := by
  rw [← b.sum_repr' v]
  simp [toW, h]

omit [FiniteDimensional ℝ W] in
lemma inner_toW_toW (b : OrthonormalBasis ι ℝ W) (x y : ι → ℚ) :
    ⟪toW b x, toW b y⟫ = ∑ i, (x i : ℝ) * y i := by
  rw [toW, sum_inner]
  simp only [inner_smul_left, inner_toW]
  simp

omit [FiniteDimensional ℝ W] in
lemma norm_toW_sq (b : OrthonormalBasis ι ℝ W) (x : ι → ℚ) :
    ‖toW b x‖ ^ 2 = ((∑ i, x i ^ 2 : ℚ) : ℝ) := by
  rw [← real_inner_self_eq_norm_sq, inner_toW_toW]
  push_cast; simp [sq]

omit [FiniteDimensional ℝ W] in
lemma norm_toW_le (b : OrthonormalBasis ι ℝ W) (x : ι → ℚ) :
    ‖toW b x‖ ≤ ∑ i, |(x i : ℝ)| := by
  refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
  rw [norm_smul, b.orthonormal.1 i, mul_one, Real.norm_eq_abs]

omit [FiniteDimensional ℝ W] in
lemma toL_apply (b : OrthonormalBasis ι ℝ W) (M : ι → ι → ℚ) (v : W) :
    toL b M v = ∑ j, ⟪b j, v⟫ • toW b (fun i => M i j) := by
  simp [toL]

omit [FiniteDimensional ℝ W] in
lemma toL_basis (b : OrthonormalBasis ι ℝ W) (M : ι → ι → ℚ) (j : ι) :
    toL b M (b j) = toW b (fun i => M i j) := by
  classical
  rw [toL_apply]
  simp only [orthonormal_iff_ite.1 b.orthonormal, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

omit [FiniteDimensional ℝ W] in
lemma inner_toL (b : OrthonormalBasis ι ℝ W) (M : ι → ι → ℚ) (i j : ι) :
    ⟪b i, toL b M (b j)⟫ = M i j := by
  rw [toL_basis, inner_toW]

omit [FiniteDimensional ℝ W] in
lemma toL_toW (b : OrthonormalBasis ι ℝ W) (M : ι → ι → ℚ) (w : ι → ℚ) :
    toL b M (toW b w) = toW b (fun i => ∑ j, M i j * w j) := by
  refine eq_toW b fun i => ?_
  rw [toL_apply, inner_sum]
  simp only [inner_smul_right, inner_toW]
  push_cast
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

omit [FiniteDimensional ℝ W] in
/-- Two continuous linear maps with the same matrix in `b` are equal. -/
lemma eq_toL (b : OrthonormalBasis ι ℝ W) {A : W →L[ℝ] W} {M : ι → ι → ℚ}
    (h : ∀ i j, ⟪b i, A (b j)⟫ = M i j) : A = toL b M := by
  refine ContinuousLinearMap.coe_injective (b.toBasis.ext fun j => ?_)
  simp only [OrthonormalBasis.coe_toBasis, ContinuousLinearMap.coe_coe]
  rw [toL_basis]
  exact eq_toW b fun i => h i j

lemma adjoint_toL (b : OrthonormalBasis ι ℝ W) (M : ι → ι → ℚ) (g : ι → ℚ) :
    ContinuousLinearMap.adjoint (toL b M) (toW b g) = toW b (fun i => ∑ j, M j i * g j) := by
  refine eq_toW b fun i => ?_
  rw [ContinuousLinearMap.adjoint_inner_right, toL_basis, inner_toW_toW]
  push_cast; rfl

omit [FiniteDimensional ℝ W] in
/-- `‖A‖ ≤ Σ|M_ij|`. -/
lemma norm_toL_le (b : OrthonormalBasis ι ℝ W) (M : ι → ι → ℚ) :
    ‖toL b M‖ ≤ ((∑ i, ∑ j, |M i j| : ℚ) : ℝ) := by
  have h0 : (0 : ℝ) ≤ ((∑ i, ∑ j, |M i j| : ℚ) : ℝ) := by
    push_cast; positivity
  refine ContinuousLinearMap.opNorm_le_bound _ h0 fun v => ?_
  rw [toL_apply]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ j, ‖⟪b j, v⟫ • toW b (fun i => M i j)‖
      ≤ ∑ j, ‖v‖ * ∑ i, |(M i j : ℝ)| := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [norm_smul, Real.norm_eq_abs]
        refine mul_le_mul ((abs_real_inner_le_norm _ _).trans ?_) (norm_toW_le b _)
          (norm_nonneg _) (norm_nonneg _)
        rw [b.orthonormal.1 j, one_mul]
    _ = ((∑ i, ∑ j, |M i j| : ℚ) : ℝ) * ‖v‖ := by
        rw [← Finset.mul_sum, Finset.sum_comm, mul_comm]; push_cast; rfl

/-- Rounding down to `2^{-n}ℤ` in `ℚ`. -/
def qfl (n : ℕ) (t : ℚ) : ℚ := ⌊2 ^ n * t⌋ / 2 ^ n

omit [FiniteDimensional ℝ W] in
lemma dyad_toW (b : OrthonormalBasis ι ℝ W) (n : ℕ) (x : ι → ℚ) :
    dyad b n (toW b x) = toW b (fun i => qfl n (x i)) := by
  refine eq_toW b fun i => ?_
  rw [inner_dyad, inner_toW, qfl]
  have : (2 : ℝ) ^ n * (x i : ℝ) = (((2 : ℚ) ^ n * x i : ℚ) : ℝ) := by push_cast; ring
  rw [this, Rat.floor_cast]
  push_cast; rfl

omit [FiniteDimensional ℝ W] in
lemma dyadMap_toL (b : OrthonormalBasis ι ℝ W) (n : ℕ) (M : ι → ι → ℚ) :
    dyadMap b n (toL b M) = toL b (fun i j => qfl n (M i j)) := by
  unfold dyadMap
  simp only [toL_basis, dyad_toW]
  rfl

omit [FiniteDimensional ℝ W] in
lemma toL_diag [DecidableEq ι] (b : OrthonormalBasis ι ℝ W) (R : ℚ) :
    toL b (fun i j => if i = j then R else 0) = (R : ℝ) • ContinuousLinearMap.id ℝ W := by
  symm
  refine eq_toL b fun i j => ?_
  rw [smul_apply, ContinuousLinearMap.id_apply, inner_smul_right,
    orthonormal_iff_ite.1 b.orthonormal]
  split_ifs <;> simp

end Rat

/-! ### The rational step -/

section Step

variable {ι : Type*} [Fintype ι]

/-- The stored state: rational center and matrix coordinates. -/
abbrev QState (ι : Type*) := (ι → ℚ) × (ι → ι → ℚ)

/-- The precision of the square roots at a state with matrix `M`: `T₀ + size⌈2^n Σ|M_ij|⌉`
(for `M ∈ 2^{-n}ℤ` this is the size of the integer `Σ|2^n M_ij|`). -/
def qPrec (T₀ n : ℕ) (M : ι → ι → ℚ) : ℕ := T₀ + Nat.size ⌈2 ^ n * ∑ i, ∑ j, |M i j|⌉₊

/-- `A*g` in coordinates. -/
def qAdj (M : ι → ι → ℚ) (g : ι → ℚ) : ι → ℚ := fun i => ∑ j, M j i * g j

/-- The normalization `s ≈ ‖A*g‖`. -/
def qNorm (T₀ n L : ℕ) (M : ι → ι → ℚ) (g : ι → ℚ) : ℚ :=
  qsqrt (qPrec T₀ n M) L (∑ i, qAdj M g i ^ 2)

/-- `β̃ ≈ (d²/(d²−1))^{1/2}`. -/
def qBeta (ι : Type*) [Fintype ι] (T : ℕ) : ℚ :=
  qsqrt T 0 ((Fintype.card ι : ℚ) ^ 2 / ((Fintype.card ι : ℚ) ^ 2 - 1))

/-- The approximate unit normal `w̃ = A*g/s`. -/
def qDir (T₀ n L : ℕ) (M : ι → ι → ℚ) (g : ι → ℚ) : ι → ℚ :=
  fun i => (qNorm T₀ n L M g)⁻¹ * qAdj M g i

/-- **The rational central cut.** From `(x, M)` and the oracle answer `g`: the approximate cut
(`s`, `β̃` by `qsqrt` at precision `qPrec`), then the enlargement `γ`, then rounding down to
`2^{-n}ℤ`. Only field operations, `⌊·⌋` and `Nat.sqrt` on rationals. -/
def qStep (n T₀ L : ℕ) (γ : ℚ) (p : QState ι) (g : ι → ℚ) : QState ι :=
  let d : ℚ := Fintype.card ι
  let w := qDir T₀ n L p.2 g
  let β := qBeta ι (qPrec T₀ n p.2)
  let Aw : ι → ℚ := fun i => ∑ j, p.2 i j * w j
  (fun i => qfl n (p.1 i - Aw i / (d + 1)),
    fun i j => qfl n (γ * (β * p.2 i j + (d / (d + 1) - β) * (Aw i * w j))))

/-- **The rational run** from `(x₀, R·I)` with a rational oracle `G` whose answers lie in
`2^{-m}ℤ`; the square roots use `L = n + m`. -/
def qRun [DecidableEq ι] (n T₀ m : ℕ) (γ : ℚ) (G : (ι → ℚ) → ι → ℚ) (x₀ : ι → ℚ) (R : ℚ) :
    ℕ → QState ι
  | 0 => (x₀, fun i j => if i = j then R else 0)
  | k + 1 => qStep n T₀ (n + m) γ (qRun n T₀ m γ G x₀ R k) (G (qRun n T₀ m γ G x₀ R k).1)

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- The interpretation of a stored state. -/
noncomputable def toP (b : OrthonormalBasis ι ℝ W) (p : QState ι) : W × (W →L[ℝ] W) :=
  (toW b p.1, toL b p.2)

/-- **The interpreted rational step is the rounded approximate cut.** -/
theorem qStep_eq (b : OrthonormalBasis ι ℝ W) (hcard : Fintype.card ι = finrank ℝ W)
    (n T₀ L : ℕ) (γ : ℚ) (p : QState ι) (g : ι → ℚ) :
    toP b (qStep n T₀ L γ p g) =
      (dyad b n (apxStep (toP b p) (toW b g) (qNorm T₀ n L p.2 g) (qBeta ι (qPrec T₀ n p.2))).1,
        dyadMap b n ((γ : ℝ) • (apxStep (toP b p) (toW b g) (qNorm T₀ n L p.2 g)
          (qBeta ι (qPrec T₀ n p.2))).2)) := by
  have hadj : ((qNorm T₀ n L p.2 g : ℚ) : ℝ)⁻¹ • ContinuousLinearMap.adjoint (toL b p.2) (toW b g)
      = toW b (qDir T₀ n L p.2 g) := by
    rw [adjoint_toL]
    refine eq_toW b fun i => ?_
    rw [inner_smul_right, inner_toW, qDir, qAdj]
    push_cast; rfl
  have hα : cα (finrank ℝ W) = (((Fintype.card ι : ℚ) / (Fintype.card ι + 1) : ℚ) : ℝ) := by
    rw [cα, ← hcard]; push_cast; rfl
  simp only [toP, apxStep, hadj]
  refine Prod.ext ?_ ?_
  · simp only
    rw [toL_toW]
    have hx : toW b p.1 - (1 / ((finrank ℝ W : ℝ) + 1)) •
        toW b (fun i => ∑ j, p.2 i j * qDir T₀ n L p.2 g j)
        = toW b (fun i => p.1 i - (∑ j, p.2 i j * qDir T₀ n L p.2 g j)
          / ((Fintype.card ι : ℚ) + 1)) := by
      refine eq_toW b fun i => ?_
      rw [inner_sub_right, inner_smul_right, inner_toW, inner_toW, ← hcard]
      push_cast; ring
    rw [hx, dyad_toW]
    rfl
  · simp only
    have hM : (γ : ℝ) • (toL b p.2).comp (apxM (finrank ℝ W) (qBeta ι (qPrec T₀ n p.2))
        (toW b (qDir T₀ n L p.2 g)))
        = toL b (fun i j => γ * (qBeta ι (qPrec T₀ n p.2) * p.2 i j
          + ((Fintype.card ι : ℚ) / (Fintype.card ι + 1) - qBeta ι (qPrec T₀ n p.2))
            * ((∑ k, p.2 i k * qDir T₀ n L p.2 g k) * qDir T₀ n L p.2 g j))) := by
      refine eq_toL b fun i j => ?_
      rw [smul_apply, ContinuousLinearMap.comp_apply, apxM_apply, map_add, map_smul, map_smul,
        toL_toW, inner_smul_right, inner_add_right, inner_smul_right, inner_smul_right,
        inner_toL, inner_toW, real_inner_comm, inner_toW, hα]
      push_cast; ring
    rw [hM, dyadMap_toL]
    rfl

omit [FiniteDimensional ℝ W] in
/-- The adaptive precision absorbs the size of the matrix: `‖A‖·2^{-qPrec} ≤ 2^{-T₀}`. -/
lemma prec_norm_le (b : OrthonormalBasis ι ℝ W) (T₀ n : ℕ) (M : ι → ι → ℚ) :
    ‖toL b M‖ / 2 ^ qPrec T₀ n M ≤ 1 / 2 ^ T₀ := by
  set F : ℚ := ∑ i, ∑ j, |M i j|
  have hF0 : (0 : ℝ) ≤ F := by simp only [F]; push_cast; positivity
  have hFn : (F : ℝ) ≤ ((2 ^ n * F : ℚ) : ℝ) := by
    push_cast
    exact le_mul_of_one_le_left hF0 (one_le_pow₀ (by norm_num))
  have hF : ((2 ^ n * F : ℚ) : ℝ) ≤ (⌈2 ^ n * F⌉₊ : ℝ) := by exact_mod_cast Nat.le_ceil _
  have hs : (⌈2 ^ n * F⌉₊ : ℝ) < 2 ^ Nat.size ⌈2 ^ n * F⌉₊ := by
    exact_mod_cast Nat.lt_size_self _
  have hA := norm_toL_le b M
  rw [qPrec, pow_add, div_le_div_iff₀ (by positivity) (by positivity)]
  have : ‖toL b M‖ ≤ 2 ^ Nat.size ⌈2 ^ n * F⌉₊ := by linarith
  nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) T₀]

/-- **One rational step is a rounded step.** With `γ = 1 + 4δ/r`, `T₀ ≥ 1` and
`28·2^{-T₀} + d²2^{-n} ≤ δ`, the interpreted rational step is `(ã, γÃ)` with `(ã, Ã)` within
`δ` of the exact central cut. -/
theorem qStep_round (b : OrthonormalBasis ι ℝ W) (hd : 0 < finrank ℝ W)
    (hcard : Fintype.card ι = finrank ℝ W) {n T₀ L : ℕ} (hT : 1 ≤ T₀) {γ : ℚ} {r δ : ℝ}
    (hr : 0 < r) (hδ : 0 ≤ δ) (hγ : (γ : ℝ) = 1 + 4 * δ / r)
    (hacc : 28 / 2 ^ T₀ + (Fintype.card ι : ℝ) ^ 2 / 2 ^ n ≤ δ) (p : QState ι) (g : ι → ℚ)
    (hL : ∑ i, qAdj p.2 g i ^ 2 = 0 ∨ 1 ≤ (∑ i, qAdj p.2 g i ^ 2) * 4 ^ L) :
    ∃ at' : W, ∃ At : W →L[ℝ] W,
      ‖at' - (cutStep (toP b p) (toW b g)).1‖ ≤ δ ∧ ‖At - (cutStep (toP b p) (toW b g)).2‖ ≤ δ ∧
        toP b (qStep n T₀ L γ p g) = (at', (1 + 4 * δ / r) • At) := by
  set P := toP b p
  set T := qPrec T₀ n p.2
  set ε : ℝ := 1 / 2 ^ T
  have hTT : T₀ ≤ T := Nat.le_add_right _ _
  have h2T : (2 : ℝ) ≤ 2 ^ T := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ T := pow_le_pow_right₀ (by norm_num) (hT.trans hTT)
  have hε0 : 0 ≤ ε := by positivity
  have hε : ε ≤ 1 / 2 := by
    simp only [ε]; exact one_div_le_one_div_of_le (by norm_num) h2T
  -- the normalization
  have hh : ContinuousLinearMap.adjoint P.2 (toW b g) = toW b (qAdj p.2 g) := adjoint_toL b _ _
  have hq0 : (0 : ℚ) ≤ ∑ i, qAdj p.2 g i ^ 2 := by positivity
  have hsq : Real.sqrt ((∑ i, qAdj p.2 g i ^ 2 : ℚ) : ℝ)
      = ‖ContinuousLinearMap.adjoint P.2 (toW b g)‖ := by
    rw [hh, ← norm_toW_sq b, Real.sqrt_sq (norm_nonneg _)]
  have hs : |(qNorm T₀ n L p.2 g : ℝ) - ‖ContinuousLinearMap.adjoint P.2 (toW b g)‖|
      ≤ ε * ‖ContinuousLinearMap.adjoint P.2 (toW b g)‖ := by
    have := qsqrt_err T L hq0 hL
    rw [hsq] at this
    simp only [ε, qNorm]
    rw [one_div_mul_eq_div]; exact this
  -- `β`
  have hβ : |(qBeta ι T : ℝ) - cβ (finrank ℝ W)| ≤ ε * cβ (finrank ℝ W) := by
    have hd1 : (1 : ℚ) ≤ Fintype.card ι := by
      rw [hcard]; exact_mod_cast hd
    have hq : (0 : ℚ) ≤ (Fintype.card ι : ℚ) ^ 2 / ((Fintype.card ι : ℚ) ^ 2 - 1) :=
      div_nonneg (by positivity) (by nlinarith)
    have hβL : (Fintype.card ι : ℚ) ^ 2 / ((Fintype.card ι : ℚ) ^ 2 - 1) = 0
        ∨ 1 ≤ (Fintype.card ι : ℚ) ^ 2 / ((Fintype.card ι : ℚ) ^ 2 - 1) * 4 ^ 0 := by
      rcases eq_or_lt_of_le hd1 with h1 | h1
      · left; rw [← h1]; norm_num
      · right
        have : (0 : ℚ) < (Fintype.card ι : ℚ) ^ 2 - 1 := by nlinarith
        rw [pow_zero, mul_one, le_div_iff₀ this]; linarith
    have := qsqrt_err T 0 hq hβL
    have e : Real.sqrt (((Fintype.card ι : ℚ) ^ 2 / ((Fintype.card ι : ℚ) ^ 2 - 1) : ℚ) : ℝ)
        = cβ (finrank ℝ W) := by
      rw [cβ, ← hcard]; push_cast; rfl
    rw [e] at this
    simp only [ε, qBeta]
    rw [one_div_mul_eq_div]; exact this
  obtain ⟨h1, h2⟩ := apx_close hd P (toW b g) hε0 hε hs hβ
  have hεA : ε * ‖P.2‖ ≤ 1 / 2 ^ T₀ := by
    have := prec_norm_le b T₀ n p.2
    simp only [ε]; rw [one_div_mul_eq_div]; exact this
  set X := apxStep P (toW b g) (qNorm T₀ n L p.2 g) (qBeta ι T)
  set C := cutStep P (toW b g)
  have hγ1 : (1 : ℝ) ≤ γ := by
    rw [hγ]; have : 0 ≤ 4 * δ / r := by positivity
    linarith
  have hγ0 : (γ : ℝ) ≠ 0 := by linarith
  have hdd : (Fintype.card ι : ℝ) ≤ (Fintype.card ι : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ Fintype.card ι := by rw [hcard]; exact_mod_cast hd
    nlinarith
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  have h2T0 : (0 : ℝ) < 2 ^ T₀ := by positivity
  refine ⟨dyad b n X.1, (γ : ℝ)⁻¹ • dyadMap b n ((γ : ℝ) • X.2), ?_, ?_, ?_⟩
  · have e : dyad b n X.1 - C.1 = (dyad b n X.1 - X.1) + (X.1 - C.1) := by abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have := dyad_sub_le b n X.1
    have : (Fintype.card ι : ℝ) / 2 ^ n ≤ (Fintype.card ι : ℝ) ^ 2 / 2 ^ n := by gcongr
    have : 28 / (2 : ℝ) ^ T₀ = 28 * (1 / 2 ^ T₀) := by ring
    have : 2 * ε * ‖P.2‖ ≤ 2 * (1 / 2 ^ T₀) := by linarith
    have : (0 : ℝ) ≤ 1 / 2 ^ T₀ := by positivity
    linarith
  · have e : (γ : ℝ)⁻¹ • dyadMap b n ((γ : ℝ) • X.2) - C.2
        = (γ : ℝ)⁻¹ • (dyadMap b n ((γ : ℝ) • X.2) - (γ : ℝ) • X.2) + (X.2 - C.2) := by
      rw [smul_sub, inv_smul_smul₀ hγ0]; abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have hr1 := dyadMap_sub_le b n ((γ : ℝ) • X.2)
    have hi : (γ : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hγ1
    have : (γ : ℝ)⁻¹ * ‖dyadMap b n ((γ : ℝ) • X.2) - (γ : ℝ) • X.2‖
        ≤ 1 * ((Fintype.card ι : ℝ) ^ 2 / 2 ^ n) :=
      mul_le_mul hi hr1 (norm_nonneg _) (by norm_num)
    have : 28 / (2 : ℝ) ^ T₀ = 28 * (1 / 2 ^ T₀) := by ring
    have : 28 * ε * ‖P.2‖ ≤ 28 * (1 / 2 ^ T₀) := by linarith
    linarith
  · rw [qStep_eq b hcard, ← hγ, smul_inv_smul₀ hγ0]

/-- Entries in `2^{-n}ℤ` and oracle answers in `2^{-m}ℤ` make `4^{n+m}‖A*g‖²` an integer, so
the square root at `L = n + m` has relative error `2^{-T}`. -/
lemma sumsq_dyadic {n m : ℕ} {M : ι → ι → ℚ} {g : ι → ℚ} (hM : ∀ i j, ∃ z : ℤ, M i j * 2 ^ n = z)
    (hg : ∀ j, ∃ z : ℤ, g j * 2 ^ m = z) :
    ∑ i, qAdj M g i ^ 2 = 0 ∨ 1 ≤ (∑ i, qAdj M g i ^ 2) * 4 ^ (n + m) := by
  choose zM hzM using hM
  choose zg hzg using hg
  have hZ : ∀ i, qAdj M g i * 2 ^ (n + m) = ((∑ j, zM j i * zg j : ℤ) : ℚ) := by
    intro i
    simp only [qAdj, Finset.sum_mul, Int.cast_sum, Int.cast_mul, ← hzM, ← hzg]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have e : (∑ i, qAdj M g i ^ 2) * 4 ^ (n + m) = ((∑ i, (∑ j, zM j i * zg j) ^ 2 : ℤ) : ℚ) := by
    rw [show (4 : ℚ) ^ (n + m) = (2 ^ (n + m)) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num,
      Finset.sum_mul]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_pow, hZ]; push_cast; rfl
  set N : ℤ := ∑ i, (∑ j, zM j i * zg j) ^ 2
  have hN : 0 ≤ N := Finset.sum_nonneg fun i _ => sq_nonneg _
  rcases eq_or_lt_of_le hN with h | h
  · left
    have : (∑ i, qAdj M g i ^ 2) * 4 ^ (n + m) = 0 := by rw [e, ← h]; simp
    exact (mul_eq_zero.1 this).resolve_right (by positivity)
  · right; rw [e]; exact_mod_cast h

/-- The matrices of the rational run stay in `2^{-n}ℤ` (for `R ∈ 2^{-n}ℤ`). -/
lemma qRun_mat_dyadic [DecidableEq ι] {n T₀ m : ℕ} {γ : ℚ} {G : (ι → ℚ) → ι → ℚ}
    {x₀ : ι → ℚ} {R : ℚ} (hR : ∃ z : ℤ, R * 2 ^ n = z) (k : ℕ) (i j : ι) :
    ∃ z : ℤ, (qRun n T₀ m γ G x₀ R k).2 i j * 2 ^ n = z := by
  cases k with
  | zero =>
    obtain ⟨z, hz⟩ := hR
    simp only [qRun]
    split_ifs
    · exact ⟨z, hz⟩
    · exact ⟨0, by simp⟩
  | succ k =>
    simp only [qRun, qStep, qfl]
    exact ⟨_, div_mul_cancel₀ _ (by positivity)⟩

/-- **The rational run is a rounded run.** If the rational oracle `G` gives the answers of `g`
at rational points, in `2^{-m}ℤ`, `R ∈ 2^{-n}ℤ`, `γ = 1 + 4δ/r`, `T₀ ≥ 1` and
`28·2^{-T₀} + d²2^{-n} ≤ δ`, then the interpreted rational run is an `IsRoundRun`. Hence
`ell_stop_round` (termination) and `roundRun_norm_le` (bit sizes) apply to it. -/
theorem qRun_isRoundRun [DecidableEq ι] (b : OrthonormalBasis ι ℝ W) (hd : 0 < finrank ℝ W)
    (hcard : Fintype.card ι = finrank ℝ W) {n T₀ m : ℕ} (hT : 1 ≤ T₀) {γ : ℚ} {r δ : ℝ}
    (hr : 0 < r) (hδ : 0 ≤ δ) (hγ : (γ : ℝ) = 1 + 4 * δ / r)
    (hacc : 28 / 2 ^ T₀ + (Fintype.card ι : ℝ) ^ 2 / 2 ^ n ≤ δ) {g : W → W}
    {G : (ι → ℚ) → ι → ℚ} (hg : ∀ x, g (toW b x) = toW b (G x))
    (hGm : ∀ x i, ∃ z : ℤ, G x i * 2 ^ m = z) (x₀ : ι → ℚ) {R : ℚ}
    (hR : ∃ z : ℤ, R * 2 ^ n = z) :
    IsRoundRun g (toW b x₀) R r δ (fun k => toP b (qRun n T₀ m γ G x₀ R k)) := by
  refine ⟨?_, fun k => ?_⟩
  · simp only [qRun, toP, toL_diag]
  · simp only
    rw [show (toP b (qRun n T₀ m γ G x₀ R k)).1 = toW b (qRun n T₀ m γ G x₀ R k).1 from rfl, hg]
    exact qStep_round b hd hcard hT hr hδ hγ hacc _ _
      (sumsq_dyadic (qRun_mat_dyadic hR k) (hGm _))

omit [FiniteDimensional ℝ W] in
lemma toW_injective (b : OrthonormalBasis ι ℝ W) : Function.Injective (toW b) := by
  intro x y hxy
  funext i
  have := congrArg (fun v => ⟪b i, v⟫) hxy
  simpa [inner_toW] using this

omit [FiniteDimensional ℝ W] in
/-- Every rational oracle is the restriction of a map on `W`. -/
lemma exists_oracle_ext (b : OrthonormalBasis ι ℝ W) (G : (ι → ℚ) → ι → ℚ) :
    ∃ g : W → W, ∀ x, g (toW b x) = toW b (G x) := by
  classical
  refine ⟨fun q => if h : ∃ x, toW b x = q then toW b (G h.choose) else 0, fun x => ?_⟩
  have h : ∃ y, toW b y = toW b x := ⟨x, rfl⟩
  simp only [h, ↓reduceDIte]
  rw [toW_injective b h.choose_spec]

/-- **`lem:nonexp` on the rational run.** The ellipsoid arithmetic is exact rational
arithmetic with integer square roots (`qStep`); the oracle `G` answers at rational points
within the accuracy of `nonexp_count_inexact`. Within `2·ellCount d (D₂+ν) (ν/16)` steps a
center passes the test, and its projection has residual at most `ν`. -/
theorem nonexp_count_rat [DecidableEq ι] (b : OrthonormalBasis ι ℝ W) (hd : 0 < finrank ℝ W)
    (hcard : Fintype.card ι = finrank ℝ W) {X : Set W} (hcpt : IsCompact X)
    (hX : Convex ℝ X) {P : W → W} (hP : ∀ a, P a ∈ X ∧ ∀ w ∈ X, ⟪a - P a, w - P a⟫ ≤ 0)
    {x₀ : ι → ℚ} {D₂ : ℝ} (hD : ∀ x ∈ X, ‖x - toW b x₀‖ ≤ D₂) {S : W → W} (hS : MapsTo S X X)
    (hnx : ∀ x ∈ X, ∀ y ∈ X, ‖S x - S y‖ ≤ ‖x - y‖) {ν : ℝ} (hν : 0 < ν) {vt : W → W}
    (hacc : ∀ q, ‖vt q - (q - S (P q))‖ ≤ ν ^ 2 / (128 * (ν + ‖q - toW b x₀‖ + D₂)))
    {G : (ι → ℚ) → ι → ℚ} (hG : ∀ x, vt (toW b x) = toW b (G x)) {m : ℕ}
    (hGm : ∀ x i, ∃ z : ℤ, G x i * 2 ^ m = z) {R : ℚ}
    (hR : (R : ℝ) = D₂ + ν) {δ : ℝ} (hδ : 0 ≤ δ)
    (hδr : δ ≤ ν / 16 / (20 * finrank ℝ W * (finrank ℝ W + 1))) {γ : ℚ}
    (hγ : (γ : ℝ) = 1 + 4 * δ / (ν / 16)) {n T₀ : ℕ} (hT : 1 ≤ T₀)
    (hprec : 28 / 2 ^ T₀ + (Fintype.card ι : ℝ) ^ 2 / 2 ^ n ≤ δ)
    (hRn : ∃ z : ℤ, R * 2 ^ n = z) :
    ∃ k < ellCount (finrank ℝ W) (D₂ + ν) (ν / 16) * 2,
      ‖vt (toW b (qRun n T₀ m γ G x₀ R k).1)‖ ≤ 3 * ν / 4 ∧
      ‖S (P (toW b (qRun n T₀ m γ G x₀ R k).1)) - P (toW b (qRun n T₀ m γ G x₀ R k).1)‖ ≤ ν := by
  have hp := qRun_isRoundRun b hd hcard hT (by positivity) hδ hγ hprec hG hGm x₀ hRn
  rw [hR] at hp
  exact nonexp_count_round hd hcpt hX hP hD hS hnx hν hacc hδ hδr hp

/-- **Bit sizes of the rational run.** For `δ ≤ min(r/8, R)`: after `k + 1` steps every
center coordinate is `m/2^n` with `|m| ≤ 2^n(‖c‖ + R·11^{k+1})`, and every matrix entry is
`m/2^n` with `|m| ≤ 2^n R·11^{k+1}`. -/
theorem qRun_bits [DecidableEq ι] (b : OrthonormalBasis ι ℝ W) (hd : 0 < finrank ℝ W)
    (hcard : Fintype.card ι = finrank ℝ W) {n T₀ m : ℕ} (hT : 1 ≤ T₀) {γ : ℚ} {r δ : ℝ}
    (hr : 0 < r) (hδ : 0 ≤ δ) (hγ : (γ : ℝ) = 1 + 4 * δ / r)
    (hacc : 28 / 2 ^ T₀ + (Fintype.card ι : ℝ) ^ 2 / 2 ^ n ≤ δ) {G : (ι → ℚ) → ι → ℚ}
    (hGm : ∀ x i, ∃ z : ℤ, G x i * 2 ^ m = z) (x₀ : ι → ℚ) {R : ℚ}
    (hRn : ∃ z : ℤ, R * 2 ^ n = z) (hR : (0 : ℝ) ≤ R) (hδr : δ ≤ r / 8) (hδR : δ ≤ R) (k : ℕ) :
    (∀ i, ∃ z : ℤ, (qRun n T₀ m γ G x₀ R (k + 1)).1 i = z / 2 ^ n ∧
      |(z : ℝ)| ≤ 2 ^ n * (‖toW b x₀‖ + R * 11 ^ (k + 1))) ∧
    (∀ i j, ∃ z : ℤ, (qRun n T₀ m γ G x₀ R (k + 1)).2 i j = z / 2 ^ n ∧
      |(z : ℝ)| ≤ 2 ^ n * (R * 11 ^ (k + 1))) := by
  obtain ⟨g', hg⟩ := exists_oracle_ext b G
  have hp := qRun_isRoundRun b hd hcard hT hr hδ hγ hacc hg hGm x₀ hRn
  obtain ⟨hA, ha⟩ := roundRun_norm_le hd hR hr hδ hδr hδR hp (k + 1)
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  set q := qRun n T₀ m γ G x₀ R (k + 1)
  set y := qStep n T₀ (n + m) γ (qRun n T₀ m γ G x₀ R k) (G (qRun n T₀ m γ G x₀ R k).1)
  have hqy : q = y := rfl
  constructor
  · intro i
    obtain ⟨u, hu⟩ : ∃ u : ℚ, y.1 i = qfl n u := ⟨_, rfl⟩
    refine ⟨⌊2 ^ n * u⌋, by rw [hqy, hu, qfl], ?_⟩
    have hx : |((q.1 i : ℚ) : ℝ)| ≤ ‖toW b x₀‖ + R * 11 ^ (k + 1) := by
      rw [← inner_toW b q.1 i]
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [b.orthonormal.1 i, one_mul]
      have := norm_le_insert' (toW b q.1) (toW b x₀)
      change ‖toW b q.1 - toW b x₀‖ ≤ _ at ha
      linarith
    rw [hqy, hu, qfl] at hx
    push_cast at hx
    rw [abs_div, abs_of_pos h2, div_le_iff₀ h2] at hx
    linarith
  · intro i j
    obtain ⟨u, hu⟩ : ∃ u : ℚ, y.2 i j = qfl n u := ⟨_, rfl⟩
    refine ⟨⌊2 ^ n * u⌋, by rw [hqy, hu, qfl], ?_⟩
    have hx : |((q.2 i j : ℚ) : ℝ)| ≤ R * 11 ^ (k + 1) := by
      rw [← inner_toL b q.2 i j]
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [b.orthonormal.1 i, one_mul]
      refine ((toL b q.2).le_opNorm _).trans ?_
      rw [b.orthonormal.1 j, mul_one]
      exact hA
    rw [hqy, hu, qfl] at hx
    push_cast at hx
    rw [abs_div, abs_of_pos h2, div_le_iff₀ h2] at hx
    linarith

/-- **The square-root precision stays polynomial**: along the rational run (`δ ≤ min(r/8, R)`)
`qPrec T₀ n M_k ≤ T₀ + size⌈2^n d²R·11^k⌉`, that is `T₀ + n + O(k + log(2 + dR))` bits. -/
theorem qRun_prec_le [DecidableEq ι] (b : OrthonormalBasis ι ℝ W) (hd : 0 < finrank ℝ W)
    (hcard : Fintype.card ι = finrank ℝ W) {n T₀ m : ℕ} (hT : 1 ≤ T₀) {γ : ℚ} {r δ : ℝ}
    (hr : 0 < r) (hδ : 0 ≤ δ) (hγ : (γ : ℝ) = 1 + 4 * δ / r)
    (hacc : 28 / 2 ^ T₀ + (Fintype.card ι : ℝ) ^ 2 / 2 ^ n ≤ δ) {G : (ι → ℚ) → ι → ℚ}
    (hGm : ∀ x i, ∃ z : ℤ, G x i * 2 ^ m = z) (x₀ : ι → ℚ) {R : ℚ}
    (hRn : ∃ z : ℤ, R * 2 ^ n = z) (hR : (0 : ℝ) ≤ R) (hδr : δ ≤ r / 8) (hδR : δ ≤ R) (k : ℕ) :
    qPrec T₀ n (qRun n T₀ m γ G x₀ R k).2
      ≤ T₀ + Nat.size ⌈2 ^ n * ((Fintype.card ι : ℚ) ^ 2 * R * 11 ^ k)⌉₊ := by
  obtain ⟨g', hg⟩ := exists_oracle_ext b G
  have hp := qRun_isRoundRun b hd hcard hT hr hδ hγ hacc hg hGm x₀ hRn
  have hA := (roundRun_norm_le hd hR hr hδ hδr hδR hp k).1
  set M := (qRun n T₀ m γ G x₀ R k).2
  have hij : ∀ i j, |M i j| ≤ R * 11 ^ k := by
    intro i j
    have : |((M i j : ℚ) : ℝ)| ≤ (R : ℝ) * 11 ^ k := by
      rw [← inner_toL b M i j]
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [b.orthonormal.1 i, one_mul]
      refine ((toL b M).le_opNorm _).trans ?_
      rw [b.orthonormal.1 j, mul_one]
      exact hA
    exact_mod_cast this
  have hF : ∑ i, ∑ j, |M i j| ≤ (Fintype.card ι : ℚ) ^ 2 * R * 11 ^ k := by
    calc ∑ i, ∑ j, |M i j| ≤ ∑ _i : ι, ∑ _j : ι, R * 11 ^ k :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hij i j
      _ = (Fintype.card ι : ℚ) ^ 2 * R * 11 ^ k := by simp; ring
  unfold qPrec
  exact Nat.add_le_add_left (Nat.size_le_size (Nat.ceil_mono
    (mul_le_mul_of_nonneg_left hF (by positivity)))) _

end Step

end Lemmata.PolyhedralPPAD.Performative
