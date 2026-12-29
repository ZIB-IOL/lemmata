module

public import Lemmata.PolyhedralPPAD.Field.SegProj
public import Lemmata.PolyhedralPPAD.Field.Path

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The ideal field and `lem:ideal`

Manuscript: Section 6, "The ideal field", equations `eq:Phi`, `eq:G` and `lem:ideal`.

For a state `X` and a projection datum `(Z, T)` (the foot and the tangent of a segment within
`4τ` of `X`), with `r = ‖X − Z‖` and `l = r/τ`,

  `Φ = ([1 − l]₊ − [1 − |l − 2|]₊) T + clip₀₁(2 − l)/max(τ, r) · (Z − X) + clip₀₁(l − 2) e`,

and `Φ = e` if there is no datum. `G⋆ = Φ + clip₀₁(2t − 1)((H_*, t) − X)`.

`ideal_gain` is `lem:ideal`: for `X` in the box and a datum with the properties collected in
`Datum` (or no datum, with `NoDatum`), there is an explicit comparison point `X' ∈ 𝓑` with
`⟨X' − X, G⋆⟩ ≥ τ²/4`. The properties of the datum are exactly those that the manuscript's
proof uses; they are established for the concrete path in `Field/Pieces.lean`.
The hypothesis on `τ` is `0 < τ ≤ 1/1000`, which holds for `τ = σ/10⁴`.
-/

open scoped RealInnerProductSpace

namespace Lemmata.PolyhedralPPAD.Field

open Lemmata.PolyhedralPPAD.Logical

variable {m : ℕ}

/-- The coefficient of the tangent in `eq:Phi`. -/
noncomputable def coefT (l : ℝ) : ℝ := max (1 - l) 0 - max (1 - |l - 2|) 0

/-- The value `eq:Phi` for a datum `(Z, T)`. -/
noncomputable def PhiVal (τ : ℝ) (X Z T : St m) : St m :=
  coefT (‖X - Z‖ / τ) • T + (clip01 (2 - ‖X - Z‖ / τ) / max τ ‖X - Z‖) • (Z - X) +
    clip01 (‖X - Z‖ / τ - 2) • e

/-- The correction term of `eq:G`, with `H_* = (hx, hy)`. -/
noncomputable def corr (hx hy : Fin m → ℝ) (X : St m) : St m :=
  clip01 (2 * X.t - 1) • (mk hx hy X.t - X)

/-- `eq:G`. -/
noncomputable def Gstar (τ : ℝ) (hx hy : Fin m → ℝ) (X : St m) : Option (St m × St m) → St m
  | none => e + corr hx hy X
  | some (Z, T) => PhiVal τ X Z T + corr hx hy X

/-- Horizontal distance to `H_*`. -/
noncomputable def rh (hx hy : Fin m → ℝ) (X : St m) : ℝ := ‖(mk (X.x - hx) (X.y - hy) 0 : St m)‖

/-- The properties of a projection datum used in `lem:ideal`. -/
structure Datum (τ : ℝ) (hx hy : Fin m → ℝ) (X Z T : St m) : Prop where
  orth : ⟪X - Z, T⟫ = 0
  T_lo : 1 ≤ ‖T‖ ^ 2
  T_up : T.t ≤ 0
  T_sup : (∀ i, |T.x i| ≤ 2) ∧ (∀ i, |T.y i| ≤ 2) ∧ |T.t| ≤ 2
  Z_box : (∀ i, |Z.x i| ≤ 1) ∧ (∀ i, |Z.y i| ≤ 1) ∧ 0 ≤ Z.t ∧ Z.t ≤ 2
  vert : 1 / 2 < X.t → (‖X - Z‖ < 3 * τ ∨ rh hx hy X < τ / 2) →
    Z = mk hx hy X.t ∧ T = -e

/-- The property of the absence of a datum used in `lem:ideal`. -/
def NoDatum (τ : ℝ) (hx hy : Fin m → ℝ) (X : St m) : Prop :=
  1 < X.t → τ / 2 ≤ rh hx hy X

lemma inner_e' (X : St m) : (inner ℝ e X : ℝ) = X.t := by rw [real_inner_comm, inner_e]

lemma clip01_eq_zero_of_le {z : ℝ} (h : z ≤ 0) : clip01 z = 0 := clip01_of_le_zero h
lemma clip01_eq_one_of_ge {z : ℝ} (h : 1 ≤ z) : clip01 z = 1 := clip01_of_one_le h

lemma PhiVal_far {τ : ℝ} (hτ : 0 < τ) {X Z T : St m} (hr : 3 * τ ≤ ‖X - Z‖) :
    PhiVal τ X Z T = e := by
  have hl : 3 ≤ ‖X - Z‖ / τ := by rw [le_div_iff₀ hτ]; linarith
  unfold PhiVal coefT
  rw [clip01_eq_zero_of_le (by linarith), clip01_eq_one_of_ge (by linarith),
    max_eq_right (by linarith), abs_of_nonneg (by linarith), max_eq_right (by linarith)]
  simp

lemma box_mk {x y : Fin m → ℝ} {t : ℝ} (hx : ∀ i, |x i| ≤ 2) (hy : ∀ i, |y i| ≤ 2)
    (ht : |t| ≤ 2) : Box (mk x y t) := ⟨hx, hy, ht⟩

lemma sq_le_of_abs {a b : ℝ} (h : |a| ≤ b) : a ^ 2 ≤ b ^ 2 := by
  have := abs_nonneg a; nlinarith [sq_abs a]

/-- Comparison with `(H_*, s)`. -/
lemma gain_H (hx hy : Fin m → ℝ) (X : St m) (s : ℝ) (V : St m) :
    ⟪mk hx hy s - X, V⟫ = ⟪(mk (hx - X.x) (hy - X.y) 0 : St m), V⟫ + (s - X.t) * V.t := by
  rw [show mk hx hy s - X = (mk (hx - X.x) (hy - X.y) 0 : St m) + (s - X.t) • e by
    apply ext' <;> simp, inner_add_left, real_inner_smul_left, inner_e']

lemma rh_sq (hx hy : Fin m → ℝ) (X : St m) :
    rh hx hy X ^ 2 = ‖(mk (hx - X.x) (hy - X.y) 0 : St m)‖ ^ 2 := by
  unfold rh
  rw [norm_sq_eq, norm_sq_eq]
  simp only [mk_x, mk_y, mk_t]
  have h1 : ndot (X.x - hx) (X.x - hx) = ndot (hx - X.x) (hx - X.x) := nd2_comm X.x hx
  have h2 : ndot (X.y - hy) (X.y - hy) = ndot (hy - X.y) (hy - X.y) := nd2_comm X.y hy
  rw [h1, h2]

lemma corr_eq (hx hy : Fin m → ℝ) (X : St m) :
    corr hx hy X = clip01 (2 * X.t - 1) • (mk (hx - X.x) (hy - X.y) 0 : St m) := by
  unfold corr; congr 1; apply ext' <;> simp

lemma corr_t (hx hy : Fin m → ℝ) (X : St m) : (corr hx hy X).t = 0 := by
  rw [corr_eq]; simp

/-- Inner product of a horizontal vector with the correction term. -/
lemma inner_corr (hx hy : Fin m → ℝ) (X : St m) :
    ⟪(mk (hx - X.x) (hy - X.y) 0 : St m), corr hx hy X⟫ =
      clip01 (2 * X.t - 1) * rh hx hy X ^ 2 := by
  rw [corr_eq, real_inner_smul_right, real_inner_self_eq_norm_sq, rh_sq]

/-- Gain against `(H_*, X.t + 1)` when `Φ = e`. -/
lemma gain_up (hx hy : Fin m → ℝ) (X : St m) :
    ⟪mk hx hy (X.t + 1) - X, e + corr hx hy X⟫ = 1 + clip01 (2 * X.t - 1) * rh hx hy X ^ 2 := by
  rw [gain_H, inner_add_right, inner_corr]
  simp only [add_t, e_t, corr_t]
  rw [show ⟪(mk (hx - X.x) (hy - X.y) 0 : St m), e⟫ = 0 by rw [inner_e]; simp]
  ring

/-- Gain against `(H_*, X.t)` when `Φ = e`. -/
lemma gain_side (hx hy : Fin m → ℝ) (X : St m) :
    ⟪mk hx hy X.t - X, e + corr hx hy X⟫ = clip01 (2 * X.t - 1) * rh hx hy X ^ 2 := by
  rw [gain_H, inner_add_right, inner_corr]
  simp only [add_t, e_t, corr_t]
  rw [show ⟪(mk (hx - X.x) (hy - X.y) 0 : St m), e⟫ = 0 by rw [inner_e]; simp]
  ring

lemma abs_le_two_of {a : ℝ} (h : |a| ≤ 1) : |a| ≤ 2 := by linarith

lemma clip01_id {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 1) : clip01 z = z := by
  unfold clip01; rw [min_eq_right h1, max_eq_right h0]

/-- The three intervals of `eq:Phi`. -/
lemma vals_a {l : ℝ} (_h0 : 0 ≤ l) (h1 : l ≤ 1) :
    coefT l = 1 - l ∧ clip01 (2 - l) = 1 ∧ clip01 (l - 2) = 0 := by
  unfold coefT
  refine ⟨?_, clip01_eq_one_of_ge (by linarith), clip01_eq_zero_of_le (by linarith)⟩
  rw [abs_of_nonpos (by linarith), max_eq_left (by linarith), max_eq_right (by linarith)]; ring

lemma vals_b {l : ℝ} (h0 : 1 < l) (h1 : l ≤ 2) :
    coefT l = -(l - 1) ∧ clip01 (2 - l) = 2 - l ∧ clip01 (l - 2) = 0 := by
  unfold coefT
  refine ⟨?_, clip01_id (by linarith) (by linarith), clip01_eq_zero_of_le (by linarith)⟩
  rw [abs_of_nonpos (by linarith), max_eq_right (by linarith), max_eq_left (by linarith)]; ring

lemma vals_c {l : ℝ} (_h0 : 2 < l) (h1 : l < 3) :
    coefT l = -(3 - l) ∧ clip01 (2 - l) = 0 ∧ clip01 (l - 2) = l - 2 := by
  unfold coefT
  refine ⟨?_, clip01_eq_zero_of_le (by linarith), clip01_id (by linarith) (by linarith)⟩
  rw [abs_of_nonneg (by linarith), max_eq_right (by linarith), max_eq_left (by linarith)]; ring

lemma coefT_abs (l : ℝ) (h0 : 0 ≤ l) : |coefT l| ≤ 1 := by
  unfold coefT
  rw [abs_le]
  constructor
  · have := le_max_right (1 - l) 0
    have : max (1 - |l - 2|) 0 ≤ 1 := max_le (by linarith [abs_nonneg (l - 2)]) (by norm_num)
    linarith
  · have : max (1 - l) 0 ≤ 1 := max_le (by linarith) (by norm_num)
    linarith [le_max_right (1 - |l - 2|) 0]

/-- The numerical core of the first two intervals. -/
lemma num_ab {τ r l w A : ℝ} (hτ : 0 < τ) (hτs : τ ≤ 1 / 1000) (hrl : r = l * τ) (hl0 : 0 ≤ l)
    (hcase : (l ≤ 1 ∧ A = 1 - l ∧ w = 1 / τ) ∨ (1 < l ∧ l ≤ 2 ∧ A = -(l - 1) ∧ w = (2 - l) / r)) :
    τ ^ 2 / 4 ≤ w * r ^ 2 + A ^ 2 / 10 := by
  rcases hcase with ⟨h1, hA, hw⟩ | ⟨h1, h2, hA, hw⟩
  · have hwr : w * r ^ 2 = l ^ 2 * τ := by rw [hw, hrl]; field_simp
    rw [hwr, hA]
    rcases le_or_gt l (1 / 2) with hl | hl
    · nlinarith [sq_nonneg l]
    · have h4 : 1 / 4 ≤ l ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right h4 hτ.le, sq_nonneg (1 - l)]
  · have hr : 0 < r := by rw [hrl]; positivity
    have hwr : w * r ^ 2 = (2 - l) * l * τ := by rw [hw, hrl]; field_simp
    rw [hwr, hA]
    rcases le_or_gt (3 / 2) l with hl | hl
    · nlinarith
    · nlinarith

/-- Gain of the comparison `Z + b/10` against `b + w (Z − X)`. -/
lemma gain_form (X Z b : St m) (w : ℝ) :
    ⟪Z + (1 / 10 : ℝ) • b - X, b + w • (Z - X)⟫ =
      (1 + w / 10) * ⟪Z - X, b⟫ + w * ‖Z - X‖ ^ 2 + ‖b‖ ^ 2 / 10 := by
  rw [show Z + (1 / 10 : ℝ) • b - X = (Z - X) + (1 / 10 : ℝ) • b by abel]
  rw [inner_add_left, inner_add_right, inner_add_right, real_inner_smul_right,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm b (Z - X)]
  ring

/-- Setting of the near case: `r < 3τ`, with the values of `eq:Phi`. -/
structure NearCtx (τ : ℝ) (hx hy : Fin m → ℝ) (X Z T : St m) : Prop where
  tau : 0 < τ
  taus : τ ≤ 1 / 1000
  dat : Datum τ hx hy X Z T
  near : ‖X - Z‖ < 3 * τ

namespace NearCtx

variable {τ : ℝ} {hx hy : Fin m → ℝ} {X Z T : St m} (H : NearCtx τ hx hy X Z T)
include H

lemma orth' : ⟪Z - X, T⟫ = 0 := by
  rw [← neg_sub, inner_neg_left, H.dat.orth, neg_zero]

lemma l_nonneg : 0 ≤ ‖X - Z‖ / τ := div_nonneg (norm_nonneg _) H.tau.le
lemma l_lt : ‖X - Z‖ / τ < 3 := by rw [div_lt_iff₀ H.tau]; linarith [H.near]
lemma r_eq : ‖X - Z‖ = ‖X - Z‖ / τ * τ := by field_simp [H.tau.ne']

/-- Gain bound on the first two intervals: `w r² + A²/10 ≥ τ²/4`. -/
lemma key_ab (hl2 : ‖X - Z‖ / τ ≤ 2) :
    τ ^ 2 / 4 ≤ clip01 (2 - ‖X - Z‖ / τ) / max τ ‖X - Z‖ * ‖X - Z‖ ^ 2 +
      coefT (‖X - Z‖ / τ) ^ 2 / 10 := by
  have hl0 := H.l_nonneg
  have hrl := H.r_eq
  rcases le_or_gt (‖X - Z‖ / τ) 1 with hl1 | hl1
  · obtain ⟨e1, e2, -⟩ := vals_a hl0 hl1
    refine num_ab H.tau H.taus hrl hl0 (Or.inl ⟨hl1, e1, ?_⟩)
    rw [e2, max_eq_left]
    rw [hrl]; nlinarith [H.tau]
  · obtain ⟨e1, e2, -⟩ := vals_b hl1 hl2
    refine num_ab H.tau H.taus hrl hl0 (Or.inr ⟨hl1, hl2, e1, ?_⟩)
    rw [e2, max_eq_right]
    rw [hrl]; nlinarith [H.tau]

/-- Decomposition `G⋆ = b₀ + w₀ (Z − X)` without the correction (`t ≤ 1/2`). -/
lemma decomp_nocorr (hth : X.t ≤ 1 / 2) : ∃ b0 : St m, ∃ w0 : ℝ,
    PhiVal τ X Z T + corr hx hy X = b0 + w0 • (Z - X) ∧ (∀ i, |b0.x i| ≤ 2) ∧
      (∀ i, |b0.y i| ≤ 2) ∧ |b0.t| ≤ 3 ∧
      τ ^ 2 / 4 ≤ (1 + w0 / 10) * ⟪Z - X, b0⟫ + w0 * ‖Z - X‖ ^ 2 + ‖b0‖ ^ 2 / 10 := by
  have hτ := H.tau
  have hd := H.dat
  have hl0 := H.l_nonneg
  have hl3 := H.l_lt
  have hTt := hd.T_up
  obtain ⟨hTx, hTy, hTt2⟩ := hd.T_sup
  have hA := coefT_abs _ hl0
  set l := ‖X - Z‖ / τ with hl
  set A := coefT l with hA_def
  set B := clip01 (l - 2) with hB_def
  set w := clip01 (2 - l) / max τ ‖X - Z‖ with hw_def
  have hB := clip01_mem (l - 2)
  have hrZ : ‖Z - X‖ = ‖X - Z‖ := norm_sub_rev _ _
  have hc0 : corr hx hy X = 0 := by
    unfold corr; rw [clip01_eq_zero_of_le (by linarith), zero_smul]
  have hPhi : PhiVal τ X Z T = A • T + w • (Z - X) + B • e := rfl
  refine ⟨A • T + B • e, w, by rw [hPhi, hc0]; abel, fun i => ?_, fun i => ?_, ?_, ?_⟩
  · simp only [add_x, smul_x, e_x, smul_zero, add_zero, Pi.smul_apply, smul_eq_mul, abs_mul]
    nlinarith [abs_nonneg A, abs_nonneg (T.x i), hTx i]
  · simp only [add_y, smul_y, e_y, smul_zero, add_zero, Pi.smul_apply, smul_eq_mul, abs_mul]
    nlinarith [abs_nonneg A, abs_nonneg (T.y i), hTy i]
  · simp only [add_t, smul_t, e_t, mul_one]
    calc |A * T.t + B| ≤ |A * T.t| + |B| := abs_add_le _ _
      _ ≤ 3 := by
        rw [abs_mul, abs_of_nonneg hB.1]
        nlinarith [abs_nonneg A, abs_nonneg T.t]
  · have horth := H.orth'
    have hTn := hd.T_lo
    rw [hrZ]
    rcases le_or_gt l 2 with hl2 | hl2
    · have hB0 : B = 0 := by rw [hB_def]; exact clip01_eq_zero_of_le (by linarith)
      rw [hB0, zero_smul, add_zero, real_inner_smul_right, horth, mul_zero, mul_zero,
        zero_add, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      have key := H.key_ab hl2
      nlinarith [sq_nonneg A]
    · obtain ⟨e1, e2, e3⟩ := vals_c hl2 hl3
      have hw' : w = 0 := by rw [hw_def, e2, zero_div]
      simp only [hw', zero_div, add_zero, zero_mul, one_mul]
      have hb2 : 1 / 2 ≤ ‖A • T + B • e‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
          inner_add_right, real_inner_smul_left, real_inner_smul_left,
          real_inner_smul_right, real_inner_smul_right, real_inner_smul_left,
          real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
          real_inner_self_eq_norm_sq, inner_e, inner_e', real_inner_self_eq_norm_sq, norm_e]
        rw [hA_def, e1, hB_def, e3]
        have h1 := mul_le_mul_of_nonneg_left hTn (sq_nonneg (3 - l))
        have h2 := mul_nonneg (mul_nonneg (show (0:ℝ) ≤ 3 - l by linarith)
          (show (0:ℝ) ≤ l - 2 by linarith)) (show (0:ℝ) ≤ -T.t by linarith)
        nlinarith [sq_nonneg (2 * l - 5)]
      have hcs : -(‖X - Z‖ * ‖A • T + B • e‖) ≤ ⟪Z - X, A • T + B • e⟫ := by
        have := abs_real_inner_le_norm (Z - X) (A • T + B • e)
        rw [hrZ] at this
        linarith [neg_abs_le ⟪Z - X, A • T + B • e⟫]
      have hN0 := norm_nonneg (A • T + B • e)
      have hN : 7 / 10 ≤ ‖A • T + B • e‖ := by nlinarith
      have hn := H.near
      have hr0 := norm_nonneg (X - Z)
      have := H.taus
      nlinarith [mul_le_mul_of_nonneg_right hn.le hN0]

/-- Decomposition with the correction active (`t > 1/2`): the datum is the vertical. -/
lemma decomp_corr (hth : 1 / 2 < X.t) : ∃ b0 : St m, ∃ w0 : ℝ,
    PhiVal τ X Z T + corr hx hy X = b0 + w0 • (Z - X) ∧ (∀ i, |b0.x i| ≤ 2) ∧
      (∀ i, |b0.y i| ≤ 2) ∧ |b0.t| ≤ 3 ∧
      τ ^ 2 / 4 ≤ (1 + w0 / 10) * ⟪Z - X, b0⟫ + w0 * ‖Z - X‖ ^ 2 + ‖b0‖ ^ 2 / 10 := by
  have hτ := H.tau
  have hd := H.dat
  have hl0 := H.l_nonneg
  have hl3 := H.l_lt
  have hA := coefT_abs _ hl0
  obtain ⟨hZ, hT⟩ := hd.vert hth (Or.inl H.near)
  set l := ‖X - Z‖ / τ with hl
  set A := coefT l with hA_def
  set B := clip01 (l - 2) with hB_def
  set w := clip01 (2 - l) / max τ ‖X - Z‖ with hw_def
  have hB := clip01_mem (l - 2)
  have hrZ : ‖Z - X‖ = ‖X - Z‖ := norm_sub_rev _ _
  have hPhi : PhiVal τ X Z T = A • T + w • (Z - X) + B • e := rfl
  have hcorr : corr hx hy X = clip01 (2 * X.t - 1) • (Z - X) := by unfold corr; rw [hZ]
  have hVt : (Z - X).t = 0 := by rw [hZ]; simp
  refine ⟨(B - A) • e, w + clip01 (2 * X.t - 1), ?_, fun i => by simp, fun i => by simp, ?_, ?_⟩
  · rw [hPhi, hcorr, hT]; module
  · simp only [smul_t, e_t, mul_one]
    rw [abs_le]; constructor <;> linarith [abs_le.1 hA]
  · rw [real_inner_smul_right, inner_e, hVt, mul_zero, mul_zero, zero_add, norm_smul,
      norm_e, mul_one, Real.norm_eq_abs, sq_abs, hrZ]
    have hc0 := (clip01_mem (2 * X.t - 1)).1
    have hcr : 0 ≤ clip01 (2 * X.t - 1) * ‖X - Z‖ ^ 2 := mul_nonneg hc0 (sq_nonneg _)
    rcases le_or_gt l 2 with hl2 | hl2
    · have hB0 : B = 0 := by rw [hB_def]; exact clip01_eq_zero_of_le (by linarith)
      have key := H.key_ab hl2
      rw [hB0]; nlinarith [sq_nonneg A]
    · obtain ⟨e1, e2, e3⟩ := vals_c hl2 hl3
      have hBA : B - A = 1 := by rw [hB_def, e3, hA_def, e1]; ring
      have hw' : w = 0 := by rw [hw_def, e2, zero_div]
      rw [hBA, hw', zero_add]
      have := H.taus
      nlinarith

end NearCtx

/-- The near case below height one. -/
lemma near_low {τ : ℝ} {hx hy : Fin m → ℝ} {X Z T : St m} (H : NearCtx τ hx hy X Z T)
    (ht : X.t ≤ 1) : ∃ X', Box X' ∧ τ ^ 2 / 4 ≤ ⟪X' - X, PhiVal τ X Z T + corr hx hy X⟫ := by
  have hd := H.dat
  have hZt : |Z.t - X.t| ≤ ‖X - Z‖ := by
    have := t_sq_le_norm Z X
    rw [norm_sub_rev] at this
    exact abs_le_of_sq_le_sq this (norm_nonneg _)
  have hn := H.near
  have hτs := H.taus
  obtain ⟨b0, w0, hG, hb0x, hb0y, hb0t, hgain⟩ : ∃ b0 : St m, ∃ w0 : ℝ,
      PhiVal τ X Z T + corr hx hy X = b0 + w0 • (Z - X) ∧ (∀ i, |b0.x i| ≤ 2) ∧
        (∀ i, |b0.y i| ≤ 2) ∧ |b0.t| ≤ 3 ∧
        τ ^ 2 / 4 ≤ (1 + w0 / 10) * ⟪Z - X, b0⟫ + w0 * ‖Z - X‖ ^ 2 + ‖b0‖ ^ 2 / 10 := by
    rcases le_or_gt X.t (1 / 2) with hth | hth
    · exact H.decomp_nocorr hth
    · exact H.decomp_corr hth
  refine ⟨Z + (1 / 10 : ℝ) • b0, ⟨fun i => ?_, fun i => ?_, ?_⟩, ?_⟩
  · simp only [add_x, smul_x, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1 := hd.Z_box.1 i; have h2 := hb0x i
    rw [abs_le] at h1 h2 ⊢; constructor <;> linarith
  · simp only [add_y, smul_y, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1 := hd.Z_box.2.1 i; have h2 := hb0y i
    rw [abs_le] at h1 h2 ⊢; constructor <;> linarith
  · simp only [add_t, smul_t]
    have := hd.Z_box.2.2.1
    rw [abs_le] at hb0t hZt ⊢; constructor <;> nlinarith
  · rw [hG, gain_form]; exact hgain

/-- The near case above height one: the datum is the vertical. -/
lemma near_high {τ : ℝ} {hx hy : Fin m → ℝ} (hhx : ∀ i, |hx i| ≤ 1) (hhy : ∀ i, |hy i| ≤ 1)
    {X Z T : St m} (hX : Box X) (H : NearCtx τ hx hy X Z T) (ht : 1 < X.t) :
    ∃ X', Box X' ∧ τ ^ 2 / 4 ≤ ⟪X' - X, PhiVal τ X Z T + corr hx hy X⟫ := by
  have hτ := H.tau
  have hXt := abs_le.1 hX.2.2
  obtain ⟨hZ, hT⟩ := H.dat.vert (by linarith) (Or.inl H.near)
  have hr0 := norm_nonneg (X - Z)
  have hrZ : ‖Z - X‖ = ‖X - Z‖ := norm_sub_rev _ _
  have hVt : (Z - X).t = 0 := by rw [hZ]; simp
  have hcorr : corr hx hy X = Z - X := by
    unfold corr; rw [clip01_eq_one_of_ge (by linarith), one_smul, hZ]
  rcases le_or_gt (τ / 2) ‖X - Z‖ with hr2 | hr2
  · refine ⟨Z, ?_, ?_⟩
    · rw [hZ]; exact box_mk (fun i => abs_le_two_of (hhx i)) (fun i => abs_le_two_of (hhy i))
        hX.2.2
    · unfold PhiVal
      rw [hcorr, inner_add_right, inner_add_right, inner_add_right, real_inner_smul_right,
        real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq, inner_e, hVt,
        hrZ, hT, inner_neg_right, inner_e, hVt]
      have hw0 : 0 ≤ clip01 (2 - ‖X - Z‖ / τ) / max τ ‖X - Z‖ :=
        div_nonneg (clip01_mem _).1 (le_max_of_le_left hτ.le)
      have := mul_nonneg hw0 (sq_nonneg ‖X - Z‖)
      nlinarith
  · have hl : ‖X - Z‖ / τ < 1 / 2 := by rw [div_lt_iff₀ hτ]; linarith
    obtain ⟨e1, e2, e3⟩ := vals_a (div_nonneg hr0 hτ.le) (by linarith)
    refine ⟨X - e, ⟨fun i => by simpa using hX.1 i, fun i => by simpa using hX.2.1 i, ?_⟩, ?_⟩
    · simp only [sub_t, e_t]; rw [abs_le]; constructor <;> linarith
    · rw [show X - e - X = -e by abel, inner_neg_left]
      unfold PhiVal
      rw [hcorr, inner_add_right, inner_add_right, inner_add_right, real_inner_smul_right,
        real_inner_smul_right, real_inner_smul_right, inner_e', inner_e', inner_e']
      rw [hVt, hT, neg_t, e_t, e1, e3]
      simp only [mul_zero, zero_mul, add_zero]
      have := H.taus
      nlinarith

/-- **`lem:ideal`**: an explicit comparison point in the box gains at least `g₀ = τ²/4`. -/
theorem ideal_gain {τ : ℝ} (hτ : 0 < τ) (hτs : τ ≤ 1 / 1000) {hx hy : Fin m → ℝ}
    (hhx : ∀ i, |hx i| ≤ 1) (hhy : ∀ i, |hy i| ≤ 1) {X : St m} (hX : Box X)
    (D : Option (St m × St m))
    (hD : match D with
      | none => NoDatum τ hx hy X
      | some (Z, T) => Datum τ hx hy X Z T) :
    ∃ X', Box X' ∧ τ ^ 2 / 4 ≤ ⟪X' - X, Gstar τ hx hy X D⟫ := by
  have hXt := abs_le.1 hX.2.2
  have hc := clip01_mem (2 * X.t - 1)
  have up_case : X.t ≤ 1 → ∃ X', Box X' ∧ τ ^ 2 / 4 ≤ ⟪X' - X, e + corr hx hy X⟫ := by
    intro ht
    refine ⟨mk hx hy (X.t + 1), box_mk (fun i => abs_le_two_of (hhx i))
      (fun i => abs_le_two_of (hhy i)) (abs_le.2 ⟨by linarith, by linarith⟩), ?_⟩
    rw [gain_up]
    have := mul_nonneg hc.1 (sq_nonneg (rh hx hy X))
    nlinarith
  have side_case : 1 < X.t → τ / 2 ≤ rh hx hy X →
      ∃ X', Box X' ∧ τ ^ 2 / 4 ≤ ⟪X' - X, e + corr hx hy X⟫ := by
    intro ht hr
    refine ⟨mk hx hy X.t, box_mk (fun i => abs_le_two_of (hhx i))
      (fun i => abs_le_two_of (hhy i)) hX.2.2, ?_⟩
    rw [gain_side, clip01_eq_one_of_ge (by linarith), one_mul]
    nlinarith
  cases D with
  | none =>
    show ∃ X', Box X' ∧ τ ^ 2 / 4 ≤ ⟪X' - X, e + corr hx hy X⟫
    rcases le_or_gt X.t 1 with ht | ht
    · exact up_case ht
    · exact side_case ht (hD ht)
  | some ZT =>
    obtain ⟨Z, T⟩ := ZT
    have hd : Datum τ hx hy X Z T := hD
    show ∃ X', Box X' ∧ τ ^ 2 / 4 ≤ ⟪X' - X, PhiVal τ X Z T + corr hx hy X⟫
    rcases le_or_gt (3 * τ) ‖X - Z‖ with hfar | hnear
    · rw [PhiVal_far hτ hfar]
      rcases le_or_gt X.t 1 with ht | ht
      · exact up_case ht
      · rcases le_or_gt (τ / 2) (rh hx hy X) with hr | hr
        · exact side_case ht hr
        · obtain ⟨hZ, -⟩ := hd.vert (by linarith) (Or.inr hr)
          have : ‖X - Z‖ = rh hx hy X := by
            rw [hZ]; unfold rh; congr 1; apply ext' <;> simp
          linarith
    · have H : NearCtx τ hx hy X Z T := ⟨hτ, hτs, hd, hnear⟩
      rcases le_or_gt X.t 1 with ht | ht
      · exact near_low H ht
      · exact near_high hhx hhy hX H ht

end Lemmata.PolyhedralPPAD.Field
