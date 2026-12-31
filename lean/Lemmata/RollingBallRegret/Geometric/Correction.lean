module

public import Lemmata.RollingBallRegret.Geometry
public import Lemmata.RollingBallRegret.Segment
public import Mathlib.Tactic

/-!
# One geometric correction

`tex/addenda/inner_radius_geometric.tex`, Definition 2 and Lemma 3.

The state is a pair `(z, k)` of a virtual iterate and the center of a certified
ball. If `z` lies outside `k + r𝔹`, one support query in the direction
`v = (z - k)/‖z - k‖` yields a new certified center `s = y - r v`, and the
correction moves both points. For every comparator `u` in the body, the
potential `½‖z-u‖² + ½‖k-u‖²` drops by a fixed amount, and the separation
`‖z - k‖` does not increase.
-/

@[expose] public section
namespace Lemmata.RollingBallRegret.Geometric

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The coefficient `λ = b e / (b + 2D)²` of (5), with `e = b - r`. -/
noncomputable def stepSize (D r b : ℝ) : ℝ := b * (b - r) / (b + 2 * D) ^ 2

/-- The potential `V_u(z, k)` of (3). -/
noncomputable def potential (u : E) (p : E × E) : ℝ :=
  ‖p.1 - u‖ ^ 2 / 2 + ‖p.2 - u‖ ^ 2 / 2

/-- The separation `‖z - k‖`. -/
noncomputable def sep (p : E × E) : ℝ := ‖p.1 - p.2‖

/-- The per-call drop guaranteed by Lemma 3 at separation `b`. -/
noncomputable def drop (D r b : ℝ) : ℝ := (b - r) ^ 2 / 2 * (b / (b + 2 * D)) ^ 2

/-- Definition 2: the corrected state, given the reply `y = LMO_C(-v)`.
Here `v = (z-k)/‖z-k‖`, `s = y - r v`, `d = s - k`. -/
noncomputable def corr (D r : ℝ) (p : E × E) (y : E) : E × E :=
  let a := p.1 - p.2
  let d := y - r • (‖a‖⁻¹ • a) - p.2
  let l := stepSize D r ‖a‖
  (p.1 - l • (a + d), p.2 + l • d)

/-- Pure inner-product core of Lemma 3, in the variables `a = z - k`,
`d = s - k` and `w = k - u`. The hypotheses are the two support inequalities
`⟨v, y - u⟩ ≥ 0`, `⟨v, d⟩ ≥ 0` (multiplied by `‖a‖`) and `‖d‖ ≤ D`. -/
theorem correction_core (a d w : E) {r D : ℝ} (hr : 0 ≤ r) (hb : r < ‖a‖)
    (h1 : 0 ≤ ⟪a, w⟫ + ⟪a, d⟫ + r * ‖a‖) (h2 : 0 ≤ ⟪a, d⟫) (h3 : ‖d‖ ≤ D) :
    drop D r ‖a‖ ≤
      (‖a + w‖ ^ 2 / 2 + ‖w‖ ^ 2 / 2) -
        (‖a + w - stepSize D r ‖a‖ • (a + d)‖ ^ 2 / 2 + ‖w + stepSize D r ‖a‖ • d‖ ^ 2 / 2) ∧
    ‖a - stepSize D r ‖a‖ • (a + (2 : ℝ) • d)‖ ≤ ‖a‖ := by
  set b := ‖a‖ with hbdef
  set l := stepSize D r b with hl
  have hb0 : 0 < b := hr.trans_lt hb
  have hD : 0 ≤ D := (norm_nonneg d).trans h3
  have hM : 0 < b + 2 * D := by linarith
  have hl0 : 0 ≤ l := by
    simp only [hl, stepSize]; exact div_nonneg (mul_nonneg hb0.le (by linarith)) (by positivity)
  have hlM : l * (b + 2 * D) ^ 2 = b * (b - r) := by
    simp only [hl, stepSize]; field_simp
  have hAA : ⟪a, a⟫ = b ^ 2 := real_inner_self_eq_norm_sq a
  have hdd : ⟪d, d⟫ = ‖d‖ ^ 2 := real_inner_self_eq_norm_sq d
  have hAd : ⟪a, d⟫ ≤ b * D :=
    (real_inner_le_norm a d).trans (mul_le_mul_of_nonneg_left h3 hb0.le)
  have hd2 : ‖d‖ ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (norm_nonneg d) h3 2
  have hda := real_inner_comm a d
  have hwa := real_inner_comm a w
  have hwd := real_inner_comm d w
  -- The `F`-norm bound (7): `‖a+d‖² + ‖d‖² ≤ (b+2D)²`.
  have hF : ⟪a, a⟫ + 2 * ⟪a, d⟫ + 2 * ⟪d, d⟫ ≤ (b + 2 * D) ^ 2 := by nlinarith
  -- The width sign (8) gives `‖a + 2d‖² ≤ (b+2D)²` and `⟪a, a+2d⟫ ≥ b²`.
  have hG : ⟪a, a⟫ + 4 * ⟪a, d⟫ + 4 * ⟪d, d⟫ ≤ (b + 2 * D) ^ 2 := by nlinarith
  constructor
  · -- Exact expansion of the potential change.
    have hexp : (‖a + w‖ ^ 2 / 2 + ‖w‖ ^ 2 / 2) -
        (‖a + w - l • (a + d)‖ ^ 2 / 2 + ‖w + l • d‖ ^ 2 / 2) =
        l * (⟪a, a⟫ + ⟪a, w⟫ + ⟪a, d⟫) - l ^ 2 / 2 * (⟪a, a⟫ + 2 * ⟪a, d⟫ + 2 * ⟪d, d⟫) := by
      simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_sub_left,
        inner_sub_right, real_inner_smul_left, real_inner_smul_right]
      rw [real_inner_comm d a, real_inner_comm w a, real_inner_comm w d]
      ring
    rw [hexp]
    -- Margin (6): `⟪F, (z-u, k-u)⟫ ≥ b e`.
    have hmargin : b * (b - r) ≤ ⟪a, a⟫ + ⟪a, w⟫ + ⟪a, d⟫ := by nlinarith
    have hlow : l * (b * (b - r)) - l ^ 2 / 2 * (b + 2 * D) ^ 2 ≤
        l * (⟪a, a⟫ + ⟪a, w⟫ + ⟪a, d⟫) - l ^ 2 / 2 * (⟪a, a⟫ + 2 * ⟪a, d⟫ + 2 * ⟪d, d⟫) := by
      have := mul_le_mul_of_nonneg_left hmargin hl0
      have := mul_le_mul_of_nonneg_left hF (by positivity : 0 ≤ l ^ 2 / 2)
      linarith
    refine le_trans (le_of_eq ?_) hlow
    simp only [drop, hl, stepSize]
    field_simp
    ring
  · -- Separation: `‖a - l(a+2d)‖² ≤ b² - 2 l b² + l b e ≤ b²`.
    have hsq : ‖a - l • (a + (2 : ℝ) • d)‖ ^ 2 =
        ⟪a, a⟫ - 2 * l * (⟪a, a⟫ + 2 * ⟪a, d⟫) +
          l ^ 2 * (⟪a, a⟫ + 4 * ⟪a, d⟫ + 4 * ⟪d, d⟫) := by
      simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_sub_left,
        inner_sub_right, real_inner_smul_left, real_inner_smul_right]
      rw [real_inner_comm d a]
      ring
    have hle : ‖a - l • (a + (2 : ℝ) • d)‖ ^ 2 ≤ b ^ 2 := by
      rw [hsq]
      have h4 := mul_le_mul_of_nonneg_left hG (by positivity : 0 ≤ l ^ 2)
      have h5 : l ^ 2 * (b + 2 * D) ^ 2 = l * (b * (b - r)) := by rw [← hlM]; ring
      have h6 : l * (b * (b - r)) ≤ l * b ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ hl0; nlinarith
      nlinarith
    exact le_of_pow_le_pow_left₀ two_ne_zero hb0.le hle

end Lemmata.RollingBallRegret.Geometric

/-! ## Lemma 3 on the unknown body -/

namespace Lemmata.RollingBallRegret.Geometric

open scoped RealInnerProductSpace

variable {n : ℕ} {x₀ : Space n} {D r : ℝ}

/-- The query `-v`, `v = (z-k)/‖z-k‖`, whose reply is a support point in direction `v`. -/
noncomputable def corrQuery (p : Space n × Space n) : Space n :=
  -(‖p.1 - p.2‖⁻¹ • (p.1 - p.2))

theorem stepSize_mem {D r b : ℝ} (hr : 0 ≤ r) (hb : r < b) (hD : 0 ≤ D) :
    0 ≤ stepSize D r b ∧ stepSize D r b ≤ 1 := by
  have hb0 : 0 < b := hr.trans_lt hb
  have hM : 0 < (b + 2 * D) ^ 2 := by positivity
  unfold stepSize
  refine ⟨div_nonneg (mul_nonneg hb0.le (by linarith)) hM.le, (div_le_one hM).mpr ?_⟩
  nlinarith

/-- If `k + r𝔹 ⊆ C` and `‖z - k‖ > r`, the reply to `corrQuery`
gives a corrected state whose center is again in the core, whose separation is no
larger, and whose potential is smaller by `drop` for every comparator in `C`. -/
theorem one_correction (C : Body x₀ D r) (O : Oracle C) (hr : 0 ≤ r)
    {p : Space n × Space n} (hk : p.2 ∈ C.core) (hb : r < sep p) :
    (corr D r p (O.answer (corrQuery p))).2 ∈ C.core ∧
    sep (corr D r p (O.answer (corrQuery p))) ≤ sep p ∧
    ∀ u ∈ C.carrier,
      drop D r (sep p) ≤ potential u p - potential u (corr D r p (O.answer (corrQuery p))) := by
  obtain ⟨z, k⟩ := p
  simp only [sep] at hb ⊢
  set a := z - k with ha
  set b := ‖a‖ with hbdef
  have hb0 : 0 < b := hr.trans_lt hb
  set v : Space n := b⁻¹ • a with hv
  have hav : a = b • v := by rw [hv, smul_smul, mul_inv_cancel₀ hb0.ne', one_smul]
  have hvn : ‖v‖ = 1 := by
    rw [hv, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hb0), inv_mul_cancel₀ hb0.ne']
  have hq : corrQuery (z, k) = -v := rfl
  set y := O.answer (-v) with hy
  set s := y + r • (-v) with hs
  set d := s - k with hd
  obtain ⟨hs_core, hs_min⟩ := O.core_reply C hr (q := -v) (by simpa using hvn)
  have hkC : k ∈ C.carrier := C.core_subset hr hk
  have hsC : s ∈ C.carrier := C.core_subset hr hs_core
  have hD : 0 ≤ D := (norm_nonneg _).trans (C.diameter _ hkC _ hkC)
  have h3 : ‖d‖ ≤ D := C.diameter _ hsC _ hkC
  -- `⟨v, d⟩ ≥ 0`: the width sign (8).
  have h2' : 0 ≤ ⟪v, d⟫ := by
    have := hs_min k hk
    simp only [hd, inner_sub_right, inner_neg_left] at this ⊢; linarith
  have hcorr : corr D r (z, k) (O.answer (corrQuery (z, k))) =
      (z - stepSize D r b • (a + d), k + stepSize D r b • d) := by
    simp only [corr, hq, ← hy, hd, hs, ← ha, ← hbdef, ← hv]
    congr 2 <;> simp [sub_eq_add_neg]
  rw [hcorr]
  obtain ⟨hl0, hl1⟩ := stepSize_mem hr hb hD
  refine ⟨?_, ?_, ?_⟩
  · have := C.core_convex hk hs_core (sub_nonneg.mpr hl1) hl0 (sub_add_cancel 1 _)
    convert this using 1
    simp only [hd, smul_sub, sub_smul, one_smul]; abel
  · have h := (correction_core a d (k - k) hr hb (by
      simp only [sub_self, inner_zero_right, zero_add]
      rw [hav, real_inner_smul_left]; positivity) (by
      rw [hav, real_inner_smul_left]; positivity) h3).2
    convert h using 2
    simp only [ha, two_smul, smul_add]; abel
  · intro u hu
    have h1' : 0 ≤ ⟪v, k - u⟫ + ⟪v, d⟫ + r := by
      have hm := O.minimizes (-v) u hu
      have hvv : ⟪v, v⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hvn]; norm_num
      have hyd : y = d + k + r • v := by
        simp only [hd, hs, smul_neg]; abel
      rw [← hy, hyd] at hm
      simp only [inner_neg_left, inner_add_right, inner_sub_right, real_inner_smul_right,
        hvv] at hm ⊢
      linarith
    have hinner : ∀ x, ⟪a, x⟫ = b * ⟪v, x⟫ := fun x => by rw [← real_inner_smul_left, ← hav]
    have h := (correction_core a d (k - u) hr hb (by
      rw [hinner, hinner, ← hbdef]; nlinarith [mul_nonneg hb0.le h1']) (by
      rw [hinner]; positivity) h3).1
    have e1 : z - u = a + (k - u) := by rw [ha]; abel
    have e2 : z - stepSize D r b • (a + d) - u = a + (k - u) - stepSize D r b • (a + d) := by
      rw [ha]; abel
    have e3 : k + stepSize D r b • d - u = (k - u) + stepSize D r b • d := by abel
    simp only [potential, e1, e2, e3]
    exact h

end Lemmata.RollingBallRegret.Geometric
