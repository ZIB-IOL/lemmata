module

public import Lemmata.RollingBallRegret.Unknown.Expectation
public import Lemmata.RollingBallRegret.Scaling
public import Mathlib.Tactic

/-! Positive spatial and loss scaling for lower-bound instances. Exact
maximum rolling radius is preserved by applying the inverse dilation to
any larger candidate on the same carrier. -/

@[expose] public section
namespace Lemmata.RollingBallRegret.Unknown
open scoped Pointwise RealInnerProductSpace
variable {n T : ℕ} {D L r d l : ℝ}

noncomputable def dilate (C : Body (0 : Space n) D r) (hd : 0 < d) :
    Body (0 : Space n) (d * D) (d * r) where
  carrier := d • C.carrier
  compact := C.compact.image (continuous_const_smul d)
  convex := C.convex.smul d
  anchor_mem := ⟨0, C.anchor_mem, smul_zero _⟩
  diameter := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hd]
    exact mul_le_mul_of_nonneg_left (C.diameter _ hx _ hy) hd.le
  rolling := by
    rintro _ ⟨z, hz, rfl⟩ q hq hmax b hb
    have sup (x) (hx : x ∈ C.carrier) : ⟪q, x⟫ ≤ ⟪q, z⟫ := by
      have h := hmax (d • x) (Set.smul_mem_smul_set hx)
      rwa [real_inner_smul_right, real_inner_smul_right, mul_le_mul_iff_right₀ hd] at h
    have bound : ‖d⁻¹ • b‖ ≤ r := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd), inv_mul_le_iff₀ hd]
      exact hb
    refine ⟨_, C.rolling z hz q hq sup _ bound, ?_⟩
    dsimp only
    rw [smul_add, smul_sub, smul_inv_smul₀ hd.ne', smul_smul]

theorem dilate_mem {C : Body (0 : Space n) D r} (hd : 0 < d) {x : Space n} :
    d • x ∈ (dilate C hd).carrier ↔ x ∈ C.carrier := by
  constructor
  · rintro ⟨y, hy, h⟩
    have he := congrArg (d⁻¹ • ·) h
    rw [inv_smul_smul₀ hd.ne', inv_smul_smul₀ hd.ne'] at he
    exact he ▸ hy
  exact fun h => ⟨x, h, rfl⟩

theorem dilate_diam {C : Body (0 : Space n) D r} (hd : 0 < d)
    (he : Metric.diam C.carrier = D) : Metric.diam (dilate C hd).carrier = d * D := by
  have hD : 0 ≤ D := he ▸ Metric.diam_nonneg
  apply le_antisymm (Metric.diam_le_of_forall_dist_le (mul_nonneg hd.le hD) fun x hx y hy => by
    rw [dist_eq_norm]; exact (dilate C hd).diameter _ hx _ hy)
  rw [← le_div_iff₀' hd]
  apply he.ge.trans
  apply Metric.diam_le_of_forall_dist_le (div_nonneg Metric.diam_nonneg hd.le)
  intro x hx y hy
  have h := Metric.dist_le_diam_of_mem (dilate C hd).compact.isBounded
    ((dilate_mem hd).mpr hx) ((dilate_mem hd).mpr hy)
  rwa [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hd,
    ← dist_eq_norm, ← le_div_iff₀' hd] at h

theorem dilate_maximum {C : Body (0 : Space n) D r} (hd : 0 < d)
    (hm : MaximumRadius C) : MaximumRadius (dilate C hd) := by
  intro b B he
  let F : Body (0 : Space n) D (d⁻¹ * b) :=
    { dilate B (inv_pos.mpr hd) with
      diameter := by
        intro x hx y hy
        simpa [inv_mul_cancel_left₀ hd.ne'] using
          (dilate B (inv_pos.mpr hd)).diameter x hx y hy }
  rw [← inv_mul_le_iff₀ hd]
  apply hm _ F
  ext x
  change x ∈ d⁻¹ • B.carrier ↔ x ∈ C.carrier
  rw [he]
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    simpa only [inv_smul_smul₀ hd.ne'] using hz
  exact fun hx => ⟨d • x, (dilate_mem hd).mpr hx, inv_smul_smul₀ hd.ne' x⟩

noncomputable def dilateOracle {C : Body (0 : Space n) D r} (O : Oracle C) (hd : 0 < d) :
    Oracle (dilate C hd) where
  answer q := d • O.answer q
  feasible q := (dilate_mem hd).mpr (O.feasible q)
  minimizes := by
    rintro q _ ⟨x, hx, rfl⟩
    rw [real_inner_smul_right, real_inner_smul_right]
    exact mul_le_mul_of_nonneg_left (O.minimizes q x hx) hd.le
  at_zero := by simp [O.at_zero]

noncomputable def Loss.scale (f : Loss n) (hd : 0 < d) (hl : 0 < l) : Loss n where
  value x := d * l * f.value (d⁻¹ • x)
  gradient x := l • f.gradient (d⁻¹ • x)
  measurable := (continuous_const_smul l).measurable.comp
    (f.measurable.comp (continuous_const_smul _).measurable)
  convex := by
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ a b ha hb hab
    dsimp only
    rw [smul_add, smul_comm d⁻¹ a, smul_comm d⁻¹ b]
    have h := mul_le_mul_of_nonneg_left
      (f.convex.2 (Set.mem_univ (d⁻¹ • x)) (Set.mem_univ (d⁻¹ • y)) ha hb hab)
      (mul_nonneg hd.le hl.le)
    simp only [smul_eq_mul] at h ⊢
    linarith
  support x u := by
    rw [← mul_sub]
    apply (mul_le_mul_of_nonneg_left (f.support _ _) (mul_nonneg hd.le hl.le)).trans_eq
    rw [← smul_sub, real_inner_smul_right, real_inner_smul_left]
    field_simp

noncomputable def Oblivious.scale (e : Oblivious n T D L r) (hd : 0 < d) (hl : 0 < l) :
    Oblivious n T (d * D) (l * L) (d * r) where
  body := dilate e.body hd
  oracle := dilateOracle e.oracle hd
  measurable_oracle := (continuous_const_smul d).measurable.comp e.measurable_oracle
  loss t := (e.loss t).scale hd hl
  bounded t ht x := by
    change ‖l • _‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hl]
    exact mul_le_mul_of_nonneg_left (e.bounded t ht _) hl.le

theorem Oblivious.Exact.scale {e : Oblivious n T D L r} (h : e.Exact) (hd : 0 < d) (hl : 0 < l) :
    (e.scale hd hl).Exact := ⟨dilate_diam hd h.1, dilate_maximum hd h.2⟩

end Lemmata.RollingBallRegret.Unknown
