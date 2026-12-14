module

public import Lemmata.LinearOracleStronglyConvex.Proof.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Topology.MetricSpace.Bounded
public import Lemmata.LinearOracleStronglyConvex.Proof.Geometry
public import Lemmata.LinearOracleStronglyConvex.Proof.Diameter
public import Lemmata.LinearOracleStronglyConvex.Proof.CurvedBasics
public import Lemmata.LinearOracleStronglyConvex.Proof.LiftGeometry
public import Mathlib.Tactic

/-! Paper-facing forms of the geometric lemmas of `sec:model` and `app:geometry`, assembled from
the endpoints used in the proofs: `lem:support` (ball inclusion, existence and uniqueness of the
support point, `eq:support-lip` for nonzero directions, the gradient of the support function, and
the Lipschitz bound on halfspaces), `lem:inball` as stated (including `r ≤ D/2`), and
`lem:averages`. -/

@[expose] public section
namespace Lemmata.LinearOracleStronglyConvex.Proof
open scoped InnerProductSpace
open Filter Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A support point in a nonzero direction supports the normalized direction. -/
lemma supports_normalize {S : Set E} {p x : E} (hp : p ≠ 0) (hx : Supports S p x) :
    Supports S (‖p‖⁻¹ • p) x := by
  refine ⟨hx.1, fun z hz => ?_⟩
  simp only [real_inner_smul_left]
  have := hx.2 z hz
  have hpos : 0 < ‖p‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hp)
  nlinarith

lemma norm_normalize {p : E} (hp : p ≠ 0) : ‖‖p‖⁻¹ • p‖ = 1 := by
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hp)]

/-- `lem:support`, ball inclusion in `eq:support-ball`. -/
theorem support_ball {S : Set E} {α : ℝ} (ha : 0 < α) (hS : Curved S α) {n x : E}
    (hn : ‖n‖ = 1) (hx : Supports S n x) : S ⊆ Metric.closedBall (x - α⁻¹ • n) α⁻¹ := by
  intro z hz
  have h := support_inequality ha hS hn hx hz
  rw [Metric.mem_closedBall, dist_eq_norm]
  have e : z - (x - α⁻¹ • n) = (z - x) + α⁻¹ • n := by abel
  have hsq : ‖z - (x - α⁻¹ • n)‖ ^ 2 ≤ (α⁻¹) ^ 2 := by
    rw [e, norm_add_sq_real, norm_smul, hn, inner_smul_right, Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 ha)]
    have h1 : ⟪z - x, n⟫_ℝ = -⟪n, x - z⟫_ℝ := by
      rw [real_inner_comm, ← inner_neg_right, neg_sub]
    rw [h1, norm_sub_rev z x]
    have h2 : α⁻¹ * (α / 2 * ‖x - z‖ ^ 2) = ‖x - z‖ ^ 2 / 2 := by field_simp
    have h3 : α⁻¹ * (α / 2 * ‖x - z‖ ^ 2) ≤ α⁻¹ * ⟪n, x - z⟫_ℝ :=
      mul_le_mul_of_nonneg_left h (inv_pos.2 ha).le
    nlinarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (inv_pos.2 ha).le two_ne_zero).1 hsq

/-- `lem:support`, uniqueness of the support point in a nonzero direction. -/
theorem support_unique {S : Set E} {α : ℝ} (ha : 0 < α) (hS : Curved S α) {p x z : E}
    (hp : p ≠ 0) (hx : Supports S p x) (hz : Supports S p z) : x = z := by
  have h1 := support_inequality ha hS (norm_normalize hp) (supports_normalize hp hx) hz.1
  have h2 := support_inequality ha hS (norm_normalize hp) (supports_normalize hp hz) hx.1
  have hsum : ⟪‖p‖⁻¹ • p, x - z⟫_ℝ + ⟪‖p‖⁻¹ • p, z - x⟫_ℝ = 0 := by
    rw [← inner_add_right]; simp
  rw [norm_sub_rev z x] at h2
  have : α * ‖x - z‖ ^ 2 ≤ 0 := by linarith
  have h0 : ‖x - z‖ ^ 2 ≤ 0 := by
    by_contra hc; push Not at hc; nlinarith
  have : ‖x - z‖ = 0 := by nlinarith [norm_nonneg (x - z)]
  exact sub_eq_zero.1 (norm_eq_zero.1 this)

/-- `lem:support`, existence and uniqueness of the support point of a compact set. -/
theorem support_existsUnique {S : Set E} {α : ℝ} (ha : 0 < α) (hK : IsCompact S)
    (hne : S.Nonempty) (hS : Curved S α) {p : E} (hp : p ≠ 0) : ∃! x, Supports S p x := by
  obtain ⟨x, hx, hmax⟩ := hK.exists_isMaxOn hne
    ((continuous_const.inner continuous_id).continuousOn (s := S) (f := fun z => ⟪p, z⟫_ℝ))
  refine ⟨x, ⟨hx, fun z hz => hmax hz⟩, fun z hz => support_unique ha hS hp hz ⟨hx, fun w hw => hmax hw⟩⟩

/-- `eq:support-lip` for nonzero directions. -/
theorem support_lipschitz_dir {S : Set E} {α : ℝ} (ha : 0 < α) (hS : Curved S α) {p q x z : E}
    (hp : p ≠ 0) (hq : q ≠ 0) (hx : Supports S p x) (hz : Supports S q z) :
    α * ‖x - z‖ ≤ ‖‖p‖⁻¹ • p - ‖q‖⁻¹ • q‖ :=
  support_lipschitz ha hS (norm_normalize hp) (norm_normalize hq)
    (supports_normalize hp hx) (supports_normalize hq hz)

/-- Normalization on a halfspace `⟪u,p⟫ ≥ h`: `h ‖p̂ - q̂‖ ≤ ‖p - q‖`. -/
lemma normalize_dist_le {u p q : E} {h : ℝ} (hu : ‖u‖ = 1) (hh : 0 < h)
    (hp : h ≤ ⟪u, p⟫_ℝ) (hq : h ≤ ⟪u, q⟫_ℝ) :
    h * ‖‖p‖⁻¹ • p - ‖q‖⁻¹ • q‖ ≤ ‖p - q‖ := by
  have hnp : h ≤ ‖p‖ := hp.trans (by simpa [hu] using real_inner_le_norm u p)
  have hnq : h ≤ ‖q‖ := hq.trans (by simpa [hu] using real_inner_le_norm u q)
  have hp0 : 0 < ‖p‖ := hh.trans_le hnp
  have hq0 : 0 < ‖q‖ := hh.trans_le hnq
  -- ‖p - q‖² = (‖p‖-‖q‖)² + ‖p‖‖q‖‖p̂ - q̂‖²
  have hid : ‖p‖ * ‖q‖ * ‖‖p‖⁻¹ • p - ‖q‖⁻¹ • q‖ ^ 2 = 2 * ‖p‖ * ‖q‖ - 2 * ⟪p, q⟫_ℝ := by
    rw [norm_sub_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right]
    simp only [norm_inv, norm_norm, conj_trivial]
    field_simp
    ring
  have hpq : ‖p - q‖ ^ 2 = ‖p‖ ^ 2 - 2 * ⟪p, q⟫_ℝ + ‖q‖ ^ 2 := norm_sub_sq_real p q
  have hsq : (h * ‖‖p‖⁻¹ • p - ‖q‖⁻¹ • q‖) ^ 2 ≤ ‖p - q‖ ^ 2 := by
    have hhh : h * h ≤ ‖p‖ * ‖q‖ := mul_le_mul hnp hnq hh.le hp0.le
    have hN := sq_nonneg (‖‖p‖⁻¹ • p - ‖q‖⁻¹ • q‖)
    have : h ^ 2 * ‖‖p‖⁻¹ • p - ‖q‖⁻¹ • q‖ ^ 2 ≤ ‖p‖ * ‖q‖ * ‖‖p‖⁻¹ • p - ‖q‖⁻¹ • q‖ ^ 2 := by
      nlinarith
    nlinarith [sq_nonneg (‖p‖ - ‖q‖)]
  exact (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).1 hsq

/-- `lem:support`, the support map is `1/(αh)`-Lipschitz on every halfspace `⟪u,p⟫ ≥ h`. -/
theorem support_lipschitz_half {S : Set E} {α : ℝ} (ha : 0 < α) (hS : Curved S α) {u p q x z : E}
    {h : ℝ} (hu : ‖u‖ = 1) (hh : 0 < h) (hp : h ≤ ⟪u, p⟫_ℝ) (hq : h ≤ ⟪u, q⟫_ℝ)
    (hx : Supports S p x) (hz : Supports S q z) : ‖x - z‖ ≤ ‖p - q‖ / (α * h) := by
  have hnp : h ≤ ‖p‖ := hp.trans (by simpa [hu] using real_inner_le_norm u p)
  have hnq : h ≤ ‖q‖ := hq.trans (by simpa [hu] using real_inner_le_norm u q)
  have hp0 : p ≠ 0 := norm_pos_iff.1 (hh.trans_le hnp)
  have hq0 : q ≠ 0 := norm_pos_iff.1 (hh.trans_le hnq)
  have h1 := support_lipschitz_dir ha hS hp0 hq0 hx hz
  have h2 := normalize_dist_le hu hh hp hq
  rw [le_div_iff₀ (mul_pos ha hh)]
  nlinarith [norm_nonneg (x - z)]

/-- `lem:support`, the support function `σ_S(q) = ⟪q, v(q)⟫` has gradient `v(p)` at `p ≠ 0`. -/
theorem support_hasGradient {S : Set E} {α : ℝ} [CompleteSpace E] (ha : 0 < α) (hS : Curved S α)
    {atom : E → E} (ho : ∀ q, Supports S q (atom q)) {p : E} (hp : p ≠ 0) :
    HasGradientAt (fun q => ⟪q, atom q⟫_ℝ) (atom p) p := by
  rw [hasGradientAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleO_nhds_zero]
  -- the remainder is `⟪p+v, atom (p+v) - atom p⟫`, between `0` and `‖v‖ ‖atom (p+v) - atom p‖`
  have hrem (v : E) : ⟪p + v, atom (p + v)⟫_ℝ - ⟪p, atom p⟫_ℝ -
      (InnerProductSpace.toDual ℝ E (atom p)) v = ⟪p + v, atom (p + v) - atom p⟫_ℝ := by
    rw [InnerProductSpace.toDual_apply_apply, inner_sub_right, inner_add_left (x := p) (y := v)
      (z := atom p), real_inner_comm (atom p) v]
    ring
  have hbound (v : E) : |⟪p + v, atom (p + v) - atom p⟫_ℝ| ≤ ‖v‖ * ‖atom (p + v) - atom p‖ := by
    have h0 : 0 ≤ ⟪p + v, atom (p + v) - atom p⟫_ℝ := by
      rw [inner_sub_right]; linarith [(ho (p + v)).2 (atom p) (ho p).1]
    have h1 : ⟪p, atom (p + v) - atom p⟫_ℝ ≤ 0 := by
      rw [inner_sub_right]; linarith [(ho p).2 (atom (p + v)) (ho (p + v)).1]
    rw [abs_of_nonneg h0]
    have : ⟪p + v, atom (p + v) - atom p⟫_ℝ ≤ ⟪v, atom (p + v) - atom p⟫_ℝ := by
      rw [inner_add_left]; linarith
    exact this.trans (real_inner_le_norm _ _)
  -- continuity of the support map at `p`
  have hcont : Tendsto (fun v : E => ‖atom (p + v) - atom p‖) (𝓝 0) (𝓝 0) := by
    have hn : Tendsto (fun v : E => ‖p + v‖⁻¹ • (p + v)) (𝓝 0) (𝓝 (‖p‖⁻¹ • p)) := by
      have hc : ContinuousAt (fun w : E => ‖w‖⁻¹ • w) p :=
        ((continuous_norm.continuousAt).inv₀ (norm_ne_zero_iff.2 hp)).smul continuousAt_id
      have ht : Tendsto (fun v : E => p + v) (𝓝 0) (𝓝 p) := by
        simpa using (tendsto_const_nhds (x := p)).add (tendsto_id (x := 𝓝 (0:E)))
      exact hc.tendsto.comp ht
    have hupper : Tendsto (fun v : E => α⁻¹ * ‖‖p + v‖⁻¹ • (p + v) - ‖p‖⁻¹ • p‖) (𝓝 0) (𝓝 0) := by
      have := (hn.sub_const (‖p‖⁻¹ • p)).norm
      simpa using this.const_mul α⁻¹
    have hev : ∀ᶠ v in 𝓝 (0:E), p + v ≠ 0 := by
      have : ∀ᶠ v in 𝓝 (0:E), ‖v‖ < ‖p‖ :=
        (tendsto_norm_zero (E := E)).eventually (gt_mem_nhds (norm_pos_iff.2 hp))
      filter_upwards [this] with v hv hpv
      have : p = -v := by rw [← sub_eq_zero, sub_neg_eq_add, hpv]
      rw [this, norm_neg] at hv; exact lt_irrefl _ hv
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (Eventually.of_forall fun v => norm_nonneg _) ?_
    filter_upwards [hev] with v hv
    have := support_lipschitz_dir ha hS hv hp (ho (p + v)) (ho p)
    rw [le_inv_mul_iff₀ ha]; linarith
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [hcont.eventually (gt_mem_nhds hc)] with v hv
  rw [hrem, Real.norm_eq_abs]
  calc |⟪p + v, atom (p + v) - atom p⟫_ℝ| ≤ ‖v‖ * ‖atom (p + v) - atom p‖ := hbound v
    _ ≤ ‖v‖ * c := mul_le_mul_of_nonneg_left hv.le (norm_nonneg v)
    _ = c * ‖v‖ := mul_comm _ _

/-- `lem:inball` as stated: two opposite linear minimizations give the ball, its lower radius
bound, and `r ≤ D/2`. -/
theorem inball_two_lmo {S : Set E} {α : ℝ} (ha : 0 < α) (hK : IsCompact S) (hS : Curved S α)
    (hD : 0 < Metric.diam S) {g sp sm : E} (hg : g ≠ 0)
    (hsp : sp ∈ S ∧ ∀ z ∈ S, ⟪g, sp⟫_ℝ ≤ ⟪g, z⟫_ℝ)
    (hsm : sm ∈ S ∧ ∀ z ∈ S, ⟪-g, sm⟫_ℝ ≤ ⟪-g, z⟫_ℝ) :
    Metric.closedBall ((1/2:ℝ) • sp + (1/2:ℝ) • sm) (α * ‖sp - sm‖ ^ 2 / 8) ⊆ S ∧
      α ^ 3 * Metric.diam S ^ 4 / 128 ≤ α * ‖sp - sm‖ ^ 2 / 8 ∧
      α * ‖sp - sm‖ ^ 2 / 8 ≤ Metric.diam S / 2 := by
  have hne : S.Nonempty := ⟨sp, hsp.1⟩
  obtain ⟨x, hx, z, hz, hxz⟩ := diameter_pair hK hne
  set n : E := -(‖g‖⁻¹ • g) with hn
  have hgn : 0 < ‖g‖ := norm_pos_iff.2 hg
  have hnu : ‖n‖ = 1 := by rw [hn, norm_neg]; exact norm_normalize hg
  have hmax : Supports S n sp := by
    refine ⟨hsp.1, fun w hw => ?_⟩
    have := hsp.2 w hw
    simp only [hn, inner_neg_left, real_inner_smul_left]
    have hpos : 0 < ‖g‖⁻¹ := inv_pos.2 hgn
    nlinarith
  have hmin : Supports S (-n) sm := by
    refine ⟨hsm.1, fun w hw => ?_⟩
    have := hsm.2 w hw
    simp only [hn, neg_neg, real_inner_smul_left]
    simp only [inner_neg_left] at this
    have hpos : 0 < ‖g‖⁻¹ := inv_pos.2 hgn
    nlinarith
  obtain ⟨hball, hrad⟩ := two_atom_inball ha hS hx hz hxz hnu hmax hmin
  refine ⟨hball, hrad, ?_⟩
  have hr : 0 < α * ‖sp - sm‖ ^ 2 / 8 := lt_of_lt_of_le (by positivity) hrad
  have := inball_diam hK hr hnu hball
  linarith

/-- `lem:averages`: intersections and weighted Minkowski averages of `1`-strongly convex sets are
`1`-strongly convex, and so are unit balls. -/
theorem averages :
    (∀ {ι : Type} (A : ι → Set E), (∀ i, Curved (A i) 1) → Curved (⋂ i, A i) 1) ∧
    (∀ (A B : Set E) (η : ℝ), η ∈ Set.Icc (0:ℝ) 1 → Curved A 1 → Curved B 1 →
      Curved (mixSet η A B) 1) ∧
    (∀ c : E, Curved (Metric.closedBall c 1) 1) :=
  ⟨fun _ h => curved_iInter h, fun _ _ _ hη hA hB => mix_curved hη zero_le_one hA hB,
    closedBall_one_curved⟩

end Lemmata.LinearOracleStronglyConvex.Proof
