module

public import Lemmata.LinearOracleStronglyConvex.Proof.SolverDefs
public import Lemmata.FrankWolfe.Defs
public import Mathlib.Topology.MetricSpace.Bounded
public import Lemmata.FrankWolfe.Proof.Scaling
public import Lemmata.LinearOracleStronglyConvex.Proof.Halfspace
public import Lemmata.LinearOracleStronglyConvex.Proof.Diameter
public import Mathlib.Tactic

/-! Uniformly convex sets in the power convention of Lemmata (`IsUniformlyConvexSet S α q`:
`θx+(1-θ)z+θ(1-θ)α‖x-z‖^q w ∈ S` for unit `w`): the scaling inequality at support points
(from Lemmata's `uniformlyConvex_scaling`), uniqueness of support points, the inexact upper
model of the projection dual on halfspaces, and the ball from two linear minimizations. -/

@[expose] public section
namespace Lemmata.LinearOracleStronglyConvex.Proof
open scoped InnerProductSpace
open Lemmata.FrankWolfe (IsUniformlyConvexSet)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Scaling inequality at a support point (inner-product form of Lemmata's
`uniformlyConvex_scaling`): `α ‖n‖ ‖x - z‖^q ≤ ⟪n, x - z⟫`. -/
theorem uc_support_inequality {S : Set E} {α q : ℝ} (hS : IsUniformlyConvexSet S α q)
    {n x z : E} (hx : Supports S n x) (hz : z ∈ S) :
    α * ‖n‖ * ‖x - z‖ ^ q ≤ ⟪n, x - z⟫_ℝ := by
  have hmin : ∀ y ∈ S, innerSL ℝ (-n) x ≤ innerSL ℝ (-n) y := by
    intro y hy
    simp only [innerSL_apply_apply, inner_neg_left]
    linarith [hx.2 y hy]
  have h := Lemmata.FrankWolfe.uniformlyConvex_scaling hS (innerSL ℝ (-n)) hx.1 hmin hz
  rw [innerSL_apply_norm, norm_neg, norm_sub_rev z x, innerSL_apply_apply, inner_neg_left,
    ← inner_neg_right, neg_sub] at h
  exact h

/-- Support points of a uniformly convex set in a nonzero direction are unique. -/
theorem uc_support_unique {S : Set E} {α q : ℝ} (ha : 0 < α) (hq : 0 < q)
    (hS : IsUniformlyConvexSet S α q) {p x z : E} (hp : p ≠ 0)
    (hx : Supports S p x) (hz : Supports S p z) : x = z := by
  have h₁ := uc_support_inequality hS hx hz.1
  have h₂ := uc_support_inequality hS hz hx.1
  rw [norm_sub_rev z x] at h₂
  have hsum : ⟪p, x - z⟫_ℝ + ⟪p, z - x⟫_ℝ = 0 := by rw [← inner_add_right]; simp
  have hpos : 0 < α * ‖p‖ := mul_pos ha (norm_pos_iff.2 hp)
  have h0 : ‖x - z‖ ^ q ≤ 0 := by
    by_contra hc; push Not at hc; nlinarith [mul_pos hpos hc]
  have : ‖x - z‖ ^ q = 0 := le_antisymm h0 (Real.rpow_nonneg (norm_nonneg _) _)
  rw [Real.rpow_eq_zero (norm_nonneg _) hq.ne'] at this
  exact sub_eq_zero.1 (norm_eq_zero.1 this)

/-- The scalar step of the inexact model: for `c > 0`, `ρ > 0` and `q ≥ 2`,
`a d - c ρ^{2-q} ... `: if `0 ≤ a`, `0 ≤ d`, then `a d - k d^q ≤ a^2/(4 k ρ^{q-2}) + k ρ^q`. -/
lemma split_bound {a d k ρ q : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d) (hk : 0 < k) (hρ : 0 < ρ)
    (hq : 2 ≤ q) : a * d - k * d ^ q ≤ a ^ 2 / (4 * (k * ρ ^ (q - 2))) + k * ρ ^ q := by
  have hc : 0 < k * ρ ^ (q - 2) := mul_pos hk (Real.rpow_pos_of_pos hρ _)
  have hamgm : a * d ≤ a ^ 2 / (4 * (k * ρ ^ (q - 2))) + (k * ρ ^ (q - 2)) * d ^ 2 := by
    rw [div_add' _ _ _ (by positivity), le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (a - 2 * (k * ρ ^ (q - 2)) * d)]
  have hρq : ρ ^ q = ρ ^ (q - 2) * ρ ^ 2 := by
    rw [← Real.rpow_natCast ρ 2, ← Real.rpow_add hρ]; norm_num
  by_cases hdρ : ρ ≤ d
  · -- k d^q ≥ k ρ^{q-2} d^2
    have hdq : d ^ q = d ^ (q - 2) * d ^ 2 := by
      have hd0 : 0 < d := hρ.trans_le hdρ
      rw [← Real.rpow_natCast d 2, ← Real.rpow_add hd0]; norm_num
    have hmono : ρ ^ (q - 2) ≤ d ^ (q - 2) := Real.rpow_le_rpow hρ.le hdρ (by linarith)
    have : (k * ρ ^ (q - 2)) * d ^ 2 ≤ k * d ^ q := by
      rw [hdq]; nlinarith [mul_le_mul_of_nonneg_right hmono (sq_nonneg d), hk.le]
    nlinarith [Real.rpow_nonneg hρ.le q]
  · push Not at hdρ
    have h1 : a * d ≤ a * ρ := mul_le_mul_of_nonneg_left hdρ.le ha
    have h2 : a * ρ ≤ a ^ 2 / (4 * (k * ρ ^ (q - 2))) + (k * ρ ^ (q - 2)) * ρ ^ 2 := by
      rw [div_add' _ _ _ (by positivity), le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (a - 2 * (k * ρ ^ (q - 2)) * ρ)]
    have h3 : 0 ≤ k * d ^ q := mul_nonneg hk.le (Real.rpow_nonneg hd _)
    rw [hρq]; nlinarith

/-- The inexact upper model of the dual on a halfspace (uniformly convex sets): for every
`ρ > 0`, `G(t) ≤ G(p) + ⟪∇G(p), t-p⟫ + (1+1/(2αhρ^{q-2}))/2 ‖t-p‖² + αhρ^q` for `p ∈ Q_h`. -/
theorem uc_half_dual_upper {S : Set E} {atom : E → E} {α q h ρ : ℝ} (ha : 0 < α) (hq : 2 ≤ q)
    (hh : 0 < h) (hρ : 0 < ρ) (hS : IsUniformlyConvexSet S α q) (ho : SupportOracle S atom)
    {u : E} (hu : ‖u‖ = 1) (y p t : E) (hp : p ∈ halfSet u h) :
    dualValue atom y t ≤ dualValue atom y p + ⟪p + atom p - y, t - p⟫_ℝ +
      (1 + 1 / (2 * α * h * ρ ^ (q - 2))) / 2 * ‖t - p‖ ^ 2 + α * h * ρ ^ q := by
  have hn : h ≤ ‖p‖ :=
    (show h ≤ ⟪u, p⟫_ℝ from hp).trans (by simpa [hu] using real_inner_le_norm u p)
  let d := atom t - atom p
  have hsc := uc_support_inequality hS (ho p) (ho t).1
  -- ⟪p, d⟫ ≤ -α h ‖d‖^q
  have hpd : ⟪p, d⟫_ℝ ≤ -(α * h * ‖d‖ ^ q) := by
    have hd' : ‖atom p - atom t‖ = ‖d‖ := norm_sub_rev _ _
    have he : ⟪p, d⟫_ℝ = -⟪p, atom p - atom t⟫_ℝ := by
      simp only [d]; rw [← inner_neg_right, neg_sub]
    have hm : α * h * ‖d‖ ^ q ≤ α * ‖p‖ * ‖d‖ ^ q :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn ha.le)
        (Real.rpow_nonneg (norm_nonneg _) _)
    rw [hd'] at hsc
    rw [he]; linarith
  -- ⟪t, d⟫ ≤ ‖t - p‖ ‖d‖ - α h ‖d‖^q ≤ split bound
  have htd : ⟪t, d⟫_ℝ ≤ ‖t - p‖ * ‖d‖ - α * h * ‖d‖ ^ q := by
    have : ⟪t, d⟫_ℝ = ⟪t - p, d⟫_ℝ + ⟪p, d⟫_ℝ := by rw [← inner_add_left]; abel_nf
    rw [this]; linarith [real_inner_le_norm (t - p) d]
  have hsplit := split_bound (norm_nonneg (t - p)) (norm_nonneg d) (by positivity : 0 < α * h) hρ hq
  -- the identity for the dual value
  have hid : dualValue atom y t - dualValue atom y p - ⟪p + atom p - y, t - p⟫_ℝ =
      ‖t - p‖ ^ 2 / 2 + ⟪t, d⟫_ℝ := by
    simp only [dualValue, atomModel, d]
    rw [norm_sub_sq_real]
    simp only [inner_sub_left, inner_sub_right, inner_add_left, real_inner_comm,
      real_inner_self_eq_norm_sq]
    ring
  have hfin : ‖t - p‖ ^ 2 / (4 * (α * h * ρ ^ (q - 2))) =
      (1 / (2 * α * h * ρ ^ (q - 2))) / 2 * ‖t - p‖ ^ 2 := by
    field_simp
    ring
  nlinarith [hid, htd, hsplit, hfin]


/-- The point at distance `α‖x-z‖^q/4` from the midpoint in a unit direction lies in `S`. -/
lemma uc_mid_point {S : Set E} {α q : ℝ} (hS : IsUniformlyConvexSet S α q) {x z n : E}
    (hx : x ∈ S) (hz : z ∈ S) (hn : ‖n‖ = 1) :
    (1/2:ℝ) • x + (1/2:ℝ) • z + (α * ‖x - z‖ ^ q / 4) • n ∈ S := by
  have h := hS x hx z hz (1/2) ⟨by norm_num, by norm_num⟩ n hn
  convert h using 2 <;> ring_nf

/-- A convex set containing `m` and every point `m + R n` with `‖n‖ = 1` contains `B(m, R)`. -/
lemma ball_of_sphere {S : Set E} (hc : Convex ℝ S) {m : E} {R : ℝ} (hm : m ∈ S)
    (hsph : ∀ n : E, ‖n‖ = 1 → m + R • n ∈ S) : Metric.closedBall m R ⊆ S := by
  intro w hw
  rw [Metric.mem_closedBall, dist_eq_norm] at hw
  by_cases hwm : w = m
  · rw [hwm]; exact hm
  have hpos : 0 < ‖w - m‖ := norm_pos_iff.2 (sub_ne_zero.2 hwm)
  have hR : 0 < R := hpos.trans_le hw
  have hn : ‖‖w - m‖⁻¹ • (w - m)‖ = 1 := by simp [norm_smul, hpos.ne']
  have hp := hsph _ hn
  have ht : ‖w - m‖ / R ∈ Set.Icc (0:ℝ) 1 := ⟨by positivity, (div_le_one hR).2 hw⟩
  have hconv := hc hm hp (sub_nonneg.2 ht.2) ht.1 (by ring)
  have he : (1 - ‖w - m‖ / R) • m + (‖w - m‖ / R) • (m + R • (‖w - m‖⁻¹ • (w - m))) = w := by
    rw [smul_add, smul_smul, smul_smul, show ‖w - m‖ / R * R * ‖w - m‖⁻¹ = 1 by field_simp, one_smul]
    module
  rwa [he] at hconv

/-- The midpoint ball of radius `α‖x-z‖^q/4` lies in a convex uniformly convex set. -/
lemma uc_mid_ball {S : Set E} {α q : ℝ} (hc : Convex ℝ S)
    (hS : IsUniformlyConvexSet S α q) {x z : E} (hx : x ∈ S) (hz : z ∈ S) :
    Metric.closedBall ((1/2:ℝ) • x + (1/2:ℝ) • z) (α * ‖x - z‖ ^ q / 4) ⊆ S :=
  ball_of_sphere hc (hc hx hz (by norm_num) (by norm_num) (by norm_num))
    (fun n hn => uc_mid_point hS hx hz hn)

/-- `lem:inball` for uniformly convex sets: the two atoms `a = LMO(v)`, `b = LMO(-v)` give the
ball `B((a+b)/2, α‖b-a‖^q/4) ⊆ S` with `α(αD^q/2)^q/4 ≤ r ≤ D/2`. -/
theorem uc_two_atom_inball {S : Set E} {atom : E → E} {α q : ℝ} (ha : 0 < α) (hq : 0 ≤ q)
    (hK : IsCompact S) (hc : Convex ℝ S) (hS : IsUniformlyConvexSet S α q)
    (ho : SupportOracle S atom) (hD : 0 < Metric.diam S) {v : E} (hv : v ≠ 0) :
    let a := atom (-v); let b := atom v
    let r := α * ‖b - a‖ ^ q / 4
    Metric.closedBall ((1/2:ℝ) • a + (1/2:ℝ) • b) r ⊆ S ∧
      α * (α * Metric.diam S ^ q / 2) ^ q / 4 ≤ r ∧ r ≤ Metric.diam S / 2 := by
  intro a b r
  set D := Metric.diam S
  have hball : Metric.closedBall ((1/2:ℝ) • a + (1/2:ℝ) • b) r ⊆ S := by
    have := uc_mid_ball hc hS (ho (-v)).1 (ho v).1
    rwa [norm_sub_rev] at this
  obtain ⟨x, hx, z, hz, hxz⟩ := diameter_pair hK ⟨_, (ho v).1⟩
  have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv
  set n := ‖v‖⁻¹ • v
  have hn : ‖n‖ = 1 := by simp [n, norm_smul, hvn.ne']
  set m := (1/2:ℝ) • x + (1/2:ℝ) • z
  set R := α * ‖x - z‖ ^ q / 4
  have hplus := uc_mid_point hS hx hz hn
  have hminus := uc_mid_point hS hx hz (show ‖-n‖ = 1 by rw [norm_neg, hn])
  change m + R • n ∈ S at hplus; change m + R • (-n) ∈ S at hminus
  have hb := (ho v).2 _ hplus
  have ha' := (ho (-v)).2 _ hminus
  have hvn' : ⟪v, n⟫_ℝ = ‖v‖ := by
    simp only [n, real_inner_smul_right, real_inner_self_eq_norm_sq]; field_simp
  simp only [inner_add_right, real_inner_smul_right, inner_neg_left, inner_neg_right, hvn'] at hb ha'
  -- ⟪v, b - a⟫ ≥ 2 R ‖v‖
  have hgap : 2 * R * ‖v‖ ≤ ⟪v, b - a⟫_ℝ := by
    rw [inner_sub_right]; change _ ≤ ⟪v, atom v⟫_ℝ - ⟪v, atom (-v)⟫_ℝ; nlinarith
  have hwidth : 2 * R ≤ ‖b - a‖ := by
    have hcs := real_inner_le_norm v (b - a)
    exact le_of_mul_le_mul_right (by nlinarith) hvn
  have hRD : 2 * R = α * D ^ q / 2 := by simp only [R, hxz]; ring
  have hlow : α * (α * D ^ q / 2) ^ q / 4 ≤ r := by
    have h0 : 0 ≤ α * D ^ q / 2 := by positivity
    have hmono := Real.rpow_le_rpow h0 (hRD ▸ hwidth) hq
    simp only [r]; nlinarith [ha.le]
  have hrpos : 0 < r := lt_of_lt_of_le (by positivity) hlow
  exact ⟨hball, hlow, by linarith [inball_diam hK hrpos hn hball]⟩


/-- The diameter of a compact `(α, q)`-uniformly convex set satisfies `α D^{q-1} ≤ 2`. -/
theorem uc_diam_bound {S : Set E} {α q : ℝ} (ha : 0 ≤ α) (hK : IsCompact S)
    (hc : Convex ℝ S) (hS : IsUniformlyConvexSet S α q) (hD : 0 < Metric.diam S) :
    α * Metric.diam S ^ (q - 1) ≤ 2 := by
  have hne : S.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    rw [h, Metric.diam_empty] at hD; exact lt_irrefl _ hD
  obtain ⟨x, hx, z, hz, hxz⟩ := diameter_pair hK hne
  set D := Metric.diam S
  have hball := uc_mid_ball hc hS hx hz
  rw [hxz] at hball
  have hxz0 : x - z ≠ 0 := by intro h0; rw [h0, norm_zero] at hxz; linarith
  have hu : ‖‖x - z‖⁻¹ • (x - z)‖ = 1 := by simp [norm_smul, norm_ne_zero_iff.2 hxz0]
  have hDq : D ^ q = D ^ (q - 1) * D := by
    rw [← Real.rpow_add_one hD.ne']; ring_nf
  rcases eq_or_lt_of_le ha with h0 | hpos
  · rw [← h0]; norm_num
  have hr : 0 < α * D ^ q / 4 := by have := Real.rpow_pos_of_pos hD q; positivity
  have h2 := inball_diam hK hr hu hball
  rw [hDq] at h2
  have : α * D ^ (q - 1) * D ≤ 2 * D := by nlinarith
  exact le_of_mul_le_mul_right this hD

end Lemmata.LinearOracleStronglyConvex.Proof
