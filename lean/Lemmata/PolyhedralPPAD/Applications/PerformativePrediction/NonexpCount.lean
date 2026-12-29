module

public import Lemmata.PolyhedralPPAD.Applications.PerformativePrediction.Ellipsoid
public import Lemmata.PolyhedralPPAD.Applications.PerformativePrediction.Cuts
public import Lemmata.PolyhedralPPAD.Applications.PerformativePrediction.Retraining

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# `lem:nonexp` and `lem:monotone`: evaluation counts of the central-cut method

Manuscript: Appendix `app:algorithms`, Lemmas `lem:nonexp`, `lem:monotone` and their proofs.

The ellipsoid iteration `ellRun` (`Ellipsoid.lean`) is run in a finite-dimensional real inner
product space `W` of dimension `d ≥ 1`, from the ball `B̄(c, D₂ + ν)`, with the residual cut
`v = q − S(Πq)` of the manuscript. The model is exact real arithmetic with oracle access to the
map (to the field for `lem:monotone`); each step makes one evaluation at the current center, and
`ellRun_congr` shows the run depends on the oracle only through these evaluations.

* `exists_fixed_nonexp`: a nonexpansive self-map of a nonempty compact convex set has a fixed
  point (the residual attains its infimum, which is `0` by `exists_small_res`);
* `nonexp_count`: with exact evaluations, among the first `ellCount d (D₂+ν) (ν/4)` centers
  `q` one passes the test `‖q − S(Πq)‖ ≤ ν`, and then `Πq` has residual at most `ν`;
* `nonexp_count_inexact`: with answers `ṽ(q)` accurate to `ν²/(128(ν + ‖q − c‖ + D₂))` and the
  test `‖ṽ(q)‖ ≤ 3ν/4`, the same holds among the first `ellCount d (D₂+ν) (ν/16)` centers;
* `log_count_le`, `ellCount_nonexp_le`: `ellCount d (D₂+ν) (ν/2^m) ≤ 2(m+1)d(d+1) log(2+D₂/ν)
  + 2`, i.e. `O(d² log(2 + D₂/ν))` evaluations;
* `monotone_count`: `lem:monotone` with exact field evaluations: regularization
  `G = F + μ(· − c)`, `μ = η/(4D₂² + 1)`, step `λ = μ/(K+μ)²`, precision
  `ν = η/(2(H + 2D₂/λ))` with `H = ‖F(c)‖ + (K+μ)D₂`; among the first `ellCount d (D₂+ν) (ν/4)`
  centers `q` one gives `x = Πq` with `⟨F(x), x − u⟩ ≤ η` on `X`;
* `monotone_count_inexact`: the same with field answers `F̃` whose error, multiplied by `λ`, is
  within the accuracy of `nonexp_count_inexact` (errors in `F` are multiplied by at most `λ`).

For the rational implementation see `OracleInstance.lean`.
-/

namespace Lemmata.PolyhedralPPAD.Performative

open Set Metric Module
open scoped RealInnerProductSpace

section Fixed

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- A nonexpansive self-map of a nonempty compact convex set has a fixed point. -/
theorem exists_fixed_nonexp {X : Set W} (hcpt : IsCompact X) (hX : Convex ℝ X)
    (hne : X.Nonempty) {S : W → W} (hS : MapsTo S X X)
    (hnx : ∀ x ∈ X, ∀ y ∈ X, ‖S x - S y‖ ≤ ‖x - y‖) : ∃ z ∈ X, S z = z := by
  obtain ⟨c, hc⟩ := hne
  obtain ⟨R, hR⟩ := hcpt.isBounded.subset_closedBall c
  have hR' : ∀ x ∈ X, ‖x - c‖ ≤ R := fun x hx => by simpa [dist_eq_norm] using hR hx
  have hcont : ContinuousOn (fun x => ‖S x - x‖) X := by
    have hL : LipschitzOnWith 1 S X := LipschitzOnWith.of_dist_le_mul fun x hx y hy => by
      simpa [dist_eq_norm] using hnx x hx y hy
    exact (hL.continuousOn.sub continuousOn_id).norm
  obtain ⟨z, hz, hmin⟩ := hcpt.exists_isMinOn ⟨c, hc⟩ hcont
  refine ⟨z, hz, ?_⟩
  have h0 : ‖S z - z‖ ≤ 0 := by
    refine le_of_forall_pos_le_add fun ν hν => ?_
    obtain ⟨w, hw, hres⟩ := exists_small_res hcpt hX hc hR' hS hnx hν
    have : ‖S z - z‖ ≤ ‖S w - w‖ := hmin hw
    linarith
  exact (sub_eq_zero.1 (norm_le_zero_iff.1 h0))

end Fixed

section Count

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

omit [FiniteDimensional ℝ W] in
/-- `U = S ∘ Π` is nonexpansive on all of `W`. -/
lemma comp_proj_nonexp {X : Set W} {P : W → W}
    (hP : ∀ a, P a ∈ X ∧ ∀ w ∈ X, ⟪a - P a, w - P a⟫ ≤ 0) {S : W → W}
    (hnx : ∀ x ∈ X, ∀ y ∈ X, ‖S x - S y‖ ≤ ‖x - y‖) (a b : W) :
    ‖S (P a) - S (P b)‖ ≤ ‖a - b‖ :=
  (hnx _ (hP a).1 _ (hP b).1).trans (proj_nonexp_cvx hP a b)

/-- **`lem:nonexp`, evaluation count, exact evaluations.** Run the central-cut method from
`B̄(c, D₂ + ν)` with the cut `q − S(Πq)`. Among the first `ellCount d (D₂+ν) (ν/4)` centers
`q` one has `‖q − S(Πq)‖ ≤ ν`, and for it `‖S(Πq) − Πq‖ ≤ ν`. -/
theorem nonexp_count (hd : 0 < finrank ℝ W) {X : Set W} (hcpt : IsCompact X)
    (hX : Convex ℝ X) {P : W → W} (hP : ∀ a, P a ∈ X ∧ ∀ w ∈ X, ⟪a - P a, w - P a⟫ ≤ 0)
    {c : W} {D₂ : ℝ} (hD : ∀ x ∈ X, ‖x - c‖ ≤ D₂) {S : W → W} (hS : MapsTo S X X)
    (hnx : ∀ x ∈ X, ∀ y ∈ X, ‖S x - S y‖ ≤ ‖x - y‖) {ν : ℝ} (hν : 0 < ν) :
    ∃ k < ellCount (finrank ℝ W) (D₂ + ν) (ν / 4),
      ‖(ellRun (fun q => q - S (P q)) c (D₂ + ν) k).1
          - S (P (ellRun (fun q => q - S (P q)) c (D₂ + ν) k).1)‖ ≤ ν ∧
      ‖S (P (ellRun (fun q => q - S (P q)) c (D₂ + ν) k).1)
          - P (ellRun (fun q => q - S (P q)) c (D₂ + ν) k).1‖ ≤ ν := by
  obtain ⟨z, hz, hfix⟩ := exists_fixed_nonexp hcpt hX ⟨P c, (hP c).1⟩ hS hnx
  have hU := comp_proj_nonexp hP hnx
  have hUz : S (P z) = z := by rw [proj_fix hP hz, hfix]
  obtain ⟨k, hk, hstop⟩ := ell_stop_count (g := fun q => q - S (P q))
    (stop := fun q => ‖q - S (P q)‖ ≤ ν) (c := c) (z := z) (R := D₂ + ν) (r := ν / 4) hd (by positivity)
    (by linarith [hD z hz]) (fun q hq => by
      have hq' : ν < ‖q - S (P q)‖ := lt_of_not_ge hq
      refine ⟨fun h0 => by rw [h0, norm_zero] at hq'; linarith, fun y hy => ?_⟩
      rw [mem_closedBall, dist_eq_norm] at hy
      exact (cut_ball (U := fun q => S (P q)) hU hUz hν.le hq' hy).le)
  exact ⟨k, hk, hstop, stop_good hP hS hstop⟩

/-- **`lem:nonexp`, evaluation count, inexact evaluations.** With answers `ṽ(q)` within
`ν²/(128(ν + ‖q − c‖ + D₂))` of `q − S(Πq)`, cut with `ṽ` and stop when `‖ṽ(q)‖ ≤ 3ν/4`
(retained ball of radius `ν/16`). Among the first `ellCount d (D₂+ν) (ν/16)` centers one stops,
and for it `‖S(Πq) − Πq‖ ≤ ν`. -/
theorem nonexp_count_inexact (hd : 0 < finrank ℝ W) {X : Set W} (hcpt : IsCompact X)
    (hX : Convex ℝ X) {P : W → W} (hP : ∀ a, P a ∈ X ∧ ∀ w ∈ X, ⟪a - P a, w - P a⟫ ≤ 0)
    {c : W} {D₂ : ℝ} (hD : ∀ x ∈ X, ‖x - c‖ ≤ D₂) {S : W → W} (hS : MapsTo S X X)
    (hnx : ∀ x ∈ X, ∀ y ∈ X, ‖S x - S y‖ ≤ ‖x - y‖) {ν : ℝ} (hν : 0 < ν) {vt : W → W}
    (hacc : ∀ q, ‖vt q - (q - S (P q))‖ ≤ ν ^ 2 / (128 * (ν + ‖q - c‖ + D₂))) :
    ∃ k < ellCount (finrank ℝ W) (D₂ + ν) (ν / 16),
      ‖vt (ellRun vt c (D₂ + ν) k).1‖ ≤ 3 * ν / 4 ∧
      ‖S (P (ellRun vt c (D₂ + ν) k).1) - P (ellRun vt c (D₂ + ν) k).1‖ ≤ ν := by
  obtain ⟨z, hz, hfix⟩ := exists_fixed_nonexp hcpt hX ⟨P c, (hP c).1⟩ hS hnx
  have hU := comp_proj_nonexp hP hnx
  have hUz : S (P z) = z := by rw [proj_fix hP hz, hfix]
  have hD₂ : 0 ≤ D₂ := (norm_nonneg _).trans (hD z hz)
  obtain ⟨k, hk, hstop⟩ := ell_stop_count (g := vt) (stop := fun q => ‖vt q‖ ≤ 3 * ν / 4)
    (c := c) (z := z) (R := D₂ + ν) (r := ν / 16) hd (by positivity) (by linarith [hD z hz])
    (fun q hq => by
      have hq' : 3 * ν / 4 < ‖vt q‖ := lt_of_not_ge hq
      refine ⟨fun h0 => by rw [h0, norm_zero] at hq'; linarith, fun y hy => ?_⟩
      rw [mem_closedBall, dist_eq_norm] at hy
      have := (inexact_cut (U := fun q => S (P q)) hU hUz hν (hD z hz) (hacc q) hq' hy).2
      rw [← neg_sub, inner_neg_right]
      linarith)
  refine ⟨k, hk, hstop, stop_good hP hS ?_⟩
  exact inexact_stop hν hD₂ (hacc _) hstop

/-- `log(2^m(1+x)) ≤ (m+1) log(2+x)` for `x ≥ 0`. -/
lemma log_count_le (m : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    Real.log (2 ^ m * (1 + x)) ≤ (m + 1) * Real.log (2 + x) := by
  have h2 : (2 : ℝ) ^ m ≤ (2 + x) ^ m := pow_le_pow_left₀ (by norm_num) (by linarith) m
  have : 2 ^ m * (1 + x) ≤ (2 + x) ^ (m + 1) := by
    rw [pow_succ]
    exact mul_le_mul h2 (by linarith) (by linarith) (by positivity)
  calc Real.log (2 ^ m * (1 + x)) ≤ Real.log ((2 + x) ^ (m + 1)) :=
        Real.log_le_log (by positivity) this
    _ = (m + 1) * Real.log (2 + x) := by rw [Real.log_pow]; push_cast; ring

/-- **The `O(d² log(2 + D₂/ν))` count.** `ellCount d (D₂+ν) (ν/2^m) ≤
2(m+1)d(d+1) log(2 + D₂/ν) + 2`. -/
lemma ellCount_nonexp_le (d m : ℕ) {D₂ ν : ℝ} (hD₂ : 0 ≤ D₂) (hν : 0 < ν) :
    (ellCount d (D₂ + ν) (ν / 2 ^ m) : ℝ)
      ≤ 2 * (m + 1) * (d : ℝ) * (d + 1) * Real.log (2 + D₂ / ν) + 2 := by
  have hr : 0 < ν / 2 ^ m := by positivity
  have hrR : ν / 2 ^ m ≤ D₂ + ν :=
    (div_le_self hν.le (one_le_pow₀ (by norm_num))).trans (by linarith)
  have h1 := ellCount_le d hr hrR
  have e : (D₂ + ν) / (ν / 2 ^ m) = 2 ^ m * (1 + D₂ / ν) := by field_simp; ring
  rw [e] at h1
  have h2 := log_count_le m (div_nonneg hD₂ hν.le)
  have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2 * (d : ℝ) * (d + 1))
  nlinarith

end Count

section Monotone

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- The regularized field `G = F + μ(· − c)`. -/
def vreg (F : W → W) (μ : ℝ) (c x : W) : W := F x + μ • (x - c)

/-- The projected step `S(x) = Π(x − λG(x))`. -/
def pstep (P G : W → W) (l : ℝ) (x : W) : W := P (x - l • G x)

/-- `μ = η/(4D₂² + 1)`. -/
noncomputable def monoMu (η D₂ : ℝ) : ℝ := η / (4 * D₂ ^ 2 + 1)

/-- `λ = μ/(K + μ)²`. -/
noncomputable def monoStep (η D₂ K : ℝ) : ℝ := monoMu η D₂ / (K + monoMu η D₂) ^ 2

/-- The precision `ν = η/(2(H + 2D₂/λ))` passed to `lem:nonexp`, with
`H = ‖F(c)‖ + (K + μ)D₂` the bound on `‖G‖` over `X`. -/
noncomputable def monoPrec (η D₂ K H₀ : ℝ) : ℝ :=
  η / (2 * (H₀ + (K + monoMu η D₂) * D₂ + 2 * D₂ / monoStep η D₂ K))

lemma monoMu_pos {η D₂ : ℝ} (hη : 0 < η) : 0 < monoMu η D₂ := by unfold monoMu; positivity

lemma monoStep_pos {η D₂ K : ℝ} (hη : 0 < η) (hK : 0 ≤ K) : 0 < monoStep η D₂ K := by
  have := monoMu_pos (D₂ := D₂) hη
  unfold monoStep; positivity

lemma monoPrec_pos {η D₂ K H₀ : ℝ} (hη : 0 < η) (hD₂ : 0 < D₂) (hK : 0 ≤ K) (hH : 0 ≤ H₀) :
    0 < monoPrec η D₂ K H₀ := by
  have := monoMu_pos (D₂ := D₂) hη
  have := monoStep_pos (D₂ := D₂) hη hK
  unfold monoPrec; positivity

/-- The regularized field is `(K + μ)`-Lipschitz. -/
lemma vreg_lip {X : Set W} {F : W → W} {K μ : ℝ} {c : W} (hμ : 0 ≤ μ)
    (hlip : ∀ x ∈ X, ∀ y ∈ X, ‖F x - F y‖ ≤ K * ‖x - y‖) :
    ∀ x ∈ X, ∀ y ∈ X, ‖vreg F μ c x - vreg F μ c y‖ ≤ (K + μ) * ‖x - y‖ := by
  intro x hx y hy
  have e : vreg F μ c x - vreg F μ c y = (F x - F y) + μ • (x - y) := by
    simp only [vreg, smul_sub]; abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_of_nonneg hμ]
  linarith [hlip x hx y hy]

/-- The regularized field is `μ`-strongly monotone and `(K + μ)`-Lipschitz. -/
lemma vreg_spec {X : Set W} {F : W → W} {K μ : ℝ} {c : W} (hμ : 0 ≤ μ)
    (hmono : ∀ x ∈ X, ∀ y ∈ X, 0 ≤ ⟪F x - F y, x - y⟫)
    (hlip : ∀ x ∈ X, ∀ y ∈ X, ‖F x - F y‖ ≤ K * ‖x - y‖) :
    (∀ x ∈ X, ∀ y ∈ X, μ * ‖x - y‖ ^ 2 ≤ ⟪vreg F μ c x - vreg F μ c y, x - y⟫) ∧
      ∀ x ∈ X, ∀ y ∈ X, ‖vreg F μ c x - vreg F μ c y‖ ≤ (K + μ) * ‖x - y‖ := by
  have e : ∀ x y, vreg F μ c x - vreg F μ c y = (F x - F y) + μ • (x - y) := by
    intro x y; simp only [vreg, smul_sub]; abel
  refine ⟨fun x hx y hy => ?_, fun x hx y hy => ?_⟩
  · rw [e, inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq]
    simp only [RCLike.conj_to_real]
    linarith [hmono x hx y hy]
  · rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg hμ]
    linarith [hlip x hx y hy]

/-- The projected step of the regularized field is a nonexpansive self-map of `X`. -/
lemma pstep_nonexp {X : Set W} {P : W → W}
    (hP : ∀ a, P a ∈ X ∧ ∀ w ∈ X, ⟪a - P a, w - P a⟫ ≤ 0) {F : W → W} {K η D₂ : ℝ} {c : W}
    (hK : 0 ≤ K) (hη : 0 < η) (hmono : ∀ x ∈ X, ∀ y ∈ X, 0 ≤ ⟪F x - F y, x - y⟫)
    (hlip : ∀ x ∈ X, ∀ y ∈ X, ‖F x - F y‖ ≤ K * ‖x - y‖) :
    MapsTo (pstep P (vreg F (monoMu η D₂) c) (monoStep η D₂ K)) X X ∧
      ∀ x ∈ X, ∀ y ∈ X, ‖pstep P (vreg F (monoMu η D₂) c) (monoStep η D₂ K) x
        - pstep P (vreg F (monoMu η D₂) c) (monoStep η D₂ K) y‖ ≤ ‖x - y‖ := by
  have hμ := monoMu_pos (D₂ := D₂) hη
  obtain ⟨hGm, hGl⟩ := vreg_spec (c := c) hμ.le hmono hlip
  refine ⟨fun x _ => (hP _).1, fun x hx y hy => ?_⟩
  have h := proj_step_sq hP hμ.le (by linarith) hGm hGl hx hy
  have h1 : (1 - monoMu η D₂ ^ 2 / (K + monoMu η D₂) ^ 2) * ‖x - y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
    have : 0 ≤ monoMu η D₂ ^ 2 / (K + monoMu η D₂) ^ 2 := by positivity
    nlinarith [sq_nonneg ‖x - y‖]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
    (h.trans h1)

/-- **Gap from residual** (proof of `lem:monotone`): if `x ∈ X` has residual at most
`monoPrec η D₂ K H₀` (any `H₀ ≥ ‖F(c)‖`) under the projected step of the regularized field, then `⟨F(x), x − u⟩ ≤ η` on `X`. -/
theorem mono_gap {X : Set W} {P : W → W}
    (hP : ∀ a, P a ∈ X ∧ ∀ w ∈ X, ⟪a - P a, w - P a⟫ ≤ 0) {c : W} (hc : c ∈ X) {D₂ : ℝ}
    (hD₂ : 0 < D₂) (hD : ∀ x ∈ X, ‖x - c‖ ≤ D₂) {F : W → W} {K : ℝ} (hK : 0 ≤ K)
    (hlip : ∀ x ∈ X, ∀ y ∈ X, ‖F x - F y‖ ≤ K * ‖x - y‖) {η : ℝ} (hη : 0 < η) {x : W}
    (hx : x ∈ X) {H₀ : ℝ} (hH₀ : ‖F c‖ ≤ H₀)
    (hres : ‖pstep P (vreg F (monoMu η D₂) c) (monoStep η D₂ K) x - x‖
      ≤ monoPrec η D₂ K H₀) :
    ∀ u ∈ X, ⟪F x, x - u⟫ ≤ η := by
  intro u hu
  set μ := monoMu η D₂
  set l := monoStep η D₂ K
  set G := vreg F μ c
  have hμ : 0 < μ := monoMu_pos hη
  have hl : 0 < l := monoStep_pos hη hK
  have hGl := vreg_lip (c := c) hμ.le hlip
  set H := H₀ + (K + μ) * D₂
  have hH : ‖G x‖ ≤ H := by
    have hGc : G c = F c := by simp [G, vreg]
    have h1 : ‖G x - G c‖ ≤ (K + μ) * ‖x - c‖ := hGl x hx c hc
    have h2 := norm_le_insert' (G x) (G c)
    rw [hGc] at h1 h2
    have := mul_le_mul_of_nonneg_left (hD x hx) (by linarith : (0 : ℝ) ≤ K + μ)
    simp only [H]; linarith
  have hp : P (x - l • G x) ∈ X := (hP _).1
  have hup : ‖u - P (x - l • G x)‖ ≤ 2 * D₂ := by
    rw [show u - P (x - l • G x) = (u - c) - (P (x - l • G x) - c) by abel]
    exact (norm_sub_le _ _).trans (by linarith [hD u hu, hD _ hp])
  have hgap := gap_of_step hP hl hu hH hup
  have hH0 : 0 ≤ H := by have := (norm_nonneg (F c)).trans hH₀; positivity
  have hB : 0 < H + 2 * D₂ / l := by positivity
  have hstep : ‖x - P (x - l • G x)‖ ≤ η / (2 * (H + 2 * D₂ / l)) := by
    rw [norm_sub_rev]; exact hres
  have h1 : ⟪G x, x - u⟫ ≤ η / 2 := by
    refine hgap.trans ?_
    calc (H + 2 * D₂ / l) * ‖x - P (x - l • G x)‖
        ≤ (H + 2 * D₂ / l) * (η / (2 * (H + 2 * D₂ / l))) :=
          mul_le_mul_of_nonneg_left hstep hB.le
      _ = η / 2 := by field_simp
  have e : ⟪G x, x - u⟫ = ⟪F x, x - u⟫ + μ * ⟪x - c, x - u⟫ := by
    simp only [G, vreg, inner_add_left, inner_smul_left, RCLike.conj_to_real]
  have hxu : ‖x - u‖ ≤ 2 * D₂ := by
    rw [show x - u = (x - c) - (u - c) by abel]
    exact (norm_sub_le _ _).trans (by linarith [hD u hu, hD x hx])
  have h2 : -⟪x - c, x - u⟫ ≤ D₂ * (2 * D₂) := by
    have := neg_abs_le ⟪x - c, x - u⟫
    have := (abs_real_inner_le_norm (x - c) (x - u)).trans
      (mul_le_mul (hD x hx) hxu (norm_nonneg _) hD₂.le)
    linarith
  have h3 : μ * (D₂ * (2 * D₂)) ≤ η / 2 := by
    simp only [μ, monoMu]
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h2 hμ.le]

end Monotone

section MonotoneCount

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- **The precision of `lem:monotone` is polynomial in the input.** With
`M = (2+D₂)(2+H₀)(2+K)(2+η)(2+1/η)`, `2 + D₂/ν ≤ 22M⁸` for `ν = monoPrec η D₂ K H₀`. -/
lemma monoPrec_le {η D₂ K H₀ : ℝ} (hη : 0 < η) (hD₂ : 0 < D₂) (hK : 0 ≤ K) (hH : 0 ≤ H₀) :
    2 + D₂ / monoPrec η D₂ K H₀
      ≤ 22 * ((2 + D₂) * (2 + H₀) * (2 + K) * (2 + η) * (2 + 1 / η)) ^ 8 := by
  set μ := monoMu η D₂
  have hμ : 0 < μ := monoMu_pos hη
  have hμη : μ ≤ η := div_le_self hη.le (by nlinarith)
  set M := (2 + D₂) * (2 + H₀) * (2 + K) * (2 + η) * (2 + 1 / η)
  have hu : 0 < 1 / η := by positivity
  have hM1 : 1 ≤ M := by
    have : (1 : ℝ) ≤ (2 + D₂) * (2 + H₀) := by nlinarith
    have : (1 : ℝ) ≤ (2 + D₂) * (2 + H₀) * (2 + K) := by nlinarith
    have : (1 : ℝ) ≤ (2 + D₂) * (2 + H₀) * (2 + K) * (2 + η) := by nlinarith
    simp only [M]; nlinarith
  -- every atom is at most `M`
  have key : ∀ {x : ℝ}, 0 ≤ x → ∀ {y : ℝ}, 1 ≤ y → x ≤ x * y := fun hx _ hy =>
    le_mul_of_one_le_right hx hy
  have ha : 2 + D₂ ≤ M := by
    have h1 := key (x := 2 + D₂) (by positivity) (y := 2 + H₀) (by linarith)
    have h2 := key (x := (2 + D₂) * (2 + H₀)) (by positivity) (y := 2 + K) (by linarith)
    have h3 := key (x := (2 + D₂) * (2 + H₀) * (2 + K)) (by positivity) (y := 2 + η)
      (by linarith)
    have h4 := key (x := (2 + D₂) * (2 + H₀) * (2 + K) * (2 + η)) (by positivity)
      (y := 2 + 1 / η) (by linarith)
    linarith
  have hb : 2 + H₀ ≤ M := by
    have e : M = (2 + H₀) * ((2 + D₂) * (2 + K) * (2 + η) * (2 + 1 / η)) := by simp only [M]; ring
    rw [e]; exact key (by positivity) (by
      have : (1 : ℝ) ≤ (2 + D₂) * (2 + K) := by nlinarith
      have : (1 : ℝ) ≤ (2 + D₂) * (2 + K) * (2 + η) := by nlinarith
      nlinarith)
  have hce : (2 + K) * (2 + η) ≤ M := by
    have e : M = ((2 + K) * (2 + η)) * ((2 + D₂) * (2 + H₀) * (2 + 1 / η)) := by
      simp only [M]; ring
    rw [e]; exact key (by positivity) (by
      have : (1 : ℝ) ≤ (2 + D₂) * (2 + H₀) := by nlinarith
      nlinarith)
  have hg : 2 + 1 / η ≤ M := by
    have e : M = (2 + 1 / η) * ((2 + D₂) * (2 + H₀) * (2 + K) * (2 + η)) := by
      simp only [M]; ring
    rw [e]; exact key (by positivity) (by
      have : (1 : ℝ) ≤ (2 + D₂) * (2 + H₀) := by nlinarith
      have : (1 : ℝ) ≤ (2 + D₂) * (2 + H₀) * (2 + K) := by nlinarith
      nlinarith)
  clear_value M
  have hkm : K + μ ≤ M := by
    have : K + μ ≤ (2 + K) * (2 + η) := by nlinarith [mul_nonneg hK hη.le]
    linarith
  have hD : D₂ ≤ M := by linarith
  have hH' : H₀ ≤ M := by linarith
  have hg' : 1 / η ≤ M := by linarith
  have ht : 4 * D₂ ^ 2 + 1 ≤ 4 * M ^ 2 := by
    have h1 : (2 + D₂) ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (by positivity) ha 2
    have h2 : 4 * D₂ ^ 2 + 1 ≤ 4 * (2 + D₂) ^ 2 := by nlinarith
    linarith
  have e : D₂ / monoPrec η D₂ K H₀
      = 2 * D₂ * (1 / η) * (H₀ + (K + μ) * D₂ + 2 * D₂ * (K + μ) ^ 2 * (4 * D₂ ^ 2 + 1)
        * (1 / η)) := by
    simp only [monoPrec, monoStep, μ, monoMu]
    field_simp
  have hf : D₂ / monoPrec η D₂ K H₀ ≤ 2 * M * M * (M + M * M + 2 * M * M ^ 2 * (4 * M ^ 2) * M) := by
    rw [e]
    gcongr
  have hM3 : M ^ 3 ≤ M ^ 8 := pow_le_pow_right₀ hM1 (by norm_num)
  have hM4 : M ^ 4 ≤ M ^ 8 := pow_le_pow_right₀ hM1 (by norm_num)
  have hM0 : 1 ≤ M ^ 8 := one_le_pow₀ hM1
  have e2 : 2 * M * M * (M + M * M + 2 * M * M ^ 2 * (4 * M ^ 2) * M)
      = 2 * M ^ 3 + 2 * M ^ 4 + 16 * M ^ 8 := by ring
  linarith

/-- `log(2 + D₂/ν) ≤ log 22 + 8(log(2+D₂) + log(2+H₀) + log(2+K) + log(2+η) + log(2+1/η))`. -/
lemma monoPrec_log_le {η D₂ K H₀ : ℝ} (hη : 0 < η) (hD₂ : 0 < D₂) (hK : 0 ≤ K)
    (hH : 0 ≤ H₀) :
    Real.log (2 + D₂ / monoPrec η D₂ K H₀) ≤ Real.log 22 + 8 * (Real.log (2 + D₂)
      + Real.log (2 + H₀) + Real.log (2 + K) + Real.log (2 + η) + Real.log (2 + 1 / η)) := by
  have hν := monoPrec_pos (H₀ := H₀) hη hD₂ hK hH
  have hu : 0 < 1 / η := by positivity
  refine (Real.log_le_log (by positivity) (monoPrec_le hη hD₂ hK hH)).trans (le_of_eq ?_)
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_mul (by positivity)
    (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity)
    (by positivity), Real.log_mul (by positivity) (by positivity)]
  push_cast; ring

/-- **`lem:monotone`, the count in the input.** The iteration bound of `monotone_count` is
`O(d²)` times `log 22 + 8(log(2+D₂) + log(2+H₀) + log(2+K) + log(2+η) + log(2+1/η))`. -/
lemma monotone_count_le (d : ℕ) {η D₂ K H₀ : ℝ} (hη : 0 < η) (hD₂ : 0 < D₂) (hK : 0 ≤ K)
    (hH : 0 ≤ H₀) :
    (ellCount d (D₂ + monoPrec η D₂ K H₀) (monoPrec η D₂ K H₀ / 4) : ℝ)
      ≤ 6 * (d : ℝ) * (d + 1) * (Real.log 22 + 8 * (Real.log (2 + D₂) + Real.log (2 + H₀)
        + Real.log (2 + K) + Real.log (2 + η) + Real.log (2 + 1 / η))) + 2 := by
  have hν := monoPrec_pos (H₀ := H₀) hη hD₂ hK hH
  have h1 := ellCount_nonexp_le d 2 hD₂.le hν
  have h2 := monoPrec_log_le hη hD₂ hK hH
  have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 6 * (d : ℝ) * (d + 1))
  norm_num at h1
  linarith

/-- The cut oracle of `lem:monotone`: `q ↦ q − S(Πq)` for the projected step `S` of the
regularized field built from the field answers `F`; one evaluation of `F`, at `Πq`. -/
noncomputable def monoOracle (P F : W → W) (c : W) (η D₂ K : ℝ) (q : W) : W :=
  q - pstep P (vreg F (monoMu η D₂) c) (monoStep η D₂ K) (P q)

/-- **`lem:monotone`, evaluation count, exact field evaluations.** With `ν = monoPrec η D₂ K H₀`
(`H₀ ≥ ‖F(c)‖`), among the first `ellCount d (D₂+ν) (ν/4)` centers `q` of the central-cut run
with oracle `monoOracle` one has `x = Πq ∈ X` with `⟨F(x), x − u⟩ ≤ η` for all `u ∈ X`. -/
theorem monotone_count (hd : 0 < finrank ℝ W) {X : Set W} (hcpt : IsCompact X)
    (hX : Convex ℝ X) {P : W → W} (hP : ∀ a, P a ∈ X ∧ ∀ w ∈ X, ⟪a - P a, w - P a⟫ ≤ 0)
    {c : W} (hc : c ∈ X) {D₂ : ℝ} (hD₂ : 0 < D₂) (hD : ∀ x ∈ X, ‖x - c‖ ≤ D₂) {F : W → W}
    {K : ℝ} (hK : 0 ≤ K) (hmono : ∀ x ∈ X, ∀ y ∈ X, 0 ≤ ⟪F x - F y, x - y⟫)
    (hlip : ∀ x ∈ X, ∀ y ∈ X, ‖F x - F y‖ ≤ K * ‖x - y‖) {η : ℝ} (hη : 0 < η) {H₀ : ℝ}
    (hH₀ : ‖F c‖ ≤ H₀) :
    ∃ k < ellCount (finrank ℝ W) (D₂ + monoPrec η D₂ K H₀) (monoPrec η D₂ K H₀ / 4),
      P (ellRun (monoOracle P F c η D₂ K) c (D₂ + monoPrec η D₂ K H₀) k).1 ∈ X ∧
      ∀ u ∈ X, ⟪F (P (ellRun (monoOracle P F c η D₂ K) c (D₂ + monoPrec η D₂ K H₀) k).1),
        P (ellRun (monoOracle P F c η D₂ K) c (D₂ + monoPrec η D₂ K H₀) k).1 - u⟫ ≤ η := by
  have hν := monoPrec_pos (H₀ := H₀) hη hD₂ hK ((norm_nonneg _).trans hH₀)
  obtain ⟨hS, hnx⟩ := pstep_nonexp (D₂ := D₂) (c := c) hP hK hη hmono hlip
  obtain ⟨k, hk, -, hres⟩ := nonexp_count hd hcpt hX hP hD hS hnx hν
  exact ⟨k, hk, (hP _).1, mono_gap hP hc hD₂ hD hK hlip hη (hP _).1 hH₀ hres⟩

/-- **`lem:monotone`, evaluation count, inexact field evaluations.** Field answers `F̃` at the
projected centers with `λ‖F̃(Πq) − F(Πq)‖ ≤ ν²/(128(ν + ‖q − c‖ + D₂))`, `ν = monoPrec η D₂ K H₀`:
stopping when `‖monoOracle(F̃)(q)‖ ≤ 3ν/4`, some center among the first
`ellCount d (D₂+ν) (ν/16)` stops, and `x = Πq` has `⟨F(x), x − u⟩ ≤ η` on `X`. -/
theorem monotone_count_inexact (hd : 0 < finrank ℝ W) {X : Set W} (hcpt : IsCompact X)
    (hX : Convex ℝ X) {P : W → W} (hP : ∀ a, P a ∈ X ∧ ∀ w ∈ X, ⟪a - P a, w - P a⟫ ≤ 0)
    {c : W} (hc : c ∈ X) {D₂ : ℝ} (hD₂ : 0 < D₂) (hD : ∀ x ∈ X, ‖x - c‖ ≤ D₂) {F : W → W}
    {K : ℝ} (hK : 0 ≤ K) (hmono : ∀ x ∈ X, ∀ y ∈ X, 0 ≤ ⟪F x - F y, x - y⟫)
    (hlip : ∀ x ∈ X, ∀ y ∈ X, ‖F x - F y‖ ≤ K * ‖x - y‖) {η : ℝ} (hη : 0 < η) {H₀ : ℝ}
    (hH₀ : ‖F c‖ ≤ H₀) {Ft : W → W}
    (hacc : ∀ q, monoStep η D₂ K * ‖Ft (P q) - F (P q)‖
      ≤ monoPrec η D₂ K H₀ ^ 2 / (128 * (monoPrec η D₂ K H₀ + ‖q - c‖ + D₂))) :
    ∃ k < ellCount (finrank ℝ W) (D₂ + monoPrec η D₂ K H₀) (monoPrec η D₂ K H₀ / 16),
      ‖monoOracle P Ft c η D₂ K
          (ellRun (monoOracle P Ft c η D₂ K) c (D₂ + monoPrec η D₂ K H₀) k).1‖
        ≤ 3 * monoPrec η D₂ K H₀ / 4 ∧
      P (ellRun (monoOracle P Ft c η D₂ K) c (D₂ + monoPrec η D₂ K H₀) k).1 ∈ X ∧
      ∀ u ∈ X, ⟪F (P (ellRun (monoOracle P Ft c η D₂ K) c (D₂ + monoPrec η D₂ K H₀) k).1),
        P (ellRun (monoOracle P Ft c η D₂ K) c (D₂ + monoPrec η D₂ K H₀) k).1 - u⟫ ≤ η := by
  have hν := monoPrec_pos (H₀ := H₀) hη hD₂ hK ((norm_nonneg _).trans hH₀)
  obtain ⟨hS, hnx⟩ := pstep_nonexp (D₂ := D₂) (c := c) hP hK hη hmono hlip
  have hl := monoStep_pos (D₂ := D₂) hη hK
  have hacc' : ∀ q, ‖monoOracle P Ft c η D₂ K q
      - (q - pstep P (vreg F (monoMu η D₂) c) (monoStep η D₂ K) (P q))‖
      ≤ monoPrec η D₂ K H₀ ^ 2 / (128 * (monoPrec η D₂ K H₀ + ‖q - c‖ + D₂)) := by
    intro q
    refine le_trans ?_ (hacc q)
    have e : monoOracle P Ft c η D₂ K q
        - (q - pstep P (vreg F (monoMu η D₂) c) (monoStep η D₂ K) (P q))
        = pstep P (vreg F (monoMu η D₂) c) (monoStep η D₂ K) (P q)
          - pstep P (vreg Ft (monoMu η D₂) c) (monoStep η D₂ K) (P q) := by
      simp only [monoOracle]; abel
    rw [e]
    refine (step_err hP hl.le).trans (le_of_eq ?_)
    rw [show vreg F (monoMu η D₂) c (P q) - vreg Ft (monoMu η D₂) c (P q) = F (P q) - Ft (P q)
      by simp only [vreg]; abel, norm_sub_rev]
  obtain ⟨k, hk, hstop, hres⟩ := nonexp_count_inexact hd hcpt hX hP hD hS hnx hν hacc'
  exact ⟨k, hk, hstop, (hP _).1, mono_gap hP hc hD₂ hD hK hlip hη (hP _).1 hH₀ hres⟩

end MonotoneCount

end Lemmata.PolyhedralPPAD.Performative
