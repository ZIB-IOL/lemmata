module

public import Lemmata.PolyhedralPPAD.Applications.PerformativePrediction.NonexpCount
public import Lemmata.PolyhedralPPAD.Applications.PerformativePrediction.Upper

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# `thm:perfupper` and `cor:erm`: the central-cut implementations with evaluation counts

Manuscript: Section 10, Theorem `thm:perfupper` and Corollary `cor:erm`, with the algorithms of
Appendix `app:algorithms`.

The model is exact real arithmetic with oracle access to the expected gradients `A_x(u)` (for
`thm:perfupper`) or to the retraining map `T` (for `cor:erm`). The points are produced by the
central-cut run `ellRun` of `Ellipsoid.lean`, which makes one oracle call per step at its
current center; the theorems bound the number of steps.

* `repField`, `viPoint`: the Euclidean representative `w ↦ rep_e F(e⁻¹w)` of a dual field in a
  chart `e : E ≃L W` and the candidate `e⁻¹(Π q_k)` after `k` steps of the run of
  `lem:monotone` (`monoOracle`) on `e(X)`;
* `vi_dual_count`: with `a₀‖e v‖₂ ≤ ‖v‖ ≤ b₀‖e v‖₂`, a monotone `K`-Lipschitz dual field on `X`
  has an `η`-solution `viPoint … k` for some `k < ellCount d (R/a₀ + ν) (ν/4)`,
  `ν = monoPrec η (R/a₀) (b₀²K) ‖rep_e F(c)‖` (the constants `a₀, b₀` enter the count);
* `perfupper_count`: `thm:perfupper` (general norm) for the damped field, at `viPoint … k`;
* `perfupper_eucl_count`: the Euclidean improvement, for the Euclidean field, chart `id`;
* `erm_oracle`, `cor_erm_count`: `cor:erm` with `ellCount d (R+ν) (ν/4) ≤ 6d(d+1) log(2 + R/ν) + 2`
  evaluations of `T`, the point `w = Π q_k`, and the three bounds at `T(w)`;
  `cor_erm_eps_count`: `ρ_perf ≤ 1 + ε/D` gives `r(w) ≤ ε` within
  `ellCount d (R+ν) (ν/4)`, `ν = ε²/(D+ε)`.

For the rational implementation see `OracleInstance.lean`.
-/

namespace Lemmata.PolyhedralPPAD.Performative

open Set Metric Module
open scoped RealInnerProductSpace

section Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- The Euclidean representative of a dual field in the chart `e`. -/
noncomputable def repField (e : E ≃L[ℝ] W) (F : E → E →L[ℝ] ℝ) (w : W) : W :=
  rep e (F (e.symm w))

/-- The candidate after `k` steps of the central-cut run of `lem:monotone` on `e(X)`:
`e⁻¹(Π q_k)`, with `D₂ = R/a₀`, Lipschitz constant `K'` and `H₀ = ‖rep_e F(c)‖`. -/
noncomputable def viPoint (e : E ≃L[ℝ] W) (P : W → W) (F : E → E →L[ℝ] ℝ) (c : E)
    (η R a₀ K' : ℝ) (k : ℕ) : E :=
  e.symm (P (ellRun (monoOracle P (repField e F) (e c) η (R / a₀) K') (e c)
    (R / a₀ + monoPrec η (R / a₀) K' ‖rep e (F c)‖) k).1)

/-- **`lem:monotone` in a chart, with evaluation count.** -/
theorem vi_dual_count (hd : 0 < finrank ℝ W) (e : E ≃L[ℝ] W) {a₀ b₀ : ℝ} (ha : 0 < a₀)
    (hb : 0 ≤ b₀) (he : ∀ v, ‖v‖ ≤ b₀ * ‖e v‖) (he' : ∀ v, a₀ * ‖e v‖ ≤ ‖v‖) {X : Set E}
    (hcpt : IsCompact X) (hX : Convex ℝ X) {P : W → W}
    (hP : ∀ a, P a ∈ e '' X ∧ ∀ w ∈ e '' X, ⟪a - P a, w - P a⟫ ≤ 0) {c : E} (hc : c ∈ X)
    {R : ℝ} (hR0 : 0 < R) (hR : ∀ x ∈ X, ‖x - c‖ ≤ R) {F : E → E →L[ℝ] ℝ} {K : ℝ}
    (hK : 0 ≤ K) (hmono : ∀ x ∈ X, ∀ y ∈ X, 0 ≤ (F x - F y) (x - y))
    (hlip : ∀ x ∈ X, ∀ y ∈ X, ‖F x - F y‖ ≤ K * ‖x - y‖) {η : ℝ} (hη : 0 < η) :
    ∃ k < ellCount (finrank ℝ W) (R / a₀ + monoPrec η (R / a₀) (b₀ ^ 2 * K) ‖rep e (F c)‖)
        (monoPrec η (R / a₀) (b₀ ^ 2 * K) ‖rep e (F c)‖ / 4),
      viPoint e P F c η R a₀ (b₀ ^ 2 * K) k ∈ X ∧
      ∀ u ∈ X, F (viPoint e P F c η R a₀ (b₀ ^ 2 * K) k)
        (viPoint e P F c η R a₀ (b₀ ^ 2 * K) k - u) ≤ η := by
  set Y := e '' X
  have hYc : IsCompact Y := hcpt.image e.continuous
  have hYx : Convex ℝ Y := hX.linear_image (e : E →ₗ[ℝ] W)
  have hmem : ∀ w ∈ Y, e.symm w ∈ X := by
    rintro _ ⟨x, hx, rfl⟩; simpa using hx
  have hGm : ∀ x ∈ Y, ∀ y ∈ Y, 0 ≤ ⟪repField e F x - repField e F y, x - y⟫ := by
    intro x hx y hy
    rw [repField, repField, ← rep_sub, rep_apply, map_sub]
    exact hmono _ (hmem x hx) _ (hmem y hy)
  have hGl : ∀ x ∈ Y, ∀ y ∈ Y, ‖repField e F x - repField e F y‖ ≤ b₀ ^ 2 * K * ‖x - y‖ :=
    fun x hx y hy => rep_lip e hb hK he hlip (hmem x hx) (hmem y hy)
  have hDY : ∀ y ∈ Y, ‖y - e c‖ ≤ R / a₀ := by
    rintro _ ⟨x, hx, rfl⟩
    rw [le_div_iff₀ ha, ← map_sub, mul_comm]
    exact (he' _).trans (hR x hx)
  have hH : ‖repField e F (e c)‖ ≤ ‖rep e (F c)‖ := by simp [repField]
  obtain ⟨k, hk, hxY, hvi⟩ := monotone_count hd hYc hYx hP (mem_image_of_mem e hc)
    (by positivity) hDY (by positivity) hGm hGl hη hH
  refine ⟨k, hk, hmem _ hxY, fun u hu => ?_⟩
  have := hvi (e u) (mem_image_of_mem e hu)
  simpa [viPoint, repField, rep_apply, map_sub] using this

end Chart

namespace Model

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
variable {m : Model E} {α β L : ℝ}

/-- **`thm:perfupper`, general norm, with evaluation count.** In a Euclidean chart
`e : E ≃L W` with `a₀‖e v‖₂ ≤ ‖v‖ ≤ b₀‖e v‖₂` and projection onto `e(X)`, after
`k < ellCount d (R/a₀ + ν) (ν/4)` central cuts (one evaluation of the damped field `A_{h(x)}(x)`
each), `ν = monoPrec η (R/a₀) (b₀²K) ‖rep_e F(c)‖`, `K = β(1 + L/(1+s))`, the point
`x = viPoint … k` satisfies the three bounds of `thm:perfupper`. -/
theorem perfupper_count (hd : 0 < finrank ℝ W) (e : E ≃L[ℝ] W) {a₀ b₀ : ℝ} (ha : 0 < a₀)
    (hb : 0 ≤ b₀) (he : ∀ v, ‖v‖ ≤ b₀ * ‖e v‖) (he' : ∀ v, a₀ * ‖e v‖ ≤ ‖v‖)
    (h : m.Assm α β L) (hcpt : IsCompact m.X) {P : W → W}
    (hP : ∀ a, P a ∈ e '' m.X ∧ ∀ w ∈ e '' m.X, ⟪a - P a, w - P a⟫ ≤ 0)
    {s R D η : ℝ} {c : E} (hs : 0 ≤ s) (hk : β * L ≤ α * (1 + s)) (hc : c ∈ m.X)
    (hR0 : 0 < R) (hR : ∀ x ∈ m.X, ‖x - c‖ ≤ R) (hD : ∀ u ∈ m.X, ∀ v ∈ m.X, ‖u - v‖ ≤ D)
    (hη : 0 < η) :
    ∃ k < ellCount (finrank ℝ W)
        (R / a₀ + monoPrec η (R / a₀) (b₀ ^ 2 * (β * (1 + L / (1 + s))))
          ‖rep e (m.dfield s c c)‖)
        (monoPrec η (R / a₀) (b₀ ^ 2 * (β * (1 + L / (1 + s)))) ‖rep e (m.dfield s c c)‖ / 4),
      viPoint e P (m.dfield s c) c η R a₀ (b₀ ^ 2 * (β * (1 + L / (1 + s)))) k ∈ m.X ∧
      m.FOLE (viPoint e P (m.dfield s c) c η R a₀ (b₀ ^ 2 * (β * (1 + L / (1 + s)))) k)
        (η + α * s * R * D) ∧
      ∀ p, m.IsRetrain (viPoint e P (m.dfield s c) c η R a₀ (b₀ ^ 2 * (β * (1 + L / (1 + s)))) k)
          p →
        ‖viPoint e P (m.dfield s c) c η R a₀ (b₀ ^ 2 * (β * (1 + L / (1 + s)))) k - p‖
          ≤ s * R + √(η / α) ∧
        m.reg (viPoint e P (m.dfield s c) c η R a₀ (b₀ ^ 2 * (β * (1 + L / (1 + s)))) k) p
          ≤ η + α / 2 * (s * R) ^ 2 := by
  have h1 : 0 < 1 + s := by linarith
  have hK : 0 ≤ β * (1 + L / (1 + s)) :=
    mul_nonneg h.beta_nonneg (by have := div_nonneg h.L_nonneg h1.le; linarith)
  obtain ⟨k, hk', hx, hvi⟩ := vi_dual_count hd e ha hb he he' hcpt h.convex hP hc hR0 hR hK
    (fun x hx y hy => by
      obtain ⟨h1, h2⟩ := dfield_mono h hs hk hc hx hy
      exact (mul_nonneg h2 (sq_nonneg _)).trans h1)
    (fun x hx y hy => dfield_lip h hs hc hx hy) hη
  exact ⟨k, hk', hx, perfupper_of_vi h hs hk hc hR hD hx hvi⟩

end General

section Eucl

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {m : Model E} {α β L : ℝ}

/-- **`thm:perfupper`, Euclidean improvement, with evaluation count.** With projection onto
`X` (chart `id`, `a₀ = b₀ = 1`), after `k < ellCount d (R + ν) (ν/4)` central cuts, one
evaluation of `A_x(x)` each, `ν = monoPrec η R K ‖rep F(c)‖`, `K = β + βL + αs`, the point
`viPoint … k` satisfies `g ≤ η + αsR²/4` and the residual and risk bounds. -/
theorem perfupper_eucl_count (hd : 0 < finrank ℝ E) (h : m.Assm α β L) (hcpt : IsCompact m.X)
    {P : E → E} (hP : ∀ a, P a ∈ m.X ∧ ∀ w ∈ m.X, ⟪a - P a, w - P a⟫ ≤ 0)
    {s R η : ℝ} {c : E} (hs : 0 ≤ s) (hk : β * L ≤ α * (1 + s)) (hc : c ∈ m.X)
    (hR0 : 0 < R) (hR : ∀ x ∈ m.X, ‖x - c‖ ≤ R) (hη : 0 < η) :
    ∃ k < ellCount (finrank ℝ E)
        (R / 1 + monoPrec η (R / 1) (1 ^ 2 * (β + β * L + α * s))
          ‖rep (ContinuousLinearEquiv.refl ℝ E) (m.efield α s c c)‖)
        (monoPrec η (R / 1) (1 ^ 2 * (β + β * L + α * s))
          ‖rep (ContinuousLinearEquiv.refl ℝ E) (m.efield α s c c)‖ / 4),
      viPoint (ContinuousLinearEquiv.refl ℝ E) P (m.efield α s c) c η R 1
          (1 ^ 2 * (β + β * L + α * s)) k ∈ m.X ∧
      m.FOLE (viPoint (ContinuousLinearEquiv.refl ℝ E) P (m.efield α s c) c η R 1
          (1 ^ 2 * (β + β * L + α * s)) k) (η + α * s * R ^ 2 / 4) ∧
      ∀ p, m.IsRetrain (viPoint (ContinuousLinearEquiv.refl ℝ E) P (m.efield α s c) c η R 1
          (1 ^ 2 * (β + β * L + α * s)) k) p →
        ‖viPoint (ContinuousLinearEquiv.refl ℝ E) P (m.efield α s c) c η R 1
            (1 ^ 2 * (β + β * L + α * s)) k - p‖ ≤ s * R + √(η / α) ∧
        m.reg (viPoint (ContinuousLinearEquiv.refl ℝ E) P (m.efield α s c) c η R 1
            (1 ^ 2 * (β + β * L + α * s)) k) p ≤ η + α / 2 * (s * R) ^ 2 := by
  have hK : 0 ≤ β + β * L + α * s := by
    have := mul_nonneg h.beta_nonneg h.L_nonneg
    have := mul_nonneg h.alpha_pos.le hs
    linarith [h.beta_nonneg]
  have hP' : ∀ a, P a ∈ (ContinuousLinearEquiv.refl ℝ E) '' m.X ∧
      ∀ w ∈ (ContinuousLinearEquiv.refl ℝ E) '' m.X, ⟪a - P a, w - P a⟫ ≤ 0 := by
    simpa using hP
  obtain ⟨k, hk', hx, hvi⟩ := vi_dual_count hd (ContinuousLinearEquiv.refl ℝ E) one_pos
    zero_le_one (fun v => by simp) (fun v => by simp) hcpt h.convex hP' hc hR0 hR hK
    (fun x hx y hy => efield_mono h hk hx hy) (fun x hx y hy => efield_lip h hs hx hy) hη
  exact ⟨k, hk', hx, perfupper_eucl_of_vi h hs hR hx hvi⟩

/-- The cut oracle of `cor:erm`: `q ↦ q − S(Πq)`, `S(w) = (T(w) + sc)/(1+s)`; one evaluation
of `T`, at `Πq`. -/
noncomputable def ermOracle (P T : E → E) (s : ℝ) (c q : E) : E := q - smap T s c (P q)

/-- **`cor:erm`, with evaluation count.** With projection onto `X`, among the first
`ellCount d (R+ν) (ν/4)` centers `q` of the central-cut run with oracle `ermOracle` (one
evaluation of `T` each) one gives `w = Πq` with `r(w) ≤ ν + sR/(1+s)`, and `x = T(w)` satisfies
the three bounds. The count is at most `6d(d+1) log(2 + R/ν) + 2`. -/
theorem cor_erm_count (hd : 0 < finrank ℝ E) (h : m.Assm α β L) (hcpt : IsCompact m.X)
    {P : E → E} (hP : ∀ a, P a ∈ m.X ∧ ∀ w ∈ m.X, ⟪a - P a, w - P a⟫ ≤ 0) {T : E → E}
    (hT : ∀ w ∈ m.X, m.IsRetrain w (T w)) {s R D ν : ℝ} {c : E} (hs : 0 ≤ s)
    (hk : β * L ≤ α * (1 + s)) (hc : c ∈ m.X) (hR : ∀ x ∈ m.X, ‖x - c‖ ≤ R)
    (hD : ∀ u ∈ m.X, ∀ v ∈ m.X, ‖u - v‖ ≤ D) (hν : 0 < ν) :
    (ellCount (finrank ℝ E) (R + ν) (ν / 4) : ℝ)
        ≤ 6 * (finrank ℝ E : ℝ) * (finrank ℝ E + 1) * Real.log (2 + R / ν) + 2 ∧
    ∃ k < ellCount (finrank ℝ E) (R + ν) (ν / 4),
      P (ellRun (ermOracle P T s c) c (R + ν) k).1 ∈ m.X ∧
      ‖P (ellRun (ermOracle P T s c) c (R + ν) k).1
          - T (P (ellRun (ermOracle P T s c) c (R + ν) k).1)‖ ≤ ν + s * R / (1 + s) ∧
      m.FOLE (T (P (ellRun (ermOracle P T s c) c (R + ν) k).1))
        (α * rperf α β L * D * ‖P (ellRun (ermOracle P T s c) c (R + ν) k).1
          - T (P (ellRun (ermOracle P T s c) c (R + ν) k).1)‖) ∧
      ‖T (P (ellRun (ermOracle P T s c) c (R + ν) k).1)
          - T (T (P (ellRun (ermOracle P T s c) c (R + ν) k).1))‖
        ≤ rperf α β L * ‖P (ellRun (ermOracle P T s c) c (R + ν) k).1
          - T (P (ellRun (ermOracle P T s c) c (R + ν) k).1)‖ ∧
      m.reg (T (P (ellRun (ermOracle P T s c) c (R + ν) k).1))
          (T (T (P (ellRun (ermOracle P T s c) c (R + ν) k).1)))
        ≤ α / 2 * rperf α β L ^ 2 * ‖P (ellRun (ermOracle P T s c) c (R + ν) k).1
          - T (P (ellRun (ermOracle P T s c) c (R + ν) k).1)‖ ^ 2 := by
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR c hc)
  refine ⟨by
    have := ellCount_nonexp_le (finrank ℝ E) 2 hR0 hν
    norm_num at this ⊢; linarith, ?_⟩
  obtain ⟨k, hk', -, hres⟩ := nonexp_count hd hcpt h.convex hP hR
    (fun w hw => smap_mem h hT hs hc hw) (fun x hx y hy => smap_nonexp h hT hs hk hx hy) hν
  have e : (fun q => q - smap T s c (P q)) = ermOracle P T s c := rfl
  rw [e] at hres
  have hw := (hP (ellRun (ermOracle P T s c) c (R + ν) k).1).1
  refine ⟨k, hk', hw, ?_, erm_after h hT hD hw⟩
  have := res_le_of_smap hT hs hR hw
  linarith

/-- **`cor:erm`, `ρ_perf ≤ 1 + ε/D`, with evaluation count.** With `R ≤ D` and
`ν = ε²/(D+ε)`, some `k < ellCount d (R+ν) (ν/4)` gives `w = Πq_k` with `r(w) ≤ ε`. -/
theorem cor_erm_eps_count (hd : 0 < finrank ℝ E) (h : m.Assm α β L) (hcpt : IsCompact m.X)
    {P : E → E} (hP : ∀ a, P a ∈ m.X ∧ ∀ w ∈ m.X, ⟪a - P a, w - P a⟫ ≤ 0) {T : E → E}
    (hT : ∀ w ∈ m.X, m.IsRetrain w (T w)) {R D ε : ℝ} {c : E} (hε : 0 < ε) (hD0 : 0 < D)
    (hρ : rperf α β L ≤ 1 + ε / D) (hc : c ∈ m.X) (hR : ∀ x ∈ m.X, ‖x - c‖ ≤ R)
    (hRD : R ≤ D) (hD : ∀ u ∈ m.X, ∀ v ∈ m.X, ‖u - v‖ ≤ D) :
    ∃ k < ellCount (finrank ℝ E) (R + ε ^ 2 / (D + ε)) (ε ^ 2 / (D + ε) / 4),
      P (ellRun (ermOracle P T (excess α β L) c) c (R + ε ^ 2 / (D + ε)) k).1 ∈ m.X ∧
      ‖P (ellRun (ermOracle P T (excess α β L) c) c (R + ε ^ 2 / (D + ε)) k).1
        - T (P (ellRun (ermOracle P T (excess α β L) c) c (R + ε ^ 2 / (D + ε)) k).1)‖
        ≤ ε := by
  obtain ⟨hs, hk⟩ := excess_spec (β := β) (L := L) h.alpha_pos
  set s := excess α β L
  have hsε : s ≤ ε / D := by
    simp only [s, excess]
    exact max_le (by linarith) (by positivity)
  obtain ⟨-, k, hk', hw, hres, -⟩ := cor_erm_count hd h hcpt hP hT hs hk hc hR hD
    (ν := ε ^ 2 / (D + ε)) (by positivity)
  refine ⟨k, hk', hw, ?_⟩
  have hsl := erm_slack hε hD0 hs hsε
  have : s * R / (1 + s) ≤ s * D / (1 + s) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hRD hs) (by linarith)
  linarith

end Eucl

end Model

end Lemmata.PolyhedralPPAD.Performative
