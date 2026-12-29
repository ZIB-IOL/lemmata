module

public import Lemmata.PolyhedralPPAD.Applications.PerformativePrediction.MonoCode
public import Lemmata.PolyhedralPPAD.Applications.PerformativePrediction.PerfCount

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# `thm:perfupper` on binary codes

Manuscript: Section 10, `thm:perfupper` ("computed in time polynomial in the input and
`log(2+1/η)`").

* `monoC_chart`: `lem:monotone` on codes for a dual field `F : E → E*` in a Euclidean chart
  `e : E ≃L W` (`a₀‖ev‖ ≤ ‖v‖ ≤ b₀‖ev‖`), applied to `repField e F` on `e(X)`; the output is
  `x = e⁻¹(P q)`.
* **`perfupper_code`**: the general-norm part of `thm:perfupper` for the damped field
  `dfield s c`, from the output of `monoC` (`Poly` by `poly_monoC`).
* **`perfupper_eucl_code`**: the Euclidean improvement for `efield α s c` (chart `id`).

The program is `monoC Gc` on the input `(I, e, C, ηₙ, η_d, D, K, H)`. `D`, `K`, `H` are integer
upper bounds for `R/a₀`, the chart Lipschitz constant `b₀²K_F` and `‖rep_e F(c)‖`. The code
oracle answers `q − S(P q)` for the projected step of the regularized field `repField e F`
within `(d+1)2^{-m}`. Building that oracle from the loss model (expected gradients) and the
rational projection is the job of the `Oracle*.lean` adapters.
-/

namespace Lemmata.PolyhedralPPAD.Performative

open Set Module
open Superstring.BitCode Superstring.BitCode.Poly Complexity PDDec
open scoped RealInnerProductSpace

variable {β : Type} [Coded β]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
variable {d : ℕ}

/-- **`lem:monotone` on codes in a chart.** -/
theorem monoC_chart [DecidableEq (Fin d)] (b : OrthonormalBasis (Fin d) ℝ W)
    (hd : 0 < finrank ℝ W) (hcard : d = finrank ℝ W) (e : E ≃L[ℝ] W) {a₀ b₀ : ℝ}
    (ha : 0 < a₀) (hb : 0 ≤ b₀) (he : ∀ v, ‖v‖ ≤ b₀ * ‖e v‖) (he' : ∀ v, a₀ * ‖e v‖ ≤ ‖v‖)
    {X : Set E} (hcpt : IsCompact X) (hX : Convex ℝ X) {P : W → W}
    (hP : ∀ a, P a ∈ e '' X ∧ ∀ w ∈ e '' X, ⟪a - P a, w - P a⟫ ≤ 0)
    (Gc : (β × ℕ × ℕ) × List Word → List Word) (I : β) (ex : ℕ) {C : List Word}
    {cz : Fin d → ℤ} (hC : RepV C cz) {c : E} (hcz : e c = toW b (fun i => (cz i : ℚ) / 2 ^ ex))
    (hc : c ∈ X) {R : ℝ} (hR : ∀ x ∈ X, ‖x - c‖ ≤ R) {ηn ηd D Kb Hb : List Bool}
    (hηn : 0 < bv ηn) (hηd : 0 < bv ηd) (hD0 : 0 < bv D) (hRD : R / a₀ ≤ bv D)
    {F : E → E →L[ℝ] ℝ} {K : ℝ} (hK : 0 ≤ K) (hKb : b₀ ^ 2 * K ≤ bv Kb)
    (hmono : ∀ x ∈ X, ∀ y ∈ X, 0 ≤ (F x - F y) (x - y))
    (hlip : ∀ x ∈ X, ∀ y ∈ X, ‖F x - F y‖ ≤ K * ‖x - y‖) (hH : ‖rep e (F c)‖ ≤ bv Hb)
    {G : ℕ → ℕ → (Fin d → ℤ) → Fin d → ℤ}
    (hGc : ∀ n m Y v, RepV Y v → RepV (Gc ((I, n, m), Y)) (G n m v))
    (hacc : ∀ n m (Y : Fin d → ℤ),
      ‖toW b (fun j => (G n m Y j : ℚ) / 2 ^ m) - (toW b (fun i => (Y i : ℚ) / 2 ^ n)
          - pstep P (vreg (repField e F) (monoMu ((bv ηn : ℝ) / bv ηd) (bv D)) (e c))
            (monoStep ((bv ηn : ℝ) / bv ηd) (bv D) (bv Kb))
            (P (toW b (fun i => (Y i : ℚ) / 2 ^ n))))‖ ≤ (d + 1) / 2 ^ m) :
    ∃ Y : Fin d → ℤ, RepV (monoC Gc (I, ex, C, ηn, ηd, D, Kb, Hb)).2 Y ∧
      e.symm (P (toW b (fun i => (Y i : ℚ) / 2 ^ (monoC Gc (I, ex, C, ηn, ηd, D, Kb, Hb)).1)))
        ∈ X ∧
      ∀ u ∈ X, F (e.symm (P (toW b (fun i => (Y i : ℚ) /
          2 ^ (monoC Gc (I, ex, C, ηn, ηd, D, Kb, Hb)).1))))
        (e.symm (P (toW b (fun i => (Y i : ℚ) / 2 ^ (monoC Gc (I, ex, C, ηn, ηd, D, Kb, Hb)).1)))
          - u) ≤ (bv ηn : ℝ) / bv ηd := by
  set Y' := e '' X
  have hYc : IsCompact Y' := hcpt.image e.continuous
  have hYx : Convex ℝ Y' := hX.linear_image (e : E →ₗ[ℝ] W)
  have hmem : ∀ w ∈ Y', e.symm w ∈ X := by
    rintro _ ⟨x, hx, rfl⟩; simpa using hx
  have hGm : ∀ x ∈ Y', ∀ y ∈ Y', 0 ≤ ⟪repField e F x - repField e F y, x - y⟫ := by
    intro x hx y hy
    rw [repField, repField, ← rep_sub, rep_apply, map_sub]
    exact hmono _ (hmem x hx) _ (hmem y hy)
  have hGl : ∀ x ∈ Y', ∀ y ∈ Y', ‖repField e F x - repField e F y‖ ≤ bv Kb * ‖x - y‖ :=
    fun x hx y hy => (rep_lip e hb hK he hlip (hmem x hx) (hmem y hy)).trans
      (mul_le_mul_of_nonneg_right hKb (norm_nonneg _))
  have hDY : ∀ y ∈ Y', ‖y - e c‖ ≤ bv D := by
    rintro _ ⟨x, hx, rfl⟩
    refine le_trans ?_ hRD
    rw [le_div_iff₀ ha, ← map_sub, mul_comm]
    exact (he' _).trans (hR x hx)
  have hH' : ‖repField e F (e c)‖ ≤ bv Hb := by simpa [repField] using hH
  rw [hcz] at hDY hH' hacc
  have hcY : toW b (fun i => (cz i : ℚ) / 2 ^ ex) ∈ Y' := hcz ▸ mem_image_of_mem e hc
  obtain ⟨Y, hY, hxY, hvi⟩ := monoC_spec b hd hcard hYc hYx hP Gc I ex hC hηn hηd hD0 hcY hDY
    hGm hGl hH' hGc hacc
  refine ⟨Y, hY, hmem _ hxY, fun u hu => ?_⟩
  have := hvi (e u) (mem_image_of_mem e hu)
  simpa [repField, rep_apply, map_sub] using this

namespace Model

variable {m : Model E} {α β' L : ℝ}

/-- **`thm:perfupper` (general norm) on codes.** The output of `monoC` on the damped field
`dfield s c` (`K ≥ b₀²β(1 + L/(1+s))`) gives `x ∈ X` with `g(x) ≤ η + αsRD`,
`‖x − p‖ ≤ sR + √(η/α)` and `reg(x) ≤ η + α(sR)²/2` for every retraining `p`. -/
theorem perfupper_code [DecidableEq (Fin d)] (b : OrthonormalBasis (Fin d) ℝ W)
    (hd : 0 < finrank ℝ W) (hcard : d = finrank ℝ W) (e : E ≃L[ℝ] W) {a₀ b₀ : ℝ}
    (ha : 0 < a₀) (hb : 0 ≤ b₀) (he : ∀ v, ‖v‖ ≤ b₀ * ‖e v‖) (he' : ∀ v, a₀ * ‖e v‖ ≤ ‖v‖)
    (h : m.Assm α β' L) (hcpt : IsCompact m.X) {P : W → W}
    (hP : ∀ a, P a ∈ e '' m.X ∧ ∀ w ∈ e '' m.X, ⟪a - P a, w - P a⟫ ≤ 0)
    {s R Dm : ℝ} (hs : 0 ≤ s) (hk : β' * L ≤ α * (1 + s))
    (Gc : (β × ℕ × ℕ) × List Word → List Word) (I : β) (ex : ℕ) {C : List Word}
    {cz : Fin d → ℤ} (hC : RepV C cz) {c : E} (hcz : e c = toW b (fun i => (cz i : ℚ) / 2 ^ ex))
    (hc : c ∈ m.X) (hR : ∀ x ∈ m.X, ‖x - c‖ ≤ R) (hDm : ∀ u ∈ m.X, ∀ v ∈ m.X, ‖u - v‖ ≤ Dm)
    {ηn ηd D Kb Hb : List Bool} (hηn : 0 < bv ηn) (hηd : 0 < bv ηd) (hD0 : 0 < bv D)
    (hRD : R / a₀ ≤ bv D) (hKb : b₀ ^ 2 * (β' * (1 + L / (1 + s))) ≤ bv Kb)
    (hH : ‖rep e (m.dfield s c c)‖ ≤ bv Hb)
    {G : ℕ → ℕ → (Fin d → ℤ) → Fin d → ℤ}
    (hGc : ∀ n t Y v, RepV Y v → RepV (Gc ((I, n, t), Y)) (G n t v))
    (hacc : ∀ n t (Y : Fin d → ℤ),
      ‖toW b (fun j => (G n t Y j : ℚ) / 2 ^ t) - (toW b (fun i => (Y i : ℚ) / 2 ^ n)
          - pstep P (vreg (repField e (m.dfield s c)) (monoMu ((bv ηn : ℝ) / bv ηd) (bv D))
              (e c))
            (monoStep ((bv ηn : ℝ) / bv ηd) (bv D) (bv Kb))
            (P (toW b (fun i => (Y i : ℚ) / 2 ^ n))))‖ ≤ (d + 1) / 2 ^ t) :
    ∃ Y : Fin d → ℤ, RepV (monoC Gc (I, ex, C, ηn, ηd, D, Kb, Hb)).2 Y ∧
      let x := e.symm (P (toW b (fun i => (Y i : ℚ) /
        2 ^ (monoC Gc (I, ex, C, ηn, ηd, D, Kb, Hb)).1)))
      x ∈ m.X ∧ m.FOLE x ((bv ηn : ℝ) / bv ηd + α * s * R * Dm) ∧
      ∀ p, m.IsRetrain x p → ‖x - p‖ ≤ s * R + √((bv ηn : ℝ) / bv ηd / α) ∧
        m.reg x p ≤ (bv ηn : ℝ) / bv ηd + α / 2 * (s * R) ^ 2 := by
  have h1 : 0 < 1 + s := by linarith
  have hK : 0 ≤ β' * (1 + L / (1 + s)) :=
    mul_nonneg h.beta_nonneg (by have := div_nonneg h.L_nonneg h1.le; linarith)
  obtain ⟨Y, hY, hx, hvi⟩ := monoC_chart b hd hcard e ha hb he he' hcpt h.convex hP Gc I ex hC
    hcz hc hR hηn hηd hD0 hRD hK hKb
    (fun x hx y hy => by
      obtain ⟨h1, h2⟩ := dfield_mono h hs hk hc hx hy
      exact (mul_nonneg h2 (sq_nonneg _)).trans h1)
    (fun x hx y hy => dfield_lip h hs hc hx hy) hH hGc hacc
  exact ⟨Y, hY, hx, perfupper_of_vi h hs hk hc hR hDm hx hvi⟩

section Eucl

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {m : Model E} {α β' L : ℝ}

/-- **`thm:perfupper` (Euclidean improvement) on codes.** Chart `id`; the field is
`efield α s c` with `K ≥ β + βL + αs`. The output `x` has `g(x) ≤ η + αsR²/4`,
`‖x − p‖ ≤ sR + √(η/α)` and `reg(x) ≤ η + α(sR)²/2`. -/
theorem perfupper_eucl_code [DecidableEq (Fin d)] (b : OrthonormalBasis (Fin d) ℝ E)
    (hd : 0 < finrank ℝ E) (hcard : d = finrank ℝ E) (h : m.Assm α β' L) (hcpt : IsCompact m.X)
    {P : E → E} (hP : ∀ a, P a ∈ m.X ∧ ∀ w ∈ m.X, ⟪a - P a, w - P a⟫ ≤ 0)
    {s R : ℝ} (hs : 0 ≤ s) (hk : β' * L ≤ α * (1 + s))
    (Gc : (β × ℕ × ℕ) × List Word → List Word) (I : β) (ex : ℕ) {C : List Word}
    {cz : Fin d → ℤ} (hC : RepV C cz) {c : E} (hcz : c = toW b (fun i => (cz i : ℚ) / 2 ^ ex))
    (hc : c ∈ m.X) (hR : ∀ x ∈ m.X, ‖x - c‖ ≤ R)
    {ηn ηd D Kb Hb : List Bool} (hηn : 0 < bv ηn) (hηd : 0 < bv ηd) (hD0 : 0 < bv D)
    (hRD : R ≤ bv D) (hKb : β' + β' * L + α * s ≤ bv Kb)
    (hH : ‖rep (ContinuousLinearEquiv.refl ℝ E) (m.efield α s c c)‖ ≤ bv Hb)
    {G : ℕ → ℕ → (Fin d → ℤ) → Fin d → ℤ}
    (hGc : ∀ n t Y v, RepV Y v → RepV (Gc ((I, n, t), Y)) (G n t v))
    (hacc : ∀ n t (Y : Fin d → ℤ),
      ‖toW b (fun j => (G n t Y j : ℚ) / 2 ^ t) - (toW b (fun i => (Y i : ℚ) / 2 ^ n)
          - pstep P (vreg (repField (ContinuousLinearEquiv.refl ℝ E) (m.efield α s c))
              (monoMu ((bv ηn : ℝ) / bv ηd) (bv D)) c)
            (monoStep ((bv ηn : ℝ) / bv ηd) (bv D) (bv Kb))
            (P (toW b (fun i => (Y i : ℚ) / 2 ^ n))))‖ ≤ (d + 1) / 2 ^ t) :
    ∃ Y : Fin d → ℤ, RepV (monoC Gc (I, ex, C, ηn, ηd, D, Kb, Hb)).2 Y ∧
      let x := P (toW b (fun i => (Y i : ℚ) / 2 ^ (monoC Gc (I, ex, C, ηn, ηd, D, Kb, Hb)).1))
      x ∈ m.X ∧ m.FOLE x ((bv ηn : ℝ) / bv ηd + α * s * R ^ 2 / 4) ∧
      ∀ p, m.IsRetrain x p → ‖x - p‖ ≤ s * R + √((bv ηn : ℝ) / bv ηd / α) ∧
        m.reg x p ≤ (bv ηn : ℝ) / bv ηd + α / 2 * (s * R) ^ 2 := by
  have hK : 0 ≤ β' + β' * L + α * s := by
    have := mul_nonneg h.beta_nonneg h.L_nonneg
    have := mul_nonneg h.alpha_pos.le hs
    linarith [h.beta_nonneg]
  have hP' : ∀ a, P a ∈ (ContinuousLinearEquiv.refl ℝ E) '' m.X ∧
      ∀ w ∈ (ContinuousLinearEquiv.refl ℝ E) '' m.X, ⟪a - P a, w - P a⟫ ≤ 0 := by
    simpa using hP
  obtain ⟨Y, hY, hx, hvi⟩ := monoC_chart b hd hcard (ContinuousLinearEquiv.refl ℝ E) one_pos
    zero_le_one (fun v => by simp) (fun v => by simp) hcpt h.convex hP' Gc I ex hC hcz hc hR
    hηn hηd hD0 (by simpa using hRD) hK (by simpa using hKb)
    (fun x hx y hy => efield_mono h hk hx hy) (fun x hx y hy => efield_lip h hs hx hy) hH hGc
    hacc
  exact ⟨Y, hY, by simpa using hx, perfupper_eucl_of_vi h hs hR (by simpa using hx)
    (by simpa using hvi)⟩

end Eucl

end Model

end Lemmata.PolyhedralPPAD.Performative
