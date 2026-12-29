module

public import Lemmata.PolyhedralPPAD.Applications.PerformativePrediction.Ellipsoid

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The central-cut method with rounded updates

Manuscript: Appendix `app:algorithms`, proof of `lem:nonexp` ("the rational implementation
[GLS88] applies with a retained ball of radius `ν/16`").

The finite-precision form of the central-cut method: after each exact central cut
`(a', A') = cutStep …`, any `(ã, Ã)` within `δ` (in norm and operator norm) may be used,
enlarged to `(ã, γÃ)`, `γ = 1 + 4δ/r`, where `r` is the radius of the retained ball. The square
root `β`, the normalization of `A*g` and any rounding of coordinates are covered by `δ`.

* `lower_of_ball`: `B̄(z, r) ⊆ E(a, A)` with `det A ≠ 0` gives `r‖v‖ ≤ ‖Av‖`;
* `abs_det_le_of_bound`: `‖Tv‖ ≤ C‖v‖` gives `|det T| ≤ C^d` (Haar measure);
* `ell_round`: `E(a', A') ⊆ E(ã, γÃ)` when `r‖v‖ ≤ ‖A'v‖` and `δ ≤ r/2`;
* `det_round_le`: `|det Ã| ≤ (1 + δ/r)^d |det A'|`;
* `roundRun_norm_le`: `‖A_k‖, ‖a_k − c‖ ≤ R·11^k` for `δ ≤ min(r/8, R)`
  (`norm_cutM_le`: `‖M_w‖ ≤ 5`);
* `IsRoundRun`, `isRoundRun_exact` (the exact run, `δ = 0`), `ell_stop_round`: a rounded run with `δ ≤ r/(20d(d+1))` stops within any `N`
  with `R^d e^{−N/(4(d+1))} < r^d`; `ell_stop_round_count`: `N = ⌈4d(d+1) log(R/r)⌉ + 1`.
-/

namespace Lemmata.PolyhedralPPAD.Performative

open Set Metric MeasureTheory Module
open scoped RealInnerProductSpace

section Round

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

lemma injective_of_det {A : W →L[ℝ] W} (hA : LinearMap.det (A : W →ₗ[ℝ] W) ≠ 0) :
    Function.Injective A := by
  intro x y hxy
  exact (LinearMap.equivOfDetNeZero _ hA).injective (by simpa using hxy)

/-- A ball of radius `r` inside `E(a, A)` bounds `A` below by `r`. -/
lemma lower_of_ball {z a : W} {A : W →L[ℝ] W} {r : ℝ} (hr : 0 < r)
    (hA : LinearMap.det (A : W →ₗ[ℝ] W) ≠ 0) (h : closedBall z r ⊆ ell a A) (v : W) :
    r * ‖v‖ ≤ ‖A v‖ := by
  have hinj := injective_of_det hA
  rcases eq_or_ne (A v) 0 with h0 | h0
  · have : v = 0 := hinj (by rw [h0, map_zero])
    simp [this]
  set t := r / ‖A v‖
  have hn : 0 < ‖A v‖ := norm_pos_iff.2 h0
  have hmem : ∀ σ : ℝ, |σ| = 1 → z + (σ * t) • A v ∈ closedBall z r := by
    intro σ hσ
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_mul, hσ, one_mul, abs_of_pos (by positivity)]
    simp only [t]; rw [div_mul_cancel₀ _ hn.ne']
  obtain ⟨u₁, hu₁, e₁⟩ := h (hmem 1 (by simp))
  obtain ⟨u₂, hu₂, e₂⟩ := h (hmem (-1) (by simp))
  simp only at e₁ e₂
  have hd : A (u₁ - u₂) = A ((2 * t) • v) := by
    rw [map_sub, map_smul]
    have : (a + A u₁) - (a + A u₂) = (1 * t) • A v - (-1 * t) • A v := by
      rw [e₁, e₂]; abel
    rw [add_sub_add_left_eq_sub] at this
    rw [this, ← sub_smul]; congr 1; ring
  have hu := hinj hd
  have hb : ‖(2 * t) • v‖ ≤ 2 := by
    rw [← hu]
    refine (norm_sub_le _ _).trans ?_
    rw [mem_closedBall_zero_iff] at hu₁ hu₂
    linarith
  rw [norm_smul, Real.norm_of_nonneg (by positivity)] at hb
  simp only [t] at hb
  rw [show 2 * (r / ‖A v‖) * ‖v‖ = 2 * (r * ‖v‖) / ‖A v‖ by ring,
    div_le_iff₀ hn] at hb
  linarith

/-- **Hadamard-type bound** by volume: `‖Tv‖ ≤ C‖v‖` for all `v` gives `|det T| ≤ C^d`. -/
lemma abs_det_le_of_bound (T : W →ₗ[ℝ] W) {C : ℝ} (hC : 0 ≤ C) (h : ∀ v, ‖T v‖ ≤ C * ‖v‖) :
    |LinearMap.det T| ≤ C ^ finrank ℝ W := by
  borelize W
  let μ : Measure W := Measure.addHaar
  have hsub : T '' closedBall 0 1 ⊆ closedBall 0 C := by
    rintro _ ⟨u, hu, rfl⟩
    rw [mem_closedBall_zero_iff] at hu ⊢
    exact (h u).trans (by nlinarith [norm_nonneg u])
  have h2 := measure_mono (μ := μ) hsub
  rw [Measure.addHaar_image_linearMap, Measure.addHaar_closedBall' μ 0 hC] at h2
  have hpos : μ (closedBall 0 1) ≠ 0 := (measure_closedBall_pos μ 0 one_pos).ne'
  have htop : μ (closedBall 0 1) ≠ ⊤ := measure_closedBall_lt_top.ne
  rwa [ENNReal.mul_le_mul_iff_left hpos htop,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2

/-- **Rounding with enlargement.** If `r‖v‖ ≤ ‖A'v‖`, `0 < δ ≤ r/2`, `‖ã − a'‖ ≤ δ` and
`‖Ã − A'‖ ≤ δ`, then `E(a', A') ⊆ E(ã, (1 + 4δ/r)Ã)`. -/
lemma ell_round {a' at' : W} {A' At : W →L[ℝ] W} {r δ : ℝ} (hr : 0 < r) (hδ : 0 ≤ δ)
    (hδr : δ ≤ r / 2) (hlow : ∀ v, r * ‖v‖ ≤ ‖A' v‖) (ha : ‖at' - a'‖ ≤ δ)
    (hA : ‖At - A'‖ ≤ δ) : ell a' A' ⊆ ell at' ((1 + 4 * δ / r) • At) := by
  have hlow' : ∀ v, (r - δ) * ‖v‖ ≤ ‖At v‖ := by
    intro v
    have h1 := hlow v
    have h2 : ‖(At - A') v‖ ≤ δ * ‖v‖ := (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right hA (norm_nonneg _))
    have h3 := norm_sub_norm_le (A' v) ((A' - At) v)
    rw [show A' v - (A' - At) v = At v by simp, ← neg_sub At A', neg_apply,
      norm_neg] at h3
    linarith
  have hinj : Function.Injective At := by
    intro x y hxy
    have := hlow' (x - y)
    rw [map_sub, hxy, sub_self, norm_zero] at this
    have hrd : 0 < r - δ := by linarith
    exact sub_eq_zero.1 (norm_le_zero_iff.1 (by nlinarith [norm_nonneg (x - y)]))
  have hsurj : Function.Surjective At :=
    LinearMap.injective_iff_surjective (f := (At : W →ₗ[ℝ] W)) |>.1 hinj
  rintro _ ⟨u, hu, rfl⟩
  rw [mem_closedBall_zero_iff] at hu
  set γ := 1 + 4 * δ / r
  have hγ : 0 < γ := by positivity
  obtain ⟨u₀, hu₀⟩ := hsurj (a' + A' u - at')
  refine ⟨γ⁻¹ • u₀, ?_, ?_⟩
  · have hdiff : ‖At (u₀ - u)‖ ≤ 2 * δ := by
      have e : At (u₀ - u) = (A' - At) u + (a' - at') := by
        rw [map_sub, hu₀, sub_apply]; abel
      rw [e]
      refine (norm_add_le _ _).trans ?_
      have h1 : ‖(A' - At) u‖ ≤ δ * 1 := by
        refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul ?_ hu (norm_nonneg _) hδ)
        rw [norm_sub_rev]; exact hA
      rw [norm_sub_rev]; linarith
    have hl := hlow' (u₀ - u)
    have hrd : r / 2 ≤ r - δ := by linarith
    have h3 : ‖u₀ - u‖ ≤ 4 * δ / r := by
      rw [le_div_iff₀ hr]
      nlinarith [norm_nonneg (u₀ - u)]
    have h4 : ‖u₀‖ ≤ γ := by
      have := norm_le_insert' u₀ u
      simp only [γ]; linarith
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hγ.le),
      inv_mul_le_iff₀ hγ, mul_one]
    exact h4
  · simp only [smul_apply, map_smul, smul_smul, inv_mul_cancel₀ hγ.ne',
      one_smul, hu₀]
    abel

/-- `|det Ã| ≤ (1 + δ/r)^d |det A'|` when `r‖v‖ ≤ ‖A'v‖` and `‖Ã − A'‖ ≤ δ`. -/
lemma det_round_le {A' At : W →L[ℝ] W} {r δ : ℝ} (hr : 0 < r) (hδ : 0 ≤ δ)
    (hdet : LinearMap.det (A' : W →ₗ[ℝ] W) ≠ 0) (hlow : ∀ v, r * ‖v‖ ≤ ‖A' v‖)
    (hA : ‖At - A'‖ ≤ δ) :
    |LinearMap.det (At : W →ₗ[ℝ] W)|
      ≤ (1 + δ / r) ^ finrank ℝ W * |LinearMap.det (A' : W →ₗ[ℝ] W)| := by
  let e := LinearMap.equivOfDetNeZero _ hdet
  have he : ∀ x, A' (e.symm x) = x := fun x => by simpa [e] using e.apply_symm_apply x
  have hinv : ∀ x, r * ‖e.symm x‖ ≤ ‖x‖ := fun x => by simpa [he] using hlow (e.symm x)
  set T : W →ₗ[ℝ] W := (e.symm : W →ₗ[ℝ] W) ∘ₗ (At : W →ₗ[ℝ] W)
  have hcomp : (A' : W →ₗ[ℝ] W) ∘ₗ T = (At : W →ₗ[ℝ] W) := by
    ext x; simp [T, he]
  have hT : ∀ v, ‖T v‖ ≤ (1 + δ / r) * ‖v‖ := by
    intro v
    have e1 : T v = v + e.symm ((At - A') v) := by
      have : e.symm (A' v) = v := by
        apply e.injective; rw [LinearEquiv.apply_symm_apply]; rfl
      simp only [T, LinearMap.comp_apply, LinearEquiv.coe_coe, ContinuousLinearMap.coe_coe,
        sub_apply, map_sub, this]
      abel
    rw [e1]
    refine (norm_add_le _ _).trans ?_
    have h1 := hinv ((At - A') v)
    have h2 : ‖(At - A') v‖ ≤ δ * ‖v‖ := (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right hA (norm_nonneg _))
    have h3 : ‖e.symm ((At - A') v)‖ ≤ δ / r * ‖v‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hr]; nlinarith
    linarith
  have hdT := abs_det_le_of_bound T (by positivity) hT
  rw [← hcomp, LinearMap.det_comp, abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right hdT (abs_nonneg _)

/-- A **rounded run**: it starts at `E(c, R·I)`, and step `k + 1` is any `(ã, γÃ)`,
`γ = 1 + 4δ/r`, with `(ã, Ã)` within `δ` of the exact central cut of step `k` with normal
`g(a_k)`. -/
def IsRoundRun (g : W → W) (c : W) (R r δ : ℝ) (p : ℕ → W × (W →L[ℝ] W)) : Prop :=
  p 0 = (c, R • ContinuousLinearMap.id ℝ W) ∧
    ∀ k, ∃ at' : W, ∃ At : W →L[ℝ] W,
      ‖at' - (cutStep (p k) (g (p k).1)).1‖ ≤ δ ∧ ‖At - (cutStep (p k) (g (p k).1)).2‖ ≤ δ ∧
        p (k + 1) = (at', (1 + 4 * δ / r) • At)

/-- The exact run is a rounded run with `δ = 0`. -/
lemma isRoundRun_exact (g : W → W) (c : W) (R r : ℝ) : IsRoundRun g c R r 0 (ellRun g c R) :=
  ⟨rfl, fun k => ⟨(cutStep (ellRun g c R k) (g (ellRun g c R k).1)).1,
    (cutStep (ellRun g c R k) (g (ellRun g c R k).1)).2, by simp, by simp, by simp [ellRun]⟩⟩

/-- The rounding loss per step: `((1 + 4δ/r)(1 + δ/r))^d ≤ e^{1/(4(d+1))}` for
`δ ≤ r/(20d(d+1))`. -/
lemma round_factor {d : ℕ} (hd : 1 ≤ d) {r δ : ℝ} (hr : 0 < r) (hδ : 0 ≤ δ)
    (hδr : δ ≤ r / (20 * d * (d + 1))) :
    (1 + 4 * δ / r) ^ d * (1 + δ / r) ^ d ≤ Real.exp (1 / (4 * ((d : ℝ) + 1))) := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  rw [← mul_pow]
  have h1 : (1 + 4 * δ / r) * (1 + δ / r) ≤ Real.exp (5 * δ / r) := by
    have e1 := Real.add_one_le_exp (4 * δ / r)
    have e2 := Real.add_one_le_exp (δ / r)
    calc (1 + 4 * δ / r) * (1 + δ / r) ≤ Real.exp (4 * δ / r) * Real.exp (δ / r) :=
          mul_le_mul (by linarith) (by linarith) (by positivity) (Real.exp_pos _).le
      _ = Real.exp (5 * δ / r) := by rw [← Real.exp_add]; congr 1; ring
  calc ((1 + 4 * δ / r) * (1 + δ / r)) ^ d ≤ Real.exp (5 * δ / r) ^ d :=
        pow_le_pow_left₀ (by positivity) h1 d
    _ = Real.exp (d * (5 * δ / r)) := by rw [← Real.exp_nat_mul]
    _ ≤ Real.exp (1 / (4 * ((d : ℝ) + 1))) := by
        apply Real.exp_le_exp.2
        have : δ / r ≤ 1 / (20 * d * (d + 1)) := by
          rw [div_le_iff₀ hr]; rw [le_div_iff₀ (by positivity)] at hδr
          rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]; linarith
        calc (d : ℝ) * (5 * δ / r) = 5 * d * (δ / r) := by ring
          _ ≤ 5 * d * (1 / (20 * d * (d + 1))) :=
              mul_le_mul_of_nonneg_left this (by positivity)
          _ = 1 / (4 * ((d : ℝ) + 1)) := by field_simp; ring

/-- **Termination of the rounded central-cut method.** With rounding `δ ≤ r/(20d(d+1))`, a
center among the first `N` stops whenever `R^d e^{−N/(4(d+1))} < r^d`. -/
theorem ell_stop_round (hd : 0 < finrank ℝ W) {g : W → W} {stop : W → Prop} {c z : W}
    {R r δ : ℝ} (hr : 0 < r) (hzR : ‖z - c‖ + r ≤ R) (hδ : 0 ≤ δ)
    (hδr : δ ≤ r / (20 * finrank ℝ W * (finrank ℝ W + 1)))
    (hcut : ∀ q, ¬ stop q → g q ≠ 0 ∧ ∀ y ∈ closedBall z r, ⟪g q, y - q⟫ ≤ 0)
    {p : ℕ → W × (W →L[ℝ] W)} (hp : IsRoundRun g c R r δ p) {N : ℕ}
    (hN : R ^ finrank ℝ W * Real.exp (-(N / (4 * ((finrank ℝ W : ℝ) + 1))))
      < r ^ finrank ℝ W) :
    ∃ k < N, stop (p k).1 := by
  by_contra hno
  simp only [not_exists, not_and] at hno
  set d := finrank ℝ W
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hR : 0 < R := by linarith [norm_nonneg (z - c)]
  have hδ2 : δ ≤ r / 2 := hδr.trans (div_le_div_of_nonneg_left hr.le (by norm_num)
    (by nlinarith))
  have inv : ∀ k ≤ N, closedBall z r ⊆ ell (p k).1 (p k).2 ∧
      LinearMap.det ((p k).2 : W →ₗ[ℝ] W) ≠ 0 ∧
      |LinearMap.det ((p k).2 : W →ₗ[ℝ] W)|
        ≤ R ^ d * Real.exp (-(k / (4 * ((d : ℝ) + 1)))) := by
    intro k
    induction k with
    | zero =>
      intro _
      have hdet : LinearMap.det ((p 0).2 : W →ₗ[ℝ] W) = R ^ d := by
        rw [hp.1]; simp [d]
      refine ⟨?_, ?_, ?_⟩
      · intro y hy
        rw [hp.1]
        refine ⟨R⁻¹ • (y - c), ?_, ?_⟩
        · rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hR.le,
            inv_mul_le_iff₀ hR, mul_one]
          have := norm_sub_le_norm_sub_add_norm_sub y z c
          rw [mem_closedBall, dist_eq_norm] at hy
          linarith
        · simp [smul_smul, hR.ne']
      · rw [hdet]; positivity
      · rw [hdet, abs_of_pos (by positivity)]; simp
    | succ k ih =>
      intro hk
      obtain ⟨hb, hdet, hle⟩ := ih (by omega)
      obtain ⟨hg0, hcutk⟩ := hcut _ (hno k (by omega))
      have hrat := cut_ratio (d := d) hd
      obtain ⟨at', At, ha, hA, hpk⟩ := hp.2 k
      set q := cutStep (p k) (g (p k).1)
      have hball' : closedBall z r ⊆ ell q.1 q.2 :=
        fun y hy => cut_subset hd hdet hg0 ⟨hb hy, hcutk y hy⟩
      have hdet' : LinearMap.det (q.2 : W →ₗ[ℝ] W) ≠ 0 := by
        rw [det_cutStep hd hdet hg0]; exact mul_ne_zero hdet hrat.1.ne'
      have hlow := lower_of_ball hr hdet' hball'
      have hball : closedBall z r ⊆ ell (p (k + 1)).1 (p (k + 1)).2 := by
        rw [hpk]; exact hball'.trans (ell_round hr hδ hδ2 hlow ha hA)
      have hpos := pow_le_det_of_ball hr.le hball
      refine ⟨hball, fun h0 => ?_, ?_⟩
      · rw [h0, abs_zero] at hpos
        exact absurd hpos (not_le.2 (by positivity))
      · have hγ : 0 ≤ 1 + 4 * δ / r := by positivity
        have e1 : LinearMap.det (((1 + 4 * δ / r) • At : W →L[ℝ] W) : W →ₗ[ℝ] W)
            = (1 + 4 * δ / r) ^ d * LinearMap.det (At : W →ₗ[ℝ] W) := by
          rw [ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul]
        rw [hpk]
        simp only
        rw [e1, abs_mul, abs_of_nonneg (pow_nonneg hγ _)]
        have h2 := det_round_le hr hδ hdet' hlow hA
        rw [det_cutStep hd hdet hg0, abs_mul, abs_of_pos hrat.1] at h2
        have hf := round_factor (d := d) hd hr hδ hδr
        calc (1 + 4 * δ / r) ^ d * |LinearMap.det (At : W →ₗ[ℝ] W)|
            ≤ (1 + 4 * δ / r) ^ d * ((1 + δ / r) ^ d *
                (|LinearMap.det ((p k).2 : W →ₗ[ℝ] W)| * (cα d * cβ d ^ (d - 1)))) :=
              mul_le_mul_of_nonneg_left h2 (pow_nonneg hγ _)
          _ = ((1 + 4 * δ / r) ^ d * (1 + δ / r) ^ d) * (cα d * cβ d ^ (d - 1)) *
                |LinearMap.det ((p k).2 : W →ₗ[ℝ] W)| := by ring
          _ ≤ Real.exp (1 / (4 * ((d : ℝ) + 1))) * Real.exp (-(1 / (2 * ((d : ℝ) + 1)))) *
                (R ^ d * Real.exp (-(k / (4 * ((d : ℝ) + 1))))) := by
              exact mul_le_mul (mul_le_mul hf hrat.2 hrat.1.le (Real.exp_pos _).le) hle
                (abs_nonneg _) (by positivity)
          _ = R ^ d * Real.exp (-(((k + 1 : ℕ) : ℝ) / (4 * ((d : ℝ) + 1)))) := by
              rw [show ∀ a b c : ℝ, Real.exp a * Real.exp b * (R ^ d * Real.exp c)
                  = R ^ d * Real.exp (c + (a + b)) from fun a b c => by
                    rw [Real.exp_add, Real.exp_add]; ring]
              congr 2; push_cast; field_simp; ring
  obtain ⟨hb, -, hle⟩ := inv N le_rfl
  have := pow_le_det_of_ball hr.le hb
  linarith

/-- The count `⌈4d(d+1) log(R/r)⌉ + 1` of the rounded method. -/
lemma ellCount_round_spec (d : ℕ) {R r : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    R ^ d * Real.exp (-((ellCount d R r * 2 : ℕ) / (4 * ((d : ℝ) + 1)))) < r ^ d := by
  have h := ellCount_spec d hr hrR
  have e : ((ellCount d R r * 2 : ℕ) : ℝ) / (4 * ((d : ℝ) + 1))
      = (ellCount d R r : ℝ) / (2 * ((d : ℝ) + 1)) := by
    push_cast; field_simp; ring
  rwa [e]

/-- **Rounded method, explicit count**: twice the exact count suffices. -/
theorem ell_stop_round_count (hd : 0 < finrank ℝ W) {g : W → W} {stop : W → Prop} {c z : W}
    {R r δ : ℝ} (hr : 0 < r) (hzR : ‖z - c‖ + r ≤ R) (hδ : 0 ≤ δ)
    (hδr : δ ≤ r / (20 * finrank ℝ W * (finrank ℝ W + 1)))
    (hcut : ∀ q, ¬ stop q → g q ≠ 0 ∧ ∀ y ∈ closedBall z r, ⟪g q, y - q⟫ ≤ 0)
    {p : ℕ → W × (W →L[ℝ] W)} (hp : IsRoundRun g c R r δ p) :
    ∃ k < ellCount (finrank ℝ W) R r * 2, stop (p k).1 :=
  ell_stop_round hd hr hzR hδ hδr hcut hp
    (ellCount_round_spec _ hr (by linarith [norm_nonneg (z - c)]))

/-- `0 ≤ β ≤ 2` (`β = 0` in dimension one). -/
lemma cbeta_le_two {d : ℕ} (hd : 1 ≤ d) : 0 ≤ cβ d ∧ cβ d ≤ 2 := by
  refine ⟨Real.sqrt_nonneg _, ?_⟩
  have h2 : cβ d ^ 2 ≤ 2 ^ 2 := by
    rw [cbeta_sq hd]
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    rcases eq_or_lt_of_le hd with h | h
    · subst h; norm_num
    · have : (2 : ℝ) ≤ d := by exact_mod_cast h
      rw [div_le_iff₀ (by nlinarith)]; nlinarith
  exact (pow_le_pow_iff_left₀ (Real.sqrt_nonneg _) (by norm_num) two_ne_zero).1 h2

lemma norm_cutDir_le (A : W →L[ℝ] W) (g : W) : ‖cutDir A g‖ ≤ 1 := by
  rw [cutDir, norm_smul, norm_inv, norm_norm]
  exact inv_mul_le_one_of_le₀ le_rfl (norm_nonneg _)

omit [FiniteDimensional ℝ W] in
/-- `‖M_w‖ ≤ 5` for `‖w‖ ≤ 1`. -/
lemma norm_cutM_le (hd : 0 < finrank ℝ W) {w : W} (hw : ‖w‖ ≤ 1) :
    ‖cutM (finrank ℝ W) w‖ ≤ 5 := by
  obtain ⟨hβ0, hβ2⟩ := cbeta_le_two (d := finrank ℝ W) hd
  have hα0 : 0 ≤ cα (finrank ℝ W) := by unfold cα; positivity
  have hα1 : cα (finrank ℝ W) ≤ 1 := by
    unfold cα; rw [div_le_one (by positivity)]; linarith
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun u => ?_
  rw [cutM_apply]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg hβ0, Real.norm_eq_abs, abs_mul]
  have h1 : |⟪w, u⟫| ≤ ‖u‖ :=
    (abs_real_inner_le_norm w u).trans (by nlinarith [norm_nonneg u])
  have h2 : |cα (finrank ℝ W) - cβ (finrank ℝ W)| ≤ 3 := by
    rw [abs_le]; constructor <;> linarith
  have h3 : |cα (finrank ℝ W) - cβ (finrank ℝ W)| * |⟪w, u⟫| * ‖w‖ ≤ 3 * ‖u‖ := by
    have := mul_le_mul h2 h1 (abs_nonneg _) (by norm_num)
    nlinarith [norm_nonneg w, abs_nonneg (cα (finrank ℝ W) - cβ (finrank ℝ W)),
      abs_nonneg ⟪w, u⟫]
  nlinarith [norm_nonneg u]

/-- **Norm growth of a rounded run.** For `δ ≤ min(r/8, R)`, `‖A_k‖ ≤ R·11^k` and
`‖a_k − c‖ ≤ R·11^k`; the numbers stored by the method have `O(k + log R)` integer bits. -/
theorem roundRun_norm_le (hd : 0 < finrank ℝ W) {g : W → W} {c : W} {R r δ : ℝ}
    (hR : 0 ≤ R) (hr : 0 < r) (hδ : 0 ≤ δ) (hδr : δ ≤ r / 8) (hδR : δ ≤ R)
    {p : ℕ → W × (W →L[ℝ] W)} (hp : IsRoundRun g c R r δ p) (k : ℕ) :
    ‖(p k).2‖ ≤ R * 11 ^ k ∧ ‖(p k).1 - c‖ ≤ R * 11 ^ k := by
  induction k with
  | zero =>
    rw [hp.1]
    simp only [pow_zero, mul_one, sub_self, norm_zero]
    refine ⟨?_, hR⟩
    rw [norm_smul, Real.norm_of_nonneg hR]
    exact mul_le_of_le_one_right hR (ContinuousLinearMap.norm_id_le)
  | succ k ih =>
    obtain ⟨hA, ha⟩ := ih
    obtain ⟨at', At, ha', hA', hpk⟩ := hp.2 k
    set q := cutStep (p k) (g (p k).1)
    have hγ0 : 0 ≤ 1 + 4 * δ / r := by positivity
    have hγ : 1 + 4 * δ / r ≤ 3 / 2 := by
      have : 4 * δ / r ≤ 1 / 2 := by rw [div_le_iff₀ hr]; linarith
      linarith
    have hw := norm_cutDir_le (p k).2 (g (p k).1)
    have hq2 : ‖q.2‖ ≤ 5 * ‖(p k).2‖ := by
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      have := norm_cutM_le hd hw
      nlinarith [norm_nonneg (p k).2]
    have hq1 : ‖q.1 - (p k).1‖ ≤ ‖(p k).2‖ := by
      change ‖((p k).1 - (1 / ((finrank ℝ W : ℝ) + 1)) • (p k).2 (cutDir (p k).2 (g (p k).1)))
        - (p k).1‖ ≤ _
      rw [sub_sub_cancel_left, norm_neg, norm_smul]
      have h1 : ‖(p k).2 (cutDir (p k).2 (g (p k).1))‖ ≤ ‖(p k).2‖ :=
        ((p k).2.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) hw)
      have h2 : ‖(1 / ((finrank ℝ W : ℝ) + 1))‖ ≤ 1 := by
        rw [Real.norm_of_nonneg (by positivity), div_le_one (by positivity)]; linarith
      nlinarith [norm_nonneg ((p k).2 (cutDir (p k).2 (g (p k).1)))]
    have hAt : ‖At‖ ≤ ‖q.2‖ + δ := by
      have := norm_le_insert' At q.2
      linarith
    have h11 : (1 : ℝ) ≤ 11 ^ k := one_le_pow₀ (by norm_num)
    rw [hpk]
    refine ⟨?_, ?_⟩
    · simp only
      rw [norm_smul, Real.norm_of_nonneg hγ0]
      calc (1 + 4 * δ / r) * ‖At‖ ≤ 3 / 2 * (5 * (R * 11 ^ k) + R) :=
            mul_le_mul hγ (by linarith) (norm_nonneg _) (by norm_num)
        _ ≤ R * 11 ^ (k + 1) := by rw [pow_succ]; nlinarith
    · simp only
      have e : at' - c = (at' - q.1) + (q.1 - (p k).1) + ((p k).1 - c) := by abel
      rw [e]
      refine (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl) |>.trans ?_
      rw [pow_succ]; nlinarith

end Round

end Lemmata.PolyhedralPPAD.Performative
