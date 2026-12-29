module

public import Mathlib

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The central-cut ellipsoid method

Manuscript: Appendix `app:algorithms`, proof of `lem:nonexp` ("the central-cut ellipsoid
method [GLS88] proves the bound, with bisection in dimension one").

Ellipsoids are `E(a, A) = a + A(B̄(0,1))` for a linear map `A` of a finite-dimensional real inner
product space `W` of dimension `d ≥ 1`. The central cut through `a` with normal `g ≠ 0` replaces
`(a, A)` by `(a − A w/(d+1), A ∘ M_w)`, where `w = A*g/‖A*g‖` and
`M_w = β(I − ww*) + α ww*`, `α = d/(d+1)`, `β = (d²/(d²−1))^{1/2}`. In dimension one
`M_w = α = 1/2`, which is bisection.

* `cut_half`: `M_w` maps the unit ball onto a set containing the half ball
  `{u : ‖u‖ ≤ 1, ⟨w, u⟩ ≤ 0}` shifted by `w/(d+1)`;
* `det_cutM`: `det M_w = αβ^{d−1}`; `cut_ratio`: `0 < αβ^{d−1} ≤ exp(−1/(2(d+1)))`;
* `cut_subset`: `E(a, A) ∩ {y : ⟨g, y − a⟩ ≤ 0} ⊆ E(a', A')`, `det A' = det A · αβ^{d−1}`;
* `pow_le_det_of_ball`: `B̄(z, r) ⊆ E(a, A)` implies `r^d ≤ |det A|` (Haar measure);
* `ellRun`: the iteration from `E(c, R·I)` with cut oracle `g`, `ellRun_congr`: the run up to
  step `k` depends on `g` only through its values at the previous centers;
* `ell_stop`: if every non-stopping center `q` has a cut `g(q) ≠ 0` whose half-space contains a
  fixed ball `B̄(z, r) ⊆ B̄(c, R)`, then some center among the first `N` stops, for every `N` with
  `R^d e^{−N/(2(d+1))} < r^d`; `ell_stop_count`: `N = ⌈2d(d+1) log(R/r)⌉ + 1` suffices.
-/

namespace Lemmata.PolyhedralPPAD.Performative

open Set Metric MeasureTheory Module
open scoped RealInnerProductSpace

section Ellipsoid

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- `α = d/(d+1)`, the new semi-axis along the cut normal. -/
noncomputable def cα (d : ℕ) : ℝ := d / (d + 1)

/-- `β = (d²/(d²−1))^{1/2}`, the new semi-axes orthogonal to the cut normal (irrelevant for
`d = 1`). -/
noncomputable def cβ (d : ℕ) : ℝ := Real.sqrt ((d : ℝ) ^ 2 / ((d : ℝ) ^ 2 - 1))

/-- `M_w = β I + (α − β) ww*`. -/
noncomputable def cutM (d : ℕ) (w : W) : W →L[ℝ] W :=
  cβ d • ContinuousLinearMap.id ℝ W + (cα d - cβ d) • (innerSL ℝ w).smulRight w

omit [FiniteDimensional ℝ W] in
lemma cutM_apply (d : ℕ) (w u : W) :
    cutM d w u = cβ d • u + ((cα d - cβ d) * ⟪w, u⟫) • w := by
  simp [cutM, mul_smul]

lemma cbeta_sq {d : ℕ} (hd : 1 ≤ d) : cβ d ^ 2 = (d : ℝ) ^ 2 / ((d : ℝ) ^ 2 - 1) := by
  have : (1 : ℝ) ≤ d := by exact_mod_cast hd
  rw [cβ, Real.sq_sqrt]
  exact div_nonneg (by positivity) (by nlinarith)

lemma cbeta_pos {d : ℕ} (hd : 2 ≤ d) : 0 < cβ d := by
  have : (2 : ℝ) ≤ d := by exact_mod_cast hd
  exact Real.sqrt_pos.2 (div_pos (by positivity) (by nlinarith))

omit [FiniteDimensional ℝ W] in
/-- In dimension one every vector orthogonal to a nonzero `w` vanishes. -/
lemma eq_zero_of_finrank_one (h1 : finrank ℝ W = 1) {w p : W} (hw : w ≠ 0)
    (hp : ⟪w, p⟫ = 0) : p = 0 := by
  obtain ⟨t, rfl⟩ := (finrank_eq_one_iff_of_nonzero' w hw).1 h1 p
  rw [inner_smul_right, real_inner_self_eq_norm_sq] at hp
  have : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
  have ht : t = 0 := by
    rcases mul_eq_zero.1 hp with h | h
    · exact h
    · exact absurd (pow_eq_zero_iff two_ne_zero |>.1 h) this
  simp [ht]

omit [FiniteDimensional ℝ W] in
/-- **The half ball fits.** For a unit `w` and `‖u‖ ≤ 1` with `⟨w, u⟩ ≤ 0` there is `u'` in the
unit ball with `M_w u' = u + w/(d+1)`. -/
lemma cut_half (hd : 0 < finrank ℝ W) {w u : W} (hw : ‖w‖ = 1) (hu : ‖u‖ ≤ 1)
    (hwu : ⟪w, u⟫ ≤ 0) :
    ∃ u', ‖u'‖ ≤ 1 ∧ cutM (finrank ℝ W) w u' = u + (1 / ((finrank ℝ W : ℝ) + 1)) • w := by
  set d := finrank ℝ W
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  set α := cα d
  set β := cβ d
  set t := ⟪w, u⟫
  have hww : ⟪w, w⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hw]; norm_num
  have hw0 : w ≠ 0 := by intro h; rw [h, norm_zero] at hw; exact zero_ne_one hw
  have hα : α = d / (d + 1) := rfl
  have hαpos : 0 < α := by rw [hα]; positivity
  set p := u - t • w
  have hp : ⟪w, p⟫ = 0 := by simp [p, inner_sub_right, inner_smul_right, t, hw]
  set s := t + 1 / ((d : ℝ) + 1)
  refine ⟨(1 / β) • p + (s / α) • w, ?_, ?_⟩
  · -- the norm computation
    have hpw : ⟪(1 / β) • p, (s / α) • w⟫ = 0 := by
      rw [inner_smul_left, inner_smul_right, real_inner_comm, hp]; simp
    have hsq := norm_add_sq_real ((1 / β) • p) ((s / α) • w)
    rw [hpw, norm_smul, norm_smul, hw] at hsq
    have hpn : ‖p‖ ^ 2 = ‖u‖ ^ 2 - t ^ 2 := by
      have e := norm_sub_sq_real u (t • w)
      rw [inner_smul_right, norm_smul, hw, real_inner_comm] at e
      simp only [Real.norm_eq_abs, sq_abs, mul_one] at e
      rw [show ‖u - t • w‖ = ‖p‖ from rfl] at e
      linarith
    have hb2 : (1 / β) ^ 2 = ((d : ℝ) ^ 2 - 1) / (d : ℝ) ^ 2 := by
      rw [div_pow, one_pow, cbeta_sq hd, one_div_div]
    have ht1 : -1 ≤ t := by
      have := neg_abs_le t
      have h2 : ‖w‖ * ‖u‖ ≤ 1 := by rw [hw, one_mul]; exact hu
      have := (abs_real_inner_le_norm w u).trans h2
      linarith
    have hu2 : ‖u‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg u]
    have key : ‖(1 / β) • p + (s / α) • w‖ ^ 2 ≤ 1 := by
      rw [hsq]
      simp only [Real.norm_eq_abs, mul_one]
      rw [mul_pow, sq_abs, sq_abs, hb2, hpn, hα]
      have hd0 : (0 : ℝ) < d := by linarith
      have e : (s / (d / (d + 1))) = ((d + 1) * t + 1) / d := by
        simp only [s]; field_simp
      rw [e, div_pow]
      rw [mul_zero, add_zero, div_mul_eq_mul_div, ← add_div, div_le_one (by positivity)]
      have hd2 : 0 ≤ (d : ℝ) ^ 2 - 1 := by nlinarith
      have htt : t * (t + 1) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hwu (by linarith)
      nlinarith [mul_le_mul_of_nonneg_left (sub_le_sub_right hu2 (t ^ 2)) hd2,
        mul_le_mul_of_nonneg_left htt (by linarith : (0 : ℝ) ≤ 2 * (d + 1))]
    have h0 : 0 ≤ ‖(1 / β) • p + (s / α) • w‖ := norm_nonneg _
    nlinarith
  · rw [cutM_apply]
    have hin : ⟪w, (1 / β) • p + (s / α) • w⟫ = s / α := by
      rw [inner_add_right, inner_smul_right, inner_smul_right, hp, hww]; ring
    rw [hin]
    have hβp : β • (1 / β) • p = p := by
      rcases eq_or_ne β 0 with h0 | h0
      · -- dimension one
        have hsq0 := cbeta_sq hd
        rw [show cβ d = β from rfl, h0] at hsq0
        have hd1' : d = 1 := by
          have : (d : ℝ) ^ 2 / ((d : ℝ) ^ 2 - 1) = 0 := by rw [← hsq0]; ring
          rcases div_eq_zero_iff.1 this with h | h
          · have : (d : ℝ) = 0 := pow_eq_zero_iff two_ne_zero |>.1 h
            linarith
          · have : (d : ℝ) = 1 := by nlinarith
            exact_mod_cast this
        rw [eq_zero_of_finrank_one hd1' hw0 hp]; simp
      · rw [smul_smul, mul_one_div_cancel h0, one_smul]
    rw [smul_add, hβp, smul_smul]
    have e2 : β * (s / α) + (α - β) * (s / α) = s := by field_simp; ring
    rw [add_assoc, ← add_smul, e2]
    simp only [p, s, add_smul]
    abel

/-- `det M_w = αβ^{d−1}`, from the orthonormal basis extending `w`. -/
lemma det_cutM (hd : 0 < finrank ℝ W) {w : W} (hw : ‖w‖ = 1) :
    LinearMap.det (cutM (finrank ℝ W) w : W →ₗ[ℝ] W)
      = cα (finrank ℝ W) * cβ (finrank ℝ W) ^ (finrank ℝ W - 1) := by
  set d := finrank ℝ W
  let i0 : Fin d := ⟨0, hd⟩
  have hv : Orthonormal ℝ (({i0} : Set (Fin d)).domRestrict (fun _ => w)) := by
    rw [orthonormal_iff_ite]
    intro i j
    have : i = j := Subsingleton.elim i j
    subst this
    simp [Set.domRestrict_apply, hw]
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (𝕜 := ℝ) (E := W) (ι := Fin d) (by simp [d]) hv
  have hb0 : b i0 = w := hb i0 rfl
  rw [← LinearMap.det_toMatrix b.toBasis]
  have hM : LinearMap.toMatrix b.toBasis b.toBasis (cutM d w : W →ₗ[ℝ] W)
      = Matrix.diagonal (fun i => if i = i0 then cα d else cβ d) := by
    ext i j
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply]
    simp only [ContinuousLinearMap.coe_coe, cutM_apply, inner_add_right, inner_smul_right,
      ← hb0]
    have ho := orthonormal_iff_ite.1 b.orthonormal
    rw [ho, ho, ho, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; by_cases h0 : i = i0 <;> simp [h0]
    · by_cases h0 : j = i0
      · subst h0; simp [hij]
      · have h1 : ¬ i0 = j := fun h => h0 h.symm
        simp [hij, h1]
  rw [hM, Matrix.det_diagonal, Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have h1 : (Finset.univ.filter fun i : Fin d => i = i0) = {i0} := by ext; simp
  have h2 : (Finset.univ.filter fun i : Fin d => ¬ i = i0).card = d - 1 := by
    rw [Finset.filter_not, Finset.card_sdiff_of_subset (Finset.filter_subset _ _), h1]
    simp
  rw [h1, h2]; simp

/-- **Volume ratio.** `0 < αβ^{d−1} ≤ exp(−1/(2(d+1)))` for `d ≥ 1`. -/
lemma cut_ratio {d : ℕ} (hd : 1 ≤ d) :
    0 < cα d * cβ d ^ (d - 1) ∧
      cα d * cβ d ^ (d - 1) ≤ Real.exp (-(1 / (2 * ((d : ℝ) + 1)))) := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hα0 : 0 < cα d := by unfold cα; positivity
  have hα : cα d ≤ Real.exp (-(1 / ((d : ℝ) + 1))) := by
    have := Real.add_one_le_exp (-(1 / ((d : ℝ) + 1)))
    have e : cα d = -(1 / ((d : ℝ) + 1)) + 1 := by unfold cα; field_simp; ring
    rw [e]; exact this
  have hβ : 0 < cβ d ^ (d - 1) ∧ cβ d ^ (d - 1) ≤ Real.exp (1 / (2 * ((d : ℝ) + 1))) := by
    rcases eq_or_lt_of_le hd with h | h
    · subst h; simp
    · have hβ0 := cbeta_pos h
      refine ⟨by positivity, ?_⟩
      have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast h
      have hne : (d : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
      have hne' : (d : ℝ) - 1 ≠ 0 := by linarith
      have hsq : (cβ d ^ (d - 1)) ^ 2 ≤ (Real.exp (1 / (2 * ((d : ℝ) + 1)))) ^ 2 := by
        rw [← pow_mul, mul_comm, pow_mul, cbeta_sq hd, ← Real.exp_nat_mul,
          show ((2 : ℕ) : ℝ) * (1 / (2 * ((d : ℝ) + 1))) = (d - 1 : ℕ) * (1 / ((d : ℝ) ^ 2 - 1))
            by
              rw [Nat.cast_sub hd]; push_cast
              rw [show (d : ℝ) ^ 2 - 1 = (d - 1) * (d + 1) by ring]; field_simp,
          Real.exp_nat_mul]
        refine pow_le_pow_left₀ (div_nonneg (by positivity) (by nlinarith)) ?_ _
        have e : (d : ℝ) ^ 2 / ((d : ℝ) ^ 2 - 1) = 1 / ((d : ℝ) ^ 2 - 1) + 1 := by
          field_simp; ring
        rw [e]; exact Real.add_one_le_exp _
      exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 hsq
  refine ⟨mul_pos hα0 hβ.1, ?_⟩
  calc cα d * cβ d ^ (d - 1)
      ≤ Real.exp (-(1 / ((d : ℝ) + 1))) * Real.exp (1 / (2 * ((d : ℝ) + 1))) :=
        mul_le_mul hα hβ.2 hβ.1.le (Real.exp_pos _).le
    _ = Real.exp (-(1 / (2 * ((d : ℝ) + 1)))) := by
        rw [← Real.exp_add]; congr 1; field_simp; ring

/-- `E(a, A) = a + A(B̄(0,1))`. -/
def ell (a : W) (A : W →L[ℝ] W) : Set W := (fun u => a + A u) '' closedBall 0 1

/-- The unit normal `w = A*g/‖A*g‖` of the cut in the coordinates of the ellipsoid. -/
noncomputable def cutDir (A : W →L[ℝ] W) (g : W) : W :=
  ‖ContinuousLinearMap.adjoint A g‖⁻¹ • ContinuousLinearMap.adjoint A g

/-- **The central-cut update** of `(a, A)` with normal `g`:
`(a − A w/(d+1), A ∘ M_w)`. -/
noncomputable def cutStep (p : W × (W →L[ℝ] W)) (g : W) : W × (W →L[ℝ] W) :=
  (p.1 - (1 / ((finrank ℝ W : ℝ) + 1)) • p.2 (cutDir p.2 g),
    p.2.comp (cutM (finrank ℝ W) (cutDir p.2 g)))

lemma adjoint_ne_zero {A : W →L[ℝ] W} (hA : LinearMap.det (A : W →ₗ[ℝ] W) ≠ 0) {g : W}
    (hg : g ≠ 0) : ContinuousLinearMap.adjoint A g ≠ 0 := by
  intro h
  obtain ⟨u, hu⟩ : ∃ u, A u = g := by
    let e := LinearMap.equivOfDetNeZero _ hA
    exact ⟨e.symm g, by simpa [e] using e.apply_symm_apply g⟩
  have : ⟪g, g⟫ = 0 := by
    have e : ⟪g, g⟫ = ⟪g, A u⟫ := by rw [hu]
    rw [e, ← ContinuousLinearMap.adjoint_inner_left, h, inner_zero_left]
  exact hg (inner_self_eq_zero.1 this)

lemma norm_cutDir {A : W →L[ℝ] W} (hA : LinearMap.det (A : W →ₗ[ℝ] W) ≠ 0) {g : W}
    (hg : g ≠ 0) : ‖cutDir A g‖ = 1 := by
  have h := adjoint_ne_zero hA hg
  rw [cutDir, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]

/-- **One central cut.** The half of `E(a, A)` on the side `⟨g, y − a⟩ ≤ 0` lies in the new
ellipsoid. -/
lemma cut_subset (hd : 0 < finrank ℝ W) {p : W × (W →L[ℝ] W)}
    (hA : LinearMap.det (p.2 : W →ₗ[ℝ] W) ≠ 0) {g : W} (hg : g ≠ 0) :
    ell p.1 p.2 ∩ {y | ⟪g, y - p.1⟫ ≤ 0} ⊆ ell (cutStep p g).1 (cutStep p g).2 := by
  rintro y ⟨⟨u, hu, rfl⟩, hy⟩
  simp only [mem_ofPred_eq, add_sub_cancel_left] at hy
  have hw := norm_cutDir hA hg
  have hwu : ⟪cutDir p.2 g, u⟫ ≤ 0 := by
    rw [cutDir, inner_smul_left, ContinuousLinearMap.adjoint_inner_left]
    simp only [RCLike.conj_to_real]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hy
  obtain ⟨u', hu', he⟩ := cut_half hd hw (mem_closedBall_zero_iff.1 hu) hwu
  refine ⟨u', mem_closedBall_zero_iff.2 hu', ?_⟩
  simp only [cutStep, ContinuousLinearMap.comp_apply, he, map_add, map_smul]
  abel

lemma det_cutStep (hd : 0 < finrank ℝ W) {p : W × (W →L[ℝ] W)}
    (hA : LinearMap.det (p.2 : W →ₗ[ℝ] W) ≠ 0) {g : W} (hg : g ≠ 0) :
    LinearMap.det ((cutStep p g).2 : W →ₗ[ℝ] W) = LinearMap.det (p.2 : W →ₗ[ℝ] W) *
      (cα (finrank ℝ W) * cβ (finrank ℝ W) ^ (finrank ℝ W - 1)) := by
  rw [show (cutStep p g).2 = p.2.comp (cutM (finrank ℝ W) (cutDir p.2 g)) from rfl,
    ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp, det_cutM hd (norm_cutDir hA hg)]

/-- **Volume.** If `B̄(z, r) ⊆ E(a, A)` then `r^d ≤ |det A|`. -/
lemma pow_le_det_of_ball {z a : W} {A : W →L[ℝ] W} {r : ℝ} (hr : 0 ≤ r)
    (h : closedBall z r ⊆ ell a A) :
    r ^ finrank ℝ W ≤ |LinearMap.det (A : W →ₗ[ℝ] W)| := by
  borelize W
  let μ : Measure W := Measure.addHaar
  have h1 : μ (ell a A) = ENNReal.ofReal |LinearMap.det (A : W →ₗ[ℝ] W)| *
      μ (closedBall 0 1) := by
    have : ell a A = (fun b => a + b) '' (A '' closedBall 0 1) := by rw [ell, image_image]
    rw [this, image_add_left, measure_preimage_add, Measure.addHaar_image_continuousLinearMap]
  have h2 := measure_mono (μ := μ) h
  rw [h1, Measure.addHaar_closedBall' μ z hr] at h2
  have hpos : μ (closedBall 0 1) ≠ 0 := (measure_closedBall_pos μ 0 one_pos).ne'
  have htop : μ (closedBall 0 1) ≠ ⊤ := measure_closedBall_lt_top.ne
  rwa [ENNReal.mul_le_mul_iff_left hpos htop,
    ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)] at h2

/-- **The ellipsoid iteration** from `E(c, R·I)`: the center `(ellRun g c R k).1` is the
`k`-th query, and the cut at step `k` uses the oracle answer `g` at that query. -/
noncomputable def ellRun (g : W → W) (c : W) (R : ℝ) : ℕ → W × (W →L[ℝ] W)
  | 0 => (c, R • ContinuousLinearMap.id ℝ W)
  | k + 1 => cutStep (ellRun g c R k) (g (ellRun g c R k).1)

/-- The run up to step `k` uses the oracle only at the centers of the earlier steps. -/
lemma ellRun_congr {g g' : W → W} {c : W} {R : ℝ} {k : ℕ}
    (h : ∀ j < k, g (ellRun g c R j).1 = g' (ellRun g c R j).1) :
    ellRun g c R k = ellRun g' c R k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have ih' := ih (fun j hj => h j (by omega))
    simp only [ellRun]
    rw [← ih', h k (by omega)]

/-- **Termination of the central-cut method.** Suppose every center `q` that does not stop has
a cut `g(q) ≠ 0` whose half-space `⟨g(q), y − q⟩ ≤ 0` contains `B̄(z, r)`, and
`‖z − c‖ + r ≤ R`. Then a center among the first `N` stops whenever
`R^d e^{−N/(2(d+1))} < r^d`. -/
theorem ell_stop (hd : 0 < finrank ℝ W) {g : W → W} {stop : W → Prop} {c z : W} {R r : ℝ}
    (hr : 0 < r) (hzR : ‖z - c‖ + r ≤ R)
    (hcut : ∀ q, ¬ stop q → g q ≠ 0 ∧ ∀ y ∈ closedBall z r, ⟪g q, y - q⟫ ≤ 0) {N : ℕ}
    (hN : R ^ finrank ℝ W * Real.exp (-(N / (2 * ((finrank ℝ W : ℝ) + 1))))
      < r ^ finrank ℝ W) :
    ∃ k < N, stop (ellRun g c R k).1 := by
  by_contra hno
  simp only [not_exists, not_and] at hno
  set d := finrank ℝ W
  have hR : 0 < R := by linarith [norm_nonneg (z - c)]
  have inv : ∀ k ≤ N, closedBall z r ⊆ ell (ellRun g c R k).1 (ellRun g c R k).2 ∧
      LinearMap.det ((ellRun g c R k).2 : W →ₗ[ℝ] W) ≠ 0 ∧
      |LinearMap.det ((ellRun g c R k).2 : W →ₗ[ℝ] W)|
        ≤ R ^ d * Real.exp (-(k / (2 * ((d : ℝ) + 1)))) := by
    intro k
    induction k with
    | zero =>
      intro _
      have hdet : LinearMap.det ((ellRun g c R 0).2 : W →ₗ[ℝ] W) = R ^ d := by
        simp [ellRun, d]
      refine ⟨?_, ?_, ?_⟩
      · intro y hy
        refine ⟨R⁻¹ • (y - c), ?_, ?_⟩
        · rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hR.le,
            inv_mul_le_iff₀ hR, mul_one]
          have := norm_sub_le_norm_sub_add_norm_sub y z c
          rw [mem_closedBall, dist_eq_norm] at hy
          linarith
        · simp [ellRun, smul_smul, hR.ne']
      · rw [hdet]; positivity
      · rw [hdet, abs_of_pos (by positivity)]; simp
    | succ k ih =>
      intro hk
      obtain ⟨hb, hdet, hle⟩ := ih (by omega)
      obtain ⟨hg0, hcutk⟩ := hcut _ (hno k (by omega))
      have hrat := cut_ratio (d := d) hd
      change closedBall z r ⊆ ell (cutStep (ellRun g c R k) (g (ellRun g c R k).1)).1
          (cutStep (ellRun g c R k) (g (ellRun g c R k).1)).2 ∧
        LinearMap.det ((cutStep (ellRun g c R k) (g (ellRun g c R k).1)).2 : W →ₗ[ℝ] W) ≠ 0 ∧
        |LinearMap.det ((cutStep (ellRun g c R k) (g (ellRun g c R k).1)).2 : W →ₗ[ℝ] W)|
          ≤ R ^ d * Real.exp (-(((k + 1 : ℕ) : ℝ) / (2 * ((d : ℝ) + 1))))
      rw [det_cutStep hd hdet hg0]
      refine ⟨fun y hy => cut_subset hd hdet hg0 ⟨hb hy, hcutk y hy⟩,
        mul_ne_zero hdet hrat.1.ne', ?_⟩
      rw [abs_mul, abs_of_pos hrat.1]
      calc |LinearMap.det ((ellRun g c R k).2 : W →ₗ[ℝ] W)| * (cα d * cβ d ^ (d - 1))
          ≤ R ^ d * Real.exp (-(k / (2 * ((d : ℝ) + 1)))) *
              Real.exp (-(1 / (2 * ((d : ℝ) + 1)))) :=
            mul_le_mul hle hrat.2 hrat.1.le (by positivity)
        _ = R ^ d * Real.exp (-(((k + 1 : ℕ) : ℝ) / (2 * ((d : ℝ) + 1)))) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; push_cast; ring
  obtain ⟨hb, -, hle⟩ := inv N le_rfl
  have := pow_le_det_of_ball hr.le hb
  linarith

/-- The iteration count `N = ⌈2d(d+1) log(R/r)⌉ + 1`. -/
noncomputable def ellCount (d : ℕ) (R r : ℝ) : ℕ :=
  ⌈2 * (d : ℝ) * (d + 1) * Real.log (R / r)⌉₊ + 1

lemma ellCount_le (d : ℕ) {R r : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    (ellCount d R r : ℝ) ≤ 2 * (d : ℝ) * (d + 1) * Real.log (R / r) + 2 := by
  have h0 : 0 ≤ 2 * (d : ℝ) * (d + 1) * Real.log (R / r) :=
    mul_nonneg (by positivity) (Real.log_nonneg ((one_le_div hr).2 hrR))
  have := Nat.ceil_lt_add_one h0
  simp only [ellCount]; push_cast; linarith

lemma ellCount_spec (d : ℕ) {R r : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    R ^ d * Real.exp (-((ellCount d R r : ℝ) / (2 * ((d : ℝ) + 1)))) < r ^ d := by
  have hR : 0 < R := hr.trans_le hrR
  set N := ellCount d R r
  have hN : 2 * (d : ℝ) * (d + 1) * Real.log (R / r) < N := by
    have := Nat.le_ceil (2 * (d : ℝ) * (d + 1) * Real.log (R / r))
    simp only [N, ellCount]; push_cast; linarith
  have hlt : -((N : ℝ) / (2 * ((d : ℝ) + 1))) < d * Real.log (r / R) := by
    rw [Real.log_div hr.ne' hR.ne', neg_lt, div_eq_mul_inv]
    have : (0 : ℝ) < 2 * ((d : ℝ) + 1) := by positivity
    rw [Real.log_div hR.ne' hr.ne'] at hN
    rw [← sub_pos] at hN ⊢
    have e : (N : ℝ) * (2 * ((d : ℝ) + 1))⁻¹ - -(d * (Real.log r - Real.log R))
        = (N - 2 * d * (d + 1) * (Real.log R - Real.log r)) * (2 * ((d : ℝ) + 1))⁻¹ := by
      field_simp; ring
    rw [e]; positivity
  calc R ^ d * Real.exp (-((N : ℝ) / (2 * ((d : ℝ) + 1))))
      < R ^ d * Real.exp (d * Real.log (r / R)) :=
        mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 hlt) (by positivity)
    _ = r ^ d := by
        rw [Real.exp_nat_mul, Real.exp_log (div_pos hr hR), div_pow]
        field_simp

/-- **Termination with the explicit count** `N = ⌈2d(d+1) log(R/r)⌉ + 1`. -/
theorem ell_stop_count (hd : 0 < finrank ℝ W) {g : W → W} {stop : W → Prop} {c z : W}
    {R r : ℝ} (hr : 0 < r) (hzR : ‖z - c‖ + r ≤ R)
    (hcut : ∀ q, ¬ stop q → g q ≠ 0 ∧ ∀ y ∈ closedBall z r, ⟪g q, y - q⟫ ≤ 0) :
    ∃ k < ellCount (finrank ℝ W) R r, stop (ellRun g c R k).1 :=
  ell_stop hd hr hzR hcut
    (ellCount_spec _ hr (by linarith [norm_nonneg (z - c)]))

end Ellipsoid

end Lemmata.PolyhedralPPAD.Performative
