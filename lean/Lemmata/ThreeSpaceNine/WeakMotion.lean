module

public import Lemmata.ThreeSpaceColoring.WeakPalette
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving

public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring Filter MeasureTheory
open scoped Topology RealInnerProductSpace

/-- Weak sequential convergence in a real Hilbert space, tested by inner products. -/
@[expose] def WeakLimit {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : ℕ → E) (b : E) : Prop :=
  ∀ v, Tendsto (fun n => ⟪f n,v⟫) atTop (𝓝 ⟪b,v⟫)

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- A uniformly bounded weakly convergent sequence may be tested against a
strongly convergent sequence. -/
theorem WeakLimit.inner_tendsto {f : ℕ → E} {b : E} (hw : WeakLimit f b)
    {M : ℝ} (hb : ∀ n, ‖f n‖ ≤ M) {v : ℕ → E} {w : E} (hv : Tendsto v atTop (𝓝 w)) :
    Tendsto (fun n => ⟪f n, v n⟫) atTop (𝓝 ⟪b,w⟫) := by
  have herr : Tendsto (fun n => ⟪f n,v n - w⟫) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun n => norm_nonneg _)
      (fun n => (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hb n) (norm_nonneg _)))
    simpa using (hv.sub (tendsto_const_nhds (x := w))).norm.const_mul M
  simpa only [inner_sub_right, sub_add_cancel, zero_add] using herr.add (hw w)

/-- A weakly convergent sequence with constant norm equal to that of its
limit converges in norm. -/
theorem WeakLimit.strong_of_norm_eq {f : ℕ → E} {b : E} (hw : WeakLimit f b)
    (hn : ∀ n, ‖f n‖ = ‖b‖) : Tendsto f atTop (𝓝 b) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have he (n) : dist (f n) b ^ 2 = 2 * ‖b‖^2 - 2*⟪f n,b⟫ := by
    rw [dist_eq_norm,norm_sub_sq_real,hn]; ring
  have ht := (tendsto_const_nhds (x := 2*‖b‖^2)).sub ((hw b).const_mul 2)
  have ht' : Tendsto (fun n => dist (f n) b ^ 2) atTop (𝓝 0) := by
    simpa only [he, real_inner_self_eq_norm_sq, sub_self] using ht
  simpa only [Function.comp_def, Real.sqrt_sq (dist_nonneg : 0 ≤ dist _ _), Real.sqrt_zero] using
    (Real.continuous_sqrt.tendsto 0).comp ht'

/-- Weak convergence is preserved by a fixed continuous linear map. -/
theorem WeakLimit.map [CompleteSpace E] [CompleteSpace F] {f : ℕ → E} {b : E}
    (hw : WeakLimit f b) (A : E →L[ℝ] F) : WeakLimit (fun n => A (f n)) (A b) := by
  intro v
  simpa only [← A.adjoint_inner_right] using hw (A.adjoint v)

/-- Varying changes of coordinates preserve weak limits if their inverses
act strongly continuously on the fixed test vectors. -/
theorem WeakLimit.map_isometry {f : ℕ → E} {b : E} (hw : WeakLimit f b)
    {M : ℝ} (hb : ∀ n, ‖f n‖ ≤ M) {A : ℕ → E ≃ₗᵢ[ℝ] F} {B : E ≃ₗᵢ[ℝ] F}
    (ha : ∀ v, Tendsto (fun n => (A n).symm v) atTop (𝓝 (B.symm v))) :
    WeakLimit (fun n => A n (f n)) (B b) := by
  intro v
  have he (L : E ≃ₗᵢ[ℝ] F) (z : E) : ⟪z,L.symm v⟫ = ⟪L z,v⟫ := by
    rw [← L.inner_map_map z (L.symm v), L.apply_symm_apply]
  simpa only [he] using hw.inner_tendsto hb (ha v)

section Pullback

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y}

/-- Pulling a weak limit back along a fixed measure-preserving map preserves it. -/
theorem WeakLimit.pullback {f : ℕ → RealL2 ν} {b : RealL2 ν} (hw : WeakLimit f b)
    {g : X → Y} (hg : MeasurePreserving g μ ν) :
    WeakLimit (fun n => Lp.compMeasurePreserving g hg (f n)) (Lp.compMeasurePreserving g hg b) :=
  hw.map (Lp.compMeasurePreservingₗᵢ ℝ g hg).toContinuousLinearMap

private theorem inner_pullback_symm (e : X ≃ᵐ Y) (he : MeasurePreserving e μ ν)
    (f : RealL2 ν) (v : RealL2 μ) :
    ⟪Lp.compMeasurePreserving e he f,v⟫ =
      ⟪f,Lp.compMeasurePreserving e.symm (he.symm e) v⟫ := by
  let L := Lp.compMeasurePreservingₗᵢ (p := 2) (E := ℝ) ℝ e he
  rw [← L.inner_map_map f (Lp.compMeasurePreserving e.symm (he.symm e) v)]
  change _ = ⟪Lp.compMeasurePreserving e he f,Lp.compMeasurePreserving e he
    (Lp.compMeasurePreserving e.symm (he.symm e) v)⟫
  rw [← Lp.compMeasurePreserving_comp_apply]
  simp only [e.symm_comp_self, Lp.compMeasurePreserving_id_apply]

end Pullback

/-- Weak limits under moving measure-preserving homeomorphisms. Compact-open
convergence of the inverses makes every fixed test converge strongly in L². -/
theorem WeakLimit.pullback_moving {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] [R1Space X] {μ : Measure X} [μ.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure μ]
    {f : ℕ → RealL2 μ} {b : RealL2 μ} (hw : WeakLimit f b) {M : ℝ} (hb : ∀ n, ‖f n‖ ≤ M)
    (g : ℕ → X ≃ₜ X) (G : X ≃ₜ X) (hg : ∀ n, MeasurePreserving (g n) μ μ)
    (hG : MeasurePreserving G μ μ)
    (hinv : Tendsto (fun n => (⟨(g n).symm,(g n).symm.continuous⟩ : C(X,X))) atTop (𝓝 (⟨G.symm,G.symm.continuous⟩ : C(X,X)))) :
    WeakLimit (fun n => Lp.compMeasurePreserving (g n) (hg n) (f n))
      (Lp.compMeasurePreserving G hG b) := by
  intro v
  have hh := (tendsto_const_nhds (x := v)).compMeasurePreservingLp hinv
    (fun n => (hg n).symm (g n).toMeasurableEquiv) (hG.symm G.toMeasurableEquiv) (by norm_num)
  have he (L : X ≃ₜ X) (hL : MeasurePreserving L μ μ) (z : RealL2 μ) :
      ⟪Lp.compMeasurePreserving L hL z,v⟫ =
        ⟪z,Lp.compMeasurePreserving L.symm (hL.symm L.toMeasurableEquiv) v⟫ :=
    inner_pullback_symm L.toMeasurableEquiv hL z v
  simp only [he]
  exact hw.inner_tendsto hb hh

/-- On a measurable patch, eventual disjointness passes to one weak and one
strong limit. The bounded nonnegative weak sequence may oscillate arbitrarily. -/
theorem WeakLimit.ae_mul_zero {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {f g : ℕ → RealL2 μ} {b c : RealL2 μ} (hw : WeakLimit f b)
    (hf : ∀ n, ∀ᵐ z ∂μ, ‖f n z‖ ≤ 1) (hb : ∀ᵐ z ∂μ, 0 ≤ b z)
    (hg : Tendsto g atTop (𝓝 c)) {S : Set X} (hS : MeasurableSet S)
    (hz : ∀ᵐ z ∂μ, z ∈ S → ∀ᶠ n in atTop, f n z * g n z = 0) :
    ∀ᵐ z ∂μ, z ∈ S → b z * c z = 0 := by
  let A := S ∩ {z | c z ≠ 0}
  have hA : MeasurableSet A := hS.inter
    (measurableSet_eq_fun (Lp.stronglyMeasurable c).measurable measurable_const).compl
  obtain ⟨φ,hφ,hgφ⟩ := (tendstoInMeasure_of_tendsto_Lp hg).exists_seq_tendsto_ae
  have hlim : ∀ᵐ z ∂μ.restrict A, Tendsto (fun n => f (φ n) z) atTop (𝓝 0) := by
    filter_upwards [ae_restrict_mem (μ := μ) hA, ae_restrict_of_ae hz, ae_restrict_of_ae hgφ]
      with z hza hprod ht
    apply tendsto_const_nhds.congr'
    filter_upwards [hφ.tendsto_atTop.eventually (hprod hza.1),
      ht.eventually_ne hza.2] with n hn hn'
    exact ((mul_eq_zero.mp hn).resolve_right hn').symm
  have ht := tendsto_integral_of_dominated_convergence (fun _ : X => (1 : ℝ))
    (fun n => (Lp.stronglyMeasurable (f (φ n))).aestronglyMeasurable) (integrable_const _)
    (fun n => ae_restrict_of_ae (hf (φ n))) hlim
  have ht' := (hw (indicatorConstLp 2 hA (measure_ne_top μ A) (1 : ℝ))).comp hφ.tendsto_atTop
  have he (v : RealL2 μ) : ⟪v,indicatorConstLp 2 hA (measure_ne_top μ A) (1 : ℝ)⟫ =
      ∫ z in A, v z ∂μ := by rw [real_inner_comm,L2.inner_indicatorConstLp_one]
  simp only [Function.comp_def,he] at ht'
  have hI : ∫ z in A, b z ∂μ = 0 := tendsto_nhds_unique ht' (by simpa using ht)
  have h0 := (integral_eq_zero_iff_of_nonneg_ae (ae_restrict_of_ae hb)
    ((Lp.memLp b).integrable (by norm_num)).integrableOn).mp hI
  filter_upwards [(ae_restrict_iff' hA).mp h0] with z h hzs
  by_cases hc : c z = 0
  · simp [hc]
  · exact mul_eq_zero_of_left (h ⟨hzs,hc⟩) _

end Lemmata.ThreeSpaceNine
