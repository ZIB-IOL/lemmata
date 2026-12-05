module

public import Lemmata.ThreeSpaceNine.AngularEstimate
public import Mathlib.Analysis.Calculus.ContDiff.Polynomial
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Topology.MetricSpace.UniformConvergence

@[expose] public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring Real Set MeasureTheory Filter Metric
open scoped NNReal ENNReal RealInnerProductSpace Topology

private noncomputable def normalizedIncrement (h : ℝ) : RealL2 surface →L[ℝ] RealL2 frameLaw :=
  if h ∈ Ioc (0:ℝ) 2 then (sqrt h)⁻¹ • angularIncrement (chordHeight h) else 0

private theorem normalized_bound (h : ℝ) (v : RealL2 surface) :
    ‖normalizedIncrement h v‖ ≤ (2*π)*‖v‖ := by
  by_cases hh : h ∈ Ioc (0:ℝ) 2
  · have H := angularIncrement_bound (chordHeight_mem ⟨hh.1.le,hh.2⟩) v
    rw [show 2*(1-chordHeight h) = h^2 by unfold chordHeight; ring,sqrt_sq hh.1.le] at H
    rw [normalizedIncrement,ite_eq_left hh,smul_apply,norm_smul,
      Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (sqrt_nonneg _)),inv_mul_eq_div,
      div_le_iff₀ (sqrt_pos_of_pos hh.1)]
    have hk : 0 ≤ 2*π*‖v‖*sqrt h := by positivity
    apply (sq_le_sq₀ (norm_nonneg _) hk).mp
    calc
      _ ≤ _ := H
      _ ≤ (2*π*‖v‖*sqrt h)^2 := by
        simp only [mul_pow,Real.sq_sqrt hh.1.le]
        nlinarith [mul_nonneg (mul_nonneg (sq_nonneg π) hh.1.le) (sq_nonneg ‖v‖)]
  · simp [normalizedIncrement,hh, mul_nonneg (by positivity : 0 ≤ 2*π) (norm_nonneg v)]

private theorem zonal_lipschitz (q : UnitSphere) (P : Polynomial ℝ) :
    ∃ K : ℝ≥0, LipschitzWith K (zonalFunction q P) := by
  have hc : ContDiff ℝ 1 P.eval := by simpa using P.contDiff_aeval (𝕜 := ℝ) 1
  obtain ⟨K,hK⟩ := hc.contDiffOn.exists_lipschitzOnWith one_ne_zero (convex_Icc (-1:ℝ) 1) isCompact_Icc
  have hm (x : UnitSphere) : ⟪(q:Space),(x:Space)⟫ ∈ Icc (-1:ℝ) 1 :=
    abs_le.mp (by simpa using abs_real_inner_le_norm (q:Space) (x:Space))
  refine ⟨K,LipschitzWith.of_dist_le_mul fun x y => (hK.dist_le_mul _ (hm x) _ (hm y)).trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ K.coe_nonneg
  rw [Real.dist_eq,← inner_sub_right]
  change _ ≤ dist (x:Space) (y:Space)
  simpa [dist_eq_norm] using abs_real_inner_le_norm (q:Space) ((x:Space)-(y:Space))

private theorem orbit_increment_lipschitz (g : C(UnitSphere,ℝ)) {K : ℝ≥0} (hg : LipschitzWith K g)
    {h : ℝ} (hh : h ∈ Icc 0 2) :
    ‖orbitL2 northPole (sphereToL2 g) - orbitL2 (sphereLatitude (chordHeight h,0)) (sphereToL2 g)‖ ≤ K*h := by
  let v := sphereLatitude (chordHeight h,0)
  have he (a : UnitSphere) : (orbitL2 a (sphereToL2 g) : FrameGroup → ℝ) =ᵐ[frameLaw]
      fun U => g (rotate U a) :=
    (Lp.coeFn_compMeasurePreserving _ (measurePreserving_orbit a)).trans
      ((measurePreserving_orbit a).quasiMeasurePreserving.ae_eq_comp (ContinuousMap.coeFn_toLp surface g))
  have hs : ∀ᵐ U ∂frameLaw,
      ‖(orbitL2 northPole (sphereToL2 g) - orbitL2 v (sphereToL2 g)) U‖ ≤ K*h := by
    filter_upwards [Lp.coeFn_sub (orbitL2 northPole (sphereToL2 g)) (orbitL2 v (sphereToL2 g)),
      he northPole,he v] with U hU h₁ h₂
    rw [hU,Pi.sub_apply,h₁,h₂,← dist_eq_norm]
    have H := hg.dist_le_mul (rotate U northPole) (rotate U v)
    rwa [dist_rotate,chordHeight_distance hh] at H
  simpa [measureUnivNNReal] using Lp.norm_le_of_ae_bound (mul_nonneg K.coe_nonneg hh.1) hs

private theorem normalized_power (q : UnitSphere) (n : ℕ) :
    Tendsto (fun h => normalizedIncrement h (spherePower q n)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  obtain ⟨K,hK⟩ := zonal_lipschitz q (zonalPolynomial (1/2) n)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (.of_forall fun _ => norm_nonneg _)
  · filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds (by norm_num : (0:ℝ) < 2)).filter_mono nhdsWithin_le_nhds] with h h₀ h₂
    have hh : h ∈ Ioc (0:ℝ) 2 := ⟨h₀,h₂.le⟩
    rw [normalizedIncrement,ite_eq_left hh,smul_apply,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (sqrt_nonneg _)), inv_mul_eq_div,div_le_iff₀ (sqrt_pos_of_pos h₀)]
    unfold angularIncrement
    simp only [ContinuousLinearMap.comp_apply,sub_apply,LinearIsometry.coe_toContinuousLinearMap]
    rw [latitudeOperator_zonal_power q (show (1/2:ℝ) ∈ Icc (-1:ℝ) 1 from ⟨by norm_num,by norm_num⟩)]
    exact (orbit_increment_lipschitz _ hK ⟨hh.1.le,hh.2⟩).trans_eq
      (show (K:ℝ)*h = K*sqrt h*sqrt h by rw [mul_assoc,Real.mul_self_sqrt h₀.le])
  · simpa using (((continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds).const_mul (K:ℝ))

/-- The expected squared increment of the neighbor average on a chord of
length `h` is little-o of `h`, for every fixed square-integrable function. -/
theorem angularIncrement_littleO (f : RealL2 surface) :
    (fun h => ‖angularIncrement (chordHeight h) f‖^2) =o[𝓝[>] (0:ℝ)] (fun h => h) := by
  let L := 𝓝[>] (0:ℝ)
  let W : Submodule ℝ (RealL2 surface) := {
    carrier := {u | Tendsto (fun h => normalizedIncrement h u) L (𝓝 0)}
    zero_mem' := by simp
    add_mem' := fun {x y} hx hy => by simpa using hx.add hy
    smul_mem' := fun r x hx => by simpa using hx.const_smul r }
  let K : ℝ≥0 := ⟨2*π,by positivity⟩
  have he := LipschitzWith.uniformEquicontinuous (fun h v => normalizedIncrement h v) K (fun h =>
    LipschitzWith.of_dist_le_mul fun x y => by simp only [dist_eq_norm,← map_sub]; exact normalized_bound h (x-y))
  have hc : IsClosed (W : Set (RealL2 surface)) :=
    he.equicontinuous.isClosed_setOfPred_tendsto (continuous_const (y := (0 : RealL2 frameLaw)))
  have hs (n : ℕ) : degreeSpace n ≤ W := by
    apply Submodule.topologicalClosure_minimal _ _ hc
    apply Submodule.span_le.mpr
    rintro _ ⟨q,j,_,rfl⟩
    exact normalized_power q j
  have hw : f ∈ W := hc.closure_subset (closure_mono (iUnion_subset fun n => hs n) (degreeSpace_dense f))
  change Tendsto (fun h => normalizedIncrement h f) L (𝓝 0) at hw
  apply Asymptotics.isLittleO_of_tendsto'
  · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h) hz
    exact (hh.ne' hz).elim
  · apply (show Tendsto (fun h => ‖normalizedIncrement h f‖^2) L (𝓝 0) by simpa using hw.norm.pow 2).congr'
    filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds (by norm_num : (0:ℝ) < 2)).filter_mono nhdsWithin_le_nhds] with h h₀ h₂
    have hh : h ∈ Ioc (0:ℝ) 2 := ⟨h₀,h₂.le⟩
    simp [normalizedIncrement,hh,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg h),mul_pow,
      Real.sq_sqrt hh.1.le,div_eq_inv_mul]

end Lemmata.ThreeSpaceNine
