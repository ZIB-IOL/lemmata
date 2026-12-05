module

public import Lemmata.ThreeSpaceNine.AngularContinuity

@[expose] public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring Real Set MeasureTheory MeasureTheory.Measure Metric Filter
open scoped ENNReal RealInnerProductSpace Topology

/-- Two independent directions sampled by choosing their relative height
uniformly and applying a common uniform orthogonal frame. -/
noncomputable def heightPair (p : ℝ × FrameGroup) : UnitSphere × UnitSphere :=
  (rotate p.2 northPole, rotate p.2 (sphereLatitude (p.1,0)))

theorem continuous_heightPair : Continuous heightPair :=
  (continuous_rotate.comp (continuous_snd.prodMk continuous_const)).prodMk
    (continuous_rotate.comp (continuous_snd.prodMk
      (continuous_sphereLatitude.comp (continuous_fst.prodMk continuous_const))))

theorem heightPair_law : MeasurePreserving heightPair (heightLaw.prod frameLaw) (surface.prod surface) := by
  let pair (p : UnitSphere × FrameGroup) := (rotate p.2 northPole,rotate p.2 p.1)
  have hc : Continuous pair := (continuous_rotate.comp (continuous_snd.prodMk continuous_const)).prodMk
    (continuous_rotate.comp (continuous_snd.prodMk continuous_fst))
  have hs : MeasurePreserving (fun p : FrameGroup × UnitSphere => (p.1,rotate p.1 p.2))
      (frameLaw.prod surface) (frameLaw.prod surface) :=
    (MeasurePreserving.id frameLaw).skew_product continuous_rotate.measurable
      (.of_forall fun U => (measurePreserving_rotate U).map_eq)
  have hp : MeasurePreserving pair (surface.prod frameLaw) (surface.prod surface) :=
    (((measurePreserving_orbit northPole).prod (MeasurePreserving.id surface)).comp hs).comp measurePreserving_swap
  refine ⟨continuous_heightPair.measurable,?_⟩
  ext S hS
  let g := S.indicator (fun _ => (1:ℝ≥0∞))
  have hg : Measurable g := measurable_const.indicator hS
  let M (v : UnitSphere) := ∫⁻ U, g (pair (v,U)) ∂frameLaw
  have hm : Measurable M := (hg.comp hc.measurable).lintegral_prod_right'
  have he (b : ℝ) (t : AngularCircle) : rotate (axialFrame t) (sphereLatitude (b,0)) = sphereLatitude (b,t) := by
    apply Subtype.ext
    change axialMap t (latitude _ 0) = latitude _ t
    rw [axial_latitude,zero_add]
  have hM (b : ℝ) (t : AngularCircle) : M (sphereLatitude (b,t)) = M (sphereLatitude (b,0)) := by
    let V := axialFrame t
    have hme : Measurable (fun U => g (pair (sphereLatitude (b,0),U))) :=
      hg.comp (hc.comp (continuous_const.prodMk continuous_id)).measurable
    have H := (measurePreserving_mul_right frameLaw V).lintegral_comp hme
    change (∫⁻ U, g (rotate (U*V) northPole,rotate (U*V) (sphereLatitude (b,0))) ∂frameLaw) = _ at H
    simpa only [rotate_mul,V,axial_north,he] using H
  calc
    _ = ∫⁻ p, g (heightPair p) ∂heightLaw.prod frameLaw := by
      rw [← lintegral_map hg continuous_heightPair.measurable]; simp [g,hS]
    _ = ∫⁻ b, M (sphereLatitude (b,0)) ∂heightLaw := lintegral_prod _ (hg.comp continuous_heightPair.measurable).aemeasurable
    _ = ∫⁻ p, M (sphereLatitude p) ∂heightLaw.prod angleLaw := by
      rw [lintegral_prod (fun p => M (sphereLatitude p)) (hm.comp continuous_sphereLatitude.measurable).aemeasurable]
      simp only [hM,lintegral_const,measure_univ,mul_one]
    _ = ∫⁻ v, M v ∂surface := sphereLatitude_law.lintegral_comp hm
    _ = ∫⁻ p, g (pair p) ∂surface.prod frameLaw := (lintegral_prod _ (hg.comp hc.measurable).aemeasurable).symm
    _ = _ := by rw [hp.lintegral_comp hg]; simp [g,hS]

/-- Intrinsic squared variation on all pairs closer than a given chord length. -/
noncomputable def closePairEnergy (g : RealL2 surface) (h : ℝ) : ℝ :=
  ∫ p in {p : UnitSphere × UnitSphere | dist p.1 p.2 < h}, (g p.1 - g p.2)^2 ∂surface.prod surface

private theorem orbit_energy (g : RealL2 surface) (a b : UnitSphere) :
    (∫ U, (g (rotate U a) - g (rotate U b))^2 ∂frameLaw) = ‖orbitL2 a g - orbitL2 b g‖^2 := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_compMeasurePreserving g (measurePreserving_orbit a),
    Lp.coeFn_compMeasurePreserving g (measurePreserving_orbit b),
    Lp.coeFn_sub (orbitL2 a g) (orbitL2 b g)] with U h₁ h₂ h₃
  change orbitL2 a g U = g (rotate U a) at h₁
  change orbitL2 b g U = g (rotate U b) at h₂
  rw [h₃,Real.inner_apply,Pi.sub_apply,h₁,h₂,pow_two]


theorem closePair_integrable (g : RealL2 surface) :
    Integrable (fun p : UnitSphere × UnitSphere => (g p.1-g p.2)^2) (surface.prod surface) :=
  ((Lp.memLp g).comp_measurePreserving (measurePreserving_fst (ν := surface)) |>.sub
    ((Lp.memLp g).comp_measurePreserving (measurePreserving_snd (μ := surface)))).integrable_sq

private theorem closePair_height_formula (g : RealL2 surface) {h : ℝ} (hh : h ∈ Icc 0 2) :
    closePairEnergy g h = ∫ b in Ioc (chordHeight h) 1,
      ‖orbitL2 northPole g - orbitL2 (sphereLatitude (b,0)) g‖^2 ∂heightLaw := by
  let S := {p : UnitSphere × UnitSphere | dist p.1 p.2 < h}
  have hm : MeasurableSet S := measurableSet_lt (continuous_fst.dist continuous_snd).measurable measurable_const
  let F := S.indicator (fun p => (g p.1-g p.2)^2)
  have hi : Integrable F (surface.prod surface) := (closePair_integrable g).indicator hm
  have he : closePairEnergy g h = ∫ p, F (heightPair p) ∂heightLaw.prod frameLaw := by
    change (∫ p in S, _ ∂surface.prod surface) = _
    rw [← integral_indicator hm,← heightPair_law.map_eq]
    exact integral_map heightPair_law.measurable.aemeasurable (by rw [heightPair_law.map_eq]; exact hi.aestronglyMeasurable)
  rw [he,integral_prod (fun p => F (heightPair p)) (heightPair_law.integrable_comp_of_integrable hi),← integral_indicator measurableSet_Ioc]
  have hb : ∀ᵐ b ∂heightLaw, b ∈ Ioc (-1 : ℝ) 1 :=
    (ae_restrict_mem measurableSet_Ioc).filter_mono (Measure.ae_smul_measure_le _)
  apply integral_congr_ae
  filter_upwards [hb] with b hb
  let d := sqrt (2*(1-b))
  have hd' : d^2 = 2*(1-b) := Real.sq_sqrt (by linarith [hb.2])
  have hd : d ∈ Icc (0:ℝ) 2 := ⟨sqrt_nonneg _,by nlinarith [sqrt_nonneg (2*(1-b)),hb.1]⟩
  have heq : chordHeight d = b := by unfold chordHeight; linarith
  have hdist (U : FrameGroup) : dist (heightPair (b,U)).1 (heightPair (b,U)).2 = d := by
    change dist (rotate U northPole) (rotate U _) = d
    rw [dist_rotate,← heq,chordHeight_distance hd]
  have hiff : d < h ↔ chordHeight h < b := by
    unfold chordHeight
    constructor
    · intro hd₁
      nlinarith [sq_lt_sq' (show -h < d by linarith [hd.1]) hd₁]
    · intro hh₁
      by_contra! hle
      nlinarith [sq_le_sq' (show -d ≤ h by linarith [hd.1,hh.1]) hle]
  by_cases hbh : chordHeight h < b
  · have H (U : FrameGroup) : heightPair (b,U) ∈ S := by change dist _ _ < h; rwa [hdist,hiff]
    simp only [F,Set.indicator_of_mem (H _),Set.indicator_of_mem (show b ∈ Ioc (chordHeight h) 1 from ⟨hbh,hb.2⟩)]
    exact orbit_energy g northPole (sphereLatitude (b,0))
  · have H (U : FrameGroup) : heightPair (b,U) ∉ S := by change ¬dist _ _ < h; rwa [hdist,hiff]
    simp only [F,Set.indicator_of_notMem (H _),Set.indicator_of_notMem (show b ∉ Ioc (chordHeight h) 1 from fun H => hbh H.1),integral_zero]

private theorem heightLaw_cap {h : ℝ} (hh : h ∈ Icc 0 2) :
    heightLaw.real (Ioc (chordHeight h) 1) = h^2/4 := by
  have ha := chordHeight_mem hh
  rw [measureReal_def,heightLaw,Measure.smul_apply,Measure.restrict_apply measurableSet_Ioc,
    inter_eq_left.mpr (Ioc_subset_Ioc_left ha.1),Real.volume_Ioc]
  simp only [smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_ofNat]
  rw [ENNReal.toReal_ofReal (by exact sub_nonneg.mpr ha.2)]
  unfold chordHeight
  ring

/-- Integrated over two independent sphere directions within chord length
`h`, the squared increment of the neighbor average is little-o of `h³`. -/
theorem closePairEnergy_littleO (f : RealL2 surface) :
    (closePairEnergy (latitudeOperator (1/2) f)) =o[𝓝[>] (0:ℝ)] (fun h => h^3) := by
  apply Asymptotics.IsLittleO.of_bound
  intro ε hε
  obtain ⟨δ,hδ,Hδ⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp ((angularIncrement_littleO f).bound hε)
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds hδ).filter_mono nhdsWithin_le_nhds,
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 2)).filter_mono nhdsWithin_le_nhds] with h hpos hsmall htwo
  have hh : h ∈ Icc (0:ℝ) 2 := ⟨le_of_lt hpos,htwo.le⟩
  let g := latitudeOperator (1/2) f
  change ‖closePairEnergy g h‖ ≤ _
  rw [Real.norm_of_nonneg (by apply integral_nonneg; intro; exact sq_nonneg _),Real.norm_of_nonneg (pow_nonneg hh.1 3),
    closePair_height_formula g hh]
  calc
    _ ≤ ∫ _ in Ioc (chordHeight h) 1, ε*h ∂heightLaw := by
      apply integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) (integrable_const _)
      filter_upwards [ae_restrict_mem (μ := heightLaw) measurableSet_Ioc] with b hb
      let d := sqrt (2*(1-b))
      have hd' : d^2 = 2*(1-b) := Real.sq_sqrt (by linarith [hb.2])
      have hd₀ : 0 ≤ d := sqrt_nonneg _
      have hdb : chordHeight d = b := by unfold chordHeight; linarith
      have hdh : d < h := by
        have hbh := hb.1
        unfold chordHeight at hbh
        by_contra! hle
        nlinarith [sq_le_sq' (show -d ≤ h by linarith [hh.1]) hle]
      by_cases hz : d = 0
      · have he := chordHeight_distance (show d ∈ Icc (0:ℝ) 2 from ⟨hd₀,hdh.le.trans hh.2⟩)
        rw [hdb,hz,dist_eq_zero] at he
        rw [he,sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0)]
        exact mul_nonneg hε.le hh.1
      · have H := Hδ (show d ∈ Ioo (0:ℝ) δ from ⟨lt_of_le_of_ne hd₀ (Ne.symm hz), hdh.trans hsmall⟩)
        change ‖‖angularIncrement (chordHeight d) f‖^2‖ ≤ ε*‖d‖ at H
        rw [Real.norm_of_nonneg (sq_nonneg _),Real.norm_of_nonneg hd₀,hdb] at H
        exact H.trans (mul_le_mul_of_nonneg_left hdh.le hε.le)
    _ ≤ _ := by
      rw [setIntegral_const,heightLaw_cap hh,smul_eq_mul]
      nlinarith [mul_nonneg hε.le (pow_nonneg hh.1 3)]

end Lemmata.ThreeSpaceNine
