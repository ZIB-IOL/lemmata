module

public import Lemmata.ThreeSpaceNine.ChartLimits
public import Lemmata.ThreeSpaceNine.AngularTraceSpace

@[expose] public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring Real Set MeasureTheory MeasureTheory.Measure Metric Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace

private theorem incidence_distance {U W : FrameGroup} {b c r t : ℝ}
    (h : circleIncidence (((circleCoefficients U b,circleCoefficients W c),r),t) = 1/2) :
    dist (rotate U (sphereLatitude (b,(r:AngularCircle)))) (rotate W (sphereLatitude (c,(t:AngularCircle)))) = 1 := by
  let x := rotate U (sphereLatitude (b,(r:AngularCircle)))
  let y := rotate W (sphereLatitude (c,(t:AngularCircle)))
  change dist (x:Space) (y:Space) = 1
  unfold circleIncidence at h
  simp only [eval_circleCoefficients] at h
  change ⟪(x:Space),(y:Space)⟫ = 1/2 at h
  have H := norm_sub_sq_real (x:Space) (y:Space)
  have hx : ‖(x:Space)‖ = 1 := mem_sphere_zero_iff_norm.mp x.prop
  have hy : ‖(y:Space)‖ = 1 := mem_sphere_zero_iff_norm.mp y.prop
  rw [dist_eq_norm]; nlinarith [norm_nonneg ((x:Space)-(y:Space))]

private theorem chart_vector_exclusion {k : ℕ} (C : SpherePalette k) (i j : Fin k)
    (hij : ∀ x ∈ C.carrier i, ∀ y ∈ C.carrier j, dist x y ≠ 1)
    {p : CirclePair} {s δ : ℝ} (D : AngularChart p s δ) {U W : FrameGroup} {b c : ℝ}
    (hq : (circleCoefficients U b,circleCoefficients W c) ∈ D.params) :
    let q := (circleCoefficients U b,circleCoefficients W c)
    ∀ᵐ (r : ℝ) ∂volume.restrict D.source, circleVector C U b i (r:AngularCircle) *
      circleVector C W c j (D.angleMap q r) = 0 := by
  classical
  intro q
  filter_upwards [D.ae_source (F := D.source) Subset.rfl (circleVector_ae C U b i),
    D.ae_target (F := D.source) Subset.rfl hq (circleVector_ae C W c j),
    ae_restrict_mem (μ := volume) D.open_source.measurableSet] with r hx hy hr
  rw [hx,hy]
  by_cases hi : (r:AngularCircle) ∈ chartClass C U b i
  · have hj : D.angleMap q r ∉ chartClass C W c j := by
      intro hj
      apply hij _ hi _ hj
      exact incidence_distance ((D.graph q hq r hr _ (D.maps q hq hr)).mpr rfl)
    dsimp only [q] at hj
    simp [hj]
  · simp [hi]

private theorem vector_norm_ae {k : ℕ} (C : SpherePalette k) (U : FrameGroup) (b : ℝ) (i : Fin k) :
    ∀ᵐ t ∂angleLaw, ‖circleVector C U b i t‖ ≤ 1 :=
  (circleVector_range C U b i).mono fun _ ht => by rw [Real.norm_of_nonneg ht.1]; exact ht.2

private theorem first_chart_limit {k : ℕ} {C : SpherePalette k} {i j : Fin k}
    (hij : ∀ x ∈ C.carrier i, ∀ y ∈ C.carrier j, dist x y ≠ 1)
    {V : FrameGroup} {T : AngularTrace k} (ht : IsAngularTraceAt C V T)
    {p : CirclePair} {s δ : ℝ} (D : AngularChart p s δ) {W : FrameGroup} {c : ℝ}
    (hq : (circleCoefficients V (1/2),circleCoefficients W c) ∈ D.params) :
    let q := (circleCoefficients V (1/2),circleCoefficients W c)
    ∀ᵐ (r : ℝ) ∂volume.restrict D.source, T.mass i (r:AngularCircle) *
      circleVector C W c j (D.angleMap q r) = 0 := by
  intro q
  obtain ⟨U,b,hU,hb,_,hw⟩ := ht
  let Q (n : ℕ) : CirclePair := (circleCoefficients (U n) (b n),circleCoefficients W c)
  have hQ : Tendsto Q atTop (𝓝 q) :=
    (continuous_circleCoefficients.continuousAt.tendsto.comp (hU.prodMk_nhds hb)).prodMk_nhds tendsto_const_nhds
  apply D.exclusion_limit D.open_source.measurableSet Subset.rfl hq hQ (hw i)
    (fun n => vector_norm_ae C _ _ i) ((T.range i).mono fun _ h => h.1)
  exact (hQ.eventually (D.open_params.mem_nhds hq)).mono fun n hn => chart_vector_exclusion C i j hij D hn

private theorem local_cross_exclusion {k : ℕ} {C : SpherePalette k} {i j : Fin k}
    (hij : ∀ x ∈ C.carrier i, ∀ y ∈ C.carrier j, dist x y ≠ 1)
    {V : FrameGroup} {T S : AngularTrace k} (ht : IsAngularTraceAt C V T)
    (hs : IsAngularTraceAt C V S) (t δ : ℝ) (hc : cos δ = 1/3) :
    ∃ F : Set ℝ, IsOpen F ∧ t ∈ F ∧ ∀ᵐ (r : ℝ) ∂volume.restrict F,
      S.mass j (r:AngularCircle) * T.mass i ((r+δ:ℝ):AngularCircle) = 0 := by
  let A := circleCoefficients V (1/2)
  let p : CirclePair := (A,A)
  obtain ⟨D⟩ := exists_angular_chart V (t+δ) (-δ) (by rwa [cos_neg])
  obtain ⟨E⟩ := exists_angular_chart V t δ hc
  obtain ⟨W,c,hW,hc',_,hw⟩ := hs
  let b (m : ℕ) := circleCoefficients (W m) (c m)
  have hb : Tendsto b atTop (𝓝 A) := continuous_circleCoefficients.continuousAt.tendsto.comp (hW.prodMk_nhds hc')
  let Q (m : ℕ) : CirclePair := (b m,A)
  let P (m : ℕ) : CirclePair := (A,b m)
  have hQ : Tendsto Q atTop (𝓝 p) := hb.prodMk_nhds tendsto_const_nhds
  have hP : Tendsto P atTop (𝓝 p) := tendsto_const_nhds.prodMk_nhds hb
  have hpt : E.branch (p,t) = t+δ := E.translation t E.mem_source
  have hcon := E.continuous_branch.continuousAt ((E.open_params.prod E.open_source).mem_nhds
    (show (p,t) ∈ E.params ×ˢ E.source from ⟨E.mem_params,E.mem_source⟩))
  have hD : t ∈ D.target := by simpa using D.mem_target
  have hnear : ∀ᶠ z : CirclePair × ℝ in 𝓝 (p,t),
      E.branch z ∈ D.source ∧ z.2 ∈ D.target ∧ z.2 ∈ E.source := by
    exact (hcon.eventually (D.open_source.mem_nhds (hpt.symm ▸ D.mem_source))).and
      (continuous_snd.continuousAt.eventually (inter_mem (D.open_target.mem_nhds hD)
        (E.open_source.mem_nhds E.mem_source)))
  obtain ⟨N,F,hN,hF,hp,hFt,hrect⟩ := open_rectangle hnear
  have hf : F ⊆ E.source := fun r hr => (hrect (show (p,r) ∈ N ×ˢ F from ⟨hp,hr⟩)).2.2
  refine ⟨F,hF,hFt,?_⟩
  have hlim := E.exclusion_limit hF.measurableSet hf E.mem_params hQ (hw j)
    (fun m => vector_norm_ae C _ _ j) ((S.range j).mono fun _ h => h.1) (T.mass i)
  have Hz : ∀ᶠ m in atTop, ∀ᵐ (r : ℝ) ∂volume.restrict F,
      circleVector C (W m) (c m) j (r:AngularCircle) * T.mass i (E.angleMap (Q m) r) = 0 := by
    filter_upwards [hQ.eventually (hN.mem_nhds hp),hQ.eventually (E.open_params.mem_nhds E.mem_params),
      hP.eventually (D.open_params.mem_nhds D.mem_params)] with m hqm hqe hpd
    let B (r : ℝ) := E.branch (Q m,r)
    have hmap : MapsTo B F D.source := fun r hr => (hrect (show (Q m,r) ∈ N ×ˢ F from ⟨hqm,hr⟩)).1
    have hm : Measurable B := E.measurable_branch.comp (measurable_const.prodMk measurable_id)
    have hquasi : QuasiMeasurePreserving B (volume.restrict F) (volume.restrict D.source) :=
      ⟨hm,Measure.absolutelyContinuous_of_le_smul (real_chart_domination (K := 2) hm hmap
        (fun r hr s hs => E.inverse_lipschitz _ hqe r (hf hr) s (hf hs)))⟩
    filter_upwards [hquasi.ae (first_chart_limit hij ht D hpd),ae_restrict_mem (μ := volume) hF.measurableSet] with r hr hrf
    have hxy := (E.graph _ hqe r (hf hrf) _ (E.maps _ hqe (hf hrf))).mpr rfl
    have hyx : circleIncidence ((P m,B r),r) = 1/2 :=
      (real_inner_comm _ _).trans hxy
    have hbr := (D.graph _ hpd _ (hmap hrf) r
      (hrect (show (Q m,r) ∈ N ×ˢ F from ⟨hqm,hrf⟩)).2.1).mp hyx
    change T.mass i ((B r:ℝ):AngularCircle) * circleVector C (W m) (c m) j ((D.branch (P m,B r):ℝ):AngularCircle) = 0 at hr
    rw [hbr,mul_comm] at hr
    exact hr
  filter_upwards [hlim Hz,ae_restrict_mem (μ := volume) hF.measurableSet] with r hr hrf
  simpa only [AngularChart.angleMap,E.translation r (hf hrf)] using hr

/-- Two limiting palettes from independently moving circles exclude every
forbidden pair across either oriented unit chord of the limiting circle. -/
theorem IsAngularTraceAt.cross_compatible {k : ℕ} {C : SpherePalette k} {V : FrameGroup}
    {T S : AngularTrace k} (ht : IsAngularTraceAt C V T) (hs : IsAngularTraceAt C V S)
    {i j : Fin k} (hij : ∀ x ∈ C.carrier i, ∀ y ∈ C.carrier j, dist x y ≠ 1)
    {δ : ℝ} (hc : cos δ = 1/3) :
    ∀ᵐ t ∂angleLaw, S.mass j t * T.mass i (t+(δ:AngularCircle)) = 0 := by
  classical
  let K := Icc 0 (2*π)
  choose F hopen hmem hz using fun t : ℝ => local_cross_exclusion hij ht hs t δ hc
  obtain ⟨v,hv⟩ := (isCompact_Icc (a := 0) (b := 2*π)).elim_finite_subcover F hopen
    (fun t _ => mem_iUnion.mpr ⟨t,hmem t⟩)
  have hreal : ∀ᵐ (r : ℝ) ∂volume.restrict (Ioc 0 (0+2*π)),
      S.mass j (r:AngularCircle) * T.mass i ((r:AngularCircle)+(δ:AngularCircle)) = 0 := by
    apply (ae_restrict_iff' measurableSet_Ioc).mpr
    filter_upwards [(ae_ball_iff v.countable_toSet).mpr (fun t _ => (ae_restrict_iff' (hopen t).measurableSet).mp (hz t))] with r hr hK
    obtain ⟨t,ht,hrF⟩ := mem_iUnion₂.mp (hv (show r ∈ K from ⟨hK.1.le,by simpa using hK.2⟩))
    simpa only [AddCircle.coe_add] using hr t ht hrF
  apply angleLaw_ac_volume.ae_le
  have mp := AddCircle.measurePreserving_mk (2*π) 0
  rw [← mp.map_eq]
  exact (ae_map_iff mp.measurable.aemeasurable (measurableSet_eq_fun
    ((Lp.stronglyMeasurable _).measurable.mul ((Lp.stronglyMeasurable _).measurable.comp
      (measurable_id.add measurable_const))) measurable_const)).mpr hreal

end Lemmata.ThreeSpaceNine
