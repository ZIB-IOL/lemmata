module

public import Lemmata.ThreeSpaceNine.AlignedTraces
public import Lemmata.ThreeSpaceColoring.TiltedLatitude

public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring MeasureTheory MeasureTheory.Measure Set Metric Real Filter
open scoped ENNReal Topology

private theorem abs_height_le_one (u : UnitSphere) : |(u : Space) 2| ≤ 1 := by
  simpa only [Real.norm_eq_abs, norm_eq_of_mem_sphere u] using
    (PiLp.norm_apply_le (p := 2) (u : Space) (2 : Fin 3))

theorem heightLaw_interior : ∀ᵐ t ∂heightLaw, t ∈ Ioo (-1 : ℝ) 1 := by
  have hc : heightLaw ≪ volume := Measure.smul_absolutelyContinuous.trans Measure.restrict_le_self.absolutelyContinuous
  have ha : ∀ᵐ t ∂heightLaw, t ∈ Ioc (-1 : ℝ) 1 :=
    (ae_restrict_mem measurableSet_Ioc).filter_mono (Measure.ae_smul_measure_le _)
  filter_upwards [ha, hc.ae_le (measure_eq_zero_iff_ae_notMem.mp (measure_singleton (μ := volume) (1:ℝ)))] with t ht he
  exact ⟨ht.1,lt_of_le_of_ne ht.2 he⟩

theorem ae_tilted_height {U : FrameGroup} (hu : |(rotate U northPole : Space) 2| < 1)
    {P : ℝ → Prop} (ht : ∀ᵐ s ∂heightLaw, P s) :
    ∀ᵐ a ∂angleLaw, P ((rotate U (neighborCircle a) : Space) 2) := by
  have hac := quasiMeasurePreserving_neighbor_height U hu
  rw [heightLaw, ae_ennreal_smul_measure_iff (by norm_num : (2:ℝ≥0∞)⁻¹ ≠ 0),
    ae_restrict_iff' measurableSet_Ioc] at ht
  filter_upwards [hac.ae ht,hac.ae (measure_eq_zero_iff_ae_notMem.mp (measure_singleton (μ := volume) (-1:ℝ)))]
    with a ha hne
  have h := abs_le.mp (abs_height_le_one (rotate U (neighborCircle a)))
  exact ha ⟨lt_of_le_of_ne (by linarith [h.1]) (Ne.symm hne),h.2⟩

/-- Two directions at a regular unit chord must realize one of the two
longitude branches, also after a common axial rotation. -/
theorem realize_chart {ε : ℝ} (hε : 0 < ε) (u v : UnitSphere) (hd : dist u v = 1)
    (a : AngularCircle) (hreg : RegularHeights ε 0
      (((u : Space) 2,(v : Space) 2),longitude v+a)) :
    ∃ sign : Bool, ∀ U : FrameGroup,
      chartLeft hε sign U 0 (((u : Space) 2,(v : Space) 2),longitude v+a) = rotate U (rotate (axialFrame a) u) ∧
      chartRight U (((u : Space) 2,(v : Space) 2),longitude v+a) = rotate U (rotate (axialFrame a) v) := by
  change dist (u : Space) (v : Space) = 1 at hd
  let s := (u : Space) 2
  let t := (v : Space) 2
  let c := (1/2-s*t) / (latitudeRadius s * latitudeRadius t)
  obtain ⟨hs,ht,hr,hcos⟩ := hreg
  have hp : 0 < latitudeRadius s * latitudeRadius t := hε.trans hr
  have he := (shifted_chord_iff 0 (Ioo_subset_Icc_self hs) (Ioo_subset_Icc_self ht)
    (longitude u) (longitude v)).mp (by simpa [s,t,latitude_height_longitude] using hd)
  have he' : Angle.cos (longitude u-longitude v) = c := by
    apply (eq_div_iff hp.ne').mpr
    simpa [s,t,mul_comm] using he
  have hc : Angle.cos (chordShift ε 0 s t) = c := by
    change cos (arccos _) = _
    have hlt : |1/2 - s*t| < latitudeRadius s * latitudeRadius t := by simpa [s,t] using hcos
    rw [max_eq_right hr.le,cos_arccos]
    · simp [c,s,t]
    · apply (le_div_iff₀ hp).mpr; simp; linarith [(abs_lt.mp hlt).1]
    · apply (div_le_iff₀ hp).mpr; simp; linarith [(abs_lt.mp hlt).2]
  have hor : longitude u - longitude v = chordShift ε 0 s t ∨
      longitude u - longitude v = -chordShift ε 0 s t :=
    Angle.cos_eq_iff_eq_or_eq_neg.mp (he'.trans hc.symm)
  obtain ⟨sign, hsign⟩ : ∃ sign : Bool, branchAngle ε sign 0 (s,t) = longitude u - longitude v := by
    rcases hor with h | h
    · exact ⟨true,h.symm⟩
    · exact ⟨false,h.symm⟩
  refine ⟨sign,fun U => ⟨congrArg (rotate U) (Subtype.ext ?_),congrArg (rotate U) (Subtype.ext ?_)⟩⟩
  · change latitude (max (-1) (min 1 s)) (longitude v+a+branchAngle ε sign 0 (s,t)) = _
    rw [min_eq_right hs.2.le,max_eq_right hs.1.le, hsign,axial_eq_latitude]
    congr 1; abel
  · change latitude (max (-1) (min 1 t)) (longitude v+a) = _
    rw [min_eq_right ht.2.le,max_eq_right ht.1.le,axial_eq_latitude]

theorem regular_of_nontangent (u v : UnitSphere) (hd : dist u v = 1)
    (hs : (u : Space) 2 ∈ Ioo (-1:ℝ) 1) (ht : (v : Space) 2 ∈ Ioo (-1:ℝ) 1)
    (hne : ((u : Space) 2 - (v : Space) 2 / 2)^2 ≠ 3/4*(1-((v : Space) 2)^2)) :
    ∃ n : ℕ, ∀ a : AngularCircle, RegularHeights (1/(n+1:ℝ)) 0 (((u : Space) 2,(v : Space) 2),a) := by
  change dist (u : Space) (v : Space) = 1 at hd
  let s := (u : Space) 2
  let t := (v : Space) 2
  have pos (z : ℝ) (hz : z ∈ Ioo (-1:ℝ) 1) : 0 < 1-z^2 := by
    nlinarith [mul_pos (sub_pos.mpr hz.2) (show 0 < z+1 by linarith [hz.1])]
  have hp : 0 < latitudeRadius s * latitudeRadius t := mul_pos (sqrt_pos_of_pos (pos s hs)) (sqrt_pos_of_pos (pos t ht))
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt hp
  refine ⟨n,fun a => ⟨hs,ht,hn,?_⟩⟩
  have he := (shifted_chord_iff 0 (Ioo_subset_Icc_self hs) (Ioo_subset_Icc_self ht)
    (longitude u) (longitude v)).mp (by simpa [latitude_height_longitude] using hd)
  have he' : latitudeRadius s * latitudeRadius t * Angle.cos (longitude u - longitude v) = 1/2-s*t := by
    simpa [s,t] using he
  have hle : |1/2-s*t| ≤ latitudeRadius s * latitudeRadius t := by
    rw [← he',abs_mul,abs_of_pos hp]
    apply mul_le_of_le_one_right hp.le
    obtain ⟨q,hq⟩ := QuotientAddGroup.mk_surjective (longitude u - longitude v)
    rw [← hq]
    exact abs_le.mpr ⟨Real.neg_one_le_cos q,Real.cos_le_one q⟩
  have hlt : |1/2-s*t| < latitudeRadius s * latitudeRadius t := by
    apply lt_of_le_of_ne hle
    intro heq
    have hpow := congrArg (fun r : ℝ => r^2) heq
    simp only [sq_abs,mul_pow,latitudeRadius,Real.sq_sqrt (pos s hs).le,
      Real.sq_sqrt (pos t ht).le] at hpow
    apply hne
    change (s-t/2)^2 = 3/4*(1-t^2)
    nlinarith [hpow]
  simpa [s,t] using hlt

/-- The two tangencies at a given nonpolar height form a null set of
opposite heights. -/
theorem ae_nontangent (t : ℝ) :
    ∀ᵐ s ∂heightLaw, (s-t/2)^2 ≠ 3/4*(1-t^2) := by
  let r := sqrt (3/4*(1-t^2))
  have hac : heightLaw ≪ volume := Measure.smul_absolutelyContinuous.trans Measure.restrict_le_self.absolutelyContinuous
  have hn := measure_eq_zero_iff_ae_notMem.mp
    (((finite_singleton (t/2+r)).insert (t/2-r)).measure_zero (volume : Measure ℝ))
  filter_upwards [hac.ae_le hn] with s h he
  apply h
  have hh : |s-t/2| = r := by rw [← Real.sqrt_sq_eq_abs,he]
  rcases le_or_gt 0 (s-t/2) with hp | hm
  · rw [abs_of_nonneg hp] at hh
    exact Or.inr (show s = t/2+r by linarith)
  · rw [abs_of_neg hm] at hh
    exact Or.inl (show s = t/2-r by linarith)

set_option maxHeartbeats 800000 in
/-- The regular height charts detect the entire invariant law on spherical
unit chords. Sampling the second endpoint by a frame and the first on its
neighbor circle gives an absolutely continuous pair of heights. -/
theorem ae_edge_of_chartDisjoint (V : FrameGroup) (f g : RealL2 surface)
    (h : ∀ (ε : ℝ) (hε : 0 < ε) (sign : Bool), ChartDisjoint hε sign V 0 f g) :
    ∀ᵐ U ∂frameLaw, f (rotate U (neighborCircle 0)) * g (rotate U northPole) = 0 := by
  let e (n : ℕ) := 1/((n:ℝ)+1)
  have he (n) : 0 < e n := by dsimp [e]; positivity
  let Good (s t : ℝ) (a : AngularCircle) := ∀ n sign, RegularHeights (e n) 0 ((s,t),a) →
    f (chartLeft (he n) sign V 0 ((s,t),a)) * g (chartRight V ((s,t),a)) = 0
  have hall : ∀ᵐ t ∂heightLaw, ∀ᵐ s ∂heightLaw, ∀ᵐ a ∂angleLaw, Good s t a := by
    have H : ∀ᵐ p ∂chordLaw, Good p.1.1 p.1.2 p.2 :=
      ae_all_iff.mpr (fun n => ae_all_iff.mpr (fun sign => h (e n) (he n) sign))
    have H' := ae_ae_of_ae_prod (μ := heightLaw.prod heightLaw) (ν := angleLaw) H
    exact ae_ae_of_ae_prod (measurePreserving_swap.quasiMeasurePreserving.ae H')
  let B (U : FrameGroup) := rotate U northPole
  let A (U : FrameGroup) (t : AngularCircle) := rotate U (neighborCircle t)
  let F (U : FrameGroup) (p : AngularCircle × AngularCircle) :=
    V * axialFrame p.2 * U * axialFrame p.1
  let P (U : FrameGroup) := f (rotate U (neighborCircle 0)) * g (rotate U northPole) = 0
  have hP : MeasurableSet {U | P U} := measurableSet_eq_fun
    (((Lp.stronglyMeasurable f).measurable.comp (measurePreserving_orbit _).measurable).mul
      ((Lp.stronglyMeasurable g).measurable.comp (measurePreserving_orbit _).measurable)) measurable_const
  have mP : MeasurableSet {q : FrameGroup × (AngularCircle × AngularCircle) | P (F q.1 q.2)} := by
    let A' (q : FrameGroup × (AngularCircle × AngularCircle)) := rotate q.1 (neighborCircle q.2.1)
    let B' (q : FrameGroup × (AngularCircle × AngularCircle)) := rotate q.1 northPole
    have ha : Measurable A' := continuous_rotate.measurable.comp
      (measurable_fst.prodMk (measurable_neighborCircle.comp (measurable_fst.comp measurable_snd)))
    have hb : Measurable B' := (measurePreserving_orbit northPole).measurable.comp measurable_fst
    have post {Y : FrameGroup × (AngularCircle × AngularCircle) → UnitSphere} (hY : Measurable Y) :
        Measurable (fun q => rotate V (rotate (axialFrame q.2.2) (Y q))) := by
      have hangle : Measurable (fun q : FrameGroup × (AngularCircle × AngularCircle) => q.2.2) :=
        measurable_snd.comp measurable_snd
      have hpair := hY.prodMk hangle
      have hact := measurable_axial_action.comp hpair
      have hrot := (measurePreserving_rotate V).measurable.comp hact
      exact hrot
    simpa only [P,F,rotate_mul,axial_neighbor,zero_add,axial_north,A',B',Pi.mul_apply,Function.comp_apply] using
      measurableSet_eq_fun (((Lp.stronglyMeasurable f).measurable.comp (post ha)).mul
        ((Lp.stronglyMeasurable g).measurable.comp (post hb))) measurable_const

  have hz : ∀ᵐ U ∂frameLaw, ∀ᵐ p ∂angleLaw.prod angleLaw, P (F U p) := by
    have hheight := measurePreserving_height.comp (measurePreserving_orbit northPole)
    filter_upwards [hheight.quasiMeasurePreserving.ae hall,
      hheight.quasiMeasurePreserving.ae heightLaw_interior] with U hU hUint
    let t := (B U : Space) 2
    have ht : |t| < 1 := abs_lt.mpr hUint
    apply (ae_prod_iff_ae_ae (mP.preimage (measurable_const.prodMk measurable_id))).mpr
    filter_upwards [ae_tilted_height ht hU, ae_tilted_height ht heightLaw_interior,
      ae_tilted_height ht (ae_nontangent t)] with a hgood hs hn
    let u := A U a
    let v := B U
    have hd : dist u v = 1 := by rw [dist_comm]; exact (dist_rotate U _ _).trans (dist_north_neighbor a)
    obtain ⟨n,hreg⟩ := regular_of_nontangent u v hd hs hUint hn
    filter_upwards [(measurePreserving_add_left angleLaw (longitude v)).quasiMeasurePreserving.ae hgood]
      with b hb
    obtain ⟨sign,hbranch⟩ := realize_chart (he n) u v hd b (hreg _)
    have hzero := hb n sign (hreg _)
    change f (chartLeft (he n) sign V 0 (((u : Space) 2,(v : Space) 2),longitude v+b)) *
      g (chartRight V (((u : Space) 2,(v : Space) 2),longitude v+b)) = 0 at hzero
    rw [(hbranch V).1,(hbranch V).2] at hzero
    simpa [P,F,u,v,A,B,rotate_mul,axial_neighbor,axial_north] using hzero
  obtain ⟨p,hp⟩ := ((ae_ae_comm (p := fun U p => P (F U p)) mP).mp hz).exists
  have hF : MeasurePreserving (fun U => F U p) frameLaw frameLaw :=
    (measurePreserving_mul_right frameLaw (axialFrame p.1)).comp
      (measurePreserving_mul_left frameLaw (V * axialFrame p.2))
  have H := (ae_map_iff hF.measurable.aemeasurable hP).mpr hp
  simpa only [hF.map_eq] using H

/-- Cross-compatibility of arbitrary translated-sphere traces at a common
spatial center, even when they arise from different sequences. -/
theorem IsTraceAt.cross_compatible {k : ℕ} {C : ColorClasses k} {x : Space}
    {T S : SphereTrace k} (hT : IsTraceAt C x T) (hS : IsTraceAt C x S) (i : Fin k) :
    ∀ᵐ U ∂frameLaw, ¬ (0 < clipped (T.mass i) (rotate U northPole) ∧
      0 < clipped (S.mass i) (rotate U (neighborCircle 0))) := by
  obtain ⟨V,hV⟩ := hS.exists_disjoint_frame hT
  filter_upwards [ae_edge_of_chartDisjoint V (S.mass i) (T.mass i) (hV i),
    (measurePreserving_orbit northPole).quasiMeasurePreserving.ae (clipped_ae (T.range i)),
    (measurePreserving_orbit (neighborCircle 0)).quasiMeasurePreserving.ae (clipped_ae (S.range i))]
    with U h hT' hS'
  rw [hT',hS']
  exact fun hp => (mul_pos hp.2 hp.1).ne' h

end Lemmata.ThreeSpaceNine
