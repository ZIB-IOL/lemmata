module

public import Lemmata.ThreeSpaceNine.HaarChords

public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring MeasureTheory MeasureTheory.Measure Set Metric Real Filter
open scoped ENNReal Topology RealInnerProductSpace

/-- Two ordered pairs with the same inner product differ by an orthogonal
frame. This also covers collinear pairs. -/
theorem exists_frame_of_pair_inner {a b u v : UnitSphere}
    (h : ⟪(a : Space),(b : Space)⟫ = ⟪(u : Space),(v : Space)⟫) :
    ∃ U : FrameGroup, rotate U a = u ∧ rotate U b = v := by
  obtain ⟨A,hA⟩ := exists_rotate a northPole
  obtain ⟨B,hB⟩ := exists_rotate u northPole
  let z := rotate A b
  let w := rotate B v
  have hh : (z : Space) 2 = (w : Space) 2 := by
    have ha := Unitary.inner_map_map A (a : Space) (b : Space)
    have hb := Unitary.inner_map_map B (u : Space) (v : Space)
    change ⟪(rotate A a : Space),(z : Space)⟫ = _ at ha
    change ⟪(rotate B u : Space),(w : Space)⟫ = _ at hb
    rwa [hA,inner_north,h,← hb,hB,inner_north] at ha
  let R := axialFrame (longitude w - longitude z)
  have he : rotate R z = w := by
    apply Subtype.ext
    rw [axial_eq_latitude,hh,show longitude z+(longitude w-longitude z) = longitude w by abel,
      latitude_height_longitude]
  have inv (s : UnitSphere) : rotate B⁻¹ (rotate B s) = s := by
    rw [← rotate_mul,inv_mul_cancel]; rfl
  refine ⟨B⁻¹ * R * A,?_,?_⟩
  · rw [rotate_mul, hA, rotate_mul, axial_north, ← hB, inv]
  · change rotate B⁻¹ (rotate R z) = v
    exact (congrArg (rotate B⁻¹) he).trans (inv v)

/-- A conull condition on independent sphere directions holds on almost
every orbit of ordered pairs of a prescribed inner product. -/
theorem ae_pairs_by_inner {P : UnitSphere × UnitSphere → Prop}
    (hp : ∀ᵐ p ∂surface.prod surface, P p) :
    ∀ᵐ h ∂heightLaw, ∀ a b : UnitSphere, ⟪(a : Space),(b : Space)⟫ = h →
      ∀ᵐ U ∂frameLaw, P (rotate U a,rotate U b) := by
  have skew : MeasurePreserving (fun p : FrameGroup × UnitSphere => (p.1,rotate p.1 p.2))
      (frameLaw.prod surface) (frameLaw.prod surface) :=
    (MeasurePreserving.id frameLaw).skew_product continuous_rotate.measurable
      (.of_forall fun U => (measurePreserving_rotate U).map_eq)
  have H := (((measurePreserving_orbit northPole).prod (MeasurePreserving.id surface)).comp skew).quasiMeasurePreserving.ae hp
  have H' : ∀ᵐ v ∂surface, ∀ᵐ U ∂frameLaw, P (rotate U northPole,rotate U v) :=
    ae_ae_of_ae_prod (measurePreserving_swap.quasiMeasurePreserving.ae H)
  have hl := ae_ae_of_ae_prod (sphereLatitude_law.quasiMeasurePreserving.ae H')
  have hI : ∀ᵐ h ∂heightLaw, h ∈ Ioc (-1 : ℝ) 1 :=
    (ae_restrict_mem measurableSet_Ioc).filter_mono (Measure.ae_smul_measure_le _)
  filter_upwards [hl,hI] with h hh hi a b hab
  obtain ⟨t,ht⟩ := hh.exists
  let v := sphereLatitude (h,t)
  have hv : ⟪(northPole : Space),(v : Space)⟫ = h := by
    rw [inner_north]
    change max (-1) (min 1 h) = h
    rw [min_eq_right hi.2,max_eq_right hi.1.le]
  obtain ⟨R,hR,hR'⟩ := exists_frame_of_pair_inner (hv.trans hab.symm)
  filter_upwards [(measurePreserving_mul_right frameLaw R).quasiMeasurePreserving.ae ht] with U hU
  change P (rotate (U*R) northPole,rotate (U*R) v) at hU
  simpa only [rotate_mul,hR,hR'] using hU

/-- Passing from inner product to midpoint height preserves null sets
on the open interval of nondegenerate unoriented plane sections. -/
theorem ae_midpoint_height {P : ℝ → Prop} (hp : ∀ᵐ h ∂heightLaw, P h) :
    ∀ᵐ b ∂volume.restrict (Ioo (0:ℝ) 1), P (2*b^2-1) := by
  rw [heightLaw, ae_ennreal_smul_measure_iff (by norm_num : (2:ℝ≥0∞)⁻¹ ≠ 0),
    ae_restrict_iff' measurableSet_Ioc] at hp
  let S := {h : ℝ | h ∈ Ioo (-1:ℝ) 1 ∧ ¬ P h}
  have hz : volume S = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [hp] with h hh hs
    exact hs.2 (hh (Ioo_subset_Ioc_self hs.1))
  let r (h : ℝ) := sqrt ((1+h)/2)
  have hd : DifferentiableOn ℝ r S := by
    intro h hh
    apply DifferentiableAt.differentiableWithinAt
    apply DifferentiableAt.sqrt (by fun_prop)
    dsimp [S] at hh
    linarith [hh.1.1]
  have hn := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hd hz
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo,
    ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp hn)] with b hb hne
  by_contra hn
  apply hne
  refine ⟨2*b^2-1,⟨⟨by nlinarith [sq_pos_of_pos hb.1],
    by nlinarith [mul_pos (sub_pos.mpr hb.2) (show 0 < 1+b by linarith [hb.1])]⟩,hn⟩,?_⟩
  dsimp [r]
  rw [show (1+(2*b^2-1))/2 = b^2 by ring,Real.sqrt_sq hb.1.le]

/-- The two points at opposite longitudes on a latitude of height $b$ sum to
twice the midpoint. Their inner product determines the latitude. -/
theorem exists_midpoint_mate {b : ℝ} (hb : b ∈ Icc (-1:ℝ) 1) :
    ∃ v : UnitSphere, (sphereLatitude (b,0) : Space) + (v : Space) = (2*b) • (northPole : Space) ∧
      ⟪(sphereLatitude (b,0) : Space),(v : Space)⟫ = 2*b^2-1 := by
  let u := sphereLatitude (b,0)
  let v := (2*b) • (northPole : Space) - (u : Space)
  have hh : ⟪(northPole : Space),(u : Space)⟫ = b := by
    rw [inner_north]
    change max (-1) (min 1 b) = b
    rw [min_eq_right hb.2,max_eq_right hb.1]
  have hv : ‖v‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    dsimp only [v]
    rw [norm_sub_sq_real, norm_smul,real_inner_smul_left,hh]
    simp only [norm_eq_of_mem_sphere, mul_one,Real.norm_eq_abs,sq_abs]
    ring
  refine ⟨⟨v,mem_sphere_zero_iff_norm.mpr hv⟩, ?_, ?_⟩
  · change (u : Space) + ((2*b) • (northPole : Space) - (u : Space)) = _
    abel
  · change ⟪(u : Space),(2*b) • (northPole : Space) - (u : Space)⟫ = _
    rw [inner_sub_right,real_inner_smul_right,real_inner_comm (northPole : Space) (u : Space),
      hh,real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere]
    ring

/-- Disintegrating a conull condition on independent unit directions over
their midpoints. The endpoint longitude is uniform on the plane circle. -/
theorem ae_midpoint_circles {P : UnitSphere → Space → Prop}
    (hm : MeasurableSet {q : UnitSphere × Space | P q.1 q.2})
    (hp : ∀ᵐ q : UnitSphere × UnitSphere ∂surface.prod surface, P q.1 ((q.1 : Space) + (q.2 : Space))) :
    ∀ᵐ b ∂volume.restrict (Ioo (0:ℝ) 1), ∀ᵐ U ∂frameLaw, ∀ᵐ t ∂angleLaw,
      P (rotate U (sphereLatitude (b,t))) ((2*b) • (rotate U northPole : Space)) := by
  filter_upwards [ae_midpoint_height (ae_pairs_by_inner hp),
    ae_restrict_mem (μ := volume) measurableSet_Ioo] with b h hbi
  have hb : b ∈ Icc (-1:ℝ) 1 := ⟨by linarith [hbi.1], hbi.2.le⟩
  obtain ⟨v,hv,hd⟩ := exists_midpoint_mate hb
  let u := sphereLatitude (b,0)
  have hpair := h u v hd
  let m (U : FrameGroup) := (2*b) • (rotate U northPole : Space)
  have hmid : ∀ᵐ U ∂frameLaw, P (rotate U u) (m U) := by
    filter_upwards [hpair] with U hU
    have H := congrArg (fun z : Space => (U : Space →L[ℝ] Space) z) hv
    change (U : Space →L[ℝ] Space) ((u : Space) + (v : Space)) =
      (U : Space →L[ℝ] Space) ((2*b) • (northPole : Space)) at H
    rw [map_add,map_smul] at H
    change P (rotate U u) ((U : Space →L[ℝ] Space) (u : Space) + (U : Space →L[ℝ] Space) (v : Space)) at hU
    rw [H] at hU
    exact hU
  have ht (t : AngularCircle) : ∀ᵐ U ∂frameLaw, P (rotate U (sphereLatitude (b,t))) (m U) := by
    have he : rotate (axialFrame t) u = sphereLatitude (b,t) := by
      apply Subtype.ext
      rw [rotate_axial_coe]
      change axialMap t (latitude _ 0) = latitude _ t
      rw [axial_latitude,zero_add]
    filter_upwards [(measurePreserving_mul_right frameLaw (axialFrame t)).quasiMeasurePreserving.ae hmid]
      with U hU
    simpa only [m,rotate_mul,axial_north,he] using hU
  have hme : Measurable (fun q : FrameGroup × AngularCircle =>
      (rotate q.1 (sphereLatitude (b,q.2)), m q.1)) :=
    (continuous_rotate.measurable.comp (measurable_fst.prodMk
      (continuous_sphereLatitude.measurable.comp (measurable_const.prodMk measurable_snd)))).prodMk
      ((measurable_const (a := 2*b)).smul (measurable_subtype_coe.comp ((measurePreserving_orbit northPole).measurable.comp measurable_fst)))
  exact (ae_ae_comm (p := fun U t => P (rotate U (sphereLatitude (b,t))) (m U)) (hm.preimage hme)).mpr
    (.of_forall ht)

/-- The spatial color at the doubled midpoint is absent from almost every
directional state on that plane circle. The exceptional circles form a
null set of height-frame parameters. -/
theorem ae_circle_omits_spatial_label {k : ℕ} (C : ColorClasses k) (x : Space)
    (c : UnitSphere → Finset (Fin k)) (hm : Measurable c)
    (he : ∀ᵐ p : UnitSphere × UnitSphere ∂surface.prod surface, ∀ i ∈ c p.1,
      x + ((p.1 : Space) + (p.2 : Space)) ∉ C.carrier i) :
    ∀ᵐ b ∂volume.restrict (Ioo (0:ℝ) 1), ∀ᵐ U ∂frameLaw, ∃ i,
      x + (2*b) • (rotate U northPole : Space) ∈ C.carrier i ∧
      ∀ᵐ a ∂angleLaw, i ∉ c (rotate U (sphereLatitude (b,a))) := by
  let P (u : UnitSphere) (z : Space) := ∃ i, x+z ∈ C.carrier i ∧ i ∉ c u
  have hP : MeasurableSet {q : UnitSphere × Space | P q.1 q.2} := by
    simp only [P,Set.ofPred_exists]
    apply MeasurableSet.iUnion
    intro i
    exact ((C.measurable i).preimage (measurable_const.add measurable_snd)).inter
      ((measurableSet_notMem_finset i).preimage (hm.comp measurable_fst))
  have hcov := ((measurePreserving_add_left volume x).quasiMeasurePreserving.comp
    quasiMeasurePreserving_sphere_sum).ae C.cover
  have hpair : ∀ᵐ p : UnitSphere × UnitSphere ∂surface.prod surface, P p.1 ((p.1 : Space)+(p.2 : Space)) := by
    filter_upwards [hcov,he] with p hp h
    obtain ⟨i,hi⟩ := hp
    exact ⟨i,hi,fun hh => h i hh hi⟩
  filter_upwards [ae_midpoint_circles hP hpair] with b hb
  filter_upwards [hb] with U hU
  obtain ⟨a,i,hi,_⟩ := hU.exists
  refine ⟨i,hi,hU.mono fun a ha => ?_⟩
  obtain ⟨j,hj,hno⟩ := ha
  have heq : i = j := by
    by_contra hn
    exact Set.disjoint_left.mp (C.disjoint hn) hi hj
  simpa only [heq] using hno

end Lemmata.ThreeSpaceNine
