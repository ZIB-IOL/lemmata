module

public import Lemmata.ThreeSpaceNine.BinaryPatches
public import Lemmata.ThreeSpaceNine.AngularStrips
import all Lemmata.ThreeSpaceColoring.NeighborAngle
public import Mathlib.Topology.Connected.LocallyConnected

@[expose] public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring Real Metric Filter Set MeasureTheory MeasureTheory.Measure Topology
open scoped ENNReal RealInnerProductSpace Topology

/-- Heights strictly on the chosen side of the neighbor circle. -/
def heightSide (above : Bool) : Set ℝ := if above then Ioi (1/2) else Iio (1/2)

theorem isOpen_heightSide (s : Bool) : IsOpen (heightSide s) := by
  cases s
  · exact isOpen_Iio
  · exact isOpen_Ioi

private theorem center_mem_closure_side (s : Bool) : (1/2:ℝ) ∈ closure (heightSide s) := by
  cases s <;> simp [heightSide]

private theorem preconnected_ball_side (s : Bool) (r : ℝ) :
    IsPreconnected (ball (1/2:ℝ) r ∩ heightSide s) := by
  apply Convex.isPreconnected
  cases s
  · exact (convex_ball _ _).inter (convex_Iio _)
  · exact (convex_ball _ _).inter (convex_Ioi _)

noncomputable def contactShift (h : ℝ × ℝ) := chordShift (1/4) 0 h.2 h.1

theorem continuous_contactShift : Continuous contactShift := by
  let f (h : ℝ × ℝ) : ℝ × (ℝ × ℝ) := (0,h.2,h.1)
  have hc : Continuous f := continuous_const.prodMk (continuous_snd.prodMk continuous_fst)
  change Continuous ((fun q : ℝ × (ℝ × ℝ) => chordShift (1/4) q.1 q.2.1 q.2.2) ∘ f)
  exact (continuous_chordShift (by norm_num : (0:ℝ)<1/4)).comp hc

theorem arccos_one_third : Real.arccos (1/3) = neighborAngle := by
  rw [← cos_neighborAngle]
  apply Real.arccos_cos
  · unfold neighborAngle; exact mul_nonneg (by norm_num) (Real.arcsin_nonneg.mpr (by positivity))
  · unfold neighborAngle; linarith [Real.arcsin_le_pi_div_two (1/sqrt 3)]

theorem contactShift_center : contactShift (1/2,1/2) = (neighborAngle:AngularCircle) := by
  have hr : latitudeRadius (1/2)*latitudeRadius (1/2) = 3/4 := by
    rw [← sq,latitudeRadius,sq_sqrt (by norm_num)]; norm_num
  unfold contactShift chordShift
  rw [hr,max_eq_right (by norm_num)]
  norm_num [arccos_one_third]

noncomputable def contactPoint (V : FrameGroup) (p : ℝ × AngularCircle) : UnitSphere := rotate V (sphereLatitude p)

theorem continuous_contactPoint (V : FrameGroup) : Continuous (contactPoint V) :=
  continuous_rotate.comp (continuous_const.prodMk continuous_sphereLatitude)

theorem contactPoint_center (V : FrameGroup) (t : AngularCircle) :
    contactPoint V (1/2,t) = rotate V (neighborCircle t) := by
  apply congrArg (rotate V); apply Subtype.ext; change latitude _ _ = latitude _ _; norm_num

theorem contact_incidence (V : FrameGroup) :
    ∀ᶠ h : ℝ × ℝ in 𝓝 (1/2,1/2), h.1 ∈ Icc (-1:ℝ) 1 ∧ h.2 ∈ Icc (-1:ℝ) 1 ∧ ∀ t,
      dist (contactPoint V (h.1,t)) (contactPoint V (h.2,t+contactShift h)) = 1 := by
  have hc : Continuous (fun h : ℝ × ℝ => ((0:ℝ),((h.2,h.1),(0:AngularCircle)))) := by fun_prop
  have hreg : RegularHeights (1/4) 0 (((1/2:ℝ),1/2),0) := by
    have hr : latitudeRadius (1/2)*latitudeRadius (1/2) = 3/4 := by
      rw [← sq,latitudeRadius,sq_sqrt (by norm_num)]; norm_num
    norm_num [RegularHeights,hr]
  filter_upwards [hc.continuousAt ((regular_open (1/4)).mem_nhds hreg)] with h hh
  have H : RegularHeights (1/4) 0 ((h.2,h.1),0) := hh
  have h₁ := Ioo_subset_Icc_self H.2.1
  have h₂ := Ioo_subset_Icc_self H.1
  refine ⟨h₁,h₂,fun t => ?_⟩
  have he := (chordShift_spec (ε := 1/4) (by norm_num) H.2.2.1.le h₂ h₁ H.2.2.2.le t).1
  rw [zero_smul,zero_add] at he
  rw [dist_comm,contactPoint,contactPoint,dist_rotate]
  change dist (latitude (max (-1) (min 1 h.2)) _) (latitude (max (-1) (min 1 h.1)) _) = 1
  rwa [min_eq_right h₂.2,max_eq_right h₂.1,min_eq_right h₁.2,max_eq_right h₁.1]

/-- A one-sided latitude neighborhood on which almost every point locally has color i. -/
def FullContactSide {k : ℕ} (C : SpherePalette k) (V : FrameGroup) (i : Fin k)
    (side : Bool) (t : AngularCircle) : Prop :=
  ∀ᶠ p in 𝓝 ((1/2:ℝ),t), p.1 ∈ heightSide side → contactPoint V p ∈ essentialInterior surface (C.carrier i)

private theorem essential_disjoint {A B : Set UnitSphere} (h : Disjoint A B) :
    Disjoint (essentialInterior surface A) (essentialInterior surface B) := by
  apply disjoint_iff_inter_eq_empty.mpr
  by_contra hn
  have ho := (isOpen_essentialInterior surface A).inter (isOpen_essentialInterior surface B)
  obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr hn
  have hc : Continuous (fun U : FrameGroup => rotate U x) := continuous_rotate.comp (continuous_id.prodMk continuous_const)
  have hp := (ho.preimage hc).measure_pos frameLaw ⟨1,hx⟩
  rw [(measurePreserving_orbit x).measure_preimage ho.measurableSet.nullMeasurableSet] at hp
  have hz : surface (essentialInterior surface A ∩ essentialInterior surface B) = 0 := measure_eq_zero_iff_ae_notMem.mpr ((ae_mem_of_essentialInterior surface A).and
    (ae_mem_of_essentialInterior surface B) |>.mono fun u hu hi => disjoint_left.mp h (hu.1 hi.1) (hu.2 hi.2))
  exact hp.ne' hz

def sidePatch (V : FrameGroup) (s : Bool) (O : Set UnitSphere) :=
  O ∩ (axisHeight (rotate V northPole)) ⁻¹' heightSide s

theorem isOpen_sidePatch {O : Set UnitSphere} (h : IsOpen O) (V : FrameGroup) (s : Bool) :
    IsOpen (sidePatch V s O) :=
  h.inter ((isOpen_heightSide s).preimage (show Continuous (axisHeight (rotate V northPole)) by unfold axisHeight; fun_prop))

/-- If incident directions admit the same binary list on their respective sides,
one whole one-sided neighborhood has the second color locally almost everywhere. -/
theorem binary_contact_side {C : SpherePalette 5} {V : FrameGroup} {i j : Fin 5} (hij : i ≠ j)
    (t : AngularCircle) (a b : Bool) {O P : Set UnitSphere} (hO : IsOpen O) (hP : IsOpen P)
    (ht : rotate V (neighborCircle t) ∈ O) (hu : rotate V (neighborCircle (t+(neighborAngle:AngularCircle))) ∈ P)
    (h₁ : BinaryOn C i j (sidePatch V a O)) (h₂ : BinaryOn C i j (sidePatch V b P)) :
    FullContactSide C V j a t ∨ FullContactSide C V j b (t+(neighborAngle:AngularCircle)) := by
  let z : (ℝ × ℝ) × AngularCircle := ((1/2,1/2),t)
  let X (p : (ℝ × ℝ) × AngularCircle) := contactPoint V (p.1.1,p.2)
  let Y (p : (ℝ × ℝ) × AngularCircle) := contactPoint V (p.1.2,p.2+contactShift p.1)
  have hcX : Continuous X := (continuous_contactPoint V).comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
  have hcY : Continuous Y := (continuous_contactPoint V).comp ((continuous_snd.comp continuous_fst).prodMk
    (continuous_snd.add (continuous_contactShift.comp continuous_fst)))
  have hX : X z ∈ O := by simpa only [X,z,contactPoint_center] using ht
  have hY : Y z ∈ P := by simpa only [Y,z,contactPoint_center,contactShift_center] using hu
  let A (l : Fin 5) := essentialInterior surface (C.carrier l)
  have hh : ∀ᶠ p in 𝓝 z, p.1.1 ∈ heightSide a → p.1.2 ∈ heightSide b →
      (X p ∈ A i ∧ Y p ∈ A j) ∨ (X p ∈ A j ∧ Y p ∈ A i) := by
    filter_upwards [hcX.continuousAt (hO.mem_nhds hX),hcY.continuousAt (hP.mem_nhds hY),
      (continuous_fst.tendsto z).eventually (contact_incidence V)] with p hx hy he hpa hpb
    apply binary_patches_opposite hij (isOpen_sidePatch hO V a) (isOpen_sidePatch hP V b) h₁ h₂
    · exact ⟨hx,by change axisHeight _ (rotate V _) ∈ heightSide a; rwa [axisHeight_rotate_latitude _ _ he.1]⟩
    · exact ⟨hy,by change axisHeight _ (rotate V _) ∈ heightSide b; rwa [axisHeight_rotate_latitude _ _ he.2.1]⟩
    · exact he.2.2 _
  obtain ⟨H,hH,Z,hZ,hrect⟩ := mem_nhds_prod_iff.mp hh
  obtain ⟨I,hI,J,hJ,hIJ⟩ := mem_nhds_prod_iff.mp hH
  obtain ⟨r,hr,hri⟩ := Metric.mem_nhds_iff.mp hI
  obtain ⟨v,hv,hvj⟩ := Metric.mem_nhds_iff.mp hJ
  let : LocallyConnectedSpace AngularCircle :=
    (QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples (2*π))).isCoinducing.locallyConnectedSpace
  obtain ⟨T,⟨hTo,htT,hTc⟩,hTZ⟩ := (LocallyConnectedSpace.open_connected_basis t).mem_iff.mp hZ
  let B₁ := ball (1/2:ℝ) r ∩ heightSide a
  let B₂ := ball (1/2:ℝ) v ∩ heightSide b
  let W := (B₁ ×ˢ B₂) ×ˢ T
  have hw : IsPreconnected W := ((preconnected_ball_side a r).prod (preconnected_ball_side b v)).prod hTc.isPreconnected
  let G (l m : Fin 5) := X ⁻¹' A l ∩ Y ⁻¹' A m
  have hg (l m) : IsOpen (G l m) := ((isOpen_essentialInterior ..).preimage hcX).inter ((isOpen_essentialInterior ..).preimage hcY)
  have hd : Disjoint (G i j) (G j i) := disjoint_left.mpr fun p hp hq =>
    disjoint_left.mp (essential_disjoint (C.disjoint hij)) hp.1 hq.1
  have Hsub : W ⊆ G i j ∪ G j i := fun p hp =>
    hrect ⟨hIJ ⟨hri hp.1.1.1,hvj hp.1.2.1⟩,hTZ hp.2⟩ hp.1.1.2 hp.1.2.2
  rcases hw.subset_or_subset (hg i j) (hg j i) hd Hsub with h | h
  · right
    let u := t+(neighborAngle:AngularCircle)
    let back (q : ℝ × (ℝ × AngularCircle)) := q.2.2-contactShift (q.1,q.2.1)
    have hback : Continuous back := (continuous_snd.comp continuous_snd).sub
      (continuous_contactShift.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))
    have he : back ((1/2:ℝ),(1/2,u)) = t := by change (t+_)-contactShift (1/2,1/2) = t; rw [contactShift_center,add_sub_cancel_right]
    have hn : ∀ᶠ q in 𝓝 ((1/2:ℝ),(1/2,u)), back q ∈ T := hback.continuousAt (hTo.mem_nhds (he ▸ htT))
    obtain ⟨K,hK,N,hN,hback'⟩ := mem_nhds_prod_iff.mp hn
    obtain ⟨c,hc,hca⟩ := mem_closure_iff_nhds.mp (center_mem_closure_side a) _ (inter_mem hK (ball_mem_nhds _ hr))
    filter_upwards [hN,(continuous_fst.tendsto ((1/2:ℝ),u)).eventually (ball_mem_nhds _ hv)] with q hq hqv hqb
    have H := h (show ((c,q.1),back (c,q)) ∈ W from ⟨⟨⟨hc.2,hca⟩,⟨hqv,hqb⟩⟩,hback' ⟨hc.1,hq⟩⟩)
    have H' := H.2
    change contactPoint V (q.1,q.2-contactShift (c,q.1)+contactShift (c,q.1)) ∈ A j at H'
    rwa [sub_add_cancel] at H'
  · left
    obtain ⟨c,hc,hcb⟩ := mem_closure_iff_nhds.mp (center_mem_closure_side b) _ (ball_mem_nhds _ hv)
    filter_upwards [(continuous_fst.tendsto ((1/2:ℝ),t)).eventually (ball_mem_nhds _ hr),
      (continuous_snd.tendsto ((1/2:ℝ),t)).eventually (hTo.mem_nhds htT)] with q hq hT hqa
    exact (h (show ((q.1,c),q.2) ∈ W from ⟨⟨⟨hq,hqa⟩,⟨hc,hcb⟩⟩,hT⟩)).1

end Lemmata.ThreeSpaceNine
