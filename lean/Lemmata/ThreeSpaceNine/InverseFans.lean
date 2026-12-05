module

public import Lemmata.ThreeSpaceNine.EssentialInteriors
public import Lemmata.ThreeSpaceNine.CommonNeighbor
public import Lemmata.ThreeSpaceNine.SplitPatterns

@[expose] public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring Real Metric Filter Set MeasureTheory MeasureTheory.Measure
open scoped ENNReal RealInnerProductSpace Topology

noncomputable def sourceAngle (ε : ℝ) (s : Bool) (p : ℝ × AngularCircle) : AngularCircle :=
  p.2 - branchAngle ε s 0 (p.1,1/2)

theorem continuous_sourceAngle {ε : ℝ} (hε : 0 < ε) (s : Bool) : Continuous (sourceAngle ε s) := by
  let f (p : ℝ × AngularCircle) : ℝ × (ℝ × ℝ) := (0,(p.1,1/2))
  have hc : Continuous f := continuous_const.prodMk (continuous_fst.prodMk continuous_const)
  have hb : Continuous (fun p : ℝ × AngularCircle => branchAngle ε s 0 (p.1,1/2)) := by
    change Continuous ((fun z : ℝ × (ℝ × ℝ) => branchAngle ε s z.1 z.2) ∘ f)
    exact Continuous.comp (continuous_branchAngle hε s) hc
  exact continuous_snd.sub hb

private theorem inverseFan_preserving {ε : ℝ} (hε : 0 < ε) (s : Bool) :
    MeasurePreserving (fun p : ℝ × AngularCircle => (p.1,sourceAngle ε s p)) (heightLaw.prod angleLaw) (heightLaw.prod angleLaw) := by
  apply (MeasurePreserving.id heightLaw).skew_product (g := fun h a => a-branchAngle ε s 0 (h,1/2))
    (continuous_sourceAngle hε s).measurable
  exact .of_forall fun h => by simpa only [sub_eq_add_neg] using (measurePreserving_add_right angleLaw (-branchAngle ε s 0 (h,1/2))).map_eq

theorem sphereLatitude_coordinates (u : UnitSphere) : sphereLatitude (sphericalCoordinates u) = u := by
  apply Subtype.ext
  have H : |(u:Space) 2| ≤ 1 := by
    have hh := abs_real_inner_le_norm (northPole:Space) (u:Space)
    simpa only [inner_north,mem_sphere_zero_iff_norm.mp northPole.prop,mem_sphere_zero_iff_norm.mp u.prop,mul_one] using hh
  change latitude (max (-1:ℝ) (min 1 ((u:Space) 2))) (longitude u) = _
  rw [min_eq_right (abs_le.mp H).2,max_eq_right (abs_le.mp H).1,latitude_height_longitude]

def fanRegular (ε : ℝ) (u : UnitSphere) : Prop :=
  RegularHeights ε 0 ((((u:Space) 2),1/2),0)

theorem isOpen_fanRegular (ε : ℝ) : IsOpen {u | fanRegular ε u} :=
  (regular_open ε).preimage (show Continuous (fun u : UnitSphere => ((0:ℝ),((((u:Space) 2),(1/2:ℝ)),(0:AngularCircle)))) by fun_prop)

noncomputable def SquareTraces.pureState {C V} (D : SquareTraces C V) (d : Bool) :=
  essentialInterior angleLaw {t | D.state t = diagonalState d}

/-- At typical points the inverse fan branch reads a usable angular trace.
A pure diagonal on that branch excludes both of its spherical colors. -/
theorem SquareTraces.inverseFan_exclusion {C V} (D : SquareTraces C V) {ε : ℝ} (hε : 0 < ε)
    (s d : Bool) : ∀ᵐ u ∂surface, fanRegular ε u →
      sourceAngle ε s (sphericalCoordinates u) ∈ D.pureState d →
      ∀ i ∈ squareDiagonal d, rotate V u ∉ C.carrier i := by
  let M (p : ℝ × AngularCircle) := (p.1,sourceAngle ε s p)
  have HM := (inverseFan_preserving hε s).quasiMeasurePreserving
  have hs := (measurePreserving_snd (μ := heightLaw) (ν := angleLaw)).quasiMeasurePreserving
  have H := HM.ae (ae_all_iff.mpr (fun j => ae_all_iff.mpr (fun i => (D.isTrace j).fan_exclusion i hε s)))
  have P := HM.ae (hs.ae ((D.diagonal_iff d).and (ae_mem_of_essentialInterior angleLaw {t | D.state t = diagonalState d})))
  have he (p : ℝ × AngularCircle) : fanPoint hε s V (1/2) (M p) = rotate V (sphereLatitude p) := by
    change rotate V (sphereLatitude (p.1,(p.2-branchAngle ε s 0 (p.1,1/2))+branchAngle ε s 0 (p.1,1/2))) = _
    rw [sub_add_cancel]
  have hc : ∀ᵐ p ∂heightLaw.prod angleLaw, RegularHeights ε 0 ((p.1,1/2),0) →
      sourceAngle ε s p ∈ D.pureState d → ∀ i ∈ squareDiagonal d, rotate V (sphereLatitude p) ∉ C.carrier i := by
    filter_upwards [H,P] with p hh hp hr hu i hi
    have hpal := hp.1.mp (hp.2 hu)
    obtain ⟨j,hj⟩ := (mem_angularPalette D.trace (sourceAngle ε s p) i).mp (hpal.symm ▸ hi)
    intro hm
    exact hj.ne' (hh j i hr (show fanPoint hε s V (1/2) (M p) ∈ C.carrier i by rw [he]; exact hm))
  filter_upwards [sphericalCoordinates_law.quasiMeasurePreserving.ae hc] with u hu
  rwa [sphereLatitude_coordinates] at hu

/-- An actual incident direction is one of the two continuous inverse branches. -/
theorem exists_sourceAngle {u : UnitSphere} {t : AngularCircle} (hi : dist u (neighborCircle t) = 1)
    {ε : ℝ} (hε : 0 < ε) (hr : fanRegular ε u) :
    ∃ s, sourceAngle ε s (sphericalCoordinates u) = t := by
  let v := neighborCircle t
  obtain ⟨s,hs⟩ := realize_chart hε u v hi 0 (show RegularHeights ε 0 ((((u:Space) 2),((v:Space) 2)),longitude v+0) from hr)
  have H := (hs 1).1
  have hu : rotate (axialFrame 0) u = u := by
    apply Subtype.ext; rw [axial_eq_latitude,add_zero,latitude_height_longitude]
  rw [hu,show longitude v = t from longitude_neighbor t,add_zero] at H
  change sphereLatitude (((u:Space) 2),t+branchAngle ε s 0 (((u:Space) 2),1/2)) = u at H
  have hh := congrArg Prod.snd ((coordinates_latitude hr.1 (t+branchAngle ε s 0 (((u:Space) 2),1/2))).symm.trans (congrArg sphericalCoordinates H))
  refine ⟨s,?_⟩
  change longitude u - branchAngle ε s 0 (((u:Space) 2),1/2) = t
  change t+_ = longitude u at hh
  rw [← hh,add_sub_cancel_right]

end Lemmata.ThreeSpaceNine
