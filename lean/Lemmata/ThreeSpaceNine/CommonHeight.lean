module

public import Lemmata.ThreeSpaceNine.CommonNeighbor
public import Lemmata.ThreeSpaceNine.ChartMeasure
public import Lemmata.ThreeSpaceColoring.TiltedLatitude

@[expose] public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring Real Metric Filter Set MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal RealInnerProductSpace Topology

/-- Height of the second common neighbor as a function of the cosine of the separation. -/
noncomputable def commonHeight (x : ℝ) := 4/(5+3*x)-1

theorem commonHeight_eq (a b : AngularCircle) : ((commonNeighbor a b:Space) 2) = commonHeight (Angle.cos (b-a)) := by
  rw [commonNeighbor_height,circleDot_symm]
  unfold circleDot commonHeight
  rw [show 1+(1+3*Angle.cos (b-a))/4 = (5+3*Angle.cos (b-a))/4 by ring,inv_div]

theorem commonHeight_nonsingular : QuasiMeasurePreserving commonHeight
    (volume.restrict (Icc (-1:ℝ) 1)) heightLaw := by
  have hm : Measurable commonHeight := by unfold commonHeight; fun_prop
  have hpos (x : ℝ) (hx : x ∈ Icc (-1:ℝ) 1) : 0 < 5+3*x := by linarith [hx.1]
  have hmap : MapsTo commonHeight (Icc (-1:ℝ) 1) (Ioc (-1:ℝ) 1) := by
    intro x hx
    dsimp [commonHeight]
    constructor
    · linarith [div_pos (by norm_num : (0:ℝ)<4) (hpos _ hx)]
    · have h : 4/(5+3*x) ≤ 2 := (div_le_iff₀ (hpos _ hx)).mpr (by linarith [hx.1])
      linarith
  have hdist (r : ℝ) (hr : r ∈ Icc (-1:ℝ) 1) (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 1) :
      dist r t ≤ (6:ℝ) * dist (commonHeight r) (commonHeight t) := by
    have H : commonHeight r-commonHeight t = 12*(t-r)/((5+3*r)*(5+3*t)) := by
      unfold commonHeight
      field_simp [(hpos _ hr).ne',(hpos _ ht).ne']; ring
    rw [Real.dist_eq,Real.dist_eq,H,abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<12),
      abs_of_pos (mul_pos (hpos _ hr) (hpos _ ht)),abs_sub_comm t r,← mul_div_assoc,
      le_div_iff₀ (mul_pos (hpos _ hr) (hpos _ ht))]
    have hprod : (5+3*r)*(5+3*t) ≤ 8*8 := mul_le_mul (by linarith [hr.2]) (by linarith [ht.2])
      (hpos _ ht).le (by norm_num)
    nlinarith [mul_nonneg (abs_nonneg (r-t)) (sub_nonneg.mpr hprod),abs_nonneg (r-t)]
  refine ⟨hm,(Measure.absolutelyContinuous_of_le_smul (real_chart_domination (K := 6) hm hmap hdist)).trans ?_⟩
  exact Measure.absolutelyContinuous_smul (by norm_num : (2:ℝ≥0∞)⁻¹ ≠ 0)

theorem commonHeight_cos_law : QuasiMeasurePreserving (fun t : AngularCircle => commonHeight (Angle.cos t)) angleLaw heightLaw := by
  have H := quasiMeasurePreserving_cos_angle.restrict (s := (univ : Set AngularCircle)) (t := Icc (-1:ℝ) 1)
    (fun t _ => by
      change -1 ≤ Angle.cos t ∧ Angle.cos t ≤ 1
      let a : Angle := t
      change -1 ≤ a.cos ∧ a.cos ≤ 1
      rw [← Angle.coe_toReal a]; exact ⟨neg_one_le_cos _,cos_le_one _⟩)
  rw [Measure.restrict_univ] at H
  exact commonHeight_nonsingular.comp H

/-- Independent angular directions give a nonsingular joint law for the
height of their other common neighbor and the first direction. -/
theorem commonNeighbor_height_law : QuasiMeasurePreserving
    (fun p : AngularCircle × AngularCircle => (((commonNeighbor p.1 p.2:Space) 2),p.1))
    (angleLaw.prod angleLaw) (heightLaw.prod angleLaw) := by
  have H := (measurePreserving_prod_sub angleLaw angleLaw)
  let f (t : AngularCircle) := commonHeight (Angle.cos t)
  have hc : QuasiMeasurePreserving (Prod.map f (id : AngularCircle → AngularCircle))
      (angleLaw.prod angleLaw) (heightLaw.prod angleLaw) := by
    refine ⟨commonHeight_cos_law.measurable.prodMap measurable_id,?_⟩
    rw [← Measure.map_prod_map _ _ commonHeight_cos_law.measurable measurable_id,Measure.map_id]
    exact commonHeight_cos_law.absolutelyContinuous.prod Measure.AbsolutelyContinuous.rfl
  have L := hc.comp (measurePreserving_swap.comp H).quasiMeasurePreserving
  simp only [commonHeight_eq]
  convert! L using 1

end Lemmata.ThreeSpaceNine
