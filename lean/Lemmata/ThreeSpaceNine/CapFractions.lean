module

public import Lemmata.ThreeSpaceNine.SymmetricPairs
public import Lemmata.ThreeSpaceNine.SurfaceCaps

@[expose] public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring Real Set MeasureTheory MeasureTheory.Measure Metric Filter
open scoped ENNReal NNReal RealInnerProductSpace Topology

private theorem frame_dist_left (U V W : FrameGroup) : dist (W*U) (W*V) = dist U V := by
  have le (a b c : FrameGroup) : dist (c*a) (c*b) ≤ dist a b := by
    change dist (c.val*a.val) (c.val*b.val) ≤ dist a.val b.val
    rw [dist_eq_norm,dist_eq_norm,← mul_sub]
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro x
    simpa only [mul_apply_eq_comp,Function.comp_apply,Unitary.norm_map] using (a.val-b.val).le_opNorm x
  exact le_antisymm (le _ _ _) (by simpa only [← mul_assoc,inv_mul_cancel,one_mul] using le (W*U) (W*V) W⁻¹)

private theorem axial_displacement_sq (t : AngularCircle) (x : Space) :
    ‖axialMap t x-x‖^2 = (2-2*Angle.cos t)*((x 0)^2+(x 1)^2) := by
  rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three]
  change ((Angle.cos t*x 0-Angle.sin t*x 1)-x 0)^2+((Angle.sin t*x 0+Angle.cos t*x 1)-x 1)^2+
    (x 2-x 2)^2=_
  linear_combination ((x 0)^2+(x 1)^2)*Angle.cos_sq_add_sin_sq t

private theorem axial_frame_norm (t : AngularCircle) : dist (axialFrame t) 1 ≤ sqrt (2-2*Angle.cos t) := by
  change dist (axialFrame t).val ((1:FrameGroup).val) ≤ _
  rw [dist_eq_norm]
  apply ContinuousLinearMap.opNorm_le_bound _ (sqrt_nonneg _)
  intro x
  change ‖axialMap t x-x‖ ≤ _
  have hn : 0 ≤ 2-2*Angle.cos t := by
    have H : Angle.cos t ≤ 1 := by
      rw [← Angle.coe_toReal t, Angle.cos_coe]
      exact Real.cos_le_one _
    linarith
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (sqrt_nonneg _) (norm_nonneg _))).mp
  rw [axial_displacement_sq,mul_pow,Real.sq_sqrt hn,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three]
  exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (x 2)]) hn

/-- Two unit vectors are joined by a frame whose operator-norm displacement
from the identity is at most their chord distance. -/
theorem exists_small_frame (x y : UnitSphere) : ∃ V : FrameGroup, rotate V x = y ∧ dist V 1 ≤ dist x y := by
  let c := ⟪(x:Space),(y:Space)⟫
  have hc : c ∈ Icc (-1:ℝ) 1 := by
    have H := abs_real_inner_le_norm (x:Space) (y:Space)
    change -1 ≤ ⟪(x:Space),(y:Space)⟫ ∧ ⟪(x:Space),(y:Space)⟫ ≤ 1
    simpa only [mem_sphere_zero_iff_norm.mp x.prop,mem_sphere_zero_iff_norm.mp y.prop,mul_one,abs_le] using H
  let t : AngularCircle := (Real.arccos c : ℝ)
  have he : Angle.cos t = c := Real.cos_arccos hc.1 hc.2
  let a : UnitSphere := ⟨latitude 0 0,latitude_mem (by norm_num) _⟩
  let b := rotate (axialFrame t) a
  have ha : (a:Space) = latitude 0 0 := rfl
  have hb : (b:Space) = latitude 0 t := by
    change axialMap t (latitude 0 0) = _; rw [axial_latitude,zero_add]
  have hin : ⟪(a:Space),(b:Space)⟫ = c := by
    rw [ha,hb,inner_latitudes]
    simp [latitudeRadius]
    exact (Angle.cos_neg t).trans he
  obtain ⟨U,hx,hy⟩ := exists_frame_of_pair_inner hin
  refine ⟨U*axialFrame t*U⁻¹,?_,?_⟩
  · rw [← hx,← rotate_mul,mul_assoc,mul_assoc,inv_mul_cancel,mul_one,rotate_mul]; exact hy
  · have H : dist (U*axialFrame t*U⁻¹) 1 = dist (axialFrame t) 1 := by
      rw [← frame_dist_right _ _ U,mul_assoc,inv_mul_cancel,mul_one,one_mul]
      simpa only [mul_one] using frame_dist_left (axialFrame t) 1 U
    rw [H]
    apply (axial_frame_norm t).trans
    rw [he,show 2-2*c = (dist x y)^2 from (sphere_dist_sq x y).symm,Real.sqrt_sq dist_nonneg]

private theorem frame_ball_measure (V : FrameGroup) (r : ℝ) :
    frameLaw.real (closedBall V r) = frameLaw.real (closedBall 1 r) := by
  have he : (fun U : FrameGroup => U*V) ⁻¹' closedBall V r = closedBall 1 r := by
    ext U
    change dist (U*V) V ≤ r ↔ dist U 1 ≤ r
    rw [← frame_dist_right U 1 V,one_mul]
  rw [measureReal_def,measureReal_def,← he,measure_preimage_mul_right]

/-- Haar mass of a doubled operator-norm ball grows by a fixed factor.
Normalize the ball in the ambient finite-dimensional space of operators and
use a fixed finite cover of that ball. -/
theorem frame_doubling_bound : ∃ K : ℝ, 0 < K ∧ ∀ r > 0,
    frameLaw.real (closedBall (1 : FrameGroup) (2*r)) ≤ K*frameLaw.real (closedBall 1 r) := by
  classical
  obtain ⟨S,_,hS,hcover⟩ := finite_cover_balls_of_compact (isCompact_closedBall (0 : Space →L[ℝ] Space) 2)
    (by norm_num : (0:ℝ) < 1/2)
  let F := hS.toFinset
  refine ⟨F.card+1,by positivity,?_⟩
  intro r hr
  let normed (U : FrameGroup) : (Space →L[ℝ] Space) := r⁻¹ • (U.val-1)
  let B := closedBall (1 : FrameGroup) (2*r)
  let Q (a : (Space →L[ℝ] Space)) := B ∩ normed ⁻¹' ball a (1/2)
  have hcov : B ⊆ ⋃ a ∈ F, Q a := by
    intro U hU
    have hu : normed U ∈ closedBall (0 : Space →L[ℝ] Space) 2 := by
      rw [mem_closedBall,dist_zero_right]
      change ‖r⁻¹ • (U.val-1)‖ ≤ 2
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr)]
      have H : ‖U.val-1‖ ≤ 2*r := by change dist U.val (1:FrameGroup).val ≤ _ at hU; rwa [dist_eq_norm] at hU
      calc r⁻¹*‖U.val-1‖ ≤ r⁻¹*(2*r) := mul_le_mul_of_nonneg_left H (inv_nonneg.mpr hr.le)
           _ = _ := by field_simp
    obtain ⟨a,hs⟩ := mem_iUnion.mp (hcover hu)
    obtain ⟨ha,hua⟩ := mem_iUnion.mp hs
    exact mem_iUnion.mpr ⟨a,mem_iUnion.mpr ⟨hS.mem_toFinset.mpr ha,hU,hua⟩⟩
  have hbound (a : (Space →L[ℝ] Space)) : frameLaw.real (Q a) ≤ frameLaw.real (closedBall 1 r) := by
    rcases (Q a).eq_empty_or_nonempty with h | ⟨V,hV⟩
    · simp [h]
    rw [← frame_ball_measure V]
    apply measureReal_mono _ (measure_ne_top _ _)
    intro U hU
    have hdist : dist (normed U) (normed V) < 1 := by
      have hu : dist (normed U) a < 1/2 := hU.2
      have hv : dist (normed V) a < 1/2 := hV.2
      linarith [dist_triangle_right (normed U) (normed V) a]
    have he : dist (normed U) (normed V) = r⁻¹*dist U V := by
      change dist (r⁻¹ • (U.val-1)) (r⁻¹ • (V.val-1)) = r⁻¹ * dist U.val V.val
      calc
        _ = ‖r⁻¹‖ * dist (U.val-1) (V.val-1) := dist_smul₀ r⁻¹ (U.val-1) (V.val-1)
        _ = _ := by rw [Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),dist_sub_right]
    rw [he,← div_eq_inv_mul,div_lt_one hr] at hdist
    exact hdist.le
  calc
    _ ≤ frameLaw.real (⋃ a ∈ F, Q a) := measureReal_mono hcov (measure_ne_top _ _)
    _ ≤ ∑ a ∈ F, frameLaw.real (Q a) := measureReal_biUnion_finset_le ..
    _ ≤ ∑ _a ∈ F, frameLaw.real (closedBall 1 r) := Finset.sum_le_sum fun a _ => hbound a
    _ ≤ _ := by simp [add_mul,nsmul_eq_mul]

private theorem orbit_displacement (U : FrameGroup) (x : UnitSphere) :
    dist (rotate U x) x ≤ dist U 1 := by
  change dist (U.val (x:Space)) (x:Space) ≤ dist U.val (1:FrameGroup).val
  rw [dist_eq_norm,dist_eq_norm]
  have H := (U.val - (1:FrameGroup).val).le_opNorm (x:Space)
  rw [mem_sphere_zero_iff_norm.mp x.prop,mul_one] at H
  exact H

private theorem nearby_frame_mass (A : Set UnitSphere) (x y : UnitSphere) {r : ℝ} (hy : dist y x ≤ r) :
    frameLaw (((fun U => rotate U x) ⁻¹' A) ∩ closedBall 1 r) ≤
      frameLaw (((fun U => rotate U y) ⁻¹' A) ∩ closedBall 1 (2*r)) := by
  obtain ⟨R,hR,hd⟩ := exists_small_frame y x
  rw [← measure_preimage_mul_right frameLaw R (((fun U => rotate U y) ⁻¹' A) ∩ closedBall 1 (2*r))]
  apply measure_mono
  intro U hU
  refine ⟨?_,?_⟩
  · change rotate (U*R) y ∈ A
    rw [rotate_mul,hR]
    exact hU.1
  · have H : dist (U*R) R = dist U 1 := by simpa only [one_mul] using frame_dist_right U 1 R
    have hu : dist U 1 ≤ r := hU.2
    change dist (U*R) 1 ≤ 2*r
    linarith [dist_triangle (U*R) R 1]

private theorem averaged_frame_mass {A : Set UnitSphere} (hA : MeasurableSet A) (x : UnitSphere) (r : ℝ) :
    frameLaw (((fun U => rotate U x) ⁻¹' A) ∩ closedBall 1 r) * surface (closedBall x r) ≤
      frameLaw (closedBall 1 (2*r)) * surface A := by
  let S := closedBall (1:FrameGroup) (2*r) ×ˢ A
  let f (p : FrameGroup × UnitSphere) := (p.1,rotate p.1 p.2)
  have hf : MeasurePreserving f (frameLaw.prod surface) (frameLaw.prod surface) :=
    (MeasurePreserving.id frameLaw).skew_product continuous_rotate.measurable
      (.of_forall fun U => (measurePreserving_rotate U).map_eq)
  have hS : MeasurableSet S := measurableSet_closedBall.prod hA
  rw [← Measure.prod_prod (μ := frameLaw) (ν := surface) (closedBall 1 (2*r)) A,← hf.measure_preimage hS.nullMeasurableSet,
    Measure.prod_apply_symm (hf.measurable hS),← lintegral_indicator_const measurableSet_closedBall]
  apply lintegral_mono
  intro y
  by_cases hy : y ∈ closedBall x r
  · rw [indicator_of_mem hy]
    exact (nearby_frame_mass A x y hy).trans (measure_mono fun U hU => ⟨hU.2,hU.1⟩)
  · simp [indicator_of_notMem hy]

/-- At every center, the mass assigned by a small Haar rotation is bounded
by a fixed multiple of the area fraction in the corresponding chord cap. -/
theorem frameFraction_cap_bound : ∃ K : ℝ, 0 < K ∧ ∀ {A : Set UnitSphere}, MeasurableSet A →
    ∀ x : UnitSphere, ∀ {r : ℝ}, 0 < r → r < 2 →
      r^2 * frameFraction A r x ≤ K * surface.real (A ∩ closedBall x r) := by
  obtain ⟨K,hK,hd⟩ := frame_doubling_bound
  refine ⟨4*K,by positivity,?_⟩
  intro A hA x r hr hr'
  let B := closedBall (1:FrameGroup) r
  let D := A ∩ closedBall x r
  have he : ((fun U => rotate U x) ⁻¹' D) ∩ B = ((fun U => rotate U x) ⁻¹' A) ∩ B := by
    ext U
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,(orbit_displacement U x).trans h.2⟩,h.2⟩⟩
  have H := averaged_frame_mass (A := D) (hA.inter measurableSet_closedBall) x r
  change frameLaw (((fun U => rotate U x) ⁻¹' D) ∩ B) * surface (closedBall x r) ≤ _ at H
  rw [he,surface_closedBall x hr.le hr'] at H
  have H' := ENNReal.toReal_mono (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)) H
  rw [ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)] at H'
  have hb : 0 < frameLaw.real B := ENNReal.toReal_pos (measure_closedBall_pos frameLaw 1 hr).ne' (measure_ne_top _ _)
  have hle := H'.trans (mul_le_mul_of_nonneg_right (hd r hr) (measureReal_nonneg (μ := surface) (s := D)))
  unfold frameFraction
  rw [← mul_div_assoc,div_le_iff₀ hb]
  change frameLaw.real _ * (r^2/4) ≤ K * frameLaw.real B * surface.real D at hle
  nlinarith only [hle]

end Lemmata.ThreeSpaceNine
