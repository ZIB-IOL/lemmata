module

public import Lemmata.ThreeSpaceNine.SurfaceCaps

@[expose] public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring Real Metric Filter Set MeasureTheory
open scoped ENNReal RealInnerProductSpace Topology

noncomputable def circleDot (t s : AngularCircle) : ℝ := (1+3*Angle.cos (t-s))/4

theorem inner_neighborCircle (t s : AngularCircle) :
    ⟪(neighborCircle t:Space),(neighborCircle s:Space)⟫ = circleDot t s := by
  change ⟪latitude (1/2) t,latitude (1/2) s⟫ = _
  rw [inner_latitudes]
  have hr : latitudeRadius (1/2)*latitudeRadius (1/2) = 3/4 := by
    rw [← sq,latitudeRadius,Real.sq_sqrt (by norm_num)]; norm_num
  rw [hr]; unfold circleDot; ring

theorem circleDot_symm (t s : AngularCircle) : circleDot t s = circleDot s t := by
  rw [← inner_neighborCircle,← inner_neighborCircle,real_inner_comm]

theorem circleDot_bounds (t s : AngularCircle) : circleDot t s ∈ Icc (-1/2:ℝ) 1 := by
  have H (a : Angle) : -1 ≤ Angle.cos a ∧ Angle.cos a ≤ 1 := by
    rw [← Angle.coe_toReal a]; exact ⟨neg_one_le_cos _,cos_le_one _⟩
  have h := H (t-s)
  change -1/2 ≤ (1+3*Angle.cos (t-s))/4 ∧ (1+3*Angle.cos (t-s))/4 ≤ 1
  constructor <;> linarith

theorem circleScale_pos (t s : AngularCircle) : 0 < 1+circleDot t s := by linarith [(circleDot_bounds t s).1]

private theorem inner_pole_neighbor (t : AngularCircle) : ⟪(northPole:Space),(neighborCircle t:Space)⟫ = 1/2 := by
  rw [inner_north]; rfl

private theorem circleSum_norm (t s : AngularCircle) :
    ‖(neighborCircle t:Space)+(neighborCircle s:Space)‖^2 = 2*(1+circleDot t s) := by
  rw [norm_add_sq_real,mem_sphere_zero_iff_norm.mp (neighborCircle t).prop,
    mem_sphere_zero_iff_norm.mp (neighborCircle s).prop,inner_neighborCircle]; ring

/-- The second common neighbor of two points on the neighbor circle of the north pole. -/
noncomputable def commonNeighbor (t s : AngularCircle) : UnitSphere :=
  ⟨(1+circleDot t s)⁻¹ • ((neighborCircle t:Space)+(neighborCircle s:Space)) - (northPole:Space),by
    rw [mem_sphere_zero_iff_norm,← sq_eq_sq₀ (norm_nonneg _) zero_le_one,norm_sub_sq_real,
      norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (circleScale_pos t s).le),mul_pow,circleSum_norm,
      real_inner_smul_left,inner_add_left,real_inner_comm (northPole:Space) (neighborCircle t:Space),
      real_inner_comm (northPole:Space) (neighborCircle s:Space),inner_pole_neighbor,inner_pole_neighbor,
      mem_sphere_zero_iff_norm.mp northPole.prop]
    field_simp [(circleScale_pos t s).ne']; ring⟩

theorem commonNeighbor_symm (t s : AngularCircle) : commonNeighbor t s = commonNeighbor s t := by
  apply Subtype.ext
  change (1+circleDot t s)⁻¹ • (_+_) - _ = (1+circleDot s t)⁻¹ • (_+_) - _
  rw [circleDot_symm t s,add_comm (neighborCircle t:Space)]

theorem commonNeighbor_incident (t s : AngularCircle) : dist (neighborCircle t) (commonNeighbor t s) = 1 := by
  have H := sphere_dist_sq (neighborCircle t) (commonNeighbor t s)
  have he : ⟪(neighborCircle t:Space),(commonNeighbor t s:Space)⟫ = 1/2 := by
    change ⟪(neighborCircle t:Space), _ • (_+_) - _⟫ = _
    rw [inner_sub_right,real_inner_smul_right,inner_add_right,real_inner_self_eq_norm_sq,
      mem_sphere_zero_iff_norm.mp (neighborCircle t).prop,inner_neighborCircle,
      real_inner_comm (northPole:Space),inner_pole_neighbor,one_pow,inv_mul_cancel₀ (circleScale_pos t s).ne']
    norm_num
  rw [he] at H
  nlinarith [dist_nonneg (x := neighborCircle t) (y := commonNeighbor t s)]

theorem commonNeighbor_height (t s : AngularCircle) :
    ((commonNeighbor t s:Space) 2) = (1+circleDot t s)⁻¹-1 := by
  rw [← inner_north]
  change ⟪(northPole:Space),_ • (_+_) - (northPole:Space)⟫ = _
  rw [inner_sub_right,real_inner_smul_right,inner_add_right,inner_pole_neighbor,inner_pole_neighbor,
    real_inner_self_eq_norm_sq,mem_sphere_zero_iff_norm.mp northPole.prop]
  ring

/-- Exact chord distance between common neighbors sharing the first direction. -/
theorem commonNeighbor_dist_sq (a b d : AngularCircle) :
    dist (commonNeighbor a b) (commonNeighbor a d)^2 =
      dist (neighborCircle b) (neighborCircle d)^2 / ((1+circleDot a b)*(1+circleDot a d)) := by
  let v (t : AngularCircle) : Space := neighborCircle t
  change dist ((1+circleDot a b)⁻¹ • (v a+v b) - (northPole:Space))
    ((1+circleDot a d)⁻¹ • (v a+v d) - (northPole:Space))^2 = _
  rw [dist_sub_right,dist_eq_norm,norm_sub_sq_real,norm_smul,norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (circleScale_pos a b).le),
    Real.norm_of_nonneg (inv_nonneg.mpr (circleScale_pos a d).le),mul_pow,mul_pow,
    circleSum_norm,circleSum_norm,real_inner_smul_left,real_inner_smul_right,
    inner_add_left,inner_add_right,inner_add_right,sphere_dist_sq]
  simp only [v,inner_neighborCircle,circleDot_symm b a]
  have he : circleDot a a = 1 := by change (1+3*Angle.cos (a-a))/4 = 1; rw [sub_self]; change (1+3*Real.cos 0)/4 = 1; norm_num
  rw [he]
  field_simp [(circleScale_pos a b).ne',(circleScale_pos a d).ne']
  ring

theorem longitude_neighbor (t : AngularCircle) : longitude (neighborCircle t) = t := by
  let a := longitude (neighborCircle t)
  have he : neighborCircle a = neighborCircle t := Subtype.ext (latitude_height_longitude (neighborCircle t))
  have H := inner_neighborCircle a t
  rw [he,real_inner_self_eq_norm_sq,mem_sphere_zero_iff_norm.mp (neighborCircle t).prop] at H
  have hc : Angle.cos (a-t) = Angle.cos (0:Angle) := by
    change 1^2 = (1+3*Angle.cos (a-t))/4 at H
    rw [Angle.cos_zero]; linarith
  have ht := Angle.cos_eq_iff_eq_or_eq_neg.mp hc
  change a = t
  apply sub_eq_zero.mp
  rcases ht with h | h
  · exact h
  · exact h.trans (neg_zero : -(0:Angle) = 0)

theorem continuous_circleDot : Continuous (Function.uncurry circleDot) :=
  ((continuous_const.add (continuous_const.mul (Angle.continuous_cos.comp (continuous_fst.sub continuous_snd)))).div_const _)

theorem continuous_commonNeighbor : Continuous (Function.uncurry commonNeighbor) := by
  have hc : Continuous (fun t : AngularCircle => (neighborCircle t:Space)) :=
    continuous_latitude.comp (continuous_const.prodMk continuous_id)
  apply Continuous.subtype_mk
  exact (((continuous_const.add continuous_circleDot).inv₀ (fun p => (circleScale_pos p.1 p.2).ne')).smul
    ((hc.comp continuous_fst).add (hc.comp continuous_snd))).sub continuous_const

end Lemmata.ThreeSpaceNine
