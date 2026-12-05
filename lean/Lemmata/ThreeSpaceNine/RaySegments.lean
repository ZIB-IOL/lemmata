module

public import Lemmata.ThreeSpaceNine.RadialRigidity
public import Lemmata.ThreeSpaceNine.SlopeInteractions
public import Mathlib.Topology.MetricSpace.Thickening

@[expose] public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring Real Set MeasureTheory MeasureTheory.Measure Metric Filter Asymptotics
open scoped ENNReal NNReal Topology

/-- Patch the radial translation estimate along every segment in an open
coordinate domain. Compact subdomains suffice for the interaction estimates. -/
theorem ae_radial_segment {A C U : Set (ℝ × ℝ)} {E : Set ℝ} (hA : MeasurableSet A)
    (hC : MeasurableSet C) (hE : MeasurableSet E) (ho : IsOpen U)
    (hbin : ∀ᵐ x ∂(volume : Measure (ℝ × ℝ)), x ∈ U → x.1 ∈ E → x ∈ A ∨ x ∈ C)
    (hsmall : ∀ D, IsCompact D → D ⊆ U →
      (fun r => (volume.prod volume).real (pairWindow A C D r)) =o[𝓝[>] (0:ℝ)] (fun r => r^3))
    {τ : ℝ} (hτ : 0 < τ) :
    ∀ᵐ x ∂(volume : Measure (ℝ × ℝ)), (∀ t ∈ Icc 0 τ, radialShift t x ∈ U) →
      x.1 ∈ E → (x ∈ A ↔ radialShift τ x ∈ A) := by
  let S := {x : ℝ × ℝ | (∀ t ∈ Icc 0 τ, radialShift t x ∈ U) ∧ x.1 ∈ E ∧
    ¬ (x ∈ A ↔ radialShift τ x ∈ A)}
  suffices hh : volume S = 0 by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hh] with x hx h1 h2
    exact Classical.byContradiction fun h => hx ⟨h1,h2,h⟩
  apply measure_null_of_locally_null
  intro x hx
  let P := (fun t => radialShift t x) '' Icc 0 τ
  have hc : IsCompact P := isCompact_Icc.image (by unfold radialShift; fun_prop)
  have hpu : P ⊆ U := image_subset_iff.mpr hx.1
  obtain ⟨r,hr,hru⟩ := hc.exists_cthickening_subset_open ho hpu
  let D := cthickening r P
  let K := thickening (r/2) P
  let B := ball x (r/2)
  have hd : IsCompact D := hc.cthickening
  have hbuf (y) (hy : y ∈ K) : closedBall y (r/2) ⊆ D := by
    obtain ⟨z,hz,hyz⟩ := mem_thickening_iff.mp hy
    intro w hw
    apply mem_cthickening_of_dist_le w z r P hz
    exact (dist_triangle w y z).trans (by linarith [mem_closedBall.mp hw])
  have hpath (y) (hy : y ∈ B) (t) (ht : t ∈ Icc 0 τ) : radialShift t y ∈ K := by
    apply mem_thickening_iff.mpr
    refine ⟨radialShift t x,mem_image_of_mem _ ht,?_⟩
    simpa [radialShift,Prod.dist_eq] using (mem_ball.mp hy)
  have H := radial_jump_zero hτ (half_pos hr) hA hC hE hd.measurableSet
    isOpen_thickening.measurableSet hd.measure_lt_top.ne hbuf hpath
    (hbin.mono fun _ h hD => h (hru hD)) (hsmall D hd hru)
  refine ⟨B ∩ S,inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x (half_pos hr))) self_mem_nhdsWithin,?_⟩
  exact measure_mono_null (fun y hy => ⟨hy.1,hy.2.2⟩ : B ∩ S ⊆ jumpSet A E B τ) H

private theorem compact_slope_window (p : ℂ) {A C Ω : Set ℂ} (hA : MeasurableSet A)
    (hC : MeasurableSet C) (hΩ : IsOpen Ω) (hf : volume Ω ≠ ⊤)
    (hsmall : (fun r => (volume.prod volume).real (pairWindow A C Ω r)) =o[𝓝[>] (0:ℝ)] (fun r => r^3))
    (D : Set (ℝ × ℝ)) (hd : IsCompact D)
    (hsub : D ⊆ {x | slopePoint p x.1 x.2 ∈ Ω ∧ x.2 ≠ 0}) :
    let T := Function.uncurry (slopePoint p)
    (fun r => (volume.prod volume).real (pairWindow (T ⁻¹' A) (T ⁻¹' C) D r)) =o[𝓝[>] (0:ℝ)] (fun r => r^3) := by
  rcases D.eq_empty_or_nonempty with rfl | hne
  · simp [pairWindow]
  obtain ⟨z,hz,hmin⟩ := hd.exists_isMinOn hne (f := fun x => |x.2|) (by fun_prop)
  obtain ⟨R,hR,hr⟩ := hd.isBounded.subset_ball_lt 0 0
  apply slope_pairWindow_littleO p hd.measurableSet hΩ.measurableSet hf hA hC
    (fun x hx => (hsub hx).1) hR.le (abs_pos.mpr (hsub hz).2) _ hsmall
  intro x hx
  have H := mem_ball.mp (hr hx)
  simp only [Prod.dist_eq,Prod.fst_zero,Prod.snd_zero,Real.dist_eq,sub_zero,max_lt_iff] at H
  exact ⟨H.1.le,H.2.le,hmin hx⟩

private theorem segment_in_slope_domain {p : ℂ} {Ω : Set ℂ} (hΩ : Convex ℝ Ω)
    {x : ℝ × ℝ} {τ : ℝ} (hτ : 0 < τ) (hx : slopePoint p x.1 x.2 ∈ Ω)
    (hy : slopePoint p x.1 (x.2+τ) ∈ Ω) (hs : 0 < x.2*(x.2+τ)) :
    ∀ t ∈ Icc 0 τ, slopePoint p x.1 (x.2+t) ∈ Ω ∧ x.2+t ≠ 0 := by
  intro t ht
  have ha : 0 ≤ t/τ := div_nonneg ht.1 hτ.le
  have hb : 0 ≤ 1-t/τ := sub_nonneg.mpr ((div_le_one hτ).mpr ht.2)
  have H := hΩ hx hy hb ha (by ring)
  have he : (1-t/τ) • slopePoint p x.1 x.2 + (t/τ) • slopePoint p x.1 (x.2+τ) =
      slopePoint p x.1 (x.2+t) := by
    apply Complex.ext <;> simp [slopePoint,Complex.real_smul] <;> field_simp <;> ring
  refine ⟨he ▸ H,?_⟩
  rcases mul_pos_iff.mp hs with ⟨h,_⟩ | ⟨_,h⟩ <;> rcases ht with ⟨h1,h2⟩ <;> linarith

/-- Inside an open convex window, the eligible binary rays have no radial
jumps across a fixed positive displacement on either side of their pole. -/
theorem ae_fixed_ray_shift (p : ℂ) {A C Ω : Set ℂ} {E : Set ℝ} (hA : MeasurableSet A)
    (hC : MeasurableSet C) (hE : MeasurableSet E) (hΩ : IsOpen Ω) (hconv : Convex ℝ Ω)
    (hf : volume Ω ≠ ⊤) (hbin : ∀ᵐ x ∂(volume : Measure (ℝ × ℝ)), slopePoint p x.1 x.2 ∈ Ω →
      x.1 ∈ E → slopePoint p x.1 x.2 ∈ A ∨ slopePoint p x.1 x.2 ∈ C)
    (hsmall : (fun r => (volume.prod volume).real (pairWindow A C Ω r)) =o[𝓝[>] (0:ℝ)] (fun r => r^3))
    {τ : ℝ} (hτ : 0 < τ) :
    ∀ᵐ x ∂(volume : Measure (ℝ × ℝ)), x.1 ∈ E → slopePoint p x.1 x.2 ∈ Ω →
      slopePoint p x.1 (x.2+τ) ∈ Ω → 0 < x.2*(x.2+τ) →
      (slopePoint p x.1 x.2 ∈ A ↔ slopePoint p x.1 (x.2+τ) ∈ A) := by
  let T := Function.uncurry (slopePoint p)
  let U := T ⁻¹' Ω ∩ {x : ℝ × ℝ | x.2 ≠ 0}
  have ho : IsOpen U := (hΩ.preimage (continuous_slopePoint p)).inter
    (isOpen_ne_fun continuous_snd continuous_const)
  have H := ae_radial_segment ((continuous_slopePoint p).measurable hA)
    ((continuous_slopePoint p).measurable hC) hE ho (hbin.mono fun _ h hx => h hx.1)
    (compact_slope_window p hA hC hΩ hf hsmall) hτ
  exact H.mono fun _ h hs hx hy hpos => h (segment_in_slope_domain hconv hτ hx hy hpos) hs

end Lemmata.ThreeSpaceNine
