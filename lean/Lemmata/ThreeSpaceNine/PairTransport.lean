module

public import Lemmata.ThreeSpaceNine.CommonHeight
public import Lemmata.ThreeSpaceNine.SplitPatterns

@[expose] public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring Real Metric Filter Set MeasureTheory MeasureTheory.Measure
open scoped ENNReal RealInnerProductSpace Topology

private noncomputable abbrev pairScale (n : ℕ) : ℝ := 1/((n:ℝ)+1)
private theorem pairScale_pos (n : ℕ) : 0 < pairScale n := by unfold pairScale; positivity

private theorem ae_commonNeighbor_chart (V : FrameGroup) :
    ∀ᵐ q ∂angleLaw.prod angleLaw, let h := ((commonNeighbor q.1 q.2 : Space) 2)
      ∃ (n : ℕ) (s : Bool), RegularHeights (pairScale n) 0 ((h,1/2),q.1) ∧
        fanPoint (pairScale_pos n) s V (1/2) (h,q.1) = rotate V (commonNeighbor q.1 q.2) := by
  have H := commonNeighbor_height_law.ae ((measurePreserving_fst (μ := heightLaw) (ν := angleLaw)).quasiMeasurePreserving.ae
    (heightLaw_interior.and (ae_nontangent (1/2))))
  filter_upwards [H] with q h
  let u := commonNeighbor q.1 q.2
  let v := neighborCircle q.1
  have hv : ((v:Space) 2) = 1/2 := rfl
  have hd : dist u v = 1 := (dist_comm ..).trans (commonNeighbor_incident ..)
  obtain ⟨n,hn⟩ := regular_of_nontangent u v hd h.1 (by rw [hv]; constructor <;> norm_num) (by rw [hv]; exact h.2)
  obtain ⟨s,hs⟩ := realize_chart (pairScale_pos n) u v hd 0 (hn _)
  have he : rotate (axialFrame 0) u = u := by
    apply Subtype.ext; rw [axial_eq_latitude,add_zero,latitude_height_longitude]
  have ha := (hs V).1
  rw [he,hv,show longitude v = q.1 from longitude_neighbor _,add_zero] at ha
  exact ⟨n,s,by simpa only [hv] using hn q.1,ha⟩

/-- Common neighbors sampled using two independent angular directions have
a law absolutely continuous with respect to the spherical area measure. -/
theorem commonNeighbor_nonsingular (V : FrameGroup) :
    QuasiMeasurePreserving (fun q : AngularCircle × AngularCircle => rotate V (commonNeighbor q.1 q.2))
      (angleLaw.prod angleLaw) surface := by
  have hm : Continuous (fun q : AngularCircle × AngularCircle => rotate V (commonNeighbor q.1 q.2)) :=
    continuous_rotate.comp (continuous_const.prodMk continuous_commonNeighbor)
  refine ⟨hm.measurable,Measure.AbsolutelyContinuous.mk (fun E hE hz => ?_)⟩
  rw [Measure.map_apply hm.measurable hE]
  apply measure_eq_zero_iff_ae_notMem.mpr
  have H (n : ℕ) (s : Bool) := commonNeighbor_height_law.ae ((fanPoint_law (pairScale_pos n) s V (1/2)).quasiMeasurePreserving.ae
    (measure_eq_zero_iff_ae_notMem.mp hz))
  filter_upwards [ae_commonNeighbor_chart V,ae_all_iff.mpr (fun n => ae_all_iff.mpr (H n))] with q hq hall
  obtain ⟨n,s,_,he⟩ := hq
  change rotate V (commonNeighbor q.1 q.2) ∉ E
  rw [← he]
  exact hall n s

/-- A positive angular trace at the first direction excludes its color
at the second common neighbor of almost every angular pair. -/
theorem IsAngularTraceAt.commonNeighbor_exclusion {k : ℕ} {C : SpherePalette k} {V : FrameGroup}
    {T : AngularTrace k} (ht : IsAngularTraceAt C V T) (i : Fin k) :
    ∀ᵐ q ∂angleLaw.prod angleLaw, 0 < T.mass i q.1 → rotate V (commonNeighbor q.1 q.2) ∉ C.carrier i := by
  have H (n : ℕ) (s : Bool) := commonNeighbor_height_law.ae (ht.fan_exclusion i (pairScale_pos n) s)
  filter_upwards [ae_commonNeighbor_chart V,ae_all_iff.mpr (fun n => ae_all_iff.mpr (H n))] with q hq hall hpos hmem
  obtain ⟨n,s,hreg,he⟩ := hq
  exact hpos.ne' (hall n s hreg (he ▸ hmem))

/-- The two pure diagonals exhaust four colors, forcing their second common
neighbor into the fifth class for almost every such pair of directions. -/
theorem SquareTraces.commonNeighbor_fifth {C V} (D : SquareTraces C V) :
    ∀ᵐ q ∂angleLaw.prod angleLaw, D.state q.1 = 0 → D.state q.2 = 1 →
      rotate V (commonNeighbor q.1 q.2) ∈ C.carrier 4 := by
  have H : ∀ᵐ q ∂angleLaw.prod angleLaw, ∀ i ∈ angularPalette D.trace q.1,
      rotate V (commonNeighbor q.1 q.2) ∉ C.carrier i := by
    filter_upwards [ae_all_iff.mpr (fun j => ae_all_iff.mpr (D.isTrace j).commonNeighbor_exclusion)] with q h i hi
    obtain ⟨j,hj⟩ := (mem_angularPalette ..).mp hi
    exact h j i hj
  filter_upwards [H,measurePreserving_swap.quasiMeasurePreserving.ae H,(commonNeighbor_nonsingular V).ae C.cover,
    (measurePreserving_fst (μ := angleLaw) (ν := angleLaw)).quasiMeasurePreserving.ae D.states,
    (measurePreserving_snd (μ := angleLaw) (ν := angleLaw)).quasiMeasurePreserving.ae D.states] with q ha hb hc hs ht h₀ h₁
  rw [hs.1.mp h₀] at ha
  change ∀ i ∈ angularPalette D.trace q.2, rotate V (commonNeighbor q.2 q.1) ∉ C.carrier i at hb
  rw [ht.2.1.mp h₁,commonNeighbor_symm q.2 q.1] at hb
  obtain ⟨i,hi⟩ := hc
  fin_cases i
  · exact (ha 0 (by decide) hi).elim
  · exact (hb 1 (by decide) hi).elim
  · exact (ha 2 (by decide) hi).elim
  · exact (hb 3 (by decide) hi).elim
  · exact hi

noncomputable def SquareTraces.stateSupport {C V} (D : SquareTraces C V) (i : Fin 3) : Set AngularCircle :=
  (angleLaw.restrict {t | D.state t = i}).support

theorem SquareTraces.commonNeighbor_support {C V} (D : SquareTraces C V) {t s : AngularCircle}
    (ht : t ∈ D.stateSupport 0) (hs : s ∈ D.stateSupport 1) :
    rotate V (commonNeighbor t s) ∈ (surface.restrict (C.carrier 4)).support := by
  let A := (surface.restrict (C.carrier 4)).support
  let F (t s : AngularCircle) := rotate V (commonNeighbor t s)
  have hc : Continuous (Function.uncurry F) := continuous_rotate.comp (continuous_const.prodMk continuous_commonNeighbor)
  have hm (i : Fin 3) : MeasurableSet {t | D.state t = i} := measurableSet_eq_fun D.measurable_state measurable_const
  have ha : ∀ᵐ u ∂surface, u ∈ C.carrier 4 → u ∈ A :=
    (ae_restrict_iff' (C.measurable 4)).mp Measure.support_mem_ae
  have H := ae_ae_of_ae_prod (p := fun q : AngularCircle × AngularCircle =>
    D.state q.1 = 0 → D.state q.2 = 1 → F q.1 q.2 ∈ A)
    ((D.commonNeighbor_fifth.and ((commonNeighbor_nonsingular V).ae ha)).mono fun q h h₀ h₁ => h.2 (h.1 h₀ h₁))
  apply Measure.support_subset_of_isClosed (t := (fun x => F x s) ⁻¹' A)
    (Measure.isClosed_support.preimage (hc.comp (continuous_id.prodMk continuous_const))) _ ht
  apply (ae_restrict_iff' (hm 0)).mpr
  filter_upwards [H] with x hx h₀
  apply Measure.support_subset_of_isClosed (t := F x ⁻¹' A)
    (Measure.isClosed_support.preimage (hc.comp (continuous_const.prodMk continuous_id))) _ hs
  exact (ae_restrict_iff' (hm 1)).mpr (hx.mono fun y hy => hy h₀)

theorem commonNeighbor_antipodal (t : AngularCircle) : commonNeighbor t (t+(π:AngularCircle)) = northPole := by
  have hh := commonHeight_eq t (t+(π:AngularCircle))
  rw [add_sub_cancel_left] at hh
  change _ = 4/(5+3*cos π)-1 at hh
  rw [cos_pi] at hh
  have he := sphere_dist_sq northPole (commonNeighbor t (t+(π:AngularCircle)))
  rw [inner_north,hh] at he
  apply (dist_eq_zero.mp _).symm
  nlinarith [dist_nonneg (x := northPole) (y := commonNeighbor t (t+(π:AngularCircle)))]

end Lemmata.ThreeSpaceNine
