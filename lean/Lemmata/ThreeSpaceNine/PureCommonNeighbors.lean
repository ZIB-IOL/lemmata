module

public import Lemmata.ThreeSpaceNine.InverseFans
public import Lemmata.ThreeSpaceNine.CommonHeight

@[expose] public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring Real Metric Filter Set MeasureTheory MeasureTheory.Measure
open scoped ENNReal RealInnerProductSpace Topology

theorem regular_commonNeighbor {t s : AngularCircle} (h : Angle.cos (s-t) ∈ Ioo (-1:ℝ) 1) :
    ∃ ε > 0, fanRegular ε (commonNeighbor t s) := by
  let u := commonNeighbor t s
  let x := Angle.cos (s-t)
  have he : ((u:Space) 2) = 4/(5+3*x)-1 := commonHeight_eq t s
  have hp : 0 < 5+3*x := by linarith [h.1]
  have hl : 1/2 < 4/(5+3*x) := (lt_div_iff₀ hp).mpr (by linarith [h.2])
  have hr : 4/(5+3*x) < 2 := (div_lt_iff₀ hp).mpr (by linarith [h.1])
  have h₁ : -1/2 < ((u:Space) 2) := by linarith
  have h₂ : ((u:Space) 2) < 1 := by linarith
  have H := regular_of_nontangent u (neighborCircle t) ((dist_comm ..).trans (commonNeighbor_incident t s))
    (show ((u:Space) 2) ∈ Ioo (-1:ℝ) 1 from ⟨by linarith,h₂⟩) (show (1/2:ℝ) ∈ Ioo (-1:ℝ) 1 by constructor <;> norm_num)
    (show (((u:Space) 2)-(1/2:ℝ)/2)^2 ≠ 3/4*(1-(1/2:ℝ)^2) by
      nlinarith [mul_pos (sub_pos.mpr h₂) (show 0 < ((u:Space) 2)+1/2 by linarith)])
  obtain ⟨n,hn⟩ := H
  exact ⟨_,by positivity,hn 0⟩

private theorem inv_rotate_cancel (V : FrameGroup) (u : UnitSphere) :
    rotate V⁻¹ (rotate V u) = u := by rw [← rotate_mul,inv_mul_cancel]; rfl

/-- Two full-measure diagonal arcs force a neighborhood of their transverse
common neighbor to have only the fifth color up to a null set. -/
theorem SquareTraces.commonNeighbor_pure {C V} (D : SquareTraces C V) {t s : AngularCircle}
    (ht : t ∈ D.pureState false) (hs : s ∈ D.pureState true) (hreg : Angle.cos (s-t) ∈ Ioo (-1:ℝ) 1) :
    rotate V (commonNeighbor t s) ∈ essentialInterior surface (C.carrier 4) := by
  let u := commonNeighbor t s
  obtain ⟨ε,hε,hr⟩ := regular_commonNeighbor hreg
  obtain ⟨a,ha⟩ := exists_sourceAngle (u := u) ((dist_comm ..).trans (commonNeighbor_incident t s)) hε hr
  have hds : dist u (neighborCircle s) = 1 := by
    change dist (commonNeighbor t s) (neighborCircle s) = 1
    rw [commonNeighbor_symm,dist_comm,commonNeighbor_incident]
  obtain ⟨b,hb⟩ := exists_sourceAngle hds hε hr
  let W (z : UnitSphere) := rotate V⁻¹ z
  have hW : Continuous W := continuous_rotate.comp (continuous_const.prodMk continuous_id)
  have he : W (rotate V u) = u := inv_rotate_cancel V u
  have H (v : Bool) : ContinuousAt (fun z => sourceAngle ε v (sphericalCoordinates (W z))) (rotate V u) :=
    (continuous_sourceAngle hε v).continuousAt.comp
      ((continuousAt_sphericalCoordinates (u := W (rotate V u)) (by rw [he]; exact hr.1)).comp hW.continuousAt)
  let O := {z | fanRegular ε (W z) ∧ sourceAngle ε a (sphericalCoordinates (W z)) ∈ D.pureState false ∧
    sourceAngle ε b (sphericalCoordinates (W z)) ∈ D.pureState true}
  have hR : ∀ᶠ z in 𝓝 (rotate V u), fanRegular ε (W z) :=
    ((isOpen_fanRegular ε).preimage hW).mem_nhds (show fanRegular ε (W (rotate V u)) by rw [he]; exact hr)
  have hA : sourceAngle ε a (sphericalCoordinates (W (rotate V u))) ∈ D.pureState false := by rw [he,ha]; exact ht
  have hB : sourceAngle ε b (sphericalCoordinates (W (rotate V u))) ∈ D.pureState true := by rw [he,hb]; exact hs
  have hA' : ∀ᶠ z in 𝓝 (rotate V u), sourceAngle ε a (sphericalCoordinates (W z)) ∈ D.pureState false :=
    (H a) ((isOpen_essentialInterior ..).mem_nhds hA)
  have hB' : ∀ᶠ z in 𝓝 (rotate V u), sourceAngle ε b (sphericalCoordinates (W z)) ∈ D.pureState true :=
    (H b) ((isOpen_essentialInterior ..).mem_nhds hB)
  have hO : O ∈ 𝓝 (rotate V u) := hR.and (hA'.and hB')
  obtain ⟨T,hT,hTo,hTu⟩ := _root_.mem_nhds_iff.mp hO
  apply mem_essentialInterior_of_mem_open hTo hTu
  have Wlaw := (measurePreserving_rotate V⁻¹).quasiMeasurePreserving
  filter_upwards [Wlaw.ae (D.inverseFan_exclusion hε a false),Wlaw.ae (D.inverseFan_exclusion hε b true),C.cover]
    with z h₀ h₁ hcov hz
  obtain ⟨hr',ht',hs'⟩ := hT hz
  have h₀ := h₀ hr' ht'
  have h₁ := h₁ hr' hs'
  have he' : rotate V (W z) = z := by change rotate V (rotate V⁻¹ z) = z; rw [← rotate_mul,mul_inv_cancel]; rfl
  change ∀ i ∈ squareDiagonal false, rotate V (W z) ∉ C.carrier i at h₀
  change ∀ i ∈ squareDiagonal true, rotate V (W z) ∉ C.carrier i at h₁
  rw [he'] at h₀ h₁
  obtain ⟨i,hi⟩ := hcov
  fin_cases i
  · exact (h₀ 0 (by decide) hi).elim
  · exact (h₁ 1 (by decide) hi).elim
  · exact (h₀ 2 (by decide) hi).elim
  · exact (h₁ 3 (by decide) hi).elim
  · exact hi

end Lemmata.ThreeSpaceNine
