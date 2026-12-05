module

public import Lemmata.ThreeSpaceNine.SquareTraceStates
public import Lemmata.ThreeSpaceNine.AngularStrips

@[expose] public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring Real Metric Filter Set MeasureTheory
open scoped RealInnerProductSpace Topology

/-- On the neighbor circle a tangent direction tests the sign of a cosine. -/
theorem tangent_azimuth (V : FrameGroup) (w : UnitSphere)
    (ht : ⟪(rotate V northPole:Space),(w:Space)⟫ = 0) :
    ∃ a : AngularCircle, ∀ t, ⟪(rotate V (neighborCircle t):Space),(w:Space)⟫ =
      sqrt (1-(1/2:ℝ)^2) * Angle.cos (t-a) := by
  let q := rotate V⁻¹ w
  have he : rotate V q = w := by change rotate V (rotate V⁻¹ w) = w; rw [← rotate_mul,mul_inv_cancel]; rfl
  have h (u : UnitSphere) : ⟪(rotate V u:Space),(w:Space)⟫ = ⟪(u:Space),(q:Space)⟫ := by
    rw [← he]; exact Unitary.inner_map_map V _ _
  have hh : (q:Space) 2 = 0 := by rwa [h,inner_north] at ht
  refine ⟨longitude q,fun t => ?_⟩
  rw [h,← latitude_height_longitude q,hh,PiLp.inner_apply,Fin.sum_univ_three]
  change sqrt (1-0^2)*Angle.cos (longitude q) * (sqrt (1-(1/2:ℝ)^2)*Angle.cos t) +
    sqrt (1-0^2)*Angle.sin (longitude q) * (sqrt (1-(1/2:ℝ)^2)*Angle.sin t) + 0*(1/2) = _
  have hc (a b : Angle) : Angle.cos (a-b) = Angle.cos a * Angle.cos b + Angle.sin a * Angle.sin b := by
    rw [sub_eq_add_neg,Angle.cos_add,Angle.cos_neg,Angle.sin_neg]; ring
  let u : Angle := t
  let v : Angle := longitude q
  change sqrt (1-0^2)*Angle.cos v * (sqrt (1-(1/2:ℝ)^2)*Angle.cos u) +
    sqrt (1-0^2)*Angle.sin v * (sqrt (1-(1/2:ℝ)^2)*Angle.sin u) + 0*(1/2) = sqrt (1-(1/2:ℝ)^2)*Angle.cos (u-v)
  rw [hc]
  norm_num
  ring

def signSide (a t : AngularCircle) (above : Bool) : Prop :=
  if above then Angle.cos (t-a) < 0 else 0 < Angle.cos (t-a)

theorem measurable_signSide (a : AngularCircle) (s : Bool) : MeasurableSet {t | signSide a t s} := by
  have hc : Continuous (fun t : AngularCircle => Angle.cos (t-a)) := Angle.continuous_cos.comp (continuous_id.sub continuous_const)
  cases s
  · exact isOpen_lt continuous_const hc |>.measurableSet
  · exact isOpen_lt hc continuous_const |>.measurableSet

/-- The two endpoint colors of each edge are excluded in the half-strip
determined by the limiting tangent of that edge. -/
structure SquareStrips (C : SpherePalette 5) (V : FrameGroup) where
  azimuth : Fin 4 → AngularCircle
  excludes : ∀ j s t, signSide (azimuth j) t s → ∀ᶠ u in 𝓝 (rotate V (neighborCircle t)),
    (if s then 1/2 < axisHeight (rotate V northPole) u else axisHeight (rotate V northPole) u < 1/2) →
    ∀ i ∈ squareEdge j, u ∉ C.carrier i

end Lemmata.ThreeSpaceNine
