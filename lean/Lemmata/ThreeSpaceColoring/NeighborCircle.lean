module

public import Lemmata.ThreeSpaceColoring.NeighborAngle
public import Mathlib.Dynamics.Ergodic.AddCircleAdd
public import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! # The obstruction to two colors on the circle of unit neighbors -/

public section

namespace Lemmata.ThreeSpaceColoring

open MeasureTheory Set Real Filter

abbrev AngularCircle := AddCircle (2 * Real.pi)

instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- Two neighbor steps generate an ergodic rotation on the angular circle. -/
theorem ergodic_double_neighbor_step :
    Ergodic (fun x : AngularCircle => x + (neighborAngle + neighborAngle : ℝ)) := by
  apply AddCircle.ergodic_add_right.mpr
  apply AddCircle.denseRange_zsmul_iff.mp
  apply AddCircle.denseRange_zsmul_coe_iff.mpr
  convert irrational_neighborAngle_div_pi using 1
  ring

/-- Even after discarding a null set there is no measurable choice of two
alternating labels for a unit step on the neighbor circle. -/
theorem no_alternating_neighbor_set {A : Set AngularCircle} (hA : NullMeasurableSet A volume) :
    ¬ (∀ᵐ x ∂volume, (x + (neighborAngle : AngularCircle) ∈ A ↔ x ∉ A)) := by
  intro halt
  let a : AngularCircle := neighborAngle
  have shift {P : AngularCircle → Prop} (hp : ∀ᵐ x ∂volume, P x) :
      ∀ᵐ x ∂volume, P (x+a) := (eventually_add_right_iff volume a).mpr hp
  have hinv : (fun x : AngularCircle => x + (neighborAngle + neighborAngle : ℝ)) ⁻¹' A =ᵐ[volume] A := by
    filter_upwards [halt, shift halt] with x hx hx'
    change (x + ((neighborAngle + neighborAngle : ℝ) : AngularCircle) ∈ A) = (x ∈ A)
    rw [AddCircle.coe_add, ← add_assoc]
    exact propext (by change (x+a+a ∈ A) ↔ x ∈ A; tauto)
  rcases ergodic_double_neighbor_step.ae_mem_or_ae_notMem hA hinv with h | h
  · obtain ⟨x, hx, hx', he⟩ := (h.and ((shift h).and halt)).exists
    exact (he.mp hx') hx
  · obtain ⟨x, hx, hx', he⟩ := (h.and ((shift h).and halt)).exists
    exact hx' (he.mpr hx)

/-- If two measurable sets cover almost the whole circle, some unit step has
both endpoints in the same set. -/
theorem neighbor_circle_monochromatic {A B : Set AngularCircle} (hA : NullMeasurableSet A volume)
    (hc : ∀ᵐ x ∂volume, x ∈ A ∨ x ∈ B) :
    ∃ x : AngularCircle, (x ∈ A ∧ x+(neighborAngle : AngularCircle) ∈ A) ∨
      (x ∈ B ∧ x+(neighborAngle : AngularCircle) ∈ B) := by
  by_contra! h
  apply no_alternating_neighbor_set hA
  filter_upwards [hc, (eventually_add_right_iff volume (neighborAngle : AngularCircle)).mpr hc] with x hx hx'
  specialize h x
  tauto

end Lemmata.ThreeSpaceColoring
