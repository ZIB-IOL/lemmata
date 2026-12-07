module

public import Lemmata.ThreeSpaceColorBounds.Spheres.Model
public import Lemmata.ThreeSpaceColoring.NeighborCircle

/-! The terminal circle of a regular simplex flag, in every dimension at least three.
The measure-theoretic argument is adapted from ThreeSpaceColoring/NeighborCircle. -/
@[expose] public section
namespace Lemmata.ThreeSpaceColorBounds.Spheres
open Lemmata.ThreeSpaceColoring MeasureTheory Set Real Filter

noncomputable def angle (j : ℕ) : ℝ := Real.arccos (height j)

theorem cos_angle {j : ℕ} (hj : 0 < j) : Real.cos (angle j) = height j := by
  have h := height_range hj
  exact Real.cos_arccos (by linarith [h.1]) h.2.le

/-- The unit chord makes an irrational multiple of π on the terminal circle. -/
theorem irrational_angle {j : ℕ} (hj : 2 ≤ j) : Irrational (angle j / Real.pi) := by
  rintro ⟨q, hq⟩
  have he : angle j = q * Real.pi := (div_eq_iff Real.pi_ne_zero).mp hq.symm
  have hv := niven ⟨q, he⟩ ⟨(1 / ((j : ℚ)+1) : ℚ), by rw [cos_angle (by omega)]; simp [height]⟩
  rw [cos_angle (by omega)] at hv
  have hh := (height_range (j := j) (by omega)).1
  have hl : height j < 1 / 2 := by
    change 1 / ((j : ℝ)+1) < 1 / 2
    have hhj : (2:ℝ) ≤ j := by exact_mod_cast hj
    exact one_div_lt_one_div_of_lt (by norm_num) (by linarith)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
  rcases hv with h|h|h|h|h <;> linarith

/-- Two neighbor steps generate an ergodic rotation on the angular circle. -/
theorem ergodic_double_step {j : ℕ} (hj : 2 ≤ j) :
    Ergodic (fun x : AngularCircle => x + (angle j + angle j : ℝ)) := by
  apply AddCircle.ergodic_add_right.mpr
  apply AddCircle.denseRange_zsmul_iff.mp
  apply AddCircle.denseRange_zsmul_coe_iff.mpr
  convert (irrational_angle hj) using 1
  ring

/-- Even after discarding a null set there is no measurable choice of two
alternating labels for a unit step on the neighbor circle. -/
theorem no_alternating {j : ℕ} (hj : 2 ≤ j) {A : Set AngularCircle} (hA : NullMeasurableSet A volume) :
    ¬ (∀ᵐ x ∂volume, (x + (angle j : AngularCircle) ∈ A ↔ x ∉ A)) := by
  intro halt
  let a : AngularCircle := angle j
  have shift {P : AngularCircle → Prop} (hp : ∀ᵐ x ∂volume, P x) :
      ∀ᵐ x ∂volume, P (x+a) := (eventually_add_right_iff volume a).mpr hp
  have hinv : (fun x : AngularCircle => x + (angle j + angle j : ℝ)) ⁻¹' A =ᵐ[volume] A := by
    filter_upwards [halt, shift halt] with x hx hx'
    change (x + ((angle j + angle j : ℝ) : AngularCircle) ∈ A) = (x ∈ A)
    rw [AddCircle.coe_add, ← add_assoc]
    exact propext (by change (x+a+a ∈ A) ↔ x ∈ A; tauto)
  rcases (ergodic_double_step hj).ae_mem_or_ae_notMem hA hinv with h | h
  · obtain ⟨x, hx, hx', he⟩ := (h.and ((shift h).and halt)).exists
    exact (he.mp hx') hx
  · obtain ⟨x, hx, hx', he⟩ := (h.and ((shift h).and halt)).exists
    exact hx' (he.mpr hx)

/-- If two measurable sets cover almost the whole circle, some unit step has
both endpoints in the same set. -/
theorem circle_monochromatic {j : ℕ} (hj : 2 ≤ j) {A B : Set AngularCircle} (hA : NullMeasurableSet A volume)
    (hc : ∀ᵐ x ∂volume, x ∈ A ∨ x ∈ B) :
    ∃ x : AngularCircle, (x ∈ A ∧ x+(angle j : AngularCircle) ∈ A) ∨
      (x ∈ B ∧ x+(angle j : AngularCircle) ∈ B) := by
  by_contra! h
  apply no_alternating hj hA
  filter_upwards [hc, (eventually_add_right_iff volume (angle j : AngularCircle)).mpr hc] with x hx hx'
  specialize h x
  tauto

end Lemmata.ThreeSpaceColorBounds.Spheres
