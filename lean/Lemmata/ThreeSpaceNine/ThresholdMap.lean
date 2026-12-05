module

public import Lemmata.ThreeSpaceNine.FillBalls

public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring Set Metric
open scoped Classical

/-- Normalize the excess over a common threshold. The threshold is chosen
below the average weight, so the denominator is positive everywhere. -/
private theorem threshold_sum_pos {k : ℕ} (p : Fin k → ℝ) (hp : ∑ i, p i = 1)
    {α : ℝ} (hα : k*α < 1) : 0 < ∑ i, max 0 (p i-α) := by
  have H := Finset.sum_le_sum (s := Finset.univ) fun i _ => le_max_right 0 (p i-α)
  simp only [Finset.sum_sub_distrib,hp,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at H
  linarith

noncomputable def simplexThreshold {X : Type*} [TopologicalSpace X] {k : ℕ}
    (p : Fin k → C(X,ℝ)) (hp : ∀ x, ∑ i, p i x = 1) {α : ℝ} (hα : k*α < 1) : C(X,Fin k → ℝ) :=
  let v (i : Fin k) (x : X) := max 0 (p i x-α)
  have hc (i) : Continuous (v i) := continuous_const.max ((p i).continuous.sub continuous_const)
  ⟨fun x i => v i x / ∑ j, v j x,continuous_pi fun i =>
    (hc i).div (continuous_finsetSum _ (fun j _ => hc j))
      (fun x => (threshold_sum_pos _ (hp x) hα).ne')⟩

theorem simplexThreshold_properties {X : Type*} [TopologicalSpace X] {k : ℕ}
    (p : Fin k → C(X,ℝ)) (hp : ∀ x, ∑ i, p i x = 1) {α : ℝ} (hα : k*α < 1) (x : X) :
    (∀ i, 0 ≤ simplexThreshold p hp hα x i) ∧ (∑ i, simplexThreshold p hp hα x i) = 1 ∧
      ∀ i, 0 < simplexThreshold p hp hα x i ↔ α < p i x := by
  let v (i : Fin k) := max 0 (p i x-α)
  have hsum : 0 < ∑ i, v i := threshold_sum_pos _ (hp x) hα
  change (∀ i, 0 ≤ v i / ∑ j, v j) ∧ (∑ i, v i / ∑ j, v j) = 1 ∧ _
  refine ⟨fun i => div_nonneg (le_max_left ..) hsum.le,by rw [← Finset.sum_div,div_self hsum.ne'],?_⟩
  intro i
  change 0 < v i / ∑ j, v j ↔ _
  rw [div_pos_iff_of_pos_right hsum]
  simp [v,sub_pos]

/-- Normalized positive parts of the eight ball fractions above a common threshold. -/
noncomputable def thresholdMap (C : ColorClasses 8) {r : ℝ} (hr : 0 < r) {α : ℝ}
    (hα : 8*α < 1) : C(Space, Fin 8 → ℝ) :=
  simplexThreshold (k := 8) (fun i => ⟨_,continuous_ballDensity (C.carrier i) hr⟩)
    (fun x => C.sum_ballDensity x hr) (by exact_mod_cast hα)

theorem thresholdMap_properties (C : ColorClasses 8) {r α : ℝ} (hr : 0 < r) (hα : 8*α < 1)
    (x : Space) : (∀ i, 0 ≤ thresholdMap C hr hα x i) ∧ (∑ i, thresholdMap C hr hα x i) = 1 ∧
      ∀ i, 0 < thresholdMap C hr hα x i ↔ α < ballDensity (C.carrier i) r x :=
  simplexThreshold_properties (k := 8) (fun i => ⟨_,continuous_ballDensity (C.carrier i) hr⟩)
    (fun y => C.sum_ballDensity y hr) (by exact_mod_cast hα) x

end Lemmata.ThreeSpaceNine
