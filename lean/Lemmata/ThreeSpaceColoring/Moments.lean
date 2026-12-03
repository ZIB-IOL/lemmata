module

public import Lemmata.ThreeSpaceColoring.OverlapVolume

/-! # Triple overlaps and the weighted spherical moments -/

public section

namespace Lemmata.ThreeSpaceColoring

open MeasureTheory Metric Set Filter Asymptotics
open scoped Topology

/-- On a triple overlap the total weighted square is bounded from below. -/
theorem triple_energy_lower {C : ColorClasses 7} {r α η : ℝ} (hη : 0 < η)
    {x : Space} (hx : x ∈ tripleOverlap C r α) (b : Fin 7 → ℝ)
    (htriple : ∀ i j l, i ≠ j → i ≠ l → j ≠ l → η ≤ b i + b j + b l) :
    α * (η/3)^2 ≤ ∑ i, ballDensity (C.carrier i) r x * (b i)^2 := by
  obtain ⟨i,j,l,hij,hil,hjl,hi,hj,hl⟩ := hx
  have hex : ∃ t, α ≤ ballDensity (C.carrier t) r x ∧ η/3 ≤ b t := by
    have H := htriple i j l hij hil hjl
    by_cases h : η/3 ≤ b i
    · exact ⟨i, hi.le, h⟩
    by_cases h' : η/3 ≤ b j
    · exact ⟨j, hj.le, h'⟩
    exact ⟨l, hl.le, by linarith⟩
  obtain ⟨t, h₁, h₂⟩ := hex
  calc
    _ ≤ ballDensity (C.carrier t) r x * (b t)^2 := by gcongr; exact ballDensity_nonneg _ _ _
    _ ≤ _ := Finset.single_le_sum (f := fun i => ballDensity (C.carrier i) r x * (b i)^2)
      (fun i _ => mul_nonneg (ballDensity_nonneg _ _ _) (sq_nonneg _)) (Finset.mem_univ t)

/-- An integral upper bound for the overlap volume. The supplied functions
are the ball-averaged spherical color densities in the application. -/
theorem overlap_volume_mul_le_moment {C : ColorClasses 7} {r α η : ℝ}
    (hα : 0 < α) (hη : 0 < η) (b : Fin 7 → Space → ℝ)
    (hb : ∀ x ∈ overlapRegion, ∀ i j l, i ≠ j → i ≠ l → j ≠ l →
      η ≤ b i x + b j x + b l x)
    (hint : IntegrableOn (fun x => ∑ i, ballDensity (C.carrier i) r x * (b i x)^2) overlapRegion) :
    (α * (η/3)^2) * volume.real (overlapRegion ∩ tripleOverlap C r α) ≤
      ∫ x in overlapRegion, ∑ i, ballDensity (C.carrier i) r x * (b i x)^2 := by
  let e (x : Space) := ∑ i, ballDensity (C.carrier i) r x * (b i x)^2
  let τ := α * (η/3)^2
  have hm := mul_meas_ge_le_integral_of_nonneg (f := e)
    (.of_forall fun x => Finset.sum_nonneg fun i _ =>
      mul_nonneg (ballDensity_nonneg _ _ _) (sq_nonneg _)) hint τ
  rw [measureReal_restrict_apply' isCompact_overlapRegion.measurableSet] at hm
  have hsub : overlapRegion ∩ tripleOverlap C r α ⊆ {x | τ ≤ e x} ∩ overlapRegion :=
    fun x hx => ⟨triple_energy_lower hη hx.2 (fun i => b i x) (hb x hx.1), hx.1⟩
  exact (mul_le_mul_of_nonneg_left (measureReal_mono hsub
    (measure_ne_top_of_subset inter_subset_right isCompact_overlapRegion.measure_lt_top.ne))
    (mul_nonneg hα.le (sq_nonneg _))).trans hm

end Lemmata.ThreeSpaceColoring
