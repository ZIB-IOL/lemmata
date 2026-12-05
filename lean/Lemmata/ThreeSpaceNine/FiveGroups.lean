module

public import Lemmata.ThreeSpaceNine.RainbowCircles

public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring MeasureTheory MeasureTheory.Measure Set Metric Real Filter
open scoped ENNReal Topology

/-- If the selected states come from five nonempty groups covering the spatial
labels, there is a properly colored spherical partition whose Borel cores
contain no five-color circle. -/
theorem sphere_partition_of_five_groups (C : ColorClasses 8) (x : Space)
    (c : UnitSphere → Finset (Fin 8)) (hc : Measurable c)
    (hchord : ∀ᵐ U ∂frameLaw, Disjoint (c (rotate U northPole)) (c (rotate U (neighborCircle 0))))
    (he : ∀ᵐ p : UnitSphere × UnitSphere ∂surface.prod surface, ∀ i ∈ c p.1,
      x + ((p.1 : Space) + (p.2 : Space)) ∉ C.carrier i)
    (group : Fin 5 → Finset (Fin 8)) (hne : ∀ j, (group j).Nonempty)
    (hcover : ∀ i, ∃ j, i ∈ group j) (hstates : ∀ᵐ u ∂surface, ∃ j, c u = group j) :
    ∃ B : SpherePalette 5, NoRainbowCircle B.carrier := by
  classical
  let pick (s : Finset (Fin 8)) : Fin 5 := if h : ∃ j, s = group j then h.choose else 0
  let d := pick ∘ c
  have hd : Measurable d := (measurable_of_finite pick).comp hc
  have heq : ∀ᵐ u ∂surface, c u = group (d u) := by
    filter_upwards [hstates] with u hu
    simpa [d,pick,hu] using hu.choose_spec
  have hp : WeakSphereColoring d := by
    filter_upwards [hchord,(measurePreserving_orbit northPole).quasiMeasurePreserving.ae heq,
      (measurePreserving_orbit (neighborCircle 0)).quasiMeasurePreserving.ae heq] with U h h₁ h₂
    intro he
    rw [h₁,h₂,he] at h
    obtain ⟨i,hi⟩ := hne (d (rotate U (neighborCircle 0)))
    exact Finset.disjoint_left.mp h hi hi
  let A (j : Fin 5) := d ⁻¹' {j}
  have hA (j) : MeasurableSet (A j) := (measurableSet_singleton j).preimage hd
  have hmiss : OmitsOnAlmostEveryCircle A := by
    have H := ae_circle_omits_spatial_label C x (group ∘ d) ((measurable_of_finite group).comp hd) (by
      filter_upwards [he,(measurePreserving_fst (μ := surface) (ν := surface)).quasiMeasurePreserving.ae heq]
        with p hex hE i hi
      apply hex i
      rwa [hE])
    filter_upwards [H] with b hb
    filter_upwards [hb] with U hU
    obtain ⟨i,_,hi⟩ := hU
    obtain ⟨j,hj⟩ := hcover i
    refine ⟨j,hi.mono fun a ha he => ?_⟩
    change d _ = j at he
    apply ha
    change i ∈ group (d _)
    rwa [he]
  obtain ⟨B,hB⟩ := ae_cores_of_weak_sphere d hd hp
  let D (j : Fin 5) := {u | Tendsto (fun n => frameFraction (A j) (reciprocalRadius n) u) atTop (𝓝 1)}
  have hmD (j) : MeasurableSet (D j) :=
    measurableSet_tendsto (𝓝 1) (fun n : ℕ => measurable_frameFraction (hA j) (reciprocalRadius n))
  let B' : SpherePalette 5 := {
    carrier := fun j => B.carrier j ∩ D j
    measurable := fun j => (B.measurable j).inter (hmD j)
    disjoint := fun _ _ h => (B.disjoint h).mono inter_subset_left inter_subset_left
    cover := by
      filter_upwards [B.cover,ae_all_iff.mpr hB,ae_all_iff.mpr (fun j => ae_frameFraction_one (hA j))]
        with u hu hcore hdens
      obtain ⟨j,hj⟩ := hu
      exact ⟨j,hj,hdens j ((hcore j).mp hj)⟩
    independent := fun j u hu v hv => B.independent j u hu.1 v hv.1 }
  refine ⟨B',fun b hb U t hr => ?_⟩
  exact no_rainbow_circle_of_omission A hA hmiss b hb U t (fun j => (hr j).2)

end Lemmata.ThreeSpaceNine
