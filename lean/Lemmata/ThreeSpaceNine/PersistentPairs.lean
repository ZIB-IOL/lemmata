module

public import Lemmata.ThreeSpaceNine.PairWindows
public import Lemmata.ThreeSpaceNine.PairEnergy
public import Lemmata.ThreeSpaceNine.FrameAverages

@[expose] public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring Real Set MeasureTheory MeasureTheory.Measure Metric Filter Asymptotics
open scoped ENNReal RealInnerProductSpace Topology

private theorem ae_pole_of_frame {P : UnitSphere → Prop} (hm : MeasurableSet {u | P u})
    (h : ∀ᵐ U ∂frameLaw, P (rotate U northPole)) : ∀ᵐ u ∂surface, P u := by
  have H := (ae_map_iff (measurePreserving_orbit northPole).measurable.aemeasurable hm).mpr h
  rwa [(measurePreserving_orbit northPole).map_eq] at H

/-- The angular measure of a sphere class on a frame's unit neighbor circle. -/
noncomputable def circleFraction (A : Set UnitSphere) (U : FrameGroup) : ℝ :=
  angleLaw.real ((fun t => rotate U (neighborCircle t)) ⁻¹' A)

theorem own_circleFraction_zero {k : ℕ} (C : SpherePalette k) (i : Fin k)
    {U : FrameGroup} (hu : rotate U northPole ∈ C.carrier i) : circleFraction (C.carrier i) U = 0 := by
  have he : (fun t => rotate U (neighborCircle t)) ⁻¹' C.carrier i = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro t ht
    exact C.independent i _ hu _ ht ((dist_rotate ..).trans (dist_north_neighbor t))
  simp [circleFraction,he]

private theorem own_mean_zero {k : ℕ} (C : SpherePalette k) (j : Fin k) :
    ∀ᵐ z ∂surface, z ∈ C.carrier j → latitudeOperator (1/2) (C.vector j) z = 0 := by
  apply ae_pole_of_frame
  · rw [show {z | z ∈ C.carrier j → latitudeOperator (1/2) (C.vector j) z = 0} =
        (C.carrier j)ᶜ ∪ {z | latitudeOperator (1/2) (C.vector j) z = 0} by ext; simp only [mem_ofPred_eq,mem_union,mem_compl_iff]; tauto]
    exact (C.measurable j).compl.union (measurableSet_eq_fun (Lp.stronglyMeasurable _).measurable measurable_const)
  filter_upwards [neighborMass_rep (C.measurable j)] with U hu hU
  exact hu.trans (own_circleFraction_zero C j hU)

/-- A persistent ordered pair supplies typical frames arbitrarily close to
its center whose neighbor circle has zero first-color mass and arbitrarily
small second-color mass. -/
theorem PersistentPairAt.exists_avoiding_frame {k : ℕ} {C : SpherePalette k} {i j : Fin k}
    {p : UnitSphere} (hp : PersistentPairAt (C.carrier i) (C.carrier j) p)
    {R η : ℝ} (hR : 0 < R) (hη : 0 < η) {Good : FrameGroup → Prop}
    (hgood : ∀ᵐ U ∂frameLaw, Good U) :
    ∃ U, rotate U northPole ∈ ball p R ∧ Good U ∧ circleFraction (C.carrier i) U = 0 ∧
      circleFraction (C.carrier j) U < η := by
  classical
  by_contra! h
  let B := ball p R
  let g := latitudeOperator (1/2) (C.vector j)
  have hlo : ∀ᵐ y ∂surface, y ∈ B ∩ C.carrier i → η ≤ g y := by
    have hm : MeasurableSet {y : UnitSphere | y ∈ B ∩ C.carrier i → η ≤ g y} := by
      rw [show {y : UnitSphere | y ∈ B ∩ C.carrier i → η ≤ g y} = (B ∩ C.carrier i)ᶜ ∪ {y | η ≤ g y} by ext; simp only [mem_ofPred_eq,mem_union,mem_compl_iff]; tauto]
      exact (measurableSet_ball.inter (C.measurable i)).compl.union (measurableSet_le measurable_const (Lp.stronglyMeasurable g).measurable)
    apply ae_pole_of_frame hm
    filter_upwards [hgood,neighborMass_rep (C.measurable j)] with U hu hj hy
    exact (h U hy.1 hu (own_circleFraction_zero C i hy.2)).trans_eq hj.symm
  apply hp R hR
  apply IsLittleO.of_bound
  intro ε hε
  filter_upwards [(closePairEnergy_littleO (C.vector j)).bound (mul_pos hε (sq_pos_of_pos hη))] with h hbound
  let W := pairWindow (C.carrier i) (C.carrier j) B h
  let E (q : UnitSphere × UnitSphere) := (g q.1 - g q.2)^2
  have hW : MeasurableSet W := measurableSet_pairWindow (C.measurable i) (C.measurable j) measurableSet_ball h
  have hE := closePair_integrable g
  have hle : (surface.prod surface).real W * η^2 ≤ closePairEnergy g h := by
    calc
      _ = ∫ _ in W, η^2 ∂surface.prod surface := by rw [setIntegral_const,smul_eq_mul]
      _ ≤ ∫ q in W, E q ∂surface.prod surface := by
        apply integral_mono_ae (integrable_const _) hE.integrableOn
        filter_upwards [ae_restrict_mem (μ := surface.prod surface) hW,
          ae_restrict_of_ae ((measurePreserving_fst (ν := surface)).quasiMeasurePreserving.ae hlo),
          ae_restrict_of_ae ((measurePreserving_snd (μ := surface)).quasiMeasurePreserving.ae (own_mean_zero C j))] with q hq h₁ h₂
        have hy := h₁ hq.1.1
        have hz : g q.2 = 0 := h₂ hq.1.2.2
        simp only [hz,sub_zero]
        exact pow_le_pow_left₀ hη.le hy 2
      _ ≤ _ := setIntegral_mono_set hE.integrableOn (.of_forall fun _ => sq_nonneg _) (.of_forall fun _ hq => hq.2)
  change ‖(surface.prod surface).real W‖ ≤ _
  rw [Real.norm_of_nonneg measureReal_nonneg]
  apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hη)).mp
  change ‖closePairEnergy g h‖ ≤ ε*η^2*‖h^3‖ at hbound
  exact (hle.trans ((le_abs_self _).trans hbound)).trans_eq (by ring)

end Lemmata.ThreeSpaceNine
