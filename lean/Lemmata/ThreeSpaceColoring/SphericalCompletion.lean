module

public import Lemmata.ThreeSpaceColoring.AxialDensity
public import Lemmata.ThreeSpaceColoring.Completion

/-! # Completing a weak spherical coloring on its exceptional null set -/

public section

namespace Lemmata.ThreeSpaceColoring

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal

/-- Haar probability conditioned on a shrinking ball around the identity. -/
@[expose] noncomputable def smallFrameLaw (n : ℕ) : Measure FrameGroup :=
  (frameLaw (closedBall 1 (reciprocalRadius n)))⁻¹ • frameLaw.restrict (closedBall 1 (reciprocalRadius n))

instance (n : ℕ) : IsProbabilityMeasure (smallFrameLaw n) := by
  refine ⟨?_⟩
  simp only [smallFrameLaw,Measure.smul_apply,Measure.restrict_apply_univ,smul_eq_mul]
  exact ENNReal.inv_mul_cancel (measure_closedBall_pos frameLaw 1 (reciprocalRadius_pos n)).ne' (measure_ne_top _ _)

theorem smallFrameLaw_ac (n) : smallFrameLaw n ≪ frameLaw :=
  Measure.smul_absolutelyContinuous.trans Measure.restrict_le_self.absolutelyContinuous

/-- Changing labels on a surface-null set preserves almost-sure edge properness. -/
theorem WeakSphereColoring.congr {k : ℕ} {a b : UnitSphere → Fin k} (h : WeakSphereColoring a)
    (he : a =ᵐ[surface] b) : WeakSphereColoring b := by
  unfold WeakSphereColoring at h ⊢
  filter_upwards [h,(measurePreserving_orbit northPole).quasiMeasurePreserving.ae he,
    (measurePreserving_orbit (neighborCircle 0)).quasiMeasurePreserving.ae he] with U hU h1 h2
  rwa [← h1,← h2]

/-- A weakly proper Borel coloring has an everywhere proper representative
with Lebesgue-measurable classes, agreeing almost everywhere with the original. -/
theorem weak_spherical_completion {k : ℕ} (c : UnitSphere → Fin k) (hm : Measurable c)
    (hc : WeakSphereColoring c) : ∃ d : UnitSphere → Fin k, d =ᵐ[surface] c ∧ Proper d ∧
      ∀ i, NullMeasurableSet {x | d x = i} surface := by
  classical
  let S (i : Fin k) := c ⁻¹' {i}
  have hS (i) : MeasurableSet (S i) := (measurableSet_singleton i).preimage hm
  let G (x : UnitSphere) := (fun U => rotate U x) ⁻¹' S (c x)
  have hG (x) : MeasurableSet (G x) := (hS _).preimage (measurePreserving_orbit x).measurable
  let D := {x : UnitSphere | Tendsto (fun n => (smallFrameLaw n).real (G x)) atTop (𝓝 1)}
  have hD : ∀ᵐ x ∂surface, x ∈ D := by
    filter_upwards [ae_all_iff.mpr (fun i => ae_frameFraction_one (hS i))] with x hx
    have H := hx (c x) (show x ∈ S (c x) from rfl)
    change Tendsto (fun n => (smallFrameLaw n).real (G x)) atTop (𝓝 1)
    have he (n) : (smallFrameLaw n).real (G x) = frameFraction (S (c x)) (reciprocalRadius n) x := by
      rw [smallFrameLaw,measureReal_ennreal_smul_apply,measureReal_restrict_apply (hG x),ENNReal.toReal_inv]
      simp only [frameFraction,div_eq_inv_mul,measureReal_def,G]
    simpa only [he,reciprocalRadius] using H
  obtain ⟨d,hfix,hproper⟩ := complete_prescribed_coloring (fun x y : UnitSphere => dist x y = 1) D c (by
    intro s
    let P := s.filter (· ∈ D)
    have hlim (x) (hx : x ∈ P) : Tendsto (fun n => (smallFrameLaw n).real (G x)ᶜ) atTop (𝓝 0) := by
      have hh := (Finset.mem_filter.mp hx).2
      change Tendsto (fun n => (smallFrameLaw n).real (G x)) atTop (𝓝 1) at hh
      simpa only [measureReal_compl (hG x),probReal_univ,sub_self] using (tendsto_const_nhds (x := (1:ℝ))).sub hh
    have hsum := tendsto_finsetSum P hlim
    simp only [Finset.sum_const_zero] at hsum
    obtain ⟨n,hn⟩ := (hsum.eventually_lt_const zero_lt_one).exists
    let Bad := ⋃ x ∈ P, (G x)ᶜ
    have hbad : (smallFrameLaw n).real Bad < 1 := (measureReal_biUnion_finset_le P (fun x => (G x)ᶜ)).trans_lt hn
    have hmB : MeasurableSet Bad := P.finite_toSet.measurableSet_biUnion (fun x _ => (hG x).compl)
    have hgood : smallFrameLaw n Badᶜ ≠ 0 := by
      have hh := measureReal_compl (μ := smallFrameLaw n) hmB
      rw [probReal_univ] at hh
      intro hz
      have he : (smallFrameLaw n).real Badᶜ = 0 := by simp [measureReal_def,hz]
      linarith
    have hE : ∀ᵐ U ∂smallFrameLaw n, ∀ x ∈ s, ∀ y ∈ s, dist x y = 1 →
        c (rotate U x) ≠ c (rotate U y) := by
      apply (smallFrameLaw_ac n).ae_le
      apply (s.eventually_all).mpr
      intro x hx
      apply (s.eventually_all).mpr
      intro y hy
      by_cases he : dist x y = 1
      · exact (hc.edge he).mono fun U hh _ => hh
      · exact .of_forall fun _ h => (he h).elim
    have hfreq : ∃ U ∈ Badᶜ, ∀ x ∈ s, ∀ y ∈ s, dist x y = 1 →
        c (rotate U x) ≠ c (rotate U y) := by
      have : NeZero ((smallFrameLaw n).restrict Badᶜ) := ⟨fun h => hgood (Measure.restrict_eq_zero.mp h)⟩
      exact ((ae_restrict_mem hmB.compl).and (ae_restrict_of_ae hE)).exists
    obtain ⟨U,hu,hU⟩ := hfreq
    refine ⟨fun x => c (rotate U x),fun x hx hd => ?_,hU⟩
    have hh : x ∈ P := Finset.mem_filter.mpr ⟨hx,hd⟩
    by_contra hn
    exact hu (mem_iUnion.mpr ⟨x,mem_iUnion.mpr ⟨hh,hn⟩⟩))
  have agree := hD.mono fun x hx => hfix x hx
  exact ⟨d,agree,hproper,nullMeasurable_classes_of_agreement agree (fun i => (hS i).nullMeasurableSet)⟩

/-- The completion also applies directly to colorings measurable for the
completion of surface measure. -/
theorem measurable_spherical_completion {k : ℕ} (c : UnitSphere → Fin k) (hm : AEMeasurable c surface)
    (hc : WeakSphereColoring c) : ∃ d : UnitSphere → Fin k, d =ᵐ[surface] c ∧ Proper d ∧
      ∀ i, NullMeasurableSet {x | d x = i} surface := by
  obtain ⟨d,hd,hp,hclass⟩ := weak_spherical_completion (hm.mk c) hm.measurable_mk (hc.congr hm.ae_eq_mk)
  exact ⟨d,hd.trans hm.ae_eq_mk.symm,hp,hclass⟩

/-- The quantitative core bound extends without loss of mass to weak
colorings with Lebesgue-measurable classes. -/
theorem weak_triple_exclusion_of_uniform (h : UniformSphereExclusion) :
    ∃ η : ℝ, 0 < η ∧ ∀ c : UnitSphere → Fin 7, AEMeasurable c surface → WeakSphereColoring c →
      ∀ i j l, i ≠ j → i ≠ l → j ≠ l → η ≤ surface.real (c ⁻¹' {i}) +
        surface.real (c ⁻¹' {j}) + surface.real (c ⁻¹' {l}) := by
  obtain ⟨η,hη,hB⟩ := h
  refine ⟨η,hη,fun c hm hc => ?_⟩
  obtain ⟨C,hC⟩ := ae_cores_of_weak_sphere (hm.mk c) hm.measurable_mk (hc.congr hm.ae_eq_mk)
  have he (i : Fin 7) : surface.real (C.carrier i) = surface.real (c ⁻¹' {i}) := by
    apply measureReal_congr
    filter_upwards [hC i,hm.ae_eq_mk] with x hx hdc
    simpa only [mem_preimage,mem_singleton_iff,hdc] using hx
  simpa only [he] using hB C.carrier C.measurable C.disjoint C.cover C.independent

end Lemmata.ThreeSpaceColoring
