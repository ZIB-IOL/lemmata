module

public import Lemmata.ThreeSpaceNine.PlanePencils
public import Lemmata.ThreeSpaceNine.SlopeCoordinates

@[expose] public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring Real Set MeasureTheory MeasureTheory.Measure Metric Filter
open scoped ENNReal NNReal Topology

/-- If almost every point of a positive-measure set eventually belongs to
each set of a sequence, those sets eventually have positive measure. -/
theorem eventually_positive_measure {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {A : Set X} {B : ℕ → Set X} (ha : μ A ≠ 0)
    (h : ∀ᵐ x ∂μ, x ∈ A → ∀ᶠ n in atTop, x ∈ B n) : ∀ᶠ n in atTop, μ (B n) ≠ 0 := by
  by_contra! hbad
  apply ha
  apply measure_eq_zero_iff_ae_notMem.mpr
  have hh (n : ℕ) : ∀ᵐ x ∂μ, μ (B n) = 0 → x ∉ B n := by
    by_cases hz : μ (B n) = 0
    · exact (measure_eq_zero_iff_ae_notMem.mp hz).mono fun _ hx _ => hx
    · exact .of_forall fun _ h => (hz h).elim
  filter_upwards [h,ae_all_iff.mpr hh] with x hx hzero hmem
  obtain ⟨n,hn,hin⟩ := (hbad.and_eventually (hx hmem)).exists
  exact hzero n hn hin

/-- Positive-mass profiles persist along a subsequence of moving centers.
Every positive-mass direction family with a prescribed profile still has
positive measure among the directions containing that profile. -/
theorem positive_profiles_persist {k : ℕ} (A : Fin k → Set ℂ)
    (hm : ∀ i, MeasurableSet (A i)) (hf : ∀ i, volume (A i) ≠ ⊤)
    {W : ℕ → ℂ} {p : ℂ} (hW : Tendsto W atTop (𝓝 p)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ a : Finset (Fin k),
      volume {s | lineProfile A p s = a} ≠ 0 →
      ∀ᶠ n in atTop, volume {s | a ⊆ lineProfile A (W (φ n)) s} ≠ 0 := by
  obtain ⟨φ,hφ,H⟩ := translated_classes_subseq A hm hf hW
  have hg (i : Fin k) := ae_ae_of_ae_prod ((slopePoint_law 0).quasiMeasurePreserving.ae (H i (Finset.mem_univ _)))
  refine ⟨φ,hφ,fun a ha => eventually_positive_measure ha ?_⟩
  filter_upwards [ae_all_iff.mpr hg] with s hs he
  change lineProfile A p s = a at he
  apply eventually_all_finite a.finite_toSet |>.mpr
  intro i hi
  have hpos := (mem_lineProfile A p s i).mp (he ▸ hi)
  have he' (t : ℝ) (q : ℂ) : slopePoint 0 s t+q = slopePoint q s t := by simp [slopePoint]
  have hmass := eventually_positive_measure (B := fun n => slopePoint (W (φ n)) s ⁻¹' A i) hpos
    (by simpa only [Function.uncurry_apply_pair,he',mem_preimage] using hs i)
  exact hmass.mono fun n hn => (mem_lineProfile ..).mpr hn

/-- For almost every slope through a fourth-color support point, one of
the other three colors has zero line mass. -/
theorem ExcludesFourOnLines.ae_missing_on_pencil {A : Fin 4 → Set ℂ} (hl : ExcludesFourOnLines A)
    (hm : ∀ i, MeasurableSet (A i)) (hf : ∀ i, volume (A i) ≠ ⊤)
    {y : ℂ} (hp : y ∈ (volume.restrict (A 3)).support) :
    ∀ᵐ s ∂(volume : Measure ℝ), ∃ i : Fin 3, i.castSucc ∉ lineProfile A y s := by
  let m := Measure.pi (fun _ : Fin 3 => radialLaw)
  let μ := (volume : Measure ℝ).prod m
  let z (i : Fin 3) (q : ℝ × (Fin 3 → ℝ)) := slopePoint 0 q.1 (q.2 i)
  have hz (i) : QuasiMeasurePreserving (z i) μ volume :=
    (slopePoint_law 0).quasiMeasurePreserving.comp ((MeasurePreserving.id volume).quasiMeasurePreserving.prodMap
      (Measure.quasiMeasurePreserving_eval (fun _ : Fin 3 => radialLaw) i))
  have hline (q : ℝ × (Fin 3 → ℝ)) : OnPlaneLine (Fin.lastCases 0 (fun i => z i q)) := by
    refine ⟨q.1,-1,0,Or.inr (by norm_num),Fin.lastCases (by change q.1*(0:ℂ).re+(-1)*(0:ℂ).im = 0; simp) (fun i => ?_)⟩
    simp [z,slopePoint]; ring
  have H := ae_ae_of_ae_prod (hl.pencil_exclusion hm hf hp hz (.of_forall hline))
  filter_upwards [H] with s hs
  let B (i : Fin 3) := (slopePoint y s) ⁻¹' A i.castSucc
  have hn : m (univ.pi B) = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [hs] with t ht htB
    apply ht
    intro i
    have H := htB i (mem_univ i)
    simpa [B,z,slopePoint] using H
  rw [show m = Measure.pi (fun _ : Fin 3 => radialLaw) from rfl, Measure.pi_pi] at hn
  obtain ⟨i,_,hi⟩ := Finset.prod_eq_zero_iff.mp hn
  exact ⟨i,fun h => (mem_lineProfile ..).mp h hi⟩

end Lemmata.ThreeSpaceNine
