module

public import Lemmata.ThreeSpaceNine.MovingPoles

@[expose] public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring Real Set MeasureTheory MeasureTheory.Measure Metric Filter
open scoped ENNReal NNReal Topology

/-- Almost every common translate of each collinear quadruple misses one
of four prescribed classes. -/
def ExcludesFourOnLines (A : Fin 4 → Set ℂ) : Prop :=
  ∀ z : Fin 4 → ℂ, OnPlaneLine z → ∀ᵐ w ∂(volume : Measure ℂ), ¬ ∀ i, z i+w ∈ A i

/-- Restricting the projected color classes to a window preserves the exclusion. -/
theorem NoRainbowCircle.excludesFourOnLines {C : SpherePalette 5} (no : NoRainbowCircle C.carrier)
    (V : FrameGroup) (e : Equiv.Perm (Fin 5))
    (hp : rotate V northPole ∈ (surface.restrict (C.carrier (e 4))).support) (D : Set ℂ) :
    ExcludesFourOnLines (fun i : Fin 4 => D ∩ (fun w => rotate V (fromPlane w)) ⁻¹' C.carrier (e i.castSucc)) := by
  intro z hz
  have H := no.ae_line_exclusion V e hp (z := fun i w => z i+w)
    (fun i => (measurePreserving_add_left (volume : Measure ℂ) (z i)).quasiMeasurePreserving)
    (.of_forall fun w => hz.translate w)
  exact H.mono fun w h paint => h (fun i => (paint i).2)

private theorem select_good_pivots {A : Set ℂ} {y : ℂ} (h : y ∈ (volume.restrict A).support)
    {P : ℂ → Prop} (hp : ∀ᵐ w ∂volume, P w) :
    ∃ W : ℕ → ℂ, Tendsto W atTop (𝓝 y) ∧ ∀ n, W n ∈ A ∧ P (W n) := by
  have H : y ∈ closure {w | w ∈ A ∧ P w} := by
    apply mem_closure_iff_nhds.mpr
    intro N hN
    obtain ⟨O,hON,ho,hy⟩ := _root_.mem_nhds_iff.mp hN
    have H := (mem_support_iff_forall y).mp h O (ho.mem_nhds hy)
    rw [Measure.restrict_apply ho.measurableSet] at H
    by_contra! hno
    apply H.ne'
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [hp] with w hw hmem
    exact (Set.not_nonempty_iff_eq_empty.mpr hno) ⟨w,hON hmem.1,hmem.2,hw⟩
  obtain ⟨W,hw,hy⟩ := mem_closure_iff_seq_limit.mp H
  exact ⟨W,hy,hw⟩

theorem translated_classes_subseq {k : ℕ} (A : Fin k → Set ℂ) (hm : ∀ i, MeasurableSet (A i))
    (hf : ∀ i, volume (A i) ≠ ⊤) {W : ℕ → ℂ} {y : ℂ} (hy : Tendsto W atTop (𝓝 y)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i ∈ (Finset.univ : Finset (Fin k)),
      ∀ᵐ w ∂volume, w+y ∈ A i → ∀ᶠ n in atTop, w+W (φ n) ∈ A i := by
  let f (i : Fin k) : RealL2 (volume : Measure ℂ) := indicatorConstLp 2 (hm i) (hf i) (1:ℝ)
  let shift (z : ℂ) : C(ℂ,ℂ) := ⟨fun w => w+z,continuous_id.add continuous_const⟩
  have hs : Continuous shift := ContinuousMap.continuous_of_continuous_uncurry shift (continuous_snd.add continuous_fst)
  let F (i : Fin k) (v : ℂ) := Lp.compMeasurePreserving (shift v) (measurePreserving_add_right volume v) (f i)
  have hc (i) : Tendsto (fun n => F i (W n)) atTop (𝓝 (F i y)) :=
    (tendsto_const_nhds (x := f i)).compMeasurePreservingLp (hs.continuousAt.tendsto.comp hy)
      (fun n => measurePreserving_add_right volume (W n)) (measurePreserving_add_right volume y) (by norm_num)
  have he (i) (v : ℂ) : (F i v : ℂ → ℝ) =ᵐ[volume] ((shift v) ⁻¹' A i).indicator (fun _ => 1) := by
    refine (Lp.coeFn_compMeasurePreserving _ _).trans (((measurePreserving_add_right volume v).quasiMeasurePreserving.ae_eq_comp
      (indicatorConstLp_coeFn (p := 2) (hs := hm i) (hμs := hf i) (c := (1:ℝ)))).trans ?_)
    exact .of_forall fun w => by by_cases h : w+v ∈ A i <;> simp [h,shift]
  exact stable_membership_subseq _ hc (fun i n => he i (W n)) (fun i => he i y)

/-- At a center in the essential support of the fourth class, three
endpoints on one random line through the center cannot realize the other
three colors when each displacement has an absolutely continuous law. -/
theorem ExcludesFourOnLines.pencil_exclusion {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    {A : Fin 4 → Set ℂ} (hl : ExcludesFourOnLines A) (hm : ∀ i, MeasurableSet (A i))
    (hf : ∀ i, volume (A i) ≠ ⊤) {y : ℂ} (hp : y ∈ (volume.restrict (A 3)).support)
    {z : Fin 3 → X → ℂ} (hZ : ∀ i, QuasiMeasurePreserving (z i) μ volume)
    (line : ∀ᵐ x ∂μ, OnPlaneLine (Fin.lastCases 0 (fun i => z i x) : Fin 4 → ℂ)) :
    ∀ᵐ x ∂μ, ¬ ∀ i, z i x+y ∈ A i.castSucc := by
  let P (w : ℂ) (x : X) := ¬ (w ∈ A 3 ∧ ∀ i : Fin 3, z i x+w ∈ A i.castSucc)
  have hP : MeasurableSet {q : ℂ × X | P q.1 q.2} := by
    have hi (i : Fin 3) : MeasurableSet {q : ℂ × X | z i q.2+q.1 ∈ A i.castSucc} :=
      (hm _).preimage (((hZ i).measurable.comp measurable_snd).add measurable_fst)
    change MeasurableSet {q : ℂ × X | ¬ (q.1 ∈ A 3 ∧ ∀ i, z i q.2+q.1 ∈ A i.castSucc)}
    apply MeasurableSet.compl
    apply (measurable_fst (hm 3)).inter
    change MeasurableSet {q : ℂ × X | ∀ i : Fin 3, z i q.2+q.1 ∈ A i.castSucc}
    rw [Set.ofPred_forall (fun (i : Fin 3) (q : ℂ × X) => z i q.2+q.1 ∈ A i.castSucc)]
    exact MeasurableSet.iInter hi
  have ha : ∀ᵐ w ∂volume, ∀ᵐ x ∂μ, P w x := by
    apply (ae_ae_comm hP).mpr
    filter_upwards [line] with x hx
    filter_upwards [hl _ hx] with w h ⟨hw,h₃⟩
    exact h (Fin.lastCases (by change 0+w ∈ A 3; simpa using hw) (fun i => by simpa using h₃ i))
  obtain ⟨W,hW,hw⟩ := select_good_pivots hp ha
  obtain ⟨φ,hφ,hc⟩ := translated_classes_subseq A hm hf hW
  have H1 (i : Fin 3) := (hZ i).ae (hc i.castSucc (Finset.mem_univ _))
  filter_upwards [ae_all_iff.mpr H1,ae_all_iff.mpr (fun n => (hw (φ n)).2)] with x hx hgood hpaint
  obtain ⟨n,hn⟩ := (eventually_all.mpr fun i => hx i (hpaint i)).exists
  exact hgood n ⟨(hw (φ n)).1,hn⟩

end Lemmata.ThreeSpaceNine
