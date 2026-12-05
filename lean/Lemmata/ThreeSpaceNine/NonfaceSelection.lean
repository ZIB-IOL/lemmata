module

public import Lemmata.ThreeSpaceNine.DirectionalPalette
public import Mathlib.Order.Minimal

public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring MeasureTheory MeasureTheory.Measure Set Metric Filter
open scoped ENNReal Topology

/-- The empty product persists because every positive-radius ball has
positive volume. -/
theorem persistent_empty {k : ℕ} (C : ColorClasses k) (x : Space) :
    PersistentAt C ∅ x := by
  intro R hR h
  have ht := h.trans_tendsto (show Tendsto (fun r : ℝ => r^2) (𝓝[>] 0) (𝓝 0) by
    simpa [Pi.pow_def] using ((continuous_id.pow 2).continuousAt (x := (0 : ℝ))).tendsto.mono_left
      nhdsWithin_le_nhds)
  have he : volume.real (closedBall x R) = 0 := by
    apply tendsto_nhds_unique (l := 𝓝[>] (0:ℝ)) tendsto_const_nhds
    simpa [faceWeight] using ht
  exact (ENNReal.toReal_pos (measure_closedBall_pos volume x hR).ne'
    (isCompact_closedBall x R).measure_lt_top.ne).ne' he

abbrev PersistentFace {k : ℕ} (C : ColorClasses k) (x : Space) :=
  {s : Finset (Fin k) // PersistentAt C s x}

/-- One avoiding trace for each persistent face. -/
noncomputable def avoidingTrace {k : ℕ} {C : ColorClasses k} {x : Space}
    (s : PersistentFace C x) : SphereTrace k := s.property.exists_avoiding_trace.choose

theorem avoidingTrace_isTraceAt {k : ℕ} {C : ColorClasses k} {x : Space} (s : PersistentFace C x) :
    IsTraceAt C x (avoidingTrace s) := s.property.exists_avoiding_trace.choose_spec.1

theorem ae_outside_persistent_faces {k : ℕ} (C : ColorClasses k) (x : Space) :
    ∀ᵐ u ∂surface, ∀ s : PersistentFace C x,
      ¬ directionalPalette (avoidingTrace (C := C) (x := x)) u ⊆ s.val := by
  classical
  apply ae_all_iff.mpr
  intro s
  let T := avoidingTrace s
  have hz (i : Fin k) (hi : i ∈ s.val) : T.mass i = 0 :=
    s.property.exists_avoiding_trace.choose_spec.2 i hi
  filter_upwards [T.ae_positive, Lp.coeFn_zero ℝ 2 surface,
    ae_all_iff.mpr (fun i => clipped_ae (T.range i))] with u hu h0 hclip hsub
  obtain ⟨i,hi⟩ := hu
  have his : i ∈ s.val := hsub ((mem_directionalPalette ..).mpr ⟨s,hi⟩)
  rw [hclip i,hz i his,h0] at hi
  exact (lt_irrefl (0:ℝ)) hi

/-- A measurable selection of minimal nonfaces with at most three labels.
Selections on a random unit chord are disjoint. Each selected label is absent at the endpoint of almost every second unit step. -/
theorem exists_minimal_nonface_selection (C : ColorClasses 8) (x : Space)
    (L : Finset (Fin 8) → Prop) (hL : ∀ s, L s → PersistentAt C s x) (h0 : L ∅) :
    ∃ c : UnitSphere → Finset (Fin 8), Measurable c ∧
      (∀ᵐ u ∂surface, Minimal (fun s => ¬ L s) (c u) ∧ (c u).Nonempty ∧ (c u).card ≤ 3) ∧
      (∀ᵐ U ∂frameLaw, Disjoint (c (rotate U northPole)) (c (rotate U (neighborCircle 0)))) ∧
      ∀ᵐ p : UnitSphere × UnitSphere ∂surface.prod surface, ∀ i ∈ c p.1,
        x + ((p.1 : Space) + (p.2 : Space)) ∉ C.carrier i := by
  classical
  let T := avoidingTrace (C := C) (x := x)
  let P := directionalPalette T
  have hp : Measurable P := measurable_finset_iff.mpr fun i =>
    measurableSet_setOfPred.mp (measurableSet_mem_directionalPalette T i)
  let choose (s : Finset (Fin 8)) :=
    if h : ¬ L s then (exists_minimal_le_of_wellFoundedLT (fun u => ¬ L u) s h).choose else ∅
  have hs (s) (h : ¬ L s) : choose s ⊆ s ∧ Minimal (fun u => ¬ L u) (choose s) := by
    simpa [choose,h] using (exists_minimal_le_of_wellFoundedLT (fun u => ¬ L u) s h).choose_spec
  have hnon : ∀ᵐ u ∂surface, ¬ L (P u) := by
    filter_upwards [ae_outside_persistent_faces C x] with u hu hlu
    exact hu ⟨P u, hL _ hlu⟩ Finset.Subset.rfl
  refine ⟨choose ∘ P, (measurable_of_finite choose).comp hp, ?_, ?_, ?_⟩
  · filter_upwards [hnon,directionalPalette_card_le_three (T := T) avoidingTrace_isTraceAt] with u hu hc
    obtain ⟨hsub,hmin⟩ := hs _ hu
    refine ⟨hmin,Finset.nonempty_iff_ne_empty.mpr (fun he => hmin.1 (by change choose (P u) = ∅ at he; rwa [he])), ?_⟩
    exact (Finset.card_le_card hsub).trans hc
  · filter_upwards [directionalPalette_disjoint (T := T) avoidingTrace_isTraceAt,
      (measurePreserving_orbit northPole).quasiMeasurePreserving.ae hnon,
      (measurePreserving_orbit (neighborCircle 0)).quasiMeasurePreserving.ae hnon] with U hU h1 h2
    exact hU.mono (hs _ h1).1 (hs _ h2).1
  · filter_upwards [directionalPalette_excludes (T := T) avoidingTrace_isTraceAt,
      (measurePreserving_fst (μ := surface) (ν := surface)).quasiMeasurePreserving.ae hnon]
      with p hp hu i hi
    exact hp i ((hs _ hu).1 hi)

end Lemmata.ThreeSpaceNine
