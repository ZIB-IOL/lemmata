module

public import Lemmata.ThreeSpaceNine.ChordCharts
public import Lemmata.ThreeSpaceColoring.WeakEdge

@[expose] public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring Real Set MeasureTheory MeasureTheory.Measure Metric Filter
open scoped ENNReal RealInnerProductSpace Topology

/-- An admissible chart sees the entire spherical partition at almost every
longitude. Charts at exceptional centers or heights need not be admissible. -/
def AdmissibleCircle {k : ℕ} (C : SpherePalette k) (U : FrameGroup) (b : ℝ) : Prop :=
  ∀ᵐ t ∂angleLaw, ∃ i, rotate U (sphereLatitude (b,t)) ∈ C.carrier i

theorem ae_admissibleCircle {k : ℕ} (C : SpherePalette k) (b : ℝ) :
    ∀ᵐ U ∂frameLaw, AdmissibleCircle C U b := by
  let X (q : FrameGroup × AngularCircle) := rotate q.1 (sphereLatitude (b,q.2))
  have hX : Measurable X := continuous_rotate.measurable.comp
    (measurable_fst.prodMk (continuous_sphereLatitude.measurable.comp (measurable_const.prodMk measurable_snd)))
  have hm : MeasurableSet {q : FrameGroup × AngularCircle | ∃ i, rotate q.1 (sphereLatitude (b,q.2)) ∈ C.carrier i} := by
    simp only [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun i => (C.measurable i).preimage hX
  have ha (t : AngularCircle) : ∀ᵐ U ∂frameLaw, ∃ i, rotate U (sphereLatitude (b,t)) ∈ C.carrier i :=
    (measurePreserving_orbit (sphereLatitude (b,t))).quasiMeasurePreserving.ae
      (p := fun u : UnitSphere => ∃ i, u ∈ C.carrier i) C.cover
  exact (ae_ae_comm (p := fun U t => ∃ i, rotate U (sphereLatitude (b,t)) ∈ C.carrier i) hm).mpr (.of_forall ha)

noncomputable def chartClass {k : ℕ} (C : SpherePalette k) (U : FrameGroup) (b : ℝ) (i : Fin k) :
    Set AngularCircle := (fun t => rotate U (sphereLatitude (b,t))) ⁻¹' C.carrier i

theorem measurableSet_chartClass {k : ℕ} (C : SpherePalette k) (U : FrameGroup) (b : ℝ) (i : Fin k) :
    MeasurableSet (chartClass C U b i) :=
  (C.measurable i).preimage (continuous_rotate.measurable.comp
    (measurable_const.prodMk (continuous_sphereLatitude.measurable.comp (measurable_const.prodMk measurable_id))))

noncomputable def circleVector {k : ℕ} (C : SpherePalette k) (U : FrameGroup) (b : ℝ) (i : Fin k) :
    RealL2 angleLaw := indicatorConstLp 2 (measurableSet_chartClass C U b i) (measure_ne_top _ _) 1

theorem circleVector_ae {k : ℕ} (C : SpherePalette k) (U : FrameGroup) (b : ℝ) (i : Fin k) :
    circleVector C U b i =ᵐ[angleLaw] (chartClass C U b i).indicator (fun _ => (1:ℝ)) :=
  indicatorConstLp_coeFn

theorem circleVector_range {k : ℕ} (C : SpherePalette k) (U : FrameGroup) (b : ℝ) (i : Fin k) :
    ∀ᵐ t ∂angleLaw, circleVector C U b i t ∈ Icc 0 1 := by
  filter_upwards [circleVector_ae C U b i] with t ht
  by_cases h : t ∈ chartClass C U b i <;> simp [ht,h]

theorem circleVector_norm {k : ℕ} (C : SpherePalette k) (U : FrameGroup) (b : ℝ) (i : Fin k) :
    ‖circleVector C U b i‖ ≤ 1 := by
  refine (norm_indicatorConstLp_le (p := 2) (hs := measurableSet_chartClass C U b i)
    (hμs := measure_ne_top angleLaw _) (c := (1:ℝ))).trans ?_
  simp only [norm_one,one_mul]
  exact Real.rpow_le_one measureReal_nonneg measureReal_le_one (by positivity)

theorem AdmissibleCircle.sum_vectors {k : ℕ} {C : SpherePalette k} {U : FrameGroup} {b : ℝ}
    (h : AdmissibleCircle C U b) : ∑ i, circleVector C U b i = oneL2 angleLaw := by
  classical
  apply Lp.ext
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (circleVector C U b),
    ae_all_iff.mpr (circleVector_ae C U b),h,oneL2_ae angleLaw] with t hsum hv ht h1
  obtain ⟨i,hi⟩ := ht
  rw [hsum,h1,Finset.sum_eq_single i]
  · simp [hv i,chartClass,hi]
  · intro j _ hji
    have hj : rotate U (sphereLatitude (b,t)) ∉ C.carrier j := fun hj => disjoint_left.mp (C.disjoint hji) hj hi
    simp [hv j,chartClass,hj]
  · simp

/-- Weak limits of angular indicator vectors on nearby admissible circles. -/
structure AngularTrace (k : ℕ) where
  mass : Fin k → RealL2 angleLaw
  range : ∀ i, ∀ᵐ t ∂angleLaw, mass i t ∈ Icc 0 1
  total : ∑ i, mass i = oneL2 angleLaw

def IsAngularTraceAt {k : ℕ} (C : SpherePalette k) (V : FrameGroup) (T : AngularTrace k) : Prop :=
  ∃ (U : ℕ → FrameGroup) (b : ℕ → ℝ), Tendsto U atTop (𝓝 V) ∧ Tendsto b atTop (𝓝 (1/2)) ∧
    (∀ n, AdmissibleCircle C (U n) (b n)) ∧ ∀ i, WeakLimit (fun n => circleVector C (U n) (b n) i) (T.mass i)

theorem exists_angular_trace {k : ℕ} (C : SpherePalette k) {U : ℕ → FrameGroup} {b : ℕ → ℝ}
    (h : ∀ n, AdmissibleCircle C (U n) (b n)) :
    ∃ T : AngularTrace k, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i,
      WeakLimit (fun n => circleVector C (U (φ n)) (b (φ n)) i) (T.mass i) := by
  let : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  let : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  let : SecondCountableTopology (RealL2 angleLaw) := Lp.SecondCountableTopology
  obtain ⟨m,φ,hφ,_,hm⟩ := exists_finite_weak_subseq (fun n => circleVector C (U n) (b n)) 1
    (fun n i => circleVector_norm C (U n) (b n) i)
  have hr (i : Fin k) : ∀ᵐ x ∂angleLaw, m i x ∈ Icc 0 1 :=
    (weak_limit_nonneg angleLaw (hm i) (fun n => (circleVector_range C _ _ i).mono fun _ h => h.1)).and
      (weak_limit_le_one angleLaw (hm i) (fun n => (circleVector_range C _ _ i).mono fun _ h => h.2))
  exact ⟨⟨m,hr,weak_limit_sum angleLaw hm (fun n => (h (φ n)).sum_vectors)⟩,φ,hφ,hm⟩

end Lemmata.ThreeSpaceNine
