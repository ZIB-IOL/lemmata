module

public import Lemmata.ThreeSpaceNine.PersistentFaces
public import Lemmata.ThreeSpaceColoring.SphereBoundary

public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring MeasureTheory Set Metric Filter
open scoped Topology ENNReal

/-- Quadratic persistence yields translated sphere palettes converging to the
given center, with the mass of each specified label tending to zero. -/
theorem PersistentAt.avoiding_spheres {k : ℕ} {C : ColorClasses k} {s : Finset (Fin k)}
    {x : Space} (h : PersistentAt C s x) :
    ∃ y : ℕ → Space, Tendsto y atTop (𝓝 x) ∧ ∃ P : ℕ → SpherePalette k,
      (∀ n i, (P n).carrier i = sectionClass (C.carrier i) (y n)) ∧
      ∀ i ∈ s, Tendsto (fun n => surface.real ((P n).carrier i)) atTop (𝓝 0) := by
  let d (n : ℕ) := 1 / ((n : ℝ) + 1)
  have hd (n) : 0 < d n := by dsimp [d]; positivity
  have hd0 : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose y hy hcov hsmall using fun n =>
    h.exists_avoiding_center (hd n) (hd n) C.ae_cover_sections
  refine ⟨y, tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun n => dist_nonneg)
    (fun n => mem_closedBall.mp (hy n)) hd0), ?_⟩
  let P (n : ℕ) : SpherePalette k :=
    { carrier := fun i => sectionClass (C.carrier i) (y n)
      measurable := fun i => measurableSet_sectionClass (C.measurable i) _
      disjoint := fun _ _ hij => (C.disjoint hij).preimage _
      cover := hcov n
      independent := fun i u hu v hv => C.section_independent (y n) i u v hu hv }
  exact ⟨P, fun _ _ => rfl, fun i hi => squeeze_zero (fun _ => measureReal_nonneg)
    (fun n => (hsmall n i hi).le) hd0⟩

/-- Positive coordinates after taking a bounded weak limit of spherical
palettes. Multiple colors may be present at one point. -/
structure SphereTrace (k : ℕ) where
  mass : Fin k → RealL2 surface
  range : ∀ i, ∀ᵐ u ∂surface, mass i u ∈ Icc 0 1
  total : ∑ i, mass i = oneL2 surface
  independent : ∀ i, ∀ᵐ U ∂frameLaw,
    ¬ (0 < clipped (mass i) (rotate U northPole) ∧
       0 < clipped (mass i) (rotate U (neighborCircle 0)))

theorem exists_sphere_trace {k : ℕ} (C : ℕ → SpherePalette k) :
    ∃ T : SphereTrace k, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i v,
      Tendsto (fun n => inner ℝ ((C (φ n)).vector i) v) atTop (𝓝 (inner ℝ (T.mass i) v)) := by
  classical
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  let : MeasurableSpace.CountablyGenerated UnitSphere := inferInstance
  let : IsSeparable surface := inferInstance
  let : SecondCountableTopology (RealL2 surface) := Lp.SecondCountableTopology
  obtain ⟨b,φ,hφ,_,hb⟩ := exists_finite_weak_subseq (fun n => (C n).vector) 1
    (fun n i => (C n).vector_norm i)
  have hr (i : Fin k) : ∀ᵐ x ∂surface, b i x ∈ Icc 0 1 :=
    (weak_limit_nonneg surface (hb i) (fun n => ((C (φ n)).vector_range i).mono fun _ h => h.1)).and
      (weak_limit_le_one surface (hb i) (fun n => ((C (φ n)).vector_range i).mono fun _ h => h.2))
  exact ⟨⟨b, hr, weak_limit_sum surface hb (fun n => (C (φ n)).sum_vector),
    fun i => weak_support_independent (C ∘ φ) i (b i) (hr i) (hb i)⟩, φ, hφ, hb⟩

/-- Classes whose surface mass tends to zero have zero trace in L². -/
theorem trace_mass_zero {k : ℕ} {C : ℕ → SpherePalette k} {T : SphereTrace k} {i : Fin k}
    (hw : ∀ v, Tendsto (fun n => inner ℝ ((C n).vector i) v) atTop (𝓝 (inner ℝ (T.mass i) v)))
    (hz : Tendsto (fun n => surface.real ((C n).carrier i)) atTop (𝓝 0)) : T.mass i = 0 := by
  simp_rw [SpherePalette.mass_eq_inner] at hz
  have hm := tendsto_nhds_unique (hw (oneL2 surface)) hz
  rw [real_inner_comm, oneL2, L2.inner_indicatorConstLp_one, setIntegral_univ] at hm
  exact Lp.eq_zero_iff_ae_eq_zero.mpr ((integral_eq_zero_iff_of_nonneg_ae
    ((T.range i).mono fun _ h => h.1) ((Lp.memLp (T.mass i)).integrable (by norm_num))).mp hm)

/-- A finite collection of trace coordinates covering almost every direction
induces a weakly proper coloring with that many labels. -/
theorem SphereTrace.select {k l : ℕ} [NeZero l] (T : SphereTrace k) (v : Fin l → Fin k)
    (hcover : ∀ᵐ x ∂surface, ∃ i, 0 < clipped (T.mass (v i)) x) :
    ∃ c : UnitSphere → Fin l, Measurable c ∧ WeakSphereColoring c := by
  classical
  let pattern (x : UnitSphere) (i : Fin l) := decide (0 < clipped (T.mass (v i)) x)
  let pick (p : Fin l → Bool) : Fin l := if h : ∃ i, p i = true then h.choose else 0
  let c := pick ∘ pattern
  have hm : Measurable pattern := Measurable.of_eval fun i => by
    have he (x : UnitSphere) : pattern x i =
        if 0 < clipped (T.mass (v i)) x then true else false := by simp [pattern]
    simp_rw [he]
    exact Measurable.ite (measurableSet_lt measurable_const (measurable_clipped _))
      measurable_const measurable_const
  have hsel : ∀ᵐ x ∂surface, 0 < clipped (T.mass (v (c x))) x := by
    filter_upwards [hcover] with x hx
    have hh : ∃ i, pattern x i = true := by simpa [pattern] using hx
    change 0 < clipped (T.mass (v (pick (pattern x)))) x
    rw [show pick (pattern x) = hh.choose from dite_eq_left hh]
    simpa [pattern] using hh.choose_spec
  refine ⟨c, (measurable_of_finite pick).comp hm, ?_⟩
  filter_upwards [(measurePreserving_orbit northPole).quasiMeasurePreserving.ae hsel,
    (measurePreserving_orbit (neighborCircle 0)).quasiMeasurePreserving.ae hsel,
    ae_all_iff.mpr T.independent] with U hu hv hall
  intro he
  apply hall (v (c (rotate U northPole)))
  exact ⟨hu, by rw [he]; exact hv⟩

/-- A weak limit of spherical palettes cannot be supported on just four labels. -/
theorem SphereTrace.not_four {k : ℕ} (T : SphereTrace k) (s : Finset (Fin k))
    (hs : s.card = 4) (hzero : ∀ i ∉ s, T.mass i = 0) : False := by
  classical
  let e : Fin 4 ≃ ↥s := Fintype.equivOfCardEq (by simpa using hs.symm)
  apply sphere_four_impossible
  obtain ⟨c,hm,hc⟩ := T.select (fun a => (e a).val) (by
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ T.mass, oneL2_ae surface,
      ae_all_iff.mpr (fun i => clipped_ae (T.range i)), Lp.coeFn_zero ℝ 2 surface]
      with u hsum hone hclip hzero'
    rw [T.total] at hsum
    by_contra! h
    have null (i) : T.mass i u = 0 := by
      by_cases hi : i ∈ s
      · obtain ⟨a, ha⟩ := e.surjective ⟨i,hi⟩
        have he : (e a).val = i := congrArg Subtype.val ha
        exact (hclip i).symm.trans (le_antisymm (he ▸ h a) (clipped_range ..).1)
      · rw [hzero i hi]
        exact hzero'
    simp [hone, null] at hsum)
  exact cores_of_weak_sphere c hm hc

/-- On every properly partitioned sphere with eight labels, one of any four
prescribed labels has surface measure bounded below uniformly in the palette. -/
theorem uniform_four_mass (s : Finset (Fin 8)) (hs : s.card = 4) :
    ∃ η > (0:ℝ), ∀ P : SpherePalette 8, ∃ i ∈ s, η ≤ surface.real (P.carrier i) := by
  classical
  by_contra! h
  let d (n : ℕ) := 1 / ((n : ℝ) + 1)
  have hd (n) : 0 < d n := by dsimp [d]; positivity
  choose P hP using fun n => h (d n) (hd n)
  obtain ⟨T,φ,hφ,hw⟩ := exists_sphere_trace P
  apply T.not_four (Finset.univ \ s)
  · rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), hs]
    decide
  · intro i hi
    have his : i ∈ s := by simpa using hi
    apply trace_mass_zero (C := P ∘ φ) (hw i)
    apply (squeeze_zero (fun _ => measureReal_nonneg) (fun n => (hP n i his).le)
      tendsto_one_div_add_atTop_nhds_zero_nat).comp hφ.tendsto_atTop

/-- On any compact region the four-fold overlap of the smoothed spatial
classes has integral of smaller order than the squared smoothing radius. -/
theorem fourfold_overlap_littleO (C : ColorClasses 8) {s : Finset (Fin 8)} (hs : s.card = 4)
    {K : Set Space} (hK : IsCompact K) :
    (fun r => ∫ y in K, faceWeight C s r y) =o[𝓝[>] (0:ℝ)] (fun r => r ^ 2) := by
  obtain ⟨η,hη,h⟩ := uniform_four_mass s hs
  apply faceWeight_littleO_of_spherical_lower_bound C s hK hη
  apply ae_restrict_of_ae
  filter_upwards [C.ae_cover_sections] with x hx
  let P : SpherePalette 8 :=
    { carrier := fun i => sectionClass (C.carrier i) x
      measurable := fun i => measurableSet_sectionClass (C.measurable i) _
      disjoint := fun _ _ hij => (C.disjoint hij).preimage _
      cover := hx
      independent := fun i u hu v hv => C.section_independent x i u v hu hv }
  exact h P

/-- The persistent faces of an eight-color partition have at most three vertices. -/
theorem PersistentAt.card_le_three {C : ColorClasses 8} {x : Space} {s : Finset (Fin 8)}
    (hp : PersistentAt C s x) : s.card ≤ 3 := by
  by_contra! h
  obtain ⟨t, hts, ht⟩ := Finset.exists_subset_card_eq (show 4 ≤ s.card by omega)
  exact (hp.mono hts) 1 zero_lt_one (fourfold_overlap_littleO C ht (isCompact_closedBall _ _))

end Lemmata.ThreeSpaceNine
