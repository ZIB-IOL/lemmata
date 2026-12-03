module

public import Lemmata.ThreeSpaceColoring.SphericalSections
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.MeasureTheory.Function.LpSpace.CompleteOfCompleteLp

/-! # Weak limits of finite spherical palettes

The Hilbert-space compactness lemmas adapt OpenAI's
`OAI.Geometry.PlaneColoring.Compactness`, Apache-2.0. -/

public section


namespace Lemmata.ThreeSpaceColoring

noncomputable section
open Filter Topology
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace.SeparableSpace E]
@[expose] def weakHilbert (v : E) : WeakDual ℝ E := StrongDual.toWeakDual (InnerProductSpace.toDual ℝ E v)
omit [TopologicalSpace.SeparableSpace E] in
@[simp] lemma weakHilbert_apply (v w : E) : weakHilbert v w = ⟪v,w⟫ := rfl
lemma exists_finite_weak_subseq {ι : Type*} [Finite ι] (f : ℕ → ι → E) (C : ℝ)
    (hf : ∀ n i, ‖f n i‖ ≤ C) :
    ∃ b : ι → E, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      (∀ i, ‖b i‖ ≤ C) ∧ ∀ i v, Tendsto (fun n => ⟪f (φ n) i,v⟫) atTop (𝓝 ⟪b i,v⟫) := by
  let K : Set (WeakDual ℝ E) := WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 C
  have hK : IsCompact K := WeakDual.isCompact_closedBall 0 C
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let : TopologicalSpace.MetrizableSpace K := WeakDual.metrizable_of_isCompact ℝ E K hK
  let u : ℕ → ι → K := fun n i => ⟨weakHilbert (f n i), by
    simpa only [K,Set.mem_preimage,Metric.mem_closedBall,dist_zero_right,weakHilbert,
      StrongDual.toStrongDual_toWeakDual,LinearIsometryEquiv.norm_map] using hf n i⟩
  obtain ⟨b,_,φ,hφ,hb⟩ := (isCompact_univ : IsCompact (Set.univ : Set (ι → K))).isSeqCompact.subseq_of_frequently_in
    (Filter.Eventually.frequently (Filter.Eventually.of_forall (fun n => Set.mem_univ (u n))))
  refine ⟨fun i => (InnerProductSpace.toDual ℝ E).symm (WeakDual.toStrongDual (b i).1),φ,hφ,?_,?_⟩
  · intro i
    simpa only [LinearIsometryEquiv.norm_map,K,Set.mem_preimage,Metric.mem_closedBall,dist_zero_right] using (b i).2
  · intro i v
    have ht := ((WeakDual.eval_continuous v).comp continuous_subtype_val).tendsto (b i)
      |>.comp ((continuous_apply i).tendsto b |>.comp hb)
    change Tendsto (fun n => ⟪f (φ n) i,v⟫) atTop (𝓝 ((b i).1 v)) at ht
    simpa only [InnerProductSpace.toDual_symm_apply,WeakDual.toStrongDual_apply] using ht
end

noncomputable section
open MeasureTheory Filter Topology
open scoped RealInnerProductSpace
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
abbrev RealL2 := Lp ℝ 2 μ
@[expose] def oneL2 : RealL2 μ := indicatorConstLp 2 MeasurableSet.univ (measure_ne_top μ Set.univ) 1
lemma oneL2_ae : oneL2 μ =ᵐ[μ] (fun _ => (1 : ℝ)) := by
  simpa only [oneL2,Set.indicator_univ] using (indicatorConstLp_coeFn (p := 2) (hs := MeasurableSet.univ)
    (hμs := measure_ne_top μ Set.univ) (c := (1 : ℝ)))
lemma weak_limit_nonneg {f : ℕ → RealL2 μ} {b : RealL2 μ}
    (ht : ∀ v, Tendsto (fun n => ⟪f n,v⟫) atTop (𝓝 ⟪b,v⟫))
    (hf : ∀ n, 0 ≤ᵐ[μ] f n) : 0 ≤ᵐ[μ] b := by
  apply ae_nonneg_of_forall_setIntegral_nonneg (MemLp.integrable (by norm_num) (Lp.memLp b))
  intro s hs hμs
  have h := ht (indicatorConstLp 2 hs hμs.ne 1)
  have he (v : RealL2 μ) : ⟪v,indicatorConstLp 2 hs hμs.ne 1⟫ = ∫ x in s, v x ∂μ := by
    rw [real_inner_comm,L2.inner_indicatorConstLp_one]
  simp_rw [he] at h
  exact ge_of_tendsto h (Eventually.of_forall fun n => integral_nonneg_of_ae (ae_restrict_of_ae (hf n)))
lemma weak_limit_le_one {f : ℕ → RealL2 μ} {b : RealL2 μ}
    (ht : ∀ v, Tendsto (fun n => ⟪f n,v⟫) atTop (𝓝 ⟪b,v⟫))
    (hf : ∀ n, f n ≤ᵐ[μ] (fun _ => (1 : ℝ))) : b ≤ᵐ[μ] (fun _ => (1 : ℝ)) := by
  have hh : 0 ≤ᵐ[μ] (oneL2 μ-b) := weak_limit_nonneg μ
    (f := fun n => oneL2 μ-f n) (fun v => by simpa only [inner_sub_left] using tendsto_const_nhds.sub (ht v)) (fun n => by
      filter_upwards [Lp.coeFn_sub (oneL2 μ) (f n),oneL2_ae μ,hf n] with x hx h1 hn
      simpa only [hx,Pi.sub_apply,Pi.zero_apply,h1,sub_nonneg] using hn)
  filter_upwards [hh,Lp.coeFn_sub (oneL2 μ) b,oneL2_ae μ] with x hx he h1
  simpa only [he,Pi.sub_apply,Pi.zero_apply,h1,sub_nonneg] using hx
lemma weak_limit_sum {ι : Type*} [Fintype ι] {f : ℕ → ι → RealL2 μ} {b : ι → RealL2 μ}
    (ht : ∀ i v, Tendsto (fun n => ⟪f n i,v⟫) atTop (𝓝 ⟪b i,v⟫))
    (hf : ∀ n, ∑ i, f n i = oneL2 μ) : ∑ i, b i = oneL2 μ := by
  apply ext_inner_right ℝ
  intro v
  have hh := tendsto_finsetSum Finset.univ (fun i _ => ht i v)
  simp_rw [← sum_inner,hf] at hh
  exact tendsto_nhds_unique hh tendsto_const_nhds
end


open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal

/-- A Borel partition of almost every unit direction into independent classes. -/
structure SpherePalette (k : ℕ) where
  carrier : Fin k → Set UnitSphere
  measurable : ∀ i, MeasurableSet (carrier i)
  disjoint : Pairwise (Function.onFun Disjoint carrier)
  cover : ∀ᵐ u ∂surface, ∃ i, u ∈ carrier i
  independent : ∀ i, ∀ u ∈ carrier i, ∀ v ∈ carrier i, dist u v ≠ 1

@[expose] noncomputable def SpherePalette.vector {k : ℕ} (C : SpherePalette k) (i : Fin k) :
    RealL2 surface := indicatorConstLp 2 (C.measurable i) (measure_ne_top _ _) 1

theorem SpherePalette.vector_ae {k : ℕ} (C : SpherePalette k) (i : Fin k) :
    C.vector i =ᵐ[surface] (C.carrier i).indicator (fun _ => (1 : ℝ)) :=
  indicatorConstLp_coeFn

theorem SpherePalette.vector_range {k : ℕ} (C : SpherePalette k) (i : Fin k) :
    ∀ᵐ x ∂surface, (C.vector i) x ∈ Icc 0 1 := by
  classical
  filter_upwards [C.vector_ae i] with x hx
  by_cases h : x ∈ C.carrier i <;> simp [hx, h]

theorem SpherePalette.vector_norm {k : ℕ} (C : SpherePalette k) (i : Fin k) :
    ‖C.vector i‖ ≤ 1 := by
  have H := norm_indicatorConstLp_le (p := 2) (hs := C.measurable i) (hμs := measure_ne_top surface _) (c := (1 : ℝ))
  refine H.trans ?_
  simp only [norm_one, one_mul]
  exact Real.rpow_le_one measureReal_nonneg measureReal_le_one (by positivity)

theorem SpherePalette.sum_vector {k : ℕ} (C : SpherePalette k) :
    ∑ i, C.vector i = oneL2 surface := by
  classical
  apply Lp.ext
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ C.vector,
    ae_all_iff.mpr C.vector_ae, C.cover, oneL2_ae surface] with x hsum hx hcover hone
  obtain ⟨i, hi⟩ := hcover
  rw [hsum, hone, Finset.sum_eq_single i]
  · simp [hx i, hi]
  · intro j _ hji
    simp [hx j, show x ∉ C.carrier j from fun hj => disjoint_left.mp (C.disjoint hji) hj hi]
  · simp

theorem SpherePalette.mass_eq_inner {k : ℕ} (C : SpherePalette k) (i : Fin k) :
    surface.real (C.carrier i) = inner ℝ (C.vector i) (oneL2 surface) := by
  simpa only [inter_univ, SpherePalette.vector, oneL2] using (L2.real_inner_indicatorConstLp_one_indicatorConstLp_one
    (μ := surface) (C.measurable i) MeasurableSet.univ).symm

/-- Failure of quantitative exclusion yields a fixed triple whose total mass
vanishes along a sequence of proper palettes. -/
theorem exists_vanishing_triple (hf : ¬ UniformSphereExclusion) :
    ∃ i j l : Fin 7, i ≠ j ∧ i ≠ l ∧ j ≠ l ∧ ∃ C : ℕ → SpherePalette 7,
    Tendsto (fun n => surface.real ((C n).carrier i) + surface.real ((C n).carrier j) +
      surface.real ((C n).carrier l)) atTop (𝓝 0) := by
  classical
  unfold UniformSphereExclusion at hf
  push Not at hf
  have H (n : ℕ) := hf (1 / ((n : ℝ)+1)) (by positivity)
  have ex (n : ℕ) : ∃ t : Fin 7 × Fin 7 × Fin 7, ∃ C : SpherePalette 7,
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧
      surface.real (C.carrier t.1) + surface.real (C.carrier t.2.1) +
        surface.real (C.carrier t.2.2) < 1 / ((n : ℝ)+1) := by
    obtain ⟨A, hm, hd, hc, hp, i, j, l, hij, hil, hjl, hlt⟩ := H n
    exact ⟨(i,j,l), ⟨A, hm, hd, hc, hp⟩, hij, hil, hjl, hlt⟩
  obtain ⟨⟨i,j,l⟩, hfreq⟩ := (frequently_exists (l := (atTop : Filter ℕ))).mp (Eventually.of_forall ex).frequently
  let P (n : ℕ) := ∃ C : SpherePalette 7, i ≠ j ∧ i ≠ l ∧ j ≠ l ∧
    surface.real (C.carrier i) + surface.real (C.carrier j) + surface.real (C.carrier l) < 1 / ((n : ℝ)+1)
  obtain ⟨φ,hφ,hp⟩ := subseq_forall_of_frequently (p := P) (x := id) tendsto_id hfreq
  choose C hij hil hjl hsmall using hp
  refine ⟨i,j,l,hij 0,hil 0,hjl 0,C, ?_⟩
  apply squeeze_zero (fun n => by positivity) (fun n => (hsmall n).le)
  exact tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ

/-- A common weak limit preserves the partition of unity and the interval
bounds. Three coordinates of this limit vanish in $L^2$. -/
theorem exists_weak_palette_of_not_uniform (hf : ¬ UniformSphereExclusion) :
    ∃ i j l : Fin 7, i ≠ j ∧ i ≠ l ∧ j ≠ l ∧ ∃ C : ℕ → SpherePalette 7,
    ∃ b : Fin 7 → RealL2 surface,
      (∀ a v, Tendsto (fun n => inner ℝ ((C n).vector a) v) atTop (𝓝 (inner ℝ (b a) v))) ∧
      (∀ a, ∀ᵐ x ∂surface, b a x ∈ Icc 0 1) ∧ (∑ a, b a = oneL2 surface) ∧
      b i = 0 ∧ b j = 0 ∧ b l = 0 := by
  classical
  obtain ⟨i,j,l,hij,hil,hjl,C,hvan⟩ := exists_vanishing_triple hf
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  obtain ⟨b,φ,hφ,_,hb⟩ := exists_finite_weak_subseq (fun n => (C n).vector) 1
    (fun n a => (C n).vector_norm a)
  have hr (a : Fin 7) : ∀ᵐ x ∂surface, b a x ∈ Icc 0 1 := by
    have hn (n : ℕ) := (C (φ n)).vector_range a
    exact (weak_limit_nonneg surface (hb a) (fun n => (hn n).mono fun _ h => h.1)).and
      (weak_limit_le_one surface (hb a) (fun n => (hn n).mono fun _ h => h.2))
  refine ⟨i,j,l,hij,hil,hjl,C ∘ φ,b,hb,hr,weak_limit_sum surface hb (fun n => (C (φ n)).sum_vector), ?_⟩
  let m (a : Fin 7) := inner ℝ (b a) (oneL2 surface)
  have hm (a) : Tendsto (fun n => surface.real ((C (φ n)).carrier a)) atTop (𝓝 (m a)) := by
    simpa only [SpherePalette.mass_eq_inner] using hb a (oneL2 surface)
  have hsum : m i + m j + m l = 0 := tendsto_nhds_unique (((hm i).add (hm j)).add (hm l))
    (hvan.comp hφ.tendsto_atTop)
  have hpos (a) : 0 ≤ m a := ge_of_tendsto' (hm a) (fun _ => measureReal_nonneg)
  have hz (a) (ha : m a = 0) : b a = 0 := by
    have he : m a = ∫ x, b a x ∂surface := by
      change inner ℝ (b a) (oneL2 surface) = _
      rw [real_inner_comm, oneL2, L2.inner_indicatorConstLp_one, setIntegral_univ]
    have hbint := (Lp.memLp (b a)).integrable (by norm_num : (1:ℝ≥0∞) ≤ 2)
    have hzero := (integral_eq_zero_iff_of_nonneg_ae ((hr a).mono fun _ h => h.1) hbint).mp (he.symm.trans ha)
    exact Lp.eq_zero_iff_ae_eq_zero.mpr hzero
  exact ⟨hz i (by linarith [hpos i,hpos j,hpos l]), hz j (by linarith [hpos i,hpos j,hpos l]),
    hz l (by linarith [hpos i,hpos j,hpos l])⟩

end Lemmata.ThreeSpaceColoring
