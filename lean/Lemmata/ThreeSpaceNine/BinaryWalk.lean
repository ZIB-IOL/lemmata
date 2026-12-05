module

public import Lemmata.ThreeSpaceNine.FrameSelection
public import Lemmata.ThreeSpaceColoring.WeakPalette
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving

@[expose] public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring Real Metric Filter Set MeasureTheory MeasureTheory.Measure
open scoped ENNReal RealInnerProductSpace Topology

/-- After taking a subsequence, a small change of frame preserves the label
of almost every endpoint of the two-step walk eventually. -/
theorem exists_walk_label_subseq {k : ℕ} (C : SpherePalette k) (i : Fin k)
    {U : ℕ → FrameGroup} {V : FrameGroup} (hU : Tendsto U atTop (𝓝 V)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ q ∂angleLaw.prod angleLaw, ∀ᶠ n in atTop,
      rotate (U (φ n)) (twoStep q) ∈ C.carrier i ↔ rotate V (twoStep q) ∈ C.carrier i := by
  let R (W : FrameGroup) : C(UnitSphere,UnitSphere) :=
    ⟨rotate W,continuous_rotate.comp (continuous_const.prodMk continuous_id)⟩
  have hc : Continuous R := ContinuousMap.continuous_of_continuous_uncurry R continuous_rotate
  let f (W : FrameGroup) := Lp.compMeasurePreserving (R W) (measurePreserving_rotate W) (C.vector i)
  have he (W : FrameGroup) : f W =ᵐ[surface] (C.carrier i).indicator (fun _ => (1:ℝ)) ∘ rotate W :=
    (Lp.coeFn_compMeasurePreserving _ _).trans ((measurePreserving_rotate W).quasiMeasurePreserving.ae_eq_comp (C.vector_ae i))
  have hl : Tendsto (fun n => f (U n)) atTop (𝓝 (f V)) := (tendsto_const_nhds (x := C.vector i)).compMeasurePreservingLp
    (hc.continuousAt.tendsto.comp hU) (fun n => measurePreserving_rotate (U n)) (measurePreserving_rotate V) (by norm_num)
  obtain ⟨φ,hφ,hp⟩ := (tendstoInMeasure_of_tendsto_Lp hl).exists_seq_tendsto_ae
  refine ⟨φ,hφ,quasiMeasurePreserving_twoStep.ae (p := fun z => ∀ᶠ n in atTop, rotate (U (φ n)) z ∈ C.carrier i ↔ rotate V z ∈ C.carrier i) ?_⟩
  filter_upwards [hp,he V,ae_all_iff.mpr (fun n => he (U (φ n)))] with z hz hv hn
  have hlim := hz.eventually (ball_mem_nhds _ (by norm_num : (0:ℝ) < 1/2))
  filter_upwards [hlim] with n hh
  change dist (f (U (φ n)) z) (f V z) < 1/2 at hh
  rw [hn n,hv] at hh
  by_cases h : rotate (U (φ n)) z ∈ C.carrier i <;> by_cases h' : rotate V z ∈ C.carrier i <;>
    simp [Function.comp_apply,h,h',Real.dist_eq] at hh ⊢ <;> norm_num at hh

abbrev WalkParameters := AngularCircle × AngularCircle

noncomputable def walkMid (q : WalkParameters) := neighborCircle q.2

theorem continuous_walkMid : Continuous walkMid :=
  (show Continuous neighborCircle from (continuous_latitude.comp (continuous_const.prodMk continuous_id)).subtype_mk _).comp continuous_snd

theorem continuous_twoStep : Continuous twoStep := by
  have h : Continuous (fun q : WalkParameters => rotate chordFlip (neighborCircle q.1)) :=
    continuous_rotate.comp (continuous_const.prodMk ((show Continuous neighborCircle from
      (continuous_latitude.comp (continuous_const.prodMk continuous_id)).subtype_mk _).comp continuous_fst))
  exact (continuous_axialMap.comp (continuous_snd.prodMk (continuous_subtype_val.comp h))).subtype_mk _

theorem dist_walk_edges (q : WalkParameters) : dist northPole (walkMid q) = 1 ∧ dist (walkMid q) (twoStep q) = 1 := by
  refine ⟨dist_north_neighbor _,?_⟩
  have he : walkMid q = rotate (axialFrame q.2) (rotate chordFlip northPole) := by
    rw [chordFlip_north,axial_neighbor,zero_add]; rfl
  change dist (walkMid q) (rotate (axialFrame q.2) (rotate chordFlip (neighborCircle q.1))) = 1
  rw [he,dist_rotate,dist_rotate,dist_north_neighbor]

theorem twoStep_origin : twoStep (0,0) = northPole := by
  change rotate (axialFrame 0) (rotate chordFlip (neighborCircle 0)) = northPole
  rw [← chordFlip_north,chordFlip_twice,axial_north]

/-- Typical frames put almost all middle and final points in the spherical partition. -/
theorem ae_frame_walk_mem
    (F : WalkParameters → UnitSphere) (hm : Measurable F) {A : Set UnitSphere}
    (hA : MeasurableSet A) (ha : ∀ᵐ u ∂surface, u ∈ A) :
    ∀ᵐ U ∂frameLaw, ∀ᵐ q ∂angleLaw.prod angleLaw, rotate U (F q) ∈ A := by
  apply (ae_ae_comm (p := fun U q => rotate U (F q) ∈ A)
    (hA.preimage (continuous_rotate.measurable.comp (measurable_fst.prodMk (hm.comp measurable_snd))))).mpr
  exact .of_forall fun q => (measurePreserving_orbit (F q)).quasiMeasurePreserving.ae ha

def BinaryOn {k : ℕ} (C : SpherePalette k) (i j : Fin k) (O : Set UnitSphere) : Prop :=
  ∀ᵐ u ∂surface, u ∈ O → u ∈ C.carrier i ∪ C.carrier j

private theorem walk_binary_frames {k : ℕ} {C : SpherePalette k} {i j : Fin k} {O P : Set UnitSphere}
    (ho : IsOpen O) (hp : IsOpen P) (hO : BinaryOn C i j O) (hP : BinaryOn C i j P) :
    ∀ᵐ W ∂frameLaw, ∀ᵐ q ∂angleLaw.prod angleLaw,
      (rotate W (walkMid q) ∈ P → rotate W (walkMid q) ∈ C.carrier i ∪ C.carrier j) ∧
      (rotate W (twoStep q) ∈ O → rotate W (twoStep q) ∈ C.carrier i ∪ C.carrier j) := by
  have H (F : WalkParameters → UnitSphere) (hm : Measurable F) (T : Set UnitSphere)
      (hT : IsOpen T) (hg : BinaryOn C i j T) := ae_frame_walk_mem F hm
    (hT.measurableSet.compl.union ((C.measurable i).union (C.measurable j))) (hg.mono fun u h => or_iff_not_imp_left.mpr fun hn => h (not_not.mp hn))
  filter_upwards [H walkMid continuous_walkMid.measurable P hp hP,H twoStep measurable_twoStep O ho hO] with W h₀ h₁
  filter_upwards [h₀,h₁] with q h₀ h₁
  exact ⟨fun h => h₀.resolve_left (fun hn => hn h), fun h => h₁.resolve_left (fun hn => hn h)⟩

/-- A supported starting color determines the endpoint of every typical
two-step walk whose intermediate and final points stay in the binary patches. -/
theorem binary_walk_from_support {k : ℕ} {C : SpherePalette k} {i j : Fin k} (V : FrameGroup)
    {O P : Set UnitSphere} (ho : IsOpen O) (hp : IsOpen P) (hO : BinaryOn C i j O) (hP : BinaryOn C i j P)
    (hs : rotate V northPole ∈ (surface.restrict (C.carrier i)).support) :
    ∀ᵐ q ∂angleLaw.prod angleLaw, rotate V (walkMid q) ∈ P → rotate V (twoStep q) ∈ O → rotate V (twoStep q) ∈ C.carrier i := by
  obtain ⟨U,hU,hg,hi⟩ := select_frames_from_support (C.measurable i) V hs (walk_binary_frames ho hp hO hP)
  obtain ⟨φ,hφ,hcarry⟩ := exists_walk_label_subseq C i hU
  have H (z : UnitSphere) : Tendsto (fun n => rotate (U (φ n)) z) atTop (𝓝 (rotate V z)) :=
    (continuous_rotate.comp (continuous_id.prodMk continuous_const)).continuousAt.tendsto.comp (hU.comp hφ.tendsto_atTop)
  filter_upwards [ae_all_iff.mpr (fun n => hg (φ n)),hcarry] with q hq hlim hmid hend
  obtain ⟨n,hm,he,hl⟩ := ((H (walkMid q)).eventually (hp.mem_nhds hmid) |>.and
    (((H (twoStep q)).eventually (ho.mem_nhds hend)).and hlim)).exists
  have hdist := dist_walk_edges q
  have hmid' := ((hq n).1 hm).resolve_left (fun h => C.independent i _ (hi _) _ h ((dist_rotate ..).trans hdist.1))
  exact hl.mp (((hq n).2 he).resolve_right (fun h => C.independent j _ hmid' _ h ((dist_rotate ..).trans hdist.2)))

end Lemmata.ThreeSpaceNine
