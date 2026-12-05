module

public import Lemmata.ThreeSpaceColoring.WeakEdge
public import Mathlib.MeasureTheory.Measure.Support

@[expose] public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring Real Set MeasureTheory MeasureTheory.Measure Metric Filter TopologicalSpace
open scoped Topology

/-- Circle charts at the pole may converge to any prescribed tangent frame.
A countable dense subset of the stabilizer suffices, so conull frame
conditions can be imposed throughout the selection. -/
theorem select_frames_at_pole (V : FrameGroup) (P : ℕ → UnitSphere → Prop)
    (hselect : ∀ n : ℕ, ∀ Good : FrameGroup → Prop, (∀ᵐ U ∂frameLaw, Good U) →
      ∃ U, dist (rotate U northPole) (rotate V northPole) < 1/((n:ℝ)+1) ∧ Good U ∧ P n (rotate U northPole))
    {Good : FrameGroup → Prop} (hgood : ∀ᵐ U ∂frameLaw, Good U) :
    ∃ U : ℕ → FrameGroup, Tendsto U atTop (𝓝 V) ∧ (∀ n, Good (U n)) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ n, P (φ n) (rotate (U n) northPole) := by
  let S := {R : FrameGroup | rotate R northPole = northPole}
  let : Nonempty S := ⟨⟨1,rfl⟩⟩
  let : SeparableSpace S := inferInstance
  obtain ⟨D,hD⟩ := exists_dense_seq S
  have hc : ∀ᵐ U ∂frameLaw, ∀ m : ℕ, Good (U * (D m).val) :=
    ae_all_iff.mpr fun m => (measurePreserving_mul_right frameLaw (D m).val).quasiMeasurePreserving.ae hgood
  choose A hdist hA hP using fun n => hselect n _ hc
  obtain ⟨W,_,φ,hφ,hW⟩ := isCompact_univ.tendsto_subseq (fun n => Set.mem_univ (A n))
  have hlim : Tendsto (fun n => rotate (A n) northPole) atTop (𝓝 (rotate V northPole)) :=
    tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
      (fun n => (hdist n).le) tendsto_one_div_add_atTop_nhds_zero_nat)
  have he := tendsto_nhds_unique ((continuous_rotate.comp
    (continuous_id.prodMk continuous_const)).continuousAt.tendsto.comp hW) (hlim.comp hφ.tendsto_atTop)
  change rotate W northPole = rotate V northPole at he
  let R : S := ⟨W⁻¹*V,by
    change rotate (W⁻¹*V) northPole = northPole
    rw [rotate_mul,← he,← rotate_mul,inv_mul_cancel]; rfl⟩
  obtain ⟨a,ha,ha'⟩ := mem_closure_iff_seq_limit.mp (hD R)
  choose m hm using ha
  have hm' : Tendsto (fun n => (D (m n)).val) atTop (𝓝 R.val) :=
    continuous_subtype_val.continuousAt.tendsto.comp (by simpa only [hm] using ha')
  refine ⟨fun n => A (φ n)*(D (m n)).val,?_,fun n => hA (φ n) (m n),φ,hφ,?_⟩
  · simpa only [R,mul_inv_cancel_left,Function.comp_apply] using hW.mul hm'
  · intro n
    rw [rotate_mul,(D (m n)).property]
    exact hP (φ n)

theorem select_frames_from_support {A : Set UnitSphere} (hA : MeasurableSet A) (V : FrameGroup)
    (hp : rotate V northPole ∈ (surface.restrict A).support)
    {G : FrameGroup → Prop} (hG : ∀ᵐ U ∂frameLaw, G U) :
    ∃ U : ℕ → FrameGroup, Tendsto U atTop (𝓝 V) ∧ (∀ n, G (U n)) ∧ ∀ n, rotate (U n) northPole ∈ A := by
  let p := rotate V northPole
  have hsel (n : ℕ) (Good : FrameGroup → Prop) (hg : ∀ᵐ U ∂frameLaw, Good U) :
      ∃ U, dist (rotate U northPole) p < 1/((n:ℝ)+1) ∧ Good U ∧ rotate U northPole ∈ A := by
    let B := ball p (1/((n:ℝ)+1))
    have hpos := (mem_support_iff_forall _).mp hp B (ball_mem_nhds _ (by positivity))
    rw [Measure.restrict_apply measurableSet_ball] at hpos
    have H := (measurePreserving_orbit northPole).measure_preimage (s := B ∩ A) (measurableSet_ball.inter hA).nullMeasurableSet
    rw [← H] at hpos
    by_contra! h
    apply hpos.ne'
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [hg] with U hU hmem
    exact h U hmem.1 hU hmem.2
  obtain ⟨U,hU,hg,_,_,hp'⟩ := select_frames_at_pole V (fun _ x => x ∈ A) hsel hG
  exact ⟨U,hU,hg,hp'⟩

end Lemmata.ThreeSpaceNine
