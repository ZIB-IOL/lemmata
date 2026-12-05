module

public import Lemmata.ThreeSpaceNine.AngularCompatibility
public import Lemmata.ThreeSpaceNine.AngularPalette
public import Mathlib.MeasureTheory.Measure.Support
public import Lemmata.ThreeSpaceNine.AngularTraces

@[expose] public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring Real Set MeasureTheory MeasureTheory.Measure Metric Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace

/-- Some admissible limiting circle at this pole avoids all the specified labels. -/
def AvoidableAt {k : ℕ} (C : SpherePalette k) (V : FrameGroup) (s : Finset (Fin k)) : Prop :=
  ∃ T : AngularTrace k, IsAngularTraceAt C V T ∧ ∀ i ∈ s, T.mass i = 0

theorem PersistentPairAt.avoidable {k : ℕ} {C : SpherePalette k} {i j : Fin k} (V : FrameGroup)
    (hp : PersistentPairAt (C.carrier i) (C.carrier j) (rotate V northPole)) :
    AvoidableAt C V {i,j} := by
  obtain ⟨T,ht,hi,hj⟩ := hp.avoiding_trace V
  exact ⟨T,ht,by intro l hl; simp only [Finset.mem_insert,Finset.mem_singleton] at hl; rcases hl with rfl | rfl <;> assumption⟩

theorem avoidable_singleton_of_support {k : ℕ} {C : SpherePalette k} (V : FrameGroup) (i : Fin k)
    (hp : rotate V northPole ∈ (surface.restrict (C.carrier i)).support) :
    AvoidableAt C V {i} := by
  classical
  obtain ⟨U,hU,hg,hP⟩ := select_frames_from_support (C.measurable i) V hp (ae_admissibleCircle C (1/2))
  obtain ⟨T,ψ,hψ,hw⟩ := exists_angular_trace C hg
  refine ⟨T,⟨U ∘ ψ,fun _ => 1/2,hU.comp hψ.tendsto_atTop,tendsto_const_nhds,(fun n => hg (ψ n)),hw⟩,?_⟩
  · intro l hl
    have hli : l = i := Finset.mem_singleton.mp hl
    subst l
    have he (n) : circleVector C (U n) (1/2) i = 0 := by
      have empty : chartClass C (U n) (1/2) i = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro a ha
        apply C.independent i _ (hP n) _ ha
        have hlat : sphereLatitude ((1/2:ℝ),a) = neighborCircle a := by
          apply Subtype.ext; change latitude _ _ = latitude _ _; norm_num
        change dist (rotate (U n) northPole) (rotate (U n) (sphereLatitude ((1/2:ℝ),a))) = 1
        rw [hlat,dist_rotate,dist_north_neighbor]
      apply Lp.eq_zero_iff_ae_eq_zero.mpr
      filter_upwards [circleVector_ae C (U n) (1/2) i] with t ht
      rw [empty,indicator_empty] at ht
      exact ht
    have htest := hw i (T.mass i)
    simp only [he,inner_zero_left] at htest
    exact inner_self_eq_zero.mp (tendsto_nhds_unique htest tendsto_const_nhds)

/-- Any finite list of avoidable sets leaves a nonbipartite disjointness
graph on the palettes of size at most two escaping every listed set. -/
theorem avoiding_states_nonbipartite {n : ℕ} {C : SpherePalette 5} {V : FrameGroup}
    (Z : Fin n → Finset (Fin 5)) (hz : ∀ j, AvoidableAt C V (Z j))
    (side : Finset (Fin 5) → Bool) :
    ∃ a b : Finset (Fin 5), a.card ≤ 2 ∧ b.card ≤ 2 ∧
      (∀ j, ¬ a ⊆ Z j) ∧ (∀ j, ¬ b ⊆ Z j) ∧ Disjoint a b ∧ side a = side b := by
  classical
  choose T ht hzero using hz
  let A := angularPalette T
  have hex : ∀ᵐ t ∂angleLaw, ∀ j, ¬ A t ⊆ Z j := by
    filter_upwards [ae_all_iff.mpr (fun j => (T j).positive_outside (hzero j))] with t h j hsub
    obtain ⟨i,hi,hpos⟩ := h j
    exact hi (hsub ((mem_angularPalette ..).mpr ⟨j,hpos⟩))
  have hg := (angularPalette_card_le_two ht).and hex
  have hs := (eventually_add_right_iff angleLaw (neighborAngle:AngularCircle)).mpr hg
  by_contra! h
  let U := {t | side (A t) = true}
  have hm : MeasurableSet U := measurableSet_eq_fun
    ((measurable_of_finite side).comp (measurable_angularPalette T)) measurable_const
  apply no_alternating_neighbor_set hm.nullMeasurableSet
  apply volume_ac_angleLaw.ae_le
  filter_upwards [hg,hs,angularPalette_disjoint_shift ht] with t h1 h2 hd
  have H := h _ _ h1.1 h2.1 h1.2 h2.2 hd
  change side (A (t+_)) = true ↔ ¬ side (A t) = true
  cases e : side (A t) <;> cases f : side (A (t+(neighborAngle:AngularCircle))) <;> simp_all [A]

end Lemmata.ThreeSpaceNine
