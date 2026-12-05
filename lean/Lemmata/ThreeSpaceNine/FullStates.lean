module

public import Lemmata.ThreeSpaceNine.AngularStates
public import Lemmata.ThreeSpaceNine.InverseFans

@[expose] public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring Real Set Filter MeasureTheory MeasureTheory.Measure Topology

noncomputable def AngularStates.fullState (D : AngularStates) (i : Fin 3) : Set AngularCircle :=
  {t | ∀ j, j ≠ i → t ∉ D.support j}

theorem AngularStates.isOpen_fullState (D : AngularStates) (i : Fin 3) : IsOpen (D.fullState i) := by
  unfold fullState
  rw [Set.ofPred_forall]
  apply isOpen_iInter_of_finite
  intro j
  by_cases h : j = i
  · simp [h]
  · change IsOpen {t | j ≠ i → t ∉ D.support j}
    convert (D.closedSupport j).isOpen_compl using 1
    ext t
    exact ⟨fun ht => ht h,fun ht _ => ht⟩

theorem AngularStates.ae_fullState_eq (D : AngularStates) (i : Fin 3) :
    ∀ᵐ u ∂angleLaw, u ∈ D.fullState i → D.state u = i :=
  D.ownSupport.mono fun u hu hi => by
    by_contra hn
    exact hi (D.state u) hn hu

theorem AngularStates.fullState_mem_support (D : AngularStates) {t : AngularCircle} {i : Fin 3}
    (h : t ∈ D.fullState i) : t ∈ D.support i := by
  by_contra hn
  let O := D.fullState i ∩ (D.support i)ᶜ
  have ho : IsOpen O := (D.isOpen_fullState i).inter (D.closedSupport i).isOpen_compl
  have hp := ho.measure_pos angleLaw ⟨t,h,hn⟩
  apply hp.ne'
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [D.ownSupport,D.ae_fullState_eq i] with u hs hf ⟨h₁,h₂⟩
  rw [hf h₁] at hs
  exact h₂ hs

theorem AngularStates.fullState_excludes_previous (D : AngularStates) (i : Fin 3) (t : AngularCircle)
    (ht : t+(neighborAngle:AngularCircle) ∈ D.fullState i) : t ∉ D.support i := by
  let f (t : AngularCircle) := t+(neighborAngle:AngularCircle)
  have he : ∀ᵐ u ∂angleLaw, u ∈ D.fullState i → D.state u = i := D.ae_fullState_eq i
  exact D.openExclusion (f ⁻¹' D.fullState i) i ((D.isOpen_fullState i).preimage (continuous_id.add continuous_const)) (by
      filter_upwards [D.proper,(eventually_add_right_iff angleLaw (neighborAngle:AngularCircle)).mpr he] with u hp hi hu hs
      exact hp (hs.trans (hi hu).symm)) ht

theorem AngularStates.fullState_excludes_next (D : AngularStates) (i : Fin 3) (t : AngularCircle)
    (ht : t ∈ D.fullState i) : t+(neighborAngle:AngularCircle) ∉ D.support i := by
  let f (t : AngularCircle) := t-(neighborAngle:AngularCircle)
  have he : ∀ᵐ u ∂angleLaw, u ∈ D.fullState i → D.state u = i := D.ae_fullState_eq i
  have hp := (eventually_add_right_iff angleLaw (-(neighborAngle:AngularCircle))).mpr (D.proper.and he)
  apply D.openExclusion (f ⁻¹' D.fullState i) i
    ((D.isOpen_fullState i).preimage (continuous_id.sub continuous_const)) _ (by simpa [f] using ht)
  filter_upwards [hp] with u hu hf hi
  have eq : u+(-(neighborAngle:AngularCircle))+(neighborAngle:AngularCircle) = u := by abel
  rw [eq] at hu
  exact hu.1 ((hu.2 hf).trans hi.symm)

theorem SquareTraces.fullState_pure {C V} (D : SquareTraces C V) {t : AngularCircle} {d : Bool}
    (ht : t ∈ D.angularStates.fullState (diagonalState d)) : t ∈ D.pureState d :=
  mem_essentialInterior_of_mem_open (D.angularStates.isOpen_fullState _) ht (D.angularStates.ae_fullState_eq _)

theorem SquareTraces.excludes_outside_splits {C V} (D : SquareTraces C V) (L : SquareStrips C V)
    (d : Bool) {O : Set AngularCircle} (ho : IsOpen O)
    (h : ∀ t ∈ O, ∀ r, t ∉ splitRegion L.azimuth d r) : O ⊆ (D.stateSupport (diagonalState d))ᶜ := by
  apply D.angularStates.openExclusion O (diagonalState d) ho
  filter_upwards [L.diagonal_regions D d] with t he ht hd
  obtain ⟨r,hr⟩ := he hd
  exact h t ht r hr

end Lemmata.ThreeSpaceNine
