module

public import Lemmata.ThreeSpaceNine.PairTransport

@[expose] public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring Real Set Filter MeasureTheory MeasureTheory.Measure

/-- The state at a typical direction and the three closed essential supports. -/
structure AngularStates where
  state : AngularCircle → Fin 3
  support : Fin 3 → Set AngularCircle
  closedSupport : ∀ i, IsClosed (support i)
  ownSupport : ∀ᵐ t ∂angleLaw, t ∈ support (state t)
  proper : ∀ᵐ t ∂angleLaw, state t ≠ state (t+(neighborAngle:AngularCircle))
  openExclusion : ∀ (O : Set AngularCircle) (i : Fin 3), IsOpen O →
    (∀ᵐ t ∂angleLaw, t ∈ O → state t ≠ i) → O ⊆ (support i)ᶜ

noncomputable def SquareTraces.angularStates {C V} (D : SquareTraces C V) : AngularStates where
  state := D.state
  support := D.stateSupport
  closedSupport _ := Measure.isClosed_support
  ownSupport := by
    have H (i : Fin 3) : ∀ᵐ t ∂angleLaw, D.state t = i → t ∈ D.stateSupport i :=
      (ae_restrict_iff' (measurableSet_eq_fun D.measurable_state measurable_const)).mp Measure.support_mem_ae
    exact (ae_all_iff.mpr H).mono fun t h => h _ rfl
  proper := D.proper
  openExclusion O i ho he := by
    apply Measure.subset_compl_support_of_isOpen ho
    rw [Measure.restrict_apply ho.measurableSet]
    exact measure_eq_zero_iff_ae_notMem.mpr (he.mono fun t ht h => ht h.1 h.2)

end Lemmata.ThreeSpaceNine
