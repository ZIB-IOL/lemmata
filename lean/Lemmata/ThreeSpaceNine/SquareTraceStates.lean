module

public import Lemmata.ThreeSpaceNine.OneSidedTraces
public import Lemmata.ThreeSpaceNine.AngularPalette

@[expose] public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring Real Set MeasureTheory MeasureTheory.Measure Metric Filter
open scoped ENNReal Topology

def squareStart (j : Fin 4) : Fin 5 := j.castSucc
def squareEnd (j : Fin 4) : Fin 5 := (j+1).castSucc
def squareEdge (j : Fin 4) : Finset (Fin 5) := {squareStart j,squareEnd j}

/-- Four traces avoid the edges of the square and two fixed-axis traces
record the two one-sided limits at its neighbor circle. -/
structure SquareTraces (C : SpherePalette 5) (V : FrameGroup) where
  trace : Fin 4 ⊕ Bool → AngularTrace 5
  isTrace : ∀ j, IsAngularTraceAt C V (trace j)
  avoids : ∀ j i, i ∈ squareEdge j → (trace (.inl j)).mass i = 0
  side : ∀ s, OneSidedTrace C V s (trace (.inr s))

/-- The diagonal states have values zero and one. The remaining state has value two. -/
def squareState (a : Finset (Fin 5)) : Fin 3 :=
  if 4 ∈ a then 2 else if 0 ∈ a then 0 else 1

private theorem finite_square_states : ∀ a : Finset (Fin 5), a.card ≤ 2 →
    (∀ j, ¬ a ⊆ squareEdge j) →
    (squareState a = 0 ↔ a = {0,2}) ∧ (squareState a = 1 ↔ a = {1,3}) ∧
    (squareState a = 2 ↔ 4 ∈ a) := by decide +kernel

noncomputable def SquareTraces.state {C V} (D : SquareTraces C V) (t : AngularCircle) : Fin 3 :=
  squareState (angularPalette D.trace t)

theorem SquareTraces.measurable_state {C V} (D : SquareTraces C V) : Measurable D.state :=
  (measurable_of_finite squareState).comp (measurable_angularPalette D.trace)

theorem SquareTraces.states {C V} (D : SquareTraces C V) :
    ∀ᵐ t ∂angleLaw, (D.state t = 0 ↔ angularPalette D.trace t = {0,2}) ∧
      (D.state t = 1 ↔ angularPalette D.trace t = {1,3}) ∧
      (D.state t = 2 ↔ 4 ∈ angularPalette D.trace t) := by
  filter_upwards [angularPalette_card_le_two D.isTrace,ae_all_iff.mpr (fun j =>
    (D.trace (.inl j)).positive_outside (D.avoids j))] with t hc hh
  apply finite_square_states _ hc
  intro j hs
  obtain ⟨i,hi,hpos⟩ := hh j
  exact hi (hs ((mem_angularPalette ..).mpr ⟨.inl j,hpos⟩))

theorem SquareTraces.proper {C V} (D : SquareTraces C V) :
    ∀ᵐ t ∂angleLaw, D.state t ≠ D.state (t+(neighborAngle:AngularCircle)) := by
  filter_upwards [D.states,(eventually_add_right_iff angleLaw (neighborAngle:AngularCircle)).mpr D.states,
    angularPalette_disjoint_shift D.isTrace] with t ht hu hd he
  have hs : ∀ l : Fin 3, D.state t = l → D.state (t+(neighborAngle:AngularCircle)) = l →
      ¬ Disjoint (angularPalette D.trace t) (angularPalette D.trace (t+(neighborAngle:AngularCircle))) := by
    intro l hl hr h
    fin_cases l
    · rw [ht.1.mp hl,hu.1.mp hr] at h; simp at h
    · rw [ht.2.1.mp hl,hu.2.1.mp hr] at h; simp at h
    · exact Finset.disjoint_left.mp h (ht.2.2.mp hl) (hu.2.2.mp hr)
  exact hs _ rfl he.symm hd

/-- Each of the two diagonals and the state containing the fifth color occurs
with positive angular measure. Omitting one would force binary alternation. -/
theorem SquareTraces.state_positive {C V} (D : SquareTraces C V) (i : Fin 3) :
    0 < angleLaw {t | D.state t = i} := by
  classical
  by_contra! h
  have hmiss := measure_eq_zero_iff_ae_notMem.mp (nonpos_iff_eq_zero.mp h)
  let j := i+1
  have H : ∀ i a b : Fin 3, a ≠ i → b ≠ i → a ≠ b → (b = i+1 ↔ a ≠ i+1) := by decide
  apply no_alternating_neighbor_set (A := {t | D.state t = j})
    (measurableSet_eq_fun D.measurable_state measurable_const).nullMeasurableSet
  apply volume_ac_angleLaw.ae_le
  filter_upwards [hmiss,(eventually_add_right_iff angleLaw (neighborAngle:AngularCircle)).mpr hmiss,D.proper]
    with t ht hu hp
  exact H i _ _ ht hu hp

end Lemmata.ThreeSpaceNine
