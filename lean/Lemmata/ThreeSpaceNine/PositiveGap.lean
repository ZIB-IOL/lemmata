module

public import Lemmata.ThreeSpaceNine.DiagonalIntervals
public import Lemmata.ThreeSpaceNine.ChordObstruction

@[expose] public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring Real Metric Set

/-- The diagonal interval at a ends at a simple boundary followed by a gap. -/
structure GapEnd (D : AngularStates) (A : AngularAxis) (i : Bool) (a l : ℝ) : Prop where
  sector : DiagonalInterval D A i a (a+l)
  gap : ∃ δ > 0, ∀ x ∈ Ioo (a+l) (a+l+δ), A.point x ∈ D.fullState 2
  simple : neighborAngle < l → ¬ (A.point (a+l-neighborAngle) ∈ D.support (diagonalState i) ∧
    A.point (a+l) ∈ D.support (diagonalState i))

/-- A long diagonal interval ending in a positive gap starts with the
diagonal, and the interval just after its first unit step has the fifth color. -/
theorem GapEnd.initial {D : AngularStates} {A : AngularAxis} {i : Bool} {a l : ℝ}
    (G : GapEnd D A i a l) (hlen : neighborAngle ≤ l) :
    l ≤ 2*neighborAngle ∧ ∃ ε > 0,
    (∀ x ∈ Ioo a (a+ε), A.point x ∈ D.fullState (diagonalState i)) ∧
    (∀ x ∈ Ioo (a+neighborAngle) (a+neighborAngle+ε), A.point x ∈ D.fullState 2) := by
  let θ := neighborAngle
  have ht : 0 < θ := neighborAngle_bounds.1
  obtain ⟨δ,hδ,hgap⟩ := G.gap
  have right (x) (hx : x ∈ Ioo (a+l-θ) (min (a+l) (a+l-θ+δ))) : A.point x ∈ D.fullState (diagonalState i) := by
    have h₁ := lt_of_lt_of_le hx.2 (min_le_left (a+l) (a+l-θ+δ))
    have h₂ := lt_of_lt_of_le hx.2 (min_le_right (a+l) (a+l-θ+δ))
    have hx' := hgap (x+θ) ⟨by linarith [hx.1],by linarith⟩
    exact D.full_of_missing i (G.sector.excludes x ⟨by linarith [hx.1],h₁⟩) (D.previous_excluded A 2 x hx')
  rcases hlen.eq_or_lt with h | h
  · subst l
    refine ⟨by linarith,min θ δ,lt_min ht hδ,?_,?_⟩
    · intro x hx
      apply right x
      exact ⟨by linarith [hx.1],lt_min (by linarith [hx.2,min_le_left θ δ]) (by linarith [hx.2,min_le_right θ δ])⟩
    · intro x hx
      exact hgap x ⟨hx.1,by linarith [hx.2,min_le_right θ δ]⟩
  · obtain ⟨bit,hb⟩ := G.sector.blocks
    cases bit
    · have hlast : A.point (a+l) ∈ D.support (diagonalState i) := hb.end_support (by linarith)
      have hr : a+l-θ < min (a+l) (a+l-θ+δ) := lt_min (by linarith) (by linarith)
      exact (G.simple h ⟨(A.endpoint_mem (D.closedSupport _) hr (fun x hx => D.fullState_mem_support (right x hx))).1,hlast⟩).elim
    · have bound : l ≤ 2*θ := by
        by_contra! hbig
        let x := a+l/2
        have h₁ : A.point x ∈ D.fullState (diagonalState i) := hb.1 x ⟨by dsimp [x]; linarith,by dsimp [x]; linarith⟩
        have h₂ : A.point x ∈ D.fullState 2 := hb.2 x ⟨by dsimp [x]; linarith,by dsimp [x]; linarith⟩
        have hn : ∀ i : Bool, diagonalState i ≠ 2 := by decide
        exact h₂ _ (hn i) (D.fullState_mem_support h₁)
      refine ⟨bound,l-θ,by linarith,?_,?_⟩
      · intro x hx
        exact hb.1 x ⟨hx.1,by linarith [hx.2]⟩
      · intro x hx
        exact hb.2 x ⟨hx.1,by linarith [hx.2]⟩

/-- A diagonal arc adjacent to a positive gap has width less than one unit step. -/
theorem SquareTraces.gap_arc_short {C V} (D : SquareTraces C V) (A : AngularAxis) (i : Bool) {l : ℝ}
    (hl : l < π) (anti : AntipodalStates D.angularStates A)
    (G : GapEnd D.angularStates A i 0 l) (G' : GapEnd D.angularStates A i π l)
    (prior : ∀ x ∈ Ioo (l-π) 0, A.point x ∉ D.stateSupport (diagonalState i))
    (later : ∀ x ∈ Ioo l π, A.point x ∉ D.stateSupport (diagonalState i)) : l < neighborAngle := by
  by_contra! hlen
  let θ := neighborAngle
  have ht : 0 < θ := neighborAngle_bounds.1
  have hπ : 2*θ < π := neighborAngle_bounds.2
  obtain ⟨bound,δ,hδ,hstart,hnext⟩ := G.initial hlen
  obtain ⟨_,δ',hδ',hstart',_⟩ := G'.initial hlen
  have hp : A.point π ∈ D.stateSupport (diagonalState i) :=
    (A.endpoint_mem (D.angularStates.closedSupport _) (show π < π+δ' by linarith)
      (fun x hx => D.angularStates.fullState_mem_support (hstart' x hx))).1
  have hn := anti π i hp
  rw [← two_mul,show 2*π = 0+2*π by ring,A.point_two_pi] at hn
  let O := A.point ⁻¹' (D.stateSupport (diagonalState (!i)))ᶜ
  have ho : IsOpen O := (D.angularStates.closedSupport _).isOpen_compl.preimage A.continuous_point
  obtain ⟨η,hη,hball⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds (show (0:ℝ) ∈ O from hn))
  let ε := min δ (min η (min (π-l) (min θ (π-2*θ))))
  have hε : 0 < ε := lt_min hδ (lt_min hη (lt_min (sub_pos.mpr hl) (lt_min ht (sub_pos.mpr hπ))))
  have ed : ε ≤ δ := min_le_left _ _
  have small : ε ≤ min η (min (π-l) (min θ (π-2*θ))) := min_le_right _ _
  have eη := small.trans (min_le_left ..)
  have tail' := small.trans (min_le_right ..)
  have el := tail'.trans (min_le_left ..)
  have rem := tail'.trans (min_le_right ..)
  have et := rem.trans (min_le_left ..)
  have eπ := rem.trans (min_le_right ..)
  apply D.no_three_pure_arcs (!i) A hε
  · intro x hx
    rw [Bool.not_not]
    exact D.fullState_pure (hstart x ⟨hx.1,by linarith [hx.2]⟩)
  · intro x hx
    rw [Bool.not_not]
    have hb : x-θ ∈ ball (0:ℝ) η := by
      rw [mem_ball,Real.dist_eq,sub_zero,abs_lt]; constructor <;> linarith [hx.1,hx.2]
    have hX := D.angularStates.fifth_of_missing i (prior (x-θ) ⟨by linarith [hx.1],by linarith [hx.2]⟩) (hball hb)
    have hnot := D.angularStates.next_excluded A 2 (x-θ) hX
    change A.point (x-θ+θ) ∉ D.stateSupport 2 at hnot
    rw [sub_add_cancel] at hnot
    exact D.fullState_pure (D.angularStates.full_of_missing i (G.sector.excludes x ⟨by linarith [hx.1],by linarith [hx.2]⟩) hnot)
  · intro x hx
    have hX := hnext (x-θ) ⟨by linarith [hx.1],by linarith [hx.2]⟩
    have hnot := D.angularStates.next_excluded A 2 (x-θ) hX
    change A.point (x-θ+θ) ∉ D.stateSupport 2 at hnot
    rw [sub_add_cancel] at hnot
    apply D.fullState_pure (D.angularStates.full_of_missing (!i) _ hnot)
    rw [Bool.not_not]
    exact later x ⟨by linarith [hx.1],by linarith [hx.2]⟩

end Lemmata.ThreeSpaceNine
