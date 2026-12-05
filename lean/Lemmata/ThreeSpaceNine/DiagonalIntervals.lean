module

public import Lemmata.ThreeSpaceNine.CycleGraphs
public import Lemmata.ThreeSpaceNine.SectorBlocks
public import Lemmata.ThreeSpaceNine.DiagonalOverlap

@[expose] public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring Real Set MeasureTheory

/-- An interval admitting a single diagonal, with the forced assignments
on its initial and terminal blocks. -/
structure DiagonalInterval (D : AngularStates) (A : AngularAxis) (i : Bool) (a b : ℝ) : Prop where
  excludes : ∀ x ∈ Ioo a b, A.point x ∉ D.support (diagonalState (!i))
  blocks : ∃ bit, SectorBlocks D A i a b bit

theorem SquareTraces.interval_of_splits {C V} (D : SquareTraces C V) (L : SquareStrips C V)
    (hC : ∀ i, C.carrier i ⊆ (surface.restrict (C.carrier i)).support)
    (A : AngularAxis) (i : Bool) (a b : ℝ)
    (hs : ∀ x ∈ Ioo a b, ∃ r, A.point x ∈ splitRegion L.azimuth i r) :
    DiagonalInterval D.angularStates A i a b := by
  have hn : ∀ i : Bool, diagonalState i ≠ diagonalState (!i) ∧ (2 : Fin 3) ≠ diagonalState (!i) := by decide
  have he (x) (hx : x ∈ Ioo a b) : A.point x ∉ D.stateSupport (diagonalState (!i)) := by
    obtain ⟨r,hr⟩ := hs x hx
    apply D.angularStates.openExclusion (splitRegion L.azimuth i r) _ (isOpen_splitRegion L.azimuth i r) _ hr
    exact (splitRegion_forces_list D L i r).mono fun u hu huv =>
      fun h => (hu huv).elim (fun e => (hn i).1 (e.symm.trans h)) (fun e => (hn i).2 (e.symm.trans h))
  refine ⟨he,D.angularStates.sector_blocks A i a b he ?_⟩
  intro x hx h₁ h₂
  have ht := neighborAngle_bounds.1
  obtain ⟨r,hr⟩ := hs x ⟨hx.1,by linarith [hx.2]⟩
  obtain ⟨s,hs'⟩ := hs (x+neighborAngle) ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have eq := A.point_step x
  cases hrev : A.reverse
  · simp only [hrev,Bool.false_eq_true,ite_false] at eq
    exact diagonal_support_no_contact D L hC i r s (A.point x) 0
      (.inl ⟨hr,fun j _ => eq.symm ▸ hs' j⟩) ⟨h₁,eq.symm ▸ h₂⟩
  · simp only [hrev,ite_true] at eq
    exact diagonal_support_no_contact D L hC i s r (A.point (x+neighborAngle)) 0
      (.inl ⟨hs',fun j _ => eq.symm ▸ hr j⟩) ⟨h₂,eq.symm ▸ h₁⟩

/-- The diagonal at x excludes the other diagonal at the antipode. -/
def AntipodalStates (D : AngularStates) (A : AngularAxis) : Prop :=
  ∀ x (i : Bool), A.point x ∈ D.support (diagonalState i) →
    A.point (x+π) ∉ D.support (diagonalState (!i))

theorem SquareTraces.antipodal_states {C V} (D : SquareTraces C V)
    (hcy : HasLabeledCycle C (rotate V northPole) false) (A : AngularAxis) : AntipodalStates D.angularStates A := by
  have H (t : AngularCircle) (h : t ∈ D.stateSupport 0) (h' : t+(π:AngularCircle) ∈ D.stateSupport 1) : False := by
    have hh := D.commonNeighbor_support h h'
    rw [commonNeighbor_antipodal] at hh
    exact hcy.outside (by decide : (4:Fin 5) ∉ cycleLabels false) hh
  intro x i h₀ h₁
  rw [A.point_add_pi] at h₁
  cases i
  · exact H _ h₀ h₁
  · apply H _ h₁
    rw [add_assoc,← AddCircle.coe_add,← two_mul,AddCircle.coe_period,add_zero]
    exact h₀

theorem SectorBlocks.start_support {D : AngularStates} {A : AngularAxis} {i bit : Bool} {a b : ℝ}
    (B : SectorBlocks D A i a b bit) (hlen : a+neighborAngle < b) :
    A.point a ∈ D.support (if bit then diagonalState i else 2) :=
  (A.endpoint_mem (D.closedSupport _) (show a < b-neighborAngle by linarith)
    (fun x hx => D.fullState_mem_support (B.1 x hx))).1

theorem SectorBlocks.end_support {D : AngularStates} {A : AngularAxis} {i bit : Bool} {a b : ℝ}
    (B : SectorBlocks D A i a b bit) (hlen : a+neighborAngle < b) :
    A.point b ∈ D.support (if bit then 2 else diagonalState i) :=
  (A.endpoint_mem (D.closedSupport _) hlen (fun x hx => D.fullState_mem_support (B.2 x hx))).2

end Lemmata.ThreeSpaceNine
