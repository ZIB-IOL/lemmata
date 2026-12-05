module

public import Lemmata.ThreeSpaceNine.DiagonalContact

@[expose] public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring Real Metric Filter Set MeasureTheory MeasureTheory.Measure TopologicalSpace
open scoped ENNReal RealInnerProductSpace Topology

theorem isOpen_splitRegion (w : Fin 4 → AngularCircle) (d r : Bool) : IsOpen (splitRegion w d r) := by
  change IsOpen {t | ∀ j, signSide (w j) t (splitPattern d r j)}
  rw [Set.ofPred_forall]
  apply isOpen_iInter_of_finite
  intro j
  have hc : Continuous (fun t : AngularCircle => Angle.cos (t-w j)) := Angle.continuous_cos.comp (continuous_id.sub continuous_const)
  cases h : splitPattern d r j
  · exact isOpen_lt continuous_const hc
  · exact isOpen_lt hc continuous_const

theorem splitRegion_forces_list {C V} (D : SquareTraces C V) (L : SquareStrips C V) (d r : Bool) :
    ∀ᵐ t ∂angleLaw, t ∈ splitRegion L.azimuth d r → D.state t = diagonalState d ∨ D.state t = 2 := by
  have hf : ∀ (d r r' : Bool), ∃ j, splitPattern d r j ≠ splitPattern (!d) r' j := by decide
  filter_upwards [L.diagonal_regions D (!d)] with t h he
  by_contra! hn
  have hd : D.state t = diagonalState (!d) := by
    have H : ∀ (x : Fin 3) (d : Bool), x ≠ diagonalState d → x ≠ 2 → x = diagonalState (!d) := by decide
    exact H _ _ hn.1 hn.2
  obtain ⟨r',hr⟩ := h hd
  obtain ⟨j,hj⟩ := hf d r r'
  have ha := he j
  have hb := hr j
  cases h₁ : splitPattern d r j <;> cases h₂ : splitPattern (!d) r' j <;>
    simp_all [signSide] <;> linarith

private theorem SquareTraces.ae_mem_stateSupport {C V} (D : SquareTraces C V) (i : Fin 3) :
    ∀ᵐ t ∂angleLaw, D.state t = i → t ∈ D.stateSupport i :=
  (ae_restrict_iff' (measurableSet_eq_fun D.measurable_state measurable_const)).mp Measure.support_mem_ae

/-- On a connected open overlap of one diagonal's allowed regions, that diagonal
and the state containing the fifth color alternate in a fixed order throughout. -/
theorem diagonal_overlap_constant {C V} (D : SquareTraces C V) (L : SquareStrips C V)
    (hC : ∀ i, C.carrier i ⊆ (surface.restrict (C.carrier i)).support)
    {O : Set AngularCircle} (ho : IsOpen O) (hc : IsPreconnected O) {d r r' : Bool}
    (h₁ : O ⊆ splitRegion L.azimuth d r)
    (h₂ : ∀ t ∈ O, t+(neighborAngle:AngularCircle) ∈ splitRegion L.azimuth d r') :
    (∀ᵐ t ∂angleLaw, t ∈ O → D.state t = diagonalState d ∧ D.state (t+(neighborAngle:AngularCircle)) = 2) ∨
    (∀ᵐ t ∂angleLaw, t ∈ O → D.state t = 2 ∧ D.state (t+(neighborAngle:AngularCircle)) = diagonalState d) := by
  let shift (t : AngularCircle) := t+(neighborAngle:AngularCircle)
  let A := D.stateSupport (diagonalState d)
  let B := shift ⁻¹' A
  have hA : IsClosed A := Measure.isClosed_support
  have hB : IsClosed B := hA.preimage (continuous_id.add continuous_const)
  have he : ∀ᵐ t ∂angleLaw, t ∈ O →
      ((D.state t = diagonalState d ∧ D.state (shift t) = 2 ∧ t ∈ A) ∨
      (D.state t = 2 ∧ D.state (shift t) = diagonalState d ∧ t ∈ B)) := by
    have R := (D.ae_mem_stateSupport (diagonalState d)).and (splitRegion_forces_list D L d r')
    filter_upwards [D.proper,splitRegion_forces_list D L d r,D.ae_mem_stateSupport (diagonalState d),
      (eventually_add_right_iff angleLaw (neighborAngle:AngularCircle)).mpr R] with t hp hl ha hs ht
    rcases hl (h₁ ht) with H | H
    · exact Or.inl ⟨H,(hs.2 (h₂ t ht)).resolve_left (fun H' => hp (H.trans H'.symm)),ha H⟩
    · have h' := (hs.2 (h₂ t ht)).resolve_right (fun h => hp (H.trans h.symm))
      exact Or.inr ⟨H,h',hs.1 h'⟩
  have hcover : O ⊆ A ∪ B := by
    intro t ht
    by_contra hn
    let S := O ∩ (A ∪ B)ᶜ
    have hp := (ho.inter (hA.union hB).isOpen_compl).measure_pos angleLaw (show S.Nonempty from ⟨t,ht,hn⟩)
    apply hp.ne'
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [he] with u hu ⟨huO,huS⟩
    exact huS ((hu huO).imp (fun h => h.2.2) (fun h => h.2.2))
  have hd (t) (ht : t ∈ O) : ¬ (t ∈ A ∧ t ∈ B) :=
    diagonal_support_no_contact D L hC d r r' t 0 (.inl ⟨h₁ ht,fun j _ => h₂ t ht j⟩)
  let P := O ∩ Bᶜ
  let Q := O ∩ Aᶜ
  have hpq : Disjoint P Q := disjoint_left.mpr fun t ht hq =>
    (hcover ht.1).elim (fun ha => hq.2 ha) (fun hb => ht.2 hb)
  have hu : O ⊆ P ∪ Q := fun t ht => by
    by_cases h : t ∈ B
    · exact Or.inr ⟨ht,fun h' => hd t ht ⟨h',h⟩⟩
    · exact Or.inl ⟨ht,h⟩
  rcases hc.subset_or_subset (ho.inter hB.isOpen_compl) (ho.inter hA.isOpen_compl) hpq hu with h | h
  · exact Or.inl (he.mono fun t hh ht => let H := (hh ht).resolve_right (fun H => (h ht).2 H.2.2); ⟨H.1,H.2.1⟩)
  · exact Or.inr (he.mono fun t hh ht => let H := (hh ht).resolve_left (fun H => (h ht).2 H.2.2); ⟨H.1,H.2.1⟩)

end Lemmata.ThreeSpaceNine
