module

public import Lemmata.ThreeSpaceNine.ContactGeometry
public import Lemmata.ThreeSpaceNine.PairTransport

@[expose] public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring Real Metric Filter Set MeasureTheory MeasureTheory.Measure
open scoped ENNReal RealInnerProductSpace Topology

/-- All labels other than i and the fifth are excluded on the selected side. -/
def BinarySide {C V} (L : SquareStrips C V) (i : Fin 5) (s : Bool) (t : AngularCircle) : Prop :=
  ∀ l, l ≠ i → l ≠ 4 → ∃ j, l ∈ squareEdge j ∧ signSide (L.azimuth j) t s

theorem BinarySide.patch {C V} {L : SquareStrips C V} {i s t} (h : BinarySide L i s t) :
    ∃ O : Set UnitSphere, IsOpen O ∧ rotate V (neighborCircle t) ∈ O ∧ BinaryOn C i 4 (sidePatch V s O) := by
  let z := rotate V (neighborCircle t)
  have he (l : Fin 5) : ∀ᶠ u in 𝓝 z, axisHeight (rotate V northPole) u ∈ heightSide s →
      l ≠ i → l ≠ 4 → u ∉ C.carrier l := by
    by_cases hli : l = i
    · exact .of_forall fun _ _ H => (H hli).elim
    by_cases hl4 : l = 4
    · exact .of_forall fun _ _ _ H => (H hl4).elim
    obtain ⟨j,hj,hsgn⟩ := h l hli hl4
    filter_upwards [L.excludes j s t hsgn] with u hu hs _ _
    exact hu (by cases s <;> exact hs) l hj
  obtain ⟨O,hO,ho,hz⟩ := _root_.mem_nhds_iff.mp (eventually_all.mpr he)
  refine ⟨O,ho,hz,C.cover.mono fun u ⟨l,hl⟩ hu => ?_⟩
  by_cases hi : l = i
  · exact Or.inl (hi ▸ hl)
  by_cases hf : l = 4
  · exact Or.inr (hf ▸ hl)
  exact (hO hu.1 l hu.2 hi hf hl).elim

theorem FullContactSide.outside_diagonal {C V} (D : SquareTraces C V)
    (hC : ∀ i, C.carrier i ⊆ (surface.restrict (C.carrier i)).support)
    {s t} (h : FullContactSide C V 4 s t) (d : Bool) : t ∉ D.stateSupport (diagonalState d) := by
  obtain ⟨I,hI,Z,hZ,hrect⟩ := mem_nhds_prod_iff.mp h
  obtain ⟨T,hTZ,ho,ht⟩ := _root_.mem_nhds_iff.mp hZ
  let U := D.trace (.inr s)
  obtain ⟨b,hb,hs,_,hw⟩ := D.side s
  have H (i : Fin 5) (hi : i ≠ 4) : ∀ᵐ u ∂angleLaw, u ∈ T → U.mass i u = 0 := by
    apply circle_weak_zero_on (hw i) ho.measurableSet
    apply Eventually.of_forall
    intro u hu
    filter_upwards [hb.eventually hI] with n hn hm
    have hc := hrect (show (b n,u) ∈ I ×ˢ Z from ⟨hn,hTZ hu⟩)
      (show b n ∈ heightSide s by cases s <;> exact hs n)
    exact hc (Measure.support_mono (Measure.restrict_mono_set surface (disjoint_left.mp (C.disjoint hi))) (hC i hm))
  have hz : ∀ᵐ u ∂angleLaw, u ∈ T → D.state u = 2 := by
    filter_upwards [ae_all_iff.mpr (fun i => (ae_all_iff.mpr (H i))),D.states,
      U.positive_outside (s := ∅) (by simp)] with u he hstate ⟨i,_,hi⟩ hu
    have hh : i = 4 := by by_contra hn; exact hi.ne' (he i hn hu)
    exact hstate.2.2.mpr ((mem_angularPalette ..).mpr ⟨.inr s,hh ▸ hi⟩)
  apply Measure.subset_compl_support_of_isOpen ho _ ht
  rw [Measure.restrict_apply ho.measurableSet]
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [hz] with u hu hmem
  have hh : (2:Fin 3) = diagonalState d := (hu hmem.1).symm.trans hmem.2
  cases d <;> contradiction

theorem binarySide_no_contact {C V} (D : SquareTraces C V) (L : SquareStrips C V)
    (hC : ∀ i, C.carrier i ⊆ (surface.restrict (C.carrier i)).support)
    {i : Fin 5} (hi : i ≠ 4) {a b : Bool} {t : AngularCircle}
    (ht : BinarySide L i a t) (hs : BinarySide L i b (t+(neighborAngle:AngularCircle))) (d : Bool) :
    t ∉ D.stateSupport (diagonalState d) ∨ t+(neighborAngle:AngularCircle) ∉ D.stateSupport (diagonalState d) := by
  obtain ⟨O,ho,h₀,h₁⟩ := ht.patch
  obtain ⟨P,hp,h₂,h₃⟩ := hs.patch
  exact (binary_contact_side hi t a b ho hp h₀ h₂ h₁ h₃).imp
    (fun h => h.outside_diagonal D hC d) (fun h => h.outside_diagonal D hC d)

private theorem full_pattern_sides : ∀ (d r : Bool) (i : Fin 5), i ∈ squareDiagonal d → ∃ s : Bool,
    ∀ l : Fin 5, l ≠ i → l ≠ 4 → ∃ j : Fin 4, l ∈ squareEdge j ∧ splitPattern d r j = s := by decide +kernel

private theorem partial_pattern_side : ∀ (d r : Bool) (e : Fin 4), ∃ i ∈ squareDiagonal d, ∃ s : Bool,
    ∀ l : Fin 5, l ≠ i → l ≠ 4 → ∃ j : Fin 4, j ≠ e ∧ l ∈ squareEdge j ∧ splitPattern d r j = s := by decide +kernel

theorem binarySide_of_split {C V} (L : SquareStrips C V) {t : AngularCircle} {d r : Bool}
    (h : t ∈ splitRegion L.azimuth d r) {i : Fin 5} (hi : i ∈ squareDiagonal d) : ∃ s, BinarySide L i s t := by
  obtain ⟨s,hs⟩ := full_pattern_sides d r i hi
  refine ⟨s,fun l hl hl' => ?_⟩
  obtain ⟨j,hj,he⟩ := hs l hl hl'
  exact ⟨j,hj,he ▸ h j⟩

theorem binarySide_of_partial_split {C V} (L : SquareStrips C V) {t : AngularCircle} {d r : Bool} {e : Fin 4}
    (h : ∀ j, j ≠ e → signSide (L.azimuth j) t (splitPattern d r j)) :
    ∃ i ∈ squareDiagonal d, ∃ s, BinarySide L i s t := by
  obtain ⟨i,hi,s,hs⟩ := partial_pattern_side d r e
  refine ⟨i,hi,s,fun l hl hl' => ?_⟩
  obtain ⟨j,hj,hl,he⟩ := hs l hl hl'
  exact ⟨j,hl,he ▸ h j hj⟩

/-- Two directions one unit chord apart cannot both support the same diagonal
if one realizes its split pattern and the other realizes at least three signs
of either orientation of that diagonal's pattern. -/
theorem diagonal_support_no_contact {C V} (D : SquareTraces C V) (L : SquareStrips C V)
    (hC : ∀ i, C.carrier i ⊆ (surface.restrict (C.carrier i)).support)
    (d r r' : Bool) (t : AngularCircle) (e : Fin 4)
    (h : let u := t+(neighborAngle:AngularCircle)
      (t ∈ splitRegion L.azimuth d r ∧ (∀ j, j ≠ e → signSide (L.azimuth j) u (splitPattern d r' j))) ∨
      ((∀ j, j ≠ e → signSide (L.azimuth j) t (splitPattern d r j)) ∧ u ∈ splitRegion L.azimuth d r')) :
    ¬ (t ∈ D.stateSupport (diagonalState d) ∧ t+(neighborAngle:AngularCircle) ∈ D.stateSupport (diagonalState d)) := by
  have H (i : Fin 5) (hi : i ∈ squareDiagonal d) (a b : Bool) (ht : BinarySide L i a t)
      (hu : BinarySide L i b (t+(neighborAngle:AngularCircle))) := by
    have hne : i ≠ 4 := by rintro rfl; cases d <;> contradiction
    exact binarySide_no_contact D L hC hne ht hu d
  intro ⟨ht,hu⟩
  rcases h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · obtain ⟨i,hi,b,hb⟩ := binarySide_of_partial_split L h₂
    obtain ⟨a,ha⟩ := binarySide_of_split L h₁ hi
    exact (H i hi a b ha hb).elim (fun h => h ht) (fun h => h hu)
  · obtain ⟨i,hi,a,ha⟩ := binarySide_of_partial_split L h₁
    obtain ⟨b,hb⟩ := binarySide_of_split L h₂ hi
    exact (H i hi a b ha hb).elim (fun h => h ht) (fun h => h hu)

end Lemmata.ThreeSpaceNine
