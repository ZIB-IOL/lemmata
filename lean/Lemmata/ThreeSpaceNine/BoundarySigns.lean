module

public import Lemmata.ThreeSpaceNine.SectorCoordinates
public import Lemmata.ThreeSpaceNine.OrientedArc

@[expose] public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring Real Set

def HasSplitAt (w : Fin 4 → AngularCircle) (d : Bool) (t : AngularCircle) : Prop :=
  ∃ r, t ∈ splitRegion w d r

def PartialSplit (w : Fin 4 → AngularCircle) (d : Bool) (t : AngularCircle) : Prop :=
  ∃ r e, ∀ j : Fin 4, j ≠ e → signSide (w j) t (splitPattern d r j)

private def weakRegion (w : Fin 4 → AngularCircle) (d r : Bool) : Set AngularCircle :=
  {t | ∀ j, if splitPattern d r j then Angle.cos (t-w j) ≤ 0 else 0 ≤ Angle.cos (t-w j)}

private theorem closed_weakRegion (w : Fin 4 → AngularCircle) (d r : Bool) : IsClosed (weakRegion w d r) := by
  unfold weakRegion
  rw [Set.ofPred_forall]
  apply isClosed_iInter
  intro j
  have hc : Continuous (fun t : AngularCircle => Angle.cos (t-w j)) := Angle.continuous_cos.comp (continuous_id.sub continuous_const)
  cases h : splitPattern d r j
  · exact isClosed_le continuous_const hc
  · exact isClosed_le hc continuous_const

private theorem split_to_weak {w d r t} (h : t ∈ splitRegion w d r) : t ∈ weakRegion w d r := by
  intro j
  have H := h j
  cases hs : splitPattern d r j <;> unfold signSide at H <;> rw [hs] at H <;> exact le_of_lt H

theorem partial_at_end {w : Fin 4 → AngularCircle} {d : Bool} (A : AngularAxis) {a b : ℝ} (hab : a < b)
    (h : ∀ x ∈ Ioo a b, HasSplitAt w d (A.point x)) (hs : SimpleDirection w (A.point b)) :
    PartialSplit w d (A.point b) := by
  let W := weakRegion w d false ∪ weakRegion w d true
  have hc : IsClosed W := (closed_weakRegion w d false).union (closed_weakRegion w d true)
  have he (x) (hx : x ∈ Ioo a b) : A.point x ∈ W := by
    obtain ⟨r,hr⟩ := h x hx
    cases r
    · exact .inl (split_to_weak hr)
    · exact .inr (split_to_weak hr)
  have hw : ∃ r, A.point b ∈ weakRegion w d r :=
    ((A.endpoint_mem hc hab he).2).elim (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩)
  obtain ⟨r,hr⟩ := hw
  obtain ⟨e,hs⟩ := hs
  refine ⟨r,e,fun j hj => ?_⟩
  have H := hr j
  have hn := hs j hj
  cases h' : splitPattern d r j <;> rw [h'] at H
  · exact lt_of_le_of_ne H hn.symm
  · exact lt_of_le_of_ne H hn

theorem hasSplitAt_antipode (w : Fin 4 → AngularCircle) (d : Bool) (t : AngularCircle) :
    HasSplitAt w d (t+(π:AngularCircle)) ↔ HasSplitAt w d t := by
  constructor <;> rintro ⟨r,hr⟩
  · have H := splitRegion_antipodal hr
    rw [add_assoc,← AddCircle.coe_add,← two_mul,AddCircle.coe_period,add_zero] at H
    exact ⟨!r,H⟩
  · exact ⟨!r,splitRegion_antipodal hr⟩

theorem simpleDirection_antipode (w : Fin 4 → AngularCircle) (t : AngularCircle) :
    SimpleDirection w (t+(π:AngularCircle)) ↔ SimpleDirection w t := by
  have hc (j) : Angle.cos (t+(π:AngularCircle)-w j) = -Angle.cos (t-w j) := by
    rw [show t+(π:AngularCircle)-w j = (t-w j)+(π:AngularCircle) by abel]
    have H (a : Angle) : Angle.cos (a+(π:Angle)) = -Angle.cos a := by
      rw [Angle.cos_add,show Angle.cos (π:Angle) = -1 from Real.cos_pi,show Angle.sin (π:Angle) = 0 from Real.sin_pi]; ring
    exact H _
  unfold SimpleDirection
  simp only [hc,neg_ne_zero]

theorem AngularAxis.split_add_pi (A : AngularAxis) (w : Fin 4 → AngularCircle) (d : Bool) (x : ℝ) :
    HasSplitAt w d (A.point (x+π)) ↔ HasSplitAt w d (A.point x) := by rw [A.point_add_pi,hasSplitAt_antipode]

theorem AngularAxis.simple_add_pi (A : AngularAxis) (w : Fin 4 → AngularCircle) (x : ℝ) :
    SimpleDirection w (A.point (x+π)) ↔ SimpleDirection w (A.point x) := by rw [A.point_add_pi,simpleDirection_antipode]

end Lemmata.ThreeSpaceNine
