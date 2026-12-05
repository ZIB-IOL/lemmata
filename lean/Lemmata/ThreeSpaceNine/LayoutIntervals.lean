module

public import Lemmata.ThreeSpaceNine.SupportBands
public import Lemmata.ThreeSpaceNine.PositiveGap
public import Lemmata.ThreeSpaceNine.ExactCross

@[expose] public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring Real Set MeasureTheory

private theorem full_first_lift {w A i l s e} (M : AngularLayout w A i l s e) (k : ℤ)
    (x : ℝ) (hx : x ∈ Ioo (k*π) (k*π+l)) : HasSplitAt w i (A.point x) := by
  let y := x-k*π
  have hy : y ∈ Ioo (0:ℝ) l := ⟨by dsimp [y]; linarith [hx.1],by dsimp [y]; linarith [hx.2]⟩
  have hy' : y ∈ Icc (0:ℝ) π := ⟨hy.1.le,hy.2.le.trans (M.firstGap.trans (M.secondPositive.le.trans M.lastGap))⟩
  have H := (A.split_add_period w i y k).mpr ((M.atAngle y hy').1.mpr hy)
  simpa only [y,sub_add_cancel] using H

private theorem full_second_lift {w A i l s e} (M : AngularLayout w A i l s e) (k : ℤ)
    (x : ℝ) (hx : x ∈ Ioo (k*π+s) (k*π+e)) : HasSplitAt w (!i) (A.point x) := by
  let y := x-k*π
  have hy : y ∈ Ioo s e := ⟨by dsimp [y]; linarith [hx.1],by dsimp [y]; linarith [hx.2]⟩
  have hy' : y ∈ Icc (0:ℝ) π := ⟨M.positive.le.trans (M.firstGap.trans hy.1.le),hy.2.le.trans M.lastGap⟩
  have H := (A.split_add_period w (!i) y k).mpr ((M.atAngle y hy').2.mpr hy)
  simpa only [y,sub_add_cancel] using H

private theorem simple_lift {w A i l s e} (M : AngularLayout w A i l s e) (hg : l < s) (k : ℤ) :
    SimpleDirection w (A.point (k*π+l)) := by
  have H : Function.Periodic (fun x => SimpleDirection w (A.point x)) π := fun y => propext (A.simple_add_pi w y)
  rw [add_comm]
  exact (Iff.of_eq (H.int_mul k l)).mpr (M.simpleEnd hg)

private theorem gap_lift {C V} (D : SquareTraces C V) (L : SquareStrips C V) {A i l s e}
    (M : AngularLayout L.azimuth A i l s e) (k : ℤ) :
    ∀ x ∈ Ioo (k*π+l) (k*π+s), A.point x ∈ D.angularStates.fullState 2 := by
  let O := Ioo (k*π+l) (k*π+s)
  have he (x) (hx : x ∈ O) : ¬HasSplitAt L.azimuth i (A.point x) ∧ ¬HasSplitAt L.azimuth (!i) (A.point x) := by
    let y := x-k*π
    have hl : l < y := by dsimp [y]; linarith [hx.1]
    have hs : y < s := by dsimp [y]; linarith [hx.2]
    have H := M.atAngle y ⟨M.positive.le.trans hl.le,hs.le.trans (M.secondPositive.le.trans M.lastGap)⟩
    have eq : x = y+k*π := by dsimp [y]; ring
    rw [eq,A.split_add_period,A.split_add_period,H.1,H.2]
    exact ⟨fun h => hl.not_gt h.2,fun h => hs.not_gt h.1⟩
  have h₁ := D.excludes_on_interval L A i (fun x hx => (he x hx).1)
  have h₂ := D.excludes_on_interval L A (!i) (fun x hx => (he x hx).2)
  exact fun x hx => D.angularStates.fifth_of_missing i (h₁ x hx) (h₂ x hx)

private theorem gap_end_lift {C V} (D : SquareTraces C V) (L : SquareStrips C V)
    (hC : ∀ i, C.carrier i ⊆ (surface.restrict (C.carrier i)).support)
    {A i l s e} (M : AngularLayout L.azimuth A i l s e) (hg : l < s) (k : ℤ) :
    GapEnd D.angularStates A i (k*π) l := by
  let a := (k:ℝ)*π
  let θ := neighborAngle
  refine ⟨D.interval_of_splits L hC A i _ _ (full_first_lift M k),?_,?_⟩
  · exact ⟨s-l,sub_pos.mpr hg,fun x hx => gap_lift D L M k x ⟨hx.1,by linarith [hx.2]⟩⟩
  · intro hlen ⟨h₁,h₂⟩
    obtain ⟨r,hr⟩ := full_first_lift M k (a+l-θ) ⟨by linarith,by linarith [neighborAngle_bounds.1]⟩
    obtain ⟨r',j,hpart⟩ := partial_at_end A (show a < a+l by linarith [M.positive])
      (full_first_lift M k) (simple_lift M hg k)
    have eq := A.point_step (a+l-θ)
    change (if A.reverse then A.point (a+l-θ+θ)+(θ:AngularCircle) = A.point (a+l-θ)
      else A.point (a+l-θ)+(θ:AngularCircle) = A.point (a+l-θ+θ)) at eq
    rw [sub_add_cancel] at eq
    cases hrev : A.reverse
    · simp only [hrev,Bool.false_eq_true,ite_false] at eq
      apply diagonal_support_no_contact D L hC i r r' (A.point (a+l-θ)) j
      · exact .inl ⟨hr,fun j' hj => eq.symm ▸ hpart j' hj⟩
      · exact ⟨h₁,eq.symm ▸ h₂⟩
    · simp only [hrev,ite_true] at eq
      apply diagonal_support_no_contact D L hC i r' r (A.point (a+l)) j
      · exact .inr ⟨hpart,eq.symm ▸ hr⟩
      · exact ⟨h₂,eq.symm ▸ h₁⟩

theorem AngularLayout.first_short {C V} (D : SquareTraces C V) (L : SquareStrips C V)
    (hC : ∀ i, C.carrier i ⊆ (surface.restrict (C.carrier i)).support)
    (hcy : HasLabeledCycle C (rotate V northPole) false)
    {A i l s e} (M : AngularLayout L.azimuth A i l s e) (hg : l < s) : l < neighborAngle := by
  have hlen := hg.trans (M.secondPositive.trans_le M.lastGap)
  apply D.gap_arc_short A i hlen (D.antipodal_states hcy A)
  · simpa only [Int.cast_zero,zero_mul] using gap_end_lift D L hC M hg 0
  · simpa only [Int.cast_one,one_mul] using gap_end_lift D L hC M hg 1
  · apply D.excludes_on_interval L A i
    intro x hx h
    exact M.first_outside (x+π) ⟨by linarith [hx.1],by linarith [hx.2]⟩ ((A.split_add_pi L.azimuth i x).mpr h)
  · exact D.excludes_on_interval L A i M.first_outside

/-- After orienting the first diagonal toward a positive gap, its projective
width is strictly less than the angular unit step. The alternative with two
zero gaps is the excluded exact cross. -/
theorem SquareStrips.exists_short_layout {C V} (L : SquareStrips C V) (D : SquareTraces C V)
    (hC : ∀ i, C.carrier i ⊆ (surface.restrict (C.carrier i)).support)
    (hcy : HasLabeledCycle C (rotate V northPole) false) (i : Bool) :
    ∃ (A : AngularAxis) (l s e : ℝ), AngularLayout L.azimuth A i l s e ∧ l < s ∧ l < neighborAngle := by
  obtain ⟨A,l,s,e,M⟩ := L.exists_angular_layout D i
  rcases M.firstGap.lt_or_eq with hg | rfl
  · exact ⟨A,l,s,e,M,hg,M.first_short D L hC hcy hg⟩
  rcases M.lastGap.lt_or_eq with hg | rfl
  · have H := M.reflect
    have h : l < π+l-e := by linarith
    exact ⟨_,_,_,_,H,h,H.first_short D L hC hcy h⟩
  exfalso
  have P (k : ℤ) := D.interval_of_splits L hC A i _ _ (full_first_lift M k)
  have Q (k : ℤ) := D.interval_of_splits L hC A (!i) _ _ (full_second_lift M k)
  apply D.no_exact_cross A i (D.antipodal_states hcy A) ⟨M.positive,M.secondPositive⟩
  · simpa only [Int.cast_zero,zero_mul,zero_add] using P 0
  · simpa only [Int.cast_zero,zero_mul,zero_add] using Q 0
  · simpa only [Int.cast_one,one_mul] using P 1
  · simpa only [Int.cast_one,one_mul,two_mul] using Q 1

end Lemmata.ThreeSpaceNine
