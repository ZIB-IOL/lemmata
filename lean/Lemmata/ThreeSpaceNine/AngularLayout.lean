module

public import Lemmata.ThreeSpaceNine.BoundarySigns

@[expose] public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring Real Set

/-- On one projective half-turn the diagonal intervals are (0,l) and (s,e).
Equality at either remaining pair of endpoints allows a zero gap. -/
structure AngularLayout (w : Fin 4 → AngularCircle) (A : AngularAxis) (i : Bool) (l s e : ℝ) : Prop where
  positive : 0 < l
  firstGap : l ≤ s
  secondPositive : s < e
  lastGap : e ≤ π
  atAngle : ∀ x ∈ Icc (0:ℝ) π,
    (HasSplitAt w i (A.point x) ↔ x ∈ Ioo 0 l) ∧ (HasSplitAt w (!i) (A.point x) ↔ x ∈ Ioo s e)
  simpleEnd : l < s → SimpleDirection w (A.point l)
  simpleStart : e < π → SimpleDirection w (A.point 0)

theorem SquareStrips.exists_angular_layout {C V} (L : SquareStrips C V) (D : SquareTraces C V) (i : Bool) :
    ∃ (A : AngularAxis) (l s e : ℝ), AngularLayout L.azimuth A i l s e := by
  obtain ⟨t,a,b,c,e,ha,hab,hbc,hce,he,hs₁,hs₂,h⟩ := L.exists_projective_arcs D (!i)
  simp only [Bool.not_not] at h
  let T : AngularAxis := ⟨t,false⟩
  let A := T.shift b
  have eq (x : ℝ) : A.point x = t+((b+x:ℝ):AngularCircle) := T.shift_point b x
  have H (y) (hy : y ∈ Icc (0:ℝ) π) :
      (HasSplitAt L.azimuth (!i) (T.point y) ↔ y < a ∨ e < y) ∧
      (HasSplitAt L.azimuth i (T.point y) ↔ y ∈ Ioo b c) := h y hy
  refine ⟨A,c-b,e-b,π+a-b,⟨by linarith,by linarith,by linarith,by linarith,?_,?_,?_⟩⟩
  · intro x hx
    change (HasSplitAt L.azimuth i ((T.shift b).point x) ↔ _) ∧ (HasSplitAt L.azimuth (!i) ((T.shift b).point x) ↔ _)
    rw [T.shift_point]
    by_cases hπ : b+x ≤ π
    · obtain ⟨h₁,h₂⟩ := H (b+x) ⟨by linarith [hx.1],hπ⟩
      rw [h₁,h₂]
      change ((b < b+x ∧ b+x < c) ↔ 0 < x ∧ x < c-b) ∧ ((b+x < a ∨ e < b+x) ↔ e-b < x ∧ x < π+a-b)
      grind [hx.1,hx.2]
    · let y := b+x-π
      have hy : y ∈ Icc (0:ℝ) π := ⟨by dsimp [y]; linarith,by dsimp [y]; linarith [hx.2]⟩
      obtain ⟨h₁,h₂⟩ := H y hy
      rw [show b+x=y+π by dsimp [y]; ring,T.split_add_pi,T.split_add_pi,h₁,h₂]
      change ((b < y ∧ y < c) ↔ 0 < x ∧ x < c-b) ∧ ((y < a ∨ e < y) ↔ e-b < x ∧ x < π+a-b)
      dsimp [y]
      grind [hx.1,hx.2]
  · intro hg
    rw [eq,show b+(c-b)=c by ring]
    exact (hs₂ (by linarith)).1
  · intro hg
    rw [eq,add_zero]
    exact (hs₁ (by linarith)).2

/-- Reflection at the end of the first diagonal exchanges its two gaps. -/
theorem AngularLayout.reflect {w A i l s e} (L : AngularLayout w A i l s e) :
    AngularLayout w (A.reflect l) i l (π+l-e) (π+l-s) := by
  obtain ⟨hl,hls,hse,he,H,h₁,h₂⟩ := L
  refine ⟨hl,by linarith,by linarith,by linarith,?_,?_,?_⟩
  · intro x hx
    rw [A.reflect_point]
    by_cases h : x ≤ l
    · obtain ⟨hp,hq⟩ := H (l-x) ⟨by linarith,by linarith [hx.1]⟩
      rw [hp,hq]; change ((0 < l-x ∧ l-x < l) ↔ 0 < x ∧ x < l) ∧
        ((s < l-x ∧ l-x < e) ↔ π+l-e < x ∧ x < π+l-s)
      grind [hx.1,hx.2]
    · have hy : l-x+π ∈ Icc (0:ℝ) π := ⟨by linarith [hx.2],by linarith⟩
      obtain ⟨hp,hq⟩ := H (l-x+π) hy
      rw [A.split_add_pi] at hp hq
      rw [hp,hq]; change ((0 < l-x+π ∧ l-x+π < l) ↔ 0 < x ∧ x < l) ∧
        ((s < l-x+π ∧ l-x+π < e) ↔ π+l-e < x ∧ x < π+l-s)
      grind [hx.1,hx.2]
  · intro h
    rw [A.reflect_point,sub_self]; exact h₂ (by linarith)
  · intro h
    rw [A.reflect_point,sub_zero]; exact h₁ (by linarith)

end Lemmata.ThreeSpaceNine
