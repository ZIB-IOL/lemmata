module

public import Lemmata.ThreeSpaceNine.DiagonalIntervals
public import Lemmata.ThreeSpaceNine.CrossChord

@[expose] public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring Real Set

/-- A sector in an exact cross must be longer than one angular unit step. -/
theorem exact_cross_sector_long (D : AngularStates) (A : AngularAxis) (anti : AntipodalStates D A)
    (i : Bool) (a α : ℝ) (hα : 0 < α)
    (L : DiagonalInterval D A i a (a+α)) (B : DiagonalInterval D A (!i) (a+α) (a+π))
    (R : DiagonalInterval D A i (a+π) (a+π+α)) : neighborAngle < α := by
  by_contra! hsmall
  let θ := neighborAngle
  have ht : 0 < θ := neighborAngle_bounds.1
  have hπ : 2*θ < π := neighborAngle_bounds.2
  have long : a+α+neighborAngle < a+π := by linarith
  obtain ⟨bit,hb⟩ := B.blocks
  cases bit
  · have hend : A.point (a+π) ∈ D.support (diagonalState (!i)) := hb.end_support long
    let r := min (a+α) (a+π-2*θ)
    have hr : a < r := lt_min (by linarith) (by linarith)
    have h (x) (hx : x ∈ Ioo a r) : A.point x ∈ D.support (diagonalState i) := by
      have h₁ := lt_of_lt_of_le hx.2 (min_le_left (a+α) (a+π-2*θ))
      have h₂ := lt_of_lt_of_le hx.2 (min_le_right (a+α) (a+π-2*θ))
      have hX : A.point (x+θ) ∈ D.fullState 2 := hb.1 _ ⟨by linarith [hx.1],by linarith⟩
      exact D.fullState_mem_support (D.full_of_missing i (L.excludes x ⟨hx.1,h₁⟩) (D.previous_excluded A 2 x hX))
    exact anti a i (A.endpoint_mem (D.closedSupport _) hr h).1 hend
  · have hstart : A.point (a+α) ∈ D.support (diagonalState (!i)) := hb.start_support long
    let l := max (a+π) (a+α+2*θ)
    have hl : l < a+π+α := max_lt (by linarith) (by linarith)
    have h (x) (hx : x ∈ Ioo l (a+π+α)) : A.point x ∈ D.support (diagonalState i) := by
      have h₁ := lt_of_le_of_lt (le_max_left (a+π) (a+α+2*θ)) hx.1
      have h₂ := lt_of_le_of_lt (le_max_right (a+π) (a+α+2*θ)) hx.1
      have hX : A.point (x-θ) ∈ D.fullState 2 := hb.2 _ ⟨by linarith,by linarith [hx.2]⟩
      have hn := D.next_excluded A 2 (x-θ) hX
      change A.point (x-θ+θ) ∉ D.support 2 at hn
      rw [sub_add_cancel] at hn
      exact D.fullState_mem_support (D.full_of_missing i (R.excludes x ⟨h₁,hx.2⟩) hn)
    have H := (A.endpoint_mem (D.closedSupport _) hl h).2
    rw [show a+π+α = a+α+π by ring] at H
    exact anti (a+α) (!i) hstart (by simpa only [Bool.not_not] using H)

theorem SectorBlocks.reflect {D : AngularStates} {A : AngularAxis} {i bit : Bool} {a b : ℝ}
    (h : SectorBlocks D A i a b bit) (c : ℝ) : SectorBlocks D (A.reflect c) i (c-b) (c-a) (!bit) := by
  constructor
  · intro x hx
    rw [A.reflect_point]
    have H := h.2 (c-x) ⟨by linarith [hx.2],by linarith [hx.1]⟩
    cases bit <;> exact H
  · intro x hx
    rw [A.reflect_point]
    have H := h.1 (c-x) ⟨by linarith [hx.2],by linarith [hx.1]⟩
    cases bit <;> exact H

private theorem two_initial_blocks {C V} (D : SquareTraces C V) (A : AngularAxis) (i : Bool) (α : ℝ)
    (hα : neighborAngle < α) (hβ : α < π-neighborAngle)
    (L : SectorBlocks D.angularStates A i 0 α true)
    (B : SectorBlocks D.angularStates A (!i) α π true)
    (he : ∀ x ∈ Ioo α π, A.point x ∉ D.stateSupport (diagonalState i)) : False := by
  let θ := neighborAngle
  have ht : 0 < θ := neighborAngle_bounds.1
  have hπ : π < 3*θ := by
    have H : cos θ < cos (π/3) := by rw [cos_pi_div_three,cos_neighborAngle]; norm_num
    by_contra! hn
    exact H.not_ge (strictAntiOn_cos.antitoneOn (show θ ∈ Icc (0:ℝ) π by constructor <;> linarith [neighborAngle_bounds.2])
      (show π/3 ∈ Icc (0:ℝ) π by constructor <;> linarith [pi_pos]) (by linarith))
  apply D.no_cross_pure_arcs i A hα hβ
  · exact fun u hu => D.fullState_pure (L.1 u hu)
  · exact fun b hb => D.fullState_pure (B.1 b hb)
  · intro x hx
    have hX : A.point (x-θ) ∈ D.angularStates.fullState 2 := L.2 _ ⟨by linarith [hx.1],by linarith [hx.2]⟩
    have hn := D.angularStates.next_excluded A 2 (x-θ) hX
    change A.point (x-θ+θ) ∉ D.stateSupport 2 at hn
    rw [sub_add_cancel] at hn
    have ho := he x ⟨by linarith [hx.1],by linarith [hx.2]⟩
    exact D.fullState_pure (D.angularStates.full_of_missing (!i) (by rw [Bool.not_not]; exact ho) hn)

/-- Four alternating sectors with no intervening gaps contradict the
common-neighbor chord obstruction. -/
theorem SquareTraces.no_exact_cross {C V} (D : SquareTraces C V) (A : AngularAxis) (i : Bool)
    (anti : AntipodalStates D.angularStates A) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) π)
    (P : DiagonalInterval D.angularStates A i 0 α)
    (Q : DiagonalInterval D.angularStates A (!i) α π)
    (R : DiagonalInterval D.angularStates A i π (π+α))
    (S : DiagonalInterval D.angularStates A (!i) (π+α) (2*π)) : False := by
  let β := π-α
  have Hα := exact_cross_sector_long D.angularStates A anti i 0 α hα.1
    (by simpa only [zero_add] using P) (by simpa only [zero_add] using Q) (by simpa only [zero_add] using R)
  have he : α+β = π := by dsimp [β]; ring
  have he' : α+π+β = 2*π := by dsimp [β]; ring
  have Hβ := exact_cross_sector_long D.angularStates A anti (!i) α β (by dsimp [β]; linarith [hα.2])
    (by rw [he]; exact Q) (by rw [he,add_comm α π,Bool.not_not]; exact R)
    (by rw [he',add_comm α π]; exact S)
  change neighborAngle < π-α at Hβ
  have H' : α < π-neighborAngle := by linarith
  obtain ⟨p,hp⟩ := P.blocks
  obtain ⟨q,hq⟩ := Q.blocks
  obtain ⟨r,hr⟩ := R.blocks
  obtain ⟨s,hs⟩ := S.blocks
  have lp : 0+neighborAngle < α := by linarith
  have lq : α+neighborAngle < π := by linarith
  have lr : π+neighborAngle < π+α := by linarith
  have ls : π+α+neighborAngle < 2*π := by linarith
  have pq : p = true → q = false → False := by
    rintro rfl rfl
    have H := anti 0 i (hp.start_support lp)
    rw [zero_add] at H
    exact H (hq.end_support lq)
  have qr : q = true → r = false → False := by
    rintro rfl rfl
    have H := anti α (!i) (hq.start_support lq)
    rw [add_comm α π,Bool.not_not] at H
    exact H (hr.end_support lr)
  have rs : r = true → s = false → False := by
    rintro rfl rfl
    have H := anti π i (hr.start_support lr)
    rw [← two_mul] at H
    exact H (hs.end_support ls)
  have sp : s = true → p = false → False := by
    rintro rfl rfl
    have H := anti α i (hp.end_support lp)
    rw [add_comm α π] at H
    exact H (hs.start_support ls)
  have bits : (p = true ∧ q = true) ∨ (r = false ∧ q = false) := by
    cases p <;> cases q <;> cases r <;> cases s <;> simp_all
  rcases bits with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact two_initial_blocks D A i α Hα H' hp hq (fun x hx => by have H := Q.excludes x hx; rw [Bool.not_not] at H; exact H)
  · let A' := A.reflect (π+α)
    have h₀ := hr.reflect (π+α)
    have h₁ := hq.reflect (π+α)
    rw [sub_self,add_sub_cancel_left] at h₀
    rw [add_sub_cancel_left,add_sub_cancel_right] at h₁
    apply two_initial_blocks D A' i α Hα H' h₀ h₁
    intro x hx
    change (A.reflect (π+α)).point x ∉ D.stateSupport (diagonalState i)
    rw [A.reflect_point]
    have H := Q.excludes (π+α-x) ⟨by linarith [hx.2],by linarith [hx.1]⟩
    rw [Bool.not_not] at H; exact H

end Lemmata.ThreeSpaceNine
