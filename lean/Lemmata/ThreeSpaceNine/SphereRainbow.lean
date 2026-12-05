module

public import Lemmata.ThreeSpaceNine.LayoutIntervals
public import Lemmata.ThreeSpaceNine.StepOrder
public import Lemmata.ThreeSpaceNine.AngularSquare

@[expose] public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring Real Set MeasureTheory

private theorem short_support_no_step {C V} (D : SquareTraces C V) (L : SquareStrips C V)
    {A i l s e} (M : AngularLayout L.azimuth A i l s e) (hl : l < neighborAngle)
    (t : AngularCircle) : ¬ (t ∈ D.stateSupport (diagonalState i) ∧ t+(neighborAngle:AngularCircle) ∈ D.stateSupport (diagonalState i)) := by
  let θ := neighborAngle
  have H (x : ℝ) (hx : A.point x ∈ D.stateSupport (diagonalState i))
      (hs : A.point (x+θ) ∈ D.stateSupport (diagonalState i)) : False :=
    short_band_disjoint (a := 0) (b := l) (by linarith : l-0 < neighborAngle) neighborAngle_bounds.2
      (D.support_in_band L A i (by simpa only [zero_add] using M.first_outside) x hx)
      (D.support_in_band L A i (by simpa only [zero_add] using M.first_outside) (x+θ) hs)
  obtain ⟨x,_,rfl⟩ := A.representative t
  intro ⟨ht,hs⟩
  cases hrev : A.reverse
  · have eq := A.point_step x
    simp only [hrev,Bool.false_eq_true,ite_false] at eq
    exact H x ht (eq ▸ hs)
  · have eq := A.point_step (x-θ)
    change (if A.reverse then A.point (x-θ+θ)+(θ:AngularCircle) = A.point (x-θ)
      else A.point (x-θ)+(θ:AngularCircle) = A.point (x-θ+θ)) at eq
    simp only [hrev,ite_true,sub_add_cancel] at eq
    exact H (x-θ) (eq ▸ hs) (by rwa [sub_add_cancel])

private theorem single_diagonal_contact {C V} (D : SquareTraces C V) (L : SquareStrips C V)
    (hcy : HasLabeledCycle C (rotate V northPole) false)
    {A l s e} (M : AngularLayout L.azimuth A false l s e) (hg : l < s) :
    ∃ p, ∀ t, t ∈ D.stateSupport 0 → t ∈ D.stateSupport 1 → t = p := by
  have loc (t) (h₀ : t ∈ D.stateSupport 0) (h₁ : t ∈ D.stateSupport 1) : t = A.point 0 ∨ t = A.point π := by
    obtain ⟨x,hx,rfl⟩ := A.representative t
    have H₀ := D.support_in_band L A false (a := 0) (b := l) (by simpa only [zero_add] using M.first_outside) x h₀
    have H₁ := D.support_in_band L A true M.second_outside x h₁
    obtain ⟨k,hk⟩ := band_intersection_seam hg M.lastGap H₀ H₁
    have hm : 0 ≤ (k:ℝ)*π := hk ▸ hx.1
    have hm' : (k:ℝ)*π < 2*π := hk ▸ hx.2
    have k₀ : (0:ℤ) ≤ k := by exact_mod_cast nonneg_of_mul_nonneg_left hm pi_pos
    have k₂ : k < (2:ℤ) := by exact_mod_cast (lt_of_mul_lt_mul_right hm' pi_pos.le)
    have H : k = 0 ∨ k = 1 := by omega
    rcases H with rfl | rfl
    · exact .inl (congrArg A.point (by simpa only [Int.cast_zero,zero_mul] using hk))
    · exact .inr (congrArg A.point (by simpa only [Int.cast_one,one_mul] using hk))
  by_cases h : A.point 0 ∈ D.stateSupport 0 ∧ A.point 0 ∈ D.stateSupport 1
  · have H := D.antipodal_states hcy A 0 false h.1
    rw [zero_add] at H
    exact ⟨A.point 0,fun t h₀ h₁ => (loc t h₀ h₁).resolve_right (fun he => H (he ▸ h₁))⟩
  · exact ⟨A.point π,fun t h₀ h₁ => (loc t h₀ h₁).resolve_left (fun he => h ⟨he ▸ h₀,he ▸ h₁⟩)⟩

/-- A five-class sphere partition cannot have a persistent square of traces
and strips with all color representatives in their essential supports. -/
theorem square_traces_impossible {C V} (D : SquareTraces C V) (L : SquareStrips C V)
    (hC : ∀ i, C.carrier i ⊆ (surface.restrict (C.carrier i)).support)
    (hcy : HasLabeledCycle C (rotate V northPole) false) : False := by
  have short := L.exists_short_layout D hC hcy
  obtain ⟨A,l,s,e,M,hg,_⟩ := short false
  obtain ⟨p,hp⟩ := single_diagonal_contact D L hcy M hg
  obtain ⟨t,i,ht,hu⟩ := D.angularStates.exists_diagonal_step p hp
  obtain ⟨A',l',s',e',M',_,hl'⟩ := short i
  exact short_support_no_step D L M' hl' t ⟨ht,hu⟩

/-- A plane circle meets every class of any five independent measurable
classes partitioning almost all of the sphere. -/
theorem five_classes_rainbow_circle (C : SpherePalette 5) :
    ∃ b ∈ Icc (0:ℝ) 1, ∃ (U : FrameGroup) (t : Fin 5 → AngularCircle),
      ∀ i, rotate U (sphereLatitude (b,t i)) ∈ C.carrier i := by
  by_contra hn
  have no : NoRainbowCircle C.carrier := fun b hb U t h => hn ⟨b,hb,U,t,h⟩
  obtain ⟨B,V,D,L,_,hB,hcy,_⟩ := exists_angular_square no
  exact square_traces_impossible D L hB hcy

end Lemmata.ThreeSpaceNine
