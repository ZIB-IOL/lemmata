module

public import Lemmata.ThreeSpaceNine.AngularLayout
public import Lemmata.ThreeSpaceNine.FullStates

@[expose] public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring Real Set

/-- All projective translates of one closed interval of angular coordinates. -/
def projectiveBand (a b : ℝ) : Set ℝ := {x | ∃ k : ℤ, x ∈ Icc (a+k*π) (b+k*π)}

theorem AngularAxis.split_add_period (A : AngularAxis) (w : Fin 4 → AngularCircle) (d : Bool) (x : ℝ) (k : ℤ) :
    HasSplitAt w d (A.point (x+k*π)) ↔ HasSplitAt w d (A.point x) := by
  have H : Function.Periodic (fun x => HasSplitAt w d (A.point x)) π := fun y => propext (A.split_add_pi w d y)
  exact Iff.of_eq (H.int_mul k x)

theorem AngularAxis.representative (A : AngularAxis) (t : AngularCircle) :
    ∃ x ∈ Ico (0:ℝ) (2*π), A.point x = t := by
  let q := if A.reverse then A.origin-t else t-A.origin
  let x := AddCircle.equivIco (2*π) 0 q
  have hx : ((x:ℝ):AngularCircle) = q := AddCircle.coe_equivIco (p := 2*π) (a := 0)
  refine ⟨x,by simpa only [zero_add] using x.2,?_⟩
  unfold AngularAxis.point
  cases h : A.reverse <;> simp only [h,Bool.false_eq_true,ite_true,ite_false,q] at hx ⊢ <;> rw [hx] <;> abel

theorem SquareTraces.excludes_on_interval {C V} (D : SquareTraces C V) (L : SquareStrips C V)
    (A : AngularAxis) (i : Bool) {a b : ℝ}
    (h : ∀ x ∈ Ioo a b, ¬HasSplitAt L.azimuth i (A.point x)) :
    ∀ x ∈ Ioo a b, A.point x ∉ D.stateSupport (diagonalState i) := by
  intro x hx
  apply D.excludes_outside_splits L i (A.isOpenMap_point _ isOpen_Ioo) _ (mem_image_of_mem A.point hx)
  rintro t ⟨y,hy,rfl⟩ r hr
  exact h y hy ⟨r,hr⟩

theorem SquareTraces.support_in_band {C V} (D : SquareTraces C V) (L : SquareStrips C V)
    (A : AngularAxis) (i : Bool) {a b : ℝ}
    (h : ∀ u ∈ Ioo b (a+π), ¬HasSplitAt L.azimuth i (A.point u)) (x : ℝ)
    (hx : A.point x ∈ D.stateSupport (diagonalState i)) : x ∈ projectiveBand a b := by
  let u := toIcoMod pi_pos a x
  let k := toIcoDiv pi_pos a x
  have eq : u+k*π = x := by simpa only [← zsmul_eq_mul] using toIcoMod_add_toIcoDiv_zsmul pi_pos a x
  have hu : u ∈ Ico a (a+π) := toIcoMod_mem_Ico pi_pos a x
  refine ⟨k,⟨by linarith [hu.1],?_⟩⟩
  by_contra! hh
  have he (y) (hy : y ∈ Ioo b (a+π)) : ¬HasSplitAt L.azimuth i ((A.shift (k*π)).point y) := by
    rw [A.shift_point,add_comm,A.split_add_period]; exact h y hy
  have hd := D.excludes_on_interval L (A.shift (k*π)) i he u ⟨by linarith,hu.2⟩
  rw [A.shift_point,add_comm,eq] at hd
  exact hd hx

theorem AngularLayout.first_outside {w A i l s e} (L : AngularLayout w A i l s e) :
    ∀ x ∈ Ioo l π, ¬HasSplitAt w i (A.point x) := by
  intro x hx h
  exact hx.1.not_gt (((L.atAngle x ⟨L.positive.le.trans hx.1.le,hx.2.le⟩).1.mp h).2)

theorem AngularLayout.second_outside {w A i l s e} (L : AngularLayout w A i l s e) :
    ∀ x ∈ Ioo e (s+π), ¬HasSplitAt w (!i) (A.point x) := by
  intro x hx h
  by_cases hπ : x ≤ π
  · have H := (L.atAngle x ⟨L.positive.le.trans (L.firstGap.trans (L.secondPositive.le.trans hx.1.le)),hπ⟩).2.mp h
    exact hx.1.not_gt H.2
  · have hy : x-π ∈ Icc (0:ℝ) π := ⟨by linarith,by linarith [hx.2,L.secondPositive,L.lastGap]⟩
    have H := A.split_add_pi w (!i) (x-π)
    rw [sub_add_cancel] at H
    exact ((L.atAngle (x-π) hy).2.mp (H.mp h)).1.not_ge (by linarith [hx.2])

theorem short_band_disjoint {a b θ x : ℝ} (hlen : b-a < θ) (hπ : 2*θ < π)
    (hx : x ∈ projectiveBand a b) : x+θ ∉ projectiveBand a b := by
  obtain ⟨k,hk⟩ := hx
  rintro ⟨m,hm⟩
  by_cases h : k < m
  · have h' : (k:ℝ)+1 ≤ (m:ℝ) := by exact_mod_cast (show k+1 ≤ m by omega)
    linarith [mul_le_mul_of_nonneg_right h' pi_pos.le,hk.2,hm.1]
  · have h' : (m:ℝ) ≤ (k:ℝ) := by exact_mod_cast le_of_not_gt h
    linarith [mul_le_mul_of_nonneg_right h' pi_pos.le,hk.1,hm.2]

theorem band_intersection_seam {l s e x : ℝ} (hg : l < s) (he : e ≤ π)
    (h₁ : x ∈ projectiveBand 0 l) (h₂ : x ∈ projectiveBand s e) : ∃ k : ℤ, x = k*π := by
  obtain ⟨k,hk⟩ := h₁
  obtain ⟨m,hm⟩ := h₂
  by_cases h : m < k
  · have h' : (m:ℝ)+1 ≤ (k:ℝ) := by exact_mod_cast (show m+1 ≤ k by omega)
    exact ⟨k,by linarith [mul_le_mul_of_nonneg_right h' pi_pos.le,hk.1,hm.2]⟩
  · have h' : (k:ℝ) ≤ (m:ℝ) := by exact_mod_cast le_of_not_gt h
    linarith [mul_le_mul_of_nonneg_right h' pi_pos.le,hk.2,hm.1]

end Lemmata.ThreeSpaceNine
