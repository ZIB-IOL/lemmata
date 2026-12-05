module

public import Lemmata.ThreeSpaceNine.ProjectiveSectors

@[expose] public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring Real Set

/-- Antipodal angles reverse all four signs. -/
theorem splitRegion_antipodal {w : Fin 4 → AngularCircle} {d r : Bool} {v : AngularCircle}
    (hv : v ∈ splitRegion w d r) : v+(π:AngularCircle) ∈ splitRegion w d (!r) := by
  intro j
  have he : Angle.cos ((v+(π:AngularCircle))-w j) = -Angle.cos (v-w j) := by
    rw [show v+(π:AngularCircle)-w j = (v-w j)+(π:AngularCircle) by abel]
    have H (a : Angle) : Angle.cos (a+(π:Angle)) = -Angle.cos a := by
      rw [Angle.cos_add,show Angle.cos (π:Angle) = -1 from Real.cos_pi,show Angle.sin (π:Angle) = 0 from Real.sin_pi]; ring
    exact H _
  have hp : splitPattern d (!r) j = !splitPattern d r j := by cases r <;> simp [splitPattern]
  have H := hv j
  change signSide (w j) v (splitPattern d r j) at H
  unfold signSide at H ⊢
  rw [hp,he]
  cases hx : splitPattern d r j <;> simp_all

private theorem lift_splitRegion {w : Fin 4 → AngularCircle} {d r : Bool} {v : AngularCircle}
    (hv : v ∈ splitRegion w d r) (t : AngularCircle) :
    ∃ x ∈ Icc (0:ℝ) π, ∃ s, t+(x:AngularCircle) ∈ splitRegion w d s := by
  let a := Angle.toReal (v-t)
  have he : t+(a:AngularCircle) = v := by rw [show (a:AngularCircle) = v-t from Angle.coe_toReal _]; abel
  by_cases h : 0 ≤ a
  · exact ⟨a,⟨h,Angle.toReal_le_pi _⟩,r,he ▸ hv⟩
  · have hx : -π < a := Angle.neg_pi_lt_toReal _
    refine ⟨a+π,⟨by linarith,by linarith⟩,!r,?_⟩
    rw [AddCircle.coe_add,← add_assoc,he]
    exact splitRegion_antipodal hv

def SimpleDirection (w : Fin 4 → AngularCircle) (t : AngularCircle) : Prop :=
  ∃ e, ∀ j : Fin 4, j ≠ e → Angle.cos (t-w j) ≠ 0

private theorem simple_crossing {w : Fin 4 → AngularCircle} {t : AngularCircle} (z : Fin 4 → ℝ)
    {x : ℝ} (hn : ∀ j, x ≠ z j → Angle.cos (t+(x:AngularCircle)-w j) ≠ 0)
    (u v : Fin 4) (hne : z u ≠ z v) (hout : ∀ j, j ≠ u → j ≠ v → x ≠ z j) :
    SimpleDirection w (t+(x:AngularCircle)) := by
  by_cases hx : x = z u
  · refine ⟨u,fun j hj => hn j ?_⟩
    by_cases h : j = v
    · simpa only [h,hx] using hne
    · exact hout j hj h
  · refine ⟨v,fun j hj => hn j ?_⟩
    by_cases h : j = u
    · simpa only [h] using hx
    · exact hout j h hj

private theorem simple_crossing_pairs {w : Fin 4 → AngularCircle} {t : AngularCircle} {z : Fin 4 → ℝ}
    (hz : ∀ j, z j ∈ Ioo (0:ℝ) π)
    (hn : ∀ x ∈ Icc (0:ℝ) π, ∀ j, x ≠ z j → Angle.cos (t+(x:AngularCircle)-w j) ≠ 0)
    (u v s q : Fin 4) (cover : ∀ j, j = u ∨ j = v ∨ j = s ∨ j = q)
    (sep : max (z u) (z v) < min (z s) (z q)) :
    let a := min (z u) (z v)
    let b := max (z u) (z v)
    let c := min (z s) (z q)
    let e := max (z s) (z q)
    (a < b → SimpleDirection w (t+(a:AngularCircle)) ∧ SimpleDirection w (t+(b:AngularCircle))) ∧
    (c < e → SimpleDirection w (t+(c:AngularCircle)) ∧ SimpleDirection w (t+(e:AngularCircle))) := by
  dsimp only
  have limits (j k) : 0 < min (z j) (z k) ∧ min (z j) (z k) ≤ max (z j) (z k) ∧ max (z j) (z k) < π :=
    ⟨lt_min (hz j).1 (hz k).1,(min_le_left ..).trans (le_max_left ..),max_lt (hz j).2 (hz k).2⟩
  have neq (j k) (h : min (z j) (z k) < max (z j) (z k)) : z j ≠ z k := by
    rintro hh; simp only [hh,min_self,max_self,lt_self_iff_false] at h
  constructor
  · intro h
    have H (x) (hx : x ∈ Icc (min (z u) (z v)) (max (z u) (z v))) : SimpleDirection w (t+(x:AngularCircle)) := by
      have hh := limits u v
      apply simple_crossing z (hn x ⟨hh.1.le.trans hx.1,hx.2.trans hh.2.2.le⟩) u v (neq _ _ h)
      intro j hju hjv
      rcases (cover j).resolve_left hju |>.resolve_left hjv with rfl | rfl
      · exact (hx.2.trans_lt (sep.trans_le (min_le_left ..))).ne
      · exact (hx.2.trans_lt (sep.trans_le (min_le_right ..))).ne
    exact ⟨H _ ⟨le_rfl,h.le⟩,H _ ⟨h.le,le_rfl⟩⟩
  · intro h
    have H (x) (hx : x ∈ Icc (min (z s) (z q)) (max (z s) (z q))) : SimpleDirection w (t+(x:AngularCircle)) := by
      have hh := limits s q
      apply simple_crossing z (hn x ⟨hh.1.le.trans hx.1,hx.2.trans hh.2.2.le⟩) s q (neq _ _ h)
      intro j hjs hjq
      rcases cover j with rfl | rfl | h' | h'
      · exact ((le_max_left ..).trans_lt (sep.trans_le hx.1)).ne'
      · exact ((le_max_right ..).trans_lt (sep.trans_le hx.1)).ne'
      · exact (hjs h').elim
      · exact (hjq h').elim
    exact ⟨H _ ⟨le_rfl,h.le⟩,H _ ⟨h.le,le_rfl⟩⟩

/-- On one half-turn both allowed diagonal regions consist of intervals:
the first wraps across the chosen origin, the second is one open interval
in the interior. Each intervening gap can have length zero. -/
theorem projective_diagonal_arcs {w : Fin 4 → AngularCircle} {i r : Bool} {t : AngularCircle}
    (ht : t ∈ splitRegion w i r) (ho : ∃ v s, v ∈ splitRegion w (!i) s) :
    ∃ a b c e : ℝ, 0 < a ∧ a ≤ b ∧ b < c ∧ c ≤ e ∧ e < π ∧
      (a < b → SimpleDirection w (t+(a:AngularCircle)) ∧ SimpleDirection w (t+(b:AngularCircle))) ∧
      (c < e → SimpleDirection w (t+(c:AngularCircle)) ∧ SimpleDirection w (t+(e:AngularCircle))) ∧ ∀ x ∈ Icc (0:ℝ) π,
      ((∃ s, t+(x:AngularCircle) ∈ splitRegion w i s) ↔ x < a ∨ e < x) ∧
      ((∃ s, t+(x:AngularCircle) ∈ splitRegion w (!i) s) ↔ x ∈ Ioo b c) := by
  obtain ⟨z,hz,hn,h⟩ := diagonal_sectors_with_zeros ht
  obtain ⟨v,s,hs⟩ := ho
  obtain ⟨x,hx,hs⟩ := lift_splitRegion hs t
  have bounds (j k) : 0 < min (z j) (z k) ∧ min (z j) (z k) ≤ max (z j) (z k) ∧ max (z j) (z k) < π :=
    ⟨lt_min (hz j).1 (hz k).1,(min_le_left ..).trans (le_max_left ..),max_lt (hz j).2 (hz k).2⟩
  have he := bounds 0 2
  have ho := bounds 1 3
  rcases (h x hx).2.mp hs with ⟨he₁,he₂⟩ | ⟨ho₁,ho₂⟩
  · have hg := he₁.trans he₂
    have H := simple_crossing_pairs hz hn 0 2 1 3 (by decide) hg
    refine ⟨_,_,_,_,he.1,he.2.1,hg,ho.2.1,ho.2.2,H.1,H.2,fun y hy => ?_⟩
    rw [(h y hy).1,(h y hy).2,min_eq_left (he.2.1.trans hg.le),max_eq_right (hg.le.trans ho.2.1)]
    constructor
    · rfl
    · change (_ ∨ _) ↔ _ ∧ _
      constructor
      · rintro (hh | ⟨hh₁,hh₂⟩)
        · exact hh
        · exact ((hh₁.trans hh₂).not_ge (he.2.1.trans (hg.le.trans ho.2.1))).elim
      · exact Or.inl
  · have hg := ho₁.trans ho₂
    have H := simple_crossing_pairs hz hn 1 3 0 2 (by decide) hg
    refine ⟨_,_,_,_,ho.1,ho.2.1,hg,he.2.1,he.2.2,H.1,H.2,fun y hy => ?_⟩
    rw [(h y hy).1,(h y hy).2,min_eq_right (ho.2.1.trans hg.le),max_eq_left (hg.le.trans he.2.1)]
    constructor
    · rfl
    · change (_ ∨ _) ↔ _ ∧ _
      constructor
      · rintro (⟨hh₁,hh₂⟩ | hh)
        · exact ((hh₁.trans hh₂).not_ge (ho.2.1.trans (hg.le.trans he.2.1))).elim
        · exact hh
      · exact Or.inr

/-- Both projective arcs occur for the traces of a persistent square. -/
theorem SquareStrips.exists_projective_arcs {C V} (L : SquareStrips C V) (D : SquareTraces C V) (i : Bool) :
    ∃ (t : AngularCircle) (a b c e : ℝ), 0 < a ∧ a ≤ b ∧ b < c ∧ c ≤ e ∧ e < π ∧
      (a < b → SimpleDirection L.azimuth (t+(a:AngularCircle)) ∧ SimpleDirection L.azimuth (t+(b:AngularCircle))) ∧
      (c < e → SimpleDirection L.azimuth (t+(c:AngularCircle)) ∧ SimpleDirection L.azimuth (t+(e:AngularCircle))) ∧ ∀ x ∈ Icc (0:ℝ) π,
      ((∃ s, t+(x:AngularCircle) ∈ splitRegion L.azimuth i s) ↔ x < a ∨ e < x) ∧
      ((∃ s, t+(x:AngularCircle) ∈ splitRegion L.azimuth (!i) s) ↔ x ∈ Ioo b c) := by
  have H (k : Bool) : ∃ t s, t ∈ splitRegion L.azimuth k s := by
    obtain ⟨t,ht,hr⟩ := MeasureTheory.Measure.exists_mem_of_measure_ne_zero_of_ae
      (D.state_positive (diagonalState k)).ne' (MeasureTheory.ae_restrict_of_ae (L.diagonal_regions D k))
    exact ⟨t,hr ht⟩
  obtain ⟨t,r,hr⟩ := H i
  exact ⟨t,projective_diagonal_arcs hr (H (!i))⟩

end Lemmata.ThreeSpaceNine
