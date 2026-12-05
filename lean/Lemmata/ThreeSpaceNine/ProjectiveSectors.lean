module

public import Lemmata.ThreeSpaceNine.SplitPatterns

@[expose] public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring Real Metric Filter Set MeasureTheory MeasureTheory.Measure
open scoped ENNReal Topology

private theorem exists_cosine_crossing (a : ℝ) (ha : cos a ≠ 0) :
    ∃ z ∈ Ioo (0:ℝ) π, ∀ x ∈ Icc (0:ℝ) π,
      (0 < cos a * cos (a+x) ↔ x < z) ∧ (cos a * cos (a+x) < 0 ↔ z < x) := by
  let f (x : ℝ) := cos a * cos (a+x)
  have hc : Continuous f := continuous_const.mul (continuous_cos.comp (continuous_const.add continuous_id))
  have h₀ : 0 < f 0 := by simpa [f] using mul_self_pos.mpr ha
  have hπ : f π < 0 := by simpa [f,cos_add_pi] using neg_lt_zero.mpr (mul_self_pos.mpr ha)
  obtain ⟨z,hz,hf⟩ := intermediate_value_Icc' pi_pos.le hc.continuousOn ⟨hπ.le,h₀.le⟩
  have hz₀ : 0 < z := lt_of_le_of_ne hz.1 (fun e => h₀.ne' (e ▸ hf))
  have hzπ : z < π := lt_of_le_of_ne hz.2 (fun e => hπ.ne (e ▸ hf))
  have he : cos (a+z) = 0 := (mul_eq_zero.mp hf).resolve_left ha
  have hsz := sin_pos_of_pos_of_lt_pi hz₀ hzπ
  refine ⟨z,⟨hz₀,hzπ⟩,fun x hx => ?_⟩
  have ident : cos (a+x)*sin z = cos a*sin (z-x)+cos (a+z)*sin x := by rw [cos_add,cos_add,sin_sub]; ring
  rw [he,zero_mul,add_zero] at ident
  have id' : (cos a*cos (a+x))*sin z = (cos a*cos a)*sin (z-x) := by
    rw [mul_assoc,ident,← mul_assoc]
  have hpos : 0 < cos a*cos a := mul_self_pos.mpr ha
  have pos (h : x < z) : 0 < cos a*cos (a+x) := by
    apply pos_of_mul_pos_left (b := sin z) _ hsz.le
    rw [id']; exact mul_pos hpos (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hx.1]))
  have neg (h : z < x) : cos a*cos (a+x) < 0 := by
    apply neg_of_mul_neg_left (b := sin z) _ hsz.le
    rw [id']; exact mul_neg_of_pos_of_neg hpos (sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith [hx.2]))
  rcases lt_trichotomy x z with h | rfl | h
  · exact ⟨iff_of_true (pos h) h,iff_of_false (pos h).not_gt h.not_gt⟩
  · simp [he]
  · exact ⟨iff_of_false (neg h).not_gt h.not_gt,iff_of_true (neg h) h⟩

private theorem same_sign_test (x y : ℝ) (p s : Bool) (hx : if p then x < 0 else 0 < x) :
    (if s then y < 0 else 0 < y) ↔ (0 < x*y ∧ s = p) ∨ (x*y < 0 ∧ s = !p) := by
  cases p <;> cases s <;> simp_all [mul_pos_iff,mul_neg_iff] <;> grind

/-- On a half-turn from a strict sign pattern, each of the four signs flips
exactly once. The crossing angles may coincide. -/
theorem split_half_turn {w : Fin 4 → AngularCircle} {d r : Bool} {t : AngularCircle}
    (ht : t ∈ splitRegion w d r) :
    ∃ z : Fin 4 → ℝ, (∀ j, z j ∈ Ioo (0:ℝ) π) ∧ ∀ x ∈ Icc (0:ℝ) π, ∀ j s,
      signSide (w j) (t+(x:AngularCircle)) s ↔
        (x < z j ∧ s = splitPattern d r j) ∨ (z j < x ∧ s = !splitPattern d r j) := by
  let a (j : Fin 4) := Angle.toReal (t-w j)
  have he (j) : cos (a j) = Angle.cos (t-w j) := by
    change Angle.cos ((a j:ℝ):Angle) = _
    rw [show ((a j:ℝ):Angle) = (t-w j : AngularCircle) from Angle.coe_toReal _]
  have hs (j) : if splitPattern d r j then cos (a j) < 0 else 0 < cos (a j) := by
    rw [he]; exact ht j
  have hn (j) : cos (a j) ≠ 0 := by
    have H := hs j
    cases hb : splitPattern d r j <;> simp only [hb,Bool.false_eq_true,ite_true,ite_false] at H <;> first | exact H.ne | exact H.ne'
  choose z hz hc using fun j => exists_cosine_crossing (a j) (hn j)
  refine ⟨z,hz,fun x hx j s => ?_⟩
  have H := same_sign_test _ (cos (a j+x)) _ s (hs j)
  rw [(hc j x hx).1,(hc j x hx).2] at H
  have harg : ((a j+x:ℝ):AngularCircle) = t+(x:AngularCircle)-w j := by
    rw [AddCircle.coe_add,show ((a j:ℝ):AngularCircle) = t-w j from Angle.coe_toReal _]; abel
  have hcos : cos (a j+x) = Angle.cos (t+(x:AngularCircle)-w j) := congrArg Angle.cos harg
  rw [hcos] at H
  exact H

/-- Starting at a direction inside one diagonal's region, its two oriented
regions meet the two ends of the half-turn. The other diagonal can occur only
between the crossings of the two opposite-edge pairs. -/
theorem diagonal_sectors_with_zeros {w : Fin 4 → AngularCircle} {d r : Bool} {t : AngularCircle}
    (ht : t ∈ splitRegion w d r) :
    ∃ z : Fin 4 → ℝ, (∀ j, z j ∈ Ioo (0:ℝ) π) ∧
      (∀ x ∈ Icc (0:ℝ) π, ∀ j, x ≠ z j → Angle.cos (t+(x:AngularCircle)-w j) ≠ 0) ∧ ∀ x ∈ Icc (0:ℝ) π,
      ((∃ s, t+(x:AngularCircle) ∈ splitRegion w d s) ↔
        x < min (min (z 0) (z 2)) (min (z 1) (z 3)) ∨
        max (max (z 0) (z 2)) (max (z 1) (z 3)) < x) ∧
      ((∃ s, t+(x:AngularCircle) ∈ splitRegion w (!d) s) ↔
        (max (z 0) (z 2) < x ∧ x < min (z 1) (z 3)) ∨
        (max (z 1) (z 3) < x ∧ x < min (z 0) (z 2))) := by
  obtain ⟨z,hz,h⟩ := split_half_turn ht
  have hn (x) (hx : x ∈ Icc (0:ℝ) π) (j) (hne : x ≠ z j) : Angle.cos (t+(x:AngularCircle)-w j) ≠ 0 := by
    have H : ∃ s, signSide (w j) (t+(x:AngularCircle)) s := by
      rcases lt_or_gt_of_ne hne with hh | hh
      · exact ⟨_,(h x hx j _).mpr (.inl ⟨hh,rfl⟩)⟩
      · exact ⟨_,(h x hx j _).mpr (.inr ⟨hh,rfl⟩)⟩
    obtain ⟨s,hs⟩ := H
    cases s
    · exact (show 0 < Angle.cos (t+(x:AngularCircle)-w j) from hs).ne'
    · exact (show Angle.cos (t+(x:AngularCircle)-w j) < 0 from hs).ne
  refine ⟨z,hz,hn,fun x hx => ?_⟩
  have H (e s : Bool) : t+(x:AngularCircle) ∈ splitRegion w e s ↔
      ∀ j, (x < z j ∧ splitPattern e s j = splitPattern d r j) ∨
        (z j < x ∧ splitPattern e s j = !splitPattern d r j) :=
    forall_congr' fun j => h x hx j _
  simp only [Bool.exists_bool,H,Fin.forall_fin_succ,lt_min_iff,max_lt_iff]
  cases d <;> cases r <;> simp [splitPattern] <;> tauto

/-- Starting at a direction inside one diagonal's region, its two oriented
regions meet the two ends of the half-turn. The other diagonal can occur only
between the crossings of the two opposite-edge pairs. -/
theorem diagonal_sectors {w : Fin 4 → AngularCircle} {d r : Bool} {t : AngularCircle}
    (ht : t ∈ splitRegion w d r) :
    ∃ z : Fin 4 → ℝ, (∀ j, z j ∈ Ioo (0:ℝ) π) ∧ ∀ x ∈ Icc (0:ℝ) π,
      ((∃ s, t+(x:AngularCircle) ∈ splitRegion w d s) ↔
        x < min (min (z 0) (z 2)) (min (z 1) (z 3)) ∨
        max (max (z 0) (z 2)) (max (z 1) (z 3)) < x) ∧
      ((∃ s, t+(x:AngularCircle) ∈ splitRegion w (!d) s) ↔
        (max (z 0) (z 2) < x ∧ x < min (z 1) (z 3)) ∨
        (max (z 1) (z 3) < x ∧ x < min (z 0) (z 2))) := by
  obtain ⟨z,hz,_,hc⟩ := diagonal_sectors_with_zeros ht
  exact ⟨z,hz,hc⟩

end Lemmata.ThreeSpaceNine
