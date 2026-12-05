module

public import Lemmata.ThreeSpaceNine.StereoPlane
public import Lemmata.ThreeSpaceNine.RainbowCircles

@[expose] public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring Real Set MeasureTheory Metric Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace

/-- A tuple in a single affine line of the stereographic plane. -/
def OnPlaneLine {ι : Type*} (z : ι → ℂ) : Prop :=
  ∃ a b d : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ ∀ i, a*(z i).re + b*(z i).im = d

theorem OnPlaneLine.translate {ι : Type*} {z : ι → ℂ} (h : OnPlaneLine z) (u : ℂ) :
    OnPlaneLine (fun i => z i+u) := by
  obtain ⟨a,b,d,hab,he⟩ := h
  exact ⟨a,b,d+(a*u.re+b*u.im),hab,fun i => by simp only [Complex.add_re,Complex.add_im]; linarith [he i]⟩

private theorem represents_plane {k : ℕ} (x : Fin k → UnitSphere) (v : UnitSphere) {c : ℝ}
    (hc : c ∈ Icc 0 1) (hx : ∀ i, ⟪(v:Space),(x i:Space)⟫ = c) :
    ∃ V : FrameGroup, ∃ t : Fin k → AngularCircle, ∀ i, rotate V (sphereLatitude (c,t i)) = x i := by
  obtain ⟨V,hV⟩ := exists_rotate northPole v
  let y (i) := rotate V⁻¹ (x i)
  have he (i) : rotate V (y i) = x i := by dsimp [y]; rw [← rotate_mul,mul_inv_cancel]; rfl
  have hh (i) : (y i:Space) 2 = c := by
    rw [← hx i,← hV,← he i]
    change _ = ⟪(V:Space →L[ℝ] Space) (northPole:Space),(V:Space →L[ℝ] Space) (y i:Space)⟫
    rw [Unitary.inner_map_map,inner_north]
  refine ⟨V,fun i => longitude (y i),fun i => ?_⟩
  have hlat : sphereLatitude (c,longitude (y i)) = y i := by
    apply Subtype.ext
    have H := latitude_height_longitude (y i)
    rw [hh i] at H
    change latitude (max (-1) (min 1 c)) _ = _
    rwa [min_eq_right hc.2,max_eq_right (by linarith [hc.1])]
  rw [hlat,he]

/-- Every sphere plane section, in any frame and any labeling, is subject
to the no-rainbow hypothesis in its latitude parametrization. -/
theorem NoRainbowCircle.plane_exclusion {k : ℕ} [NeZero k] {C : Fin k → Set UnitSphere}
    (no : NoRainbowCircle C) (x : Fin k → UnitSphere) (n : Space) (hn : n ≠ 0)
    {d : ℝ} (he : ∀ i, ⟪n,(x i:Space)⟫ = d) (W : FrameGroup) (e : Equiv.Perm (Fin k)) :
    ¬ ∀ i, rotate W (x i) ∈ C (e i) := by
  suffices H : ∀ n' : Space, ∀ d' : ℝ, n' ≠ 0 → 0 ≤ d' → (∀ i, ⟪n',(x i:Space)⟫ = d') →
      ¬ ∀ i, rotate W (x i) ∈ C (e i) by
    rcases le_total 0 d with hd | hd
    · exact H n d hn hd he
    · exact H (-n) (-d) (neg_ne_zero.mpr hn) (neg_nonneg.mpr hd) (by intro i; simp [he])
  intro m b hm hb hall paint
  have hpos := norm_pos_iff.mpr hm
  let v : UnitSphere := ⟨‖m‖⁻¹ • m,by
    simp [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),hpos.ne']⟩
  have hinner (i) : ⟪(v:Space),(x i:Space)⟫ = b/‖m‖ := by
    change ⟪‖m‖⁻¹ • m,(x i:Space)⟫ = _
    rw [real_inner_smul_left,hall]; ring
  have hc : b/‖m‖ ∈ Icc 0 1 := ⟨div_nonneg hb hpos.le,by
    rw [← hinner 0]; simpa using real_inner_le_norm (v:Space) (x 0:Space)⟩
  obtain ⟨V,t,ht⟩ := represents_plane x v hc hinner
  apply no _ hc (W*V) (t ∘ e.symm)
  intro j
  simpa only [Function.comp_apply,rotate_mul,ht,e.apply_symm_apply] using paint (e.symm j)

theorem NoRainbowCircle.line_exclusion {C : Fin 5 → Set UnitSphere} (no : NoRainbowCircle C)
    (W : FrameGroup) (e : Equiv.Perm (Fin 5)) (z : Fin 4 → ℂ) (hl : OnPlaneLine z)
    (hp : rotate W northPole ∈ C (e 4)) : ¬ ∀ i : Fin 4, rotate W (fromPlane (z i)) ∈ C (e i.castSucc) := by
  obtain ⟨a,b,d,hab,hline⟩ := hl
  let n : Space := WithLp.toLp 2 ![a,b,d]
  have hn : n ≠ 0 := by
    intro h
    rcases hab with ha | hb
    · exact ha (congrArg (fun v : Space => v 0) h)
    · exact hb (congrArg (fun v : Space => v 1) h)
  let x : Fin 5 → UnitSphere := Fin.lastCases northPole (fun i => fromPlane (z i))
  have he : ∀ i, ⟪n,(x i:Space)⟫ = d := by
    apply Fin.lastCases
    · change ⟪n,(northPole:Space)⟫ = _
      rw [real_inner_comm,inner_north]; rfl
    · intro i
      simp only [x,Fin.lastCases_castSucc]
      rw [PiLp.inner_apply,Fin.sum_univ_three]
      change (2*(z i).re/stereoWeight (z i))*a + (2*(z i).im/stereoWeight (z i))*b +
        (1-2/stereoWeight (z i))*d = d
      field_simp [(stereoWeight_pos (z i)).ne']; linarith [hline i]
  intro paint
  apply no.plane_exclusion x n hn he W e
  exact Fin.lastCases hp (fun i => by simpa only [x,Fin.lastCases_castSucc] using paint i)

end Lemmata.ThreeSpaceNine
