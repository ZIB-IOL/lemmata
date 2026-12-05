module

public import Lemmata.ThreeSpaceNine.OrientedArc
public import Lemmata.ThreeSpaceNine.ContactGeometry
public import Lemmata.ThreeSpaceNine.PureCommonNeighbors

@[expose] public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring Real Metric Set MeasureTheory

/-- The factor in the common-neighbor distance formula for an angular difference. -/
noncomputable def chordFactor (x : ℝ) : ℝ := (5+3*cos x)/4

/-- Numerator minus denominator in the squared distance between the second
common neighbors of the pairs of directions (a,b) and (a,d). -/
noncomputable def commonChordGap (a b d : ℝ) : ℝ :=
  3/2*(1-cos (d-b))-chordFactor (a-b)*chordFactor (a-d)

private theorem pure_mixed_commonNeighbor {C V} (D : SquareTraces C V) (i : Bool)
    {t s : AngularCircle} (ht : t ∈ D.pureState i) (hs : s ∈ D.pureState (!i))
    (hr : Angle.cos (s-t) ∈ Ioo (-1:ℝ) 1) :
    rotate V (commonNeighbor t s) ∈ essentialInterior surface (C.carrier 4) := by
  cases i
  · exact D.commonNeighbor_pure ht hs hr
  · rw [commonNeighbor_symm]
    apply D.commonNeighbor_pure hs ht
    rw [← neg_sub s t,show Angle.cos (-(s-t)) = Angle.cos (s-t) from Angle.cos_neg _]
    exact hr

/-- Three pure directions of alternating diagonals cannot give two
unit-separated common neighbors. All three angles are measured from p. -/
theorem SquareTraces.commonChordGap_ne_zero {C V} (D : SquareTraces C V) (i : Bool)
    (p : AngularCircle) {a b d : ℝ}
    (ha : p+(a:AngularCircle) ∈ D.pureState i)
    (hb : p+(b:AngularCircle) ∈ D.pureState (!i))
    (hd : p+(d:AngularCircle) ∈ D.pureState (!i))
    (hrb : cos (b-a) ∈ Ioo (-1:ℝ) 1) (hrd : cos (d-a) ∈ Ioo (-1:ℝ) 1) :
    commonChordGap a b d ≠ 0 := by
  let T (x : ℝ) := p+(x:AngularCircle)
  have hc (x y : ℝ) : Angle.cos (T x - T y) = cos (x-y) := by
    change Angle.cos ((p+(x:AngularCircle)) - (p+(y:AngularCircle))) = _
    rw [add_sub_add_left_eq_sub,← AddCircle.coe_sub]; rfl
  have hf (x y : ℝ) : 1+circleDot (T x) (T y) = chordFactor (x-y) := by
    unfold circleDot chordFactor
    rw [hc]; ring
  have hm (x : ℝ) (hx : T x ∈ D.pureState (!i)) (hr : cos (x-a) ∈ Ioo (-1:ℝ) 1) :=
    pure_mixed_commonNeighbor D i ha hx (by rwa [hc] : Angle.cos (T x - T a) ∈ Ioo (-1:ℝ) 1)
  have H := independent_essentialInterior _ (C.independent 4) (hm b hb hrb) (hm d hd hrd)
  rw [dist_rotate] at H
  intro hz
  apply H
  have hs := commonNeighbor_dist_sq (T a) (T b) (T d)
  have hp := mul_pos (circleScale_pos (T a) (T b)) (circleScale_pos (T a) (T d))
  have he := (eq_div_iff hp.ne').mp hs
  have hnum : dist (neighborCircle (T b)) (neighborCircle (T d))^2 = 3/2*(1-cos (d-b)) := by
    rw [sphere_dist_sq,inner_neighborCircle,circleDot_symm (T b) (T d)]
    unfold circleDot
    rw [hc]; ring
  rw [hnum] at he
  unfold commonChordGap at hz
  rw [← hf a b,← hf a d] at hz
  have hsq : dist (commonNeighbor (T a) (T b)) (commonNeighbor (T a) (T d))^2 = 1 := by
    apply mul_right_cancel₀ hp.ne'
    rw [one_mul,he]; linarith only [hz]
  change dist (commonNeighbor (T a) (T b)) (commonNeighbor (T a) (T d)) = 1
  nlinarith only [hsq,dist_nonneg (x := commonNeighbor (T a) (T b)) (y := commonNeighbor (T a) (T d))]

theorem chordFactor_pos (x : ℝ) : 0 < chordFactor x := by unfold chordFactor; linarith [neg_one_le_cos x]

theorem chordFactor_strictAntiOn : StrictAntiOn chordFactor (Icc 0 π) := by
  intro x hx y hy hxy
  unfold chordFactor
  linarith [strictAntiOn_cos hx hy hxy]

/-- Every sufficiently small triple of one-sided intervals at 2θ, 0 and θ
contains a zero of the gap. A path through the open box has opposite signs
at its two limiting endpoints. -/
theorem exists_one_sided_chord_zero {θ : ℝ} (hθ : 0 < θ) (hπ : 2*θ < π)
    (hcos : cos θ = 1/3) {ε : ℝ} (hε : 0 < ε) :
    ∃ a ∈ Ioo (2*θ) (2*θ+ε), ∃ b ∈ Ioo 0 ε, ∃ d ∈ Ioo (θ-ε) θ,
      a-b ∈ Ioo 0 π ∧ a-d ∈ Ioo 0 π ∧ commonChordGap a b d = 0 := by
  obtain ⟨e,he,hemin⟩ := exists_between (lt_min hε (lt_min hθ (sub_pos.mpr hπ)))
  have heε := lt_of_lt_of_le hemin (min_le_left ..)
  have heθ := lt_of_lt_of_le hemin ((min_le_right ..).trans (min_le_left ..))
  have heπ := lt_of_lt_of_le hemin ((min_le_right ..).trans (min_le_right ..))
  have base : commonChordGap (2*θ) 0 θ = 0 := by
    simp only [commonChordGap,chordFactor,sub_zero,show 2*θ-θ=θ by ring,cos_two_mul,hcos]; norm_num
  have neg : commonChordGap (2*θ) e θ < 0 := by
    have hc := strictAntiOn_cos (a := θ-e) (b := θ) (by constructor <;> linarith) (by constructor <;> linarith) (by linarith)
    have hf := chordFactor_strictAntiOn (a := 2*θ-e) (b := 2*θ) (by constructor <;> linarith) (by constructor <;> linarith) (by linarith)
    simp only [commonChordGap,sub_zero] at base ⊢
    linarith [mul_lt_mul_of_pos_right hf (chordFactor_pos (2*θ-θ))]
  have pos : 0 < commonChordGap (2*θ+e) 0 θ := by
    have h₁ := chordFactor_strictAntiOn (a := 2*θ) (b := 2*θ+e) (by constructor <;> linarith) (by constructor <;> linarith) (by linarith)
    have h₂ := chordFactor_strictAntiOn (a := 2*θ-θ) (b := 2*θ+e-θ) (by constructor <;> linarith) (by constructor <;> linarith) (by linarith)
    simp only [commonChordGap,sub_zero] at base ⊢
    linarith [mul_lt_mul_of_pos_right h₁ (chordFactor_pos (2*θ+e-θ)),mul_lt_mul_of_pos_left h₂ (chordFactor_pos (2*θ))]
  let f (t : ℝ) := commonChordGap (2*θ+e*t) (e*(1-t)) (θ-e*t*(1-t))
  have hc : Continuous f := by unfold f commonChordGap chordFactor; fun_prop
  have h₀ : f 0 < 0 := by simpa [f] using neg
  have h₁ : 0 < f 1 := by simpa [f] using pos
  obtain ⟨t,ht,htf⟩ := intermediate_value_Icc zero_le_one hc.continuousOn ⟨h₀.le,h₁.le⟩
  have ht₀ : 0 < t := lt_of_le_of_ne ht.1 (fun h => h₀.ne (h ▸ htf))
  have ht₁ : t < 1 := lt_of_le_of_ne ht.2 (fun h => h₁.ne' (h ▸ htf))
  have hv := mul_pos he ht₀
  have hw := mul_pos he (sub_pos.mpr ht₁)
  have hx := mul_pos hv (sub_pos.mpr ht₁)
  have hy : e*t*(1-t) < e*t := by nlinarith [mul_pos hv ht₀]
  refine ⟨2*θ+e*t,⟨by linarith,by linarith⟩,e*(1-t),⟨hw,by linarith⟩,θ-e*t*(1-t),⟨by linarith,by linarith⟩,?_,?_,htf⟩ <;>
    constructor <;> linarith

/-- The gap depends only on cosines of angular differences and hence applies
in either orientation. -/
theorem SquareTraces.oriented_gap_ne_zero {C V} (D : SquareTraces C V) (i : Bool)
    (A : AngularAxis) {a b d : ℝ} (ha : A.point a ∈ D.pureState i)
    (hb : A.point b ∈ D.pureState (!i)) (hd : A.point d ∈ D.pureState (!i))
    (hrb : cos (b-a) ∈ Ioo (-1:ℝ) 1) (hrd : cos (d-a) ∈ Ioo (-1:ℝ) 1) :
    commonChordGap a b d ≠ 0 := by
  obtain ⟨p,r⟩ := A
  cases r
  · exact D.commonChordGap_ne_zero i p ha hb hd hrb hrd
  · have H (x y : ℝ) : cos (-x - -y) = cos (x-y) := by rw [show -x - -y = -(x-y) by ring,cos_neg]
    have h := D.commonChordGap_ne_zero i p (a := -a) (b := -b) (d := -d)
      (by simpa only [AngularAxis.point,ite_true,AddCircle.coe_neg] using ha)
      (by simpa only [AngularAxis.point,ite_true,AddCircle.coe_neg] using hb)
      (by simpa only [AngularAxis.point,ite_true,AddCircle.coe_neg] using hd) (by rwa [H]) (by rwa [H])
    simpa only [commonChordGap,chordFactor,H] using h

private theorem cos_neg_diff_mem {x : ℝ} (hx : x ∈ Ioo (0:ℝ) π) : cos (-x) ∈ Ioo (-1:ℝ) 1 := by
  rw [cos_neg]
  constructor
  · rw [← cos_pi]
    exact strictAntiOn_cos ⟨hx.1.le,hx.2.le⟩ ⟨pi_pos.le,le_rfl⟩ hx.2
  · rw [← cos_zero]
    exact strictAntiOn_cos ⟨le_rfl,pi_pos.le⟩ ⟨hx.1.le,hx.2.le⟩ hx.1

/-- A pure diagonal immediately to the right of zero and to the left of θ
excludes an interval of the opposite pure diagonal immediately after 2θ. -/
theorem SquareTraces.no_three_pure_arcs {C V} (D : SquareTraces C V) (i : Bool)
    (p : AngularAxis) {ε : ℝ} (hε : 0 < ε)
    (h₁ : ∀ b ∈ Ioo (0:ℝ) ε, p.point b ∈ D.pureState (!i))
    (h₂ : ∀ d ∈ Ioo (neighborAngle-ε) neighborAngle, p.point d ∈ D.pureState (!i))
    (h₃ : ∀ a ∈ Ioo (2*neighborAngle) (2*neighborAngle+ε), p.point a ∈ D.pureState i) : False := by
  have hθ : 0 < neighborAngle := by rw [← arccos_one_third]; exact arccos_pos.mpr (by norm_num)
  have hπ : 2*neighborAngle < π := by
    rw [← arccos_one_third]
    linarith [arccos_lt_pi_div_two.mpr (by norm_num : (0:ℝ) < 1/3)]
  obtain ⟨a,ha,b,hb,d,hd,hrb,hrd,hzero⟩ := exists_one_sided_chord_zero hθ hπ cos_neighborAngle hε
  apply D.oriented_gap_ne_zero i p (h₃ a ha) (h₁ b hb) (h₂ d hd) _ _ hzero
  · simpa only [neg_sub] using cos_neg_diff_mem hrb
  · simpa only [neg_sub] using cos_neg_diff_mem hrd

end Lemmata.ThreeSpaceNine
