module

public import Lemmata.FWSharpRates.HEBTwoLimit
public import Lemmata.FWSharpRates.HEBNeutralTrack
public import Lemmata.FWSharpRates.HEBContinuous

@[expose] public section

namespace Lemmata.FWSharpRates
open Lemmata.FWCurvatureLB Set Filter Topology

/-- A strictly outward limiting two-step map produces a covered band for the
actual maps, including both raw odd-stage formulas and their local regularity. -/
theorem heb_neutral_band {short : Bool} {p a L C : ℝ} (hp : 1<p) (ha : 2≤a)
    (hL : 0<L) (hC : 0<C) (hC1 : C<1) (hA : 0<1-C^conj p/p)
    (hfix : hebF short p L C=C)
    (sides : ∀ y>0, 0<hebF short p L y →
      (y<C → hebF short p L (hebF short p L y)<y) ∧
      (C<y → y<hebF short p L (hebF short p L y))) :
    ∃ l r cap k, 0<l ∧ r<1 ∧ HEBNeutralBand short p a L C l r cap k := by
  let F := hebF short p L
  let T := hebNext short p a L
  obtain ⟨R,hR,k,hk,safe⟩ := heb_uniform_safe hp ha hL hC hA short
  let b := min C R / 2
  have hb : 0<b := by dsimp [b]; positivity
  have bC : b<C := by dsimp [b]; linarith [min_le_left C R]
  have bR : b<R := by dsimp [b]; linarith [min_le_right C R]
  have fc (x : ℝ) (hx : 0<x) : ContinuousAt F x :=
    (continuousAt_const.mul (continuousAt_id.rpow_const (Or.inl hx.ne'))).sub
      (continuousAt_const.mul continuousAt_id)
  have Ac (x : ℝ) (hx : 0<x) : ContinuousAt (fun x : ℝ => 1-x^conj p/p) x :=
    continuousAt_const.sub ((continuousAt_id.rpow_const (Or.inl hx.ne')).div_const p)
  have hfc := (fc C hC).tendsto
  rw [show F C=C from hfix] at hfc
  have haF := (Ac C hC).tendsto.comp hfc
  have hdist := hfc.sub (tendsto_const_nhds (x := C))
  rw [sub_self] at hdist
  have H : ∀ᶠ y in 𝓝 C, 0<y ∧ y<1 ∧ |y-C|<b ∧ 0<1-y^conj p/p ∧
      0<F y ∧ 0<1-(F y)^conj p/p ∧ |F y-C|<b/2 := by
    filter_upwards [lt_mem_nhds hC,gt_mem_nhds hC1,Metric.ball_mem_nhds C hb,
      (Ac C hC).eventually (lt_mem_nhds hA), hfc.eventually (lt_mem_nhds hC),
      haF.eventually (lt_mem_nhds hA), hdist.abs.eventually (gt_mem_nhds (show |(0:ℝ)|<b/2 by
        rw [abs_zero]; positivity))] with y s1 s2 s3 s4 s5 s6 s7
    exact ⟨s1,s2,by simpa [Metric.mem_ball,Real.dist_eq] using s3,s4,s5,s6,s7⟩
  obtain ⟨δ,hδ,near⟩ := Metric.mem_nhds_iff.mp H
  let l := C-δ/2
  let r := C+δ/2
  let J := Icc l r
  have lr : l<r := by dsimp [l,r]; linarith
  have jc (y : ℝ) (hy : y∈J) := near (show y∈Metric.ball C δ by
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    change C-δ/2≤y ∧ y≤C+δ/2 at hy
    constructor <;> linarith [hy.1,hy.2])
  have hleft : l ∈ J := left_mem_Icc.mpr lr.le
  have hright : r ∈ J := right_mem_Icc.mpr lr.le
  have first (y : ℝ) (hy : y∈J) := (jc y hy).2.2.2
  have α := hebPhi_uniform (β := 2/L) hp ha (J := J) isCompact_Icc
    (fun y hy => (jc y hy).1) (fun y hy => (first y hy).1) short
  have approx := heb_twice_uniform (L := L) short hp ha (J := J) isCompact_Icc
    (fun y hy => (jc y hy).1) (fun y hy => (first y hy).1)
    (fun y hy => (first y hy).2.1) (fun y hy => (first y hy).2.2.1)
  have left' := (sides l (jc l hleft).1 (first l hleft).2.1).1 (by dsimp [l]; linarith)
  have right' := (sides r (jc r hright).1 (first r hright).2.1).2 (by dsimp [r]; linarith)
  let e := min (l-F (F l)) (F (F r)-r)/2
  have ep : 0<e := by dsimp [e]; exact div_pos (lt_min (sub_pos.mpr left') (sub_pos.mpr right')) two_pos
  obtain ⟨c,hc,happrox⟩ := approx e ep
  obtain ⟨d,hd,hfirst⟩ := α (b/2) (by positivity)
  let cap := min R (min c d)
  have hcap : 0<cap := lt_min hR (lt_min hc hd)
  have cu : cap ≤ R := min_le_left _ _
  have cc : cap ≤ c := (min_le_right _ _).trans (min_le_left _ _)
  have cd : cap ≤ d := (min_le_right _ _).trans (min_le_right _ _)
  have both : ∀ z∈Ioc (0:ℝ) cap ×ˢ J, HEBOneSafe short p a L k z ∧
      HEBOneSafe short p a L k (T z) := by
    rintro ⟨u,y⟩ ⟨hu,hy⟩
    have hj := jc y hy
    have hS := safe u ⟨hu.1,hu.2.trans cu⟩ y hj.1 (hj.2.2.1.le.trans bR.le)
    have xU : (T (u,y)).1 ∈ Ioc (0:ℝ) u :=
      ⟨mul_pos hu.1 (sub_pos.mpr hS.2.2.1),
        mul_le_of_le_one_right hu.1.le (by linarith [mul_pos hS.2.1.1 hS.1])⟩
    have xY : |(T (u,y)).2-C| < b := by
      have hh := abs_sub_le (T (u,y)).2 (F y) C
      have b1 := hfirst u ⟨hu.1,hu.2.trans cd⟩ y hy
      change |(T (u,y)).2-F y|≤b/2 at b1
      linarith [(first y hy).2.2.2]
    have yp : 0<(T (u,y)).2 := by linarith [(abs_lt.mp xY).1]
    exact ⟨⟨hu.1,hj.1,hS⟩,xU.1,yp,safe _ ⟨xU.1,xU.2.trans (hu.2.trans cu)⟩ _
      yp (xY.le.trans bR.le)⟩
  refine ⟨l,r,cap,k,(jc l hleft).1,(jc r hright).2.1,⟨lr,hcap,hk,both,?_,?_,approx,?_,?_⟩⟩
  · intro z hz
    have cont (w : ℝ×ℝ) (h : HEBOneSafe short p a L k w) : ContinuousAt T w := by
      obtain ⟨hu,hy,hA,hG,hη,hk',hsmall,hM⟩ := h
      obtain ⟨_,hR,hP⟩ := hebStep_continuousAt short (by linarith : 1≤a) hu hy hA hsmall hη
      exact hR.prodMk hP
    exact ((cont _ (both z hz).2).comp (cont _ (both z hz).1)).continuousWithinAt
  · intro u hu
    have a := abs_le.mp (happrox u ⟨hu.1,hu.2.trans cc⟩ l hleft)
    have b' := abs_le.mp (happrox u ⟨hu.1,hu.2.trans cc⟩ r hright)
    change -e≤(T (T (u,l))).2-F (F l) ∧ (T (T (u,l))).2-F (F l)≤e at a
    change -e≤(T (T (u,r))).2-F (F r) ∧ _ at b'
    change (T (T (u,l))).2 ≤ l ∧ r ≤ (T (T (u,r))).2
    have e1 : e ≤ l - F (F l) := by dsimp [e]; linarith [min_le_left (l-F (F l)) (F (F r)-r)]
    have e2 : e ≤ F (F r) - r := by dsimp [e]; linarith [min_le_right (l-F (F l)) (F (F r)-r)]
    constructor <;> linarith [a.2,b'.1]
  · intro y hy
    exact ((fc _ (first y hy).2.1).comp (fc _ (jc y hy).1)).continuousWithinAt
  · intro y hy hn
    have side := sides y (jc y hy).1 (first y hy).2.1
    rcases lt_or_gt_of_ne hn with hlo|hhi
    · have lt := side.1 hlo
      rw [abs_of_neg (sub_neg.mpr hlo),abs_of_neg (sub_neg.mpr (lt.trans hlo))]
      linarith
    · have lt := side.2 hhi
      rw [abs_of_pos (sub_pos.mpr hhi),abs_of_pos (sub_pos.mpr (hhi.trans lt))]
      linarith

end Lemmata.FWSharpRates
