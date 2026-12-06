module

public import Lemmata.FWCurvatureLB.Main
public import Mathlib.Tactic

@[expose] public section

namespace Lemmata.FWSharpRates
open Lemmata.FWCurvatureLB Set Filter Topology

theorem derivative_at_fixed {p : ℝ} (hp : 1 < p) :
    HasDerivAt (fMap p) (-(2/(p-1))) (cP p) := by
  have hc := cP_pos hp
  convert hasDerivAt_fMap (p := p) hc using 1
  rw [Real.rpow_neg hc.le,cP_rpow hp]
  unfold conj
  have h1 : p-1 ≠ 0 := by linarith
  have h2 : p ≠ 0 := by linarith
  have h3 : p+1 ≠ 0 := by linarith
  field_simp
  ring

/-- Strict signed overshoot and expansion about the actual Lemmata fixed point. -/
theorem repelling_interval {p : ℝ} (hp : 2 ≤ p) (h3 : p < 3) :
    ∃ δ > 0, ∃ lam > 1, 0 < cP p - δ ∧ cP p + δ < 1 ∧
      cP p + δ < fMap p (cP p-δ) ∧ fMap p (cP p+δ) < cP p-δ ∧
      ∀ y ∈ Icc (cP p-δ) (cP p+δ), lam*|y-cP p| ≤ |fMap p y-cP p| := by
  have h1 : 1 < p := by linarith
  have hc := cP_pos h1
  have hc1 : cP p < 1 := by
    by_contra! hn
    have he := Real.rpow_le_rpow (zero_le_one' ℝ) hn (show 0 ≤ conj p by linarith [conj_gt_one h1])
    rw [Real.one_rpow,cP_rpow h1] at he
    have : p/(p+1)<1 := (div_lt_one (by positivity)).mpr (by linarith)
    linarith
  let lam := (1+2/(p-1))/2
  have hmag : 1 < 2/(p-1) := (one_lt_div (by linarith)).mpr (by linarith)
  have hlam : 1 < lam := by dsimp [lam]; linarith
  have hl' : -(2/(p-1)) < -lam := by dsimp [lam]; linarith
  have ht := (derivative_at_fixed h1).tendsto_slope.eventually (gt_mem_nhds hl')
  obtain ⟨s,hs,hslope⟩ := Metric.mem_nhdsWithin_iff.mp ht
  let δ := min (min s (cP p)) (1-cP p)/2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hds : δ < s := by
    dsimp [δ]; linarith [min_le_left (min s (cP p)) (1-cP p), min_le_left s (cP p)]
  have hdc : δ < cP p := by
    dsimp [δ]; linarith [min_le_left (min s (cP p)) (1-cP p), min_le_right s (cP p)]
  have hdu : δ < 1-cP p := by dsimp [δ]; linarith [min_le_right (min s (cP p)) (1-cP p)]
  have cut (y : ℝ) (hy : y ∈ Icc (cP p-δ) (cP p+δ)) (hne : y ≠ cP p) :
      (fMap p y-cP p)/(y-cP p) < -lam := by
    have hd : dist y (cP p) < s := by
      rw [Real.dist_eq,abs_lt]
      constructor <;> linarith [hy.1,hy.2]
    have hv := hslope (show y ∈ Metric.ball (cP p) s ∩ {cP p}ᶜ from ⟨hd,hne⟩)
    change slope (fMap p) (cP p) y < -lam at hv
    simpa only [slope_def_field,fMap_cP h1] using hv
  have hle : cP p-δ ≤ cP p+δ := by linarith
  refine ⟨δ,hδ,lam,hlam,by linarith,by linarith,?_,?_,?_⟩
  · have e := (div_lt_iff_of_neg (by linarith : (cP p-δ)-cP p<0)).mp
              (cut _ (left_mem_Icc.mpr hle) (by linarith))
    nlinarith [mul_pos (sub_pos.mpr hlam) hδ]
  · have e := (div_lt_iff₀ (by linarith : 0<(cP p+δ)-cP p)).mp
              (cut _ (right_mem_Icc.mpr hle) (by linarith))
    nlinarith [mul_pos (sub_pos.mpr hlam) hδ]
  · intro y hy
    rcases lt_trichotomy y (cP p) with ha|rfl|ha
    · have e := (div_lt_iff_of_neg (sub_neg.mpr ha)).mp (cut _ hy ha.ne)
      rw [abs_of_neg (sub_neg.mpr ha)]
      nlinarith [le_abs_self (fMap p y-cP p)]
    · simp [fMap_cP h1]
    · have e := (div_lt_iff₀ (sub_pos.mpr ha)).mp (cut _ hy ha.ne')
      rw [abs_of_pos (sub_pos.mpr ha)]
      nlinarith [neg_abs_le (fMap p y-cP p)]

/-- Continuity for positive radius and transverse coordinate, with an unclipped radial factor. -/
theorem continuous_step {p u y : ℝ} (hp : 1 < p) (hu : 0 < u) (hy : 0 < y)
    (hη : eta p u y < 1) :
    ContinuousAt (fun z : ℝ × ℝ => z.1*(1-eta p z.1 z.2)) (u,y) ∧
    ContinuousAt (fun z : ℝ × ℝ => phiMap p z.1 z.2) (u,y) := by
  let z := (u,y)
  have cy (a : ℝ) : ContinuousAt (fun v : ℝ × ℝ => v.2^a) z :=
    continuousAt_snd.rpow_const (Or.inl hy.ne')
  have cu (a : ℝ) : ContinuousAt (fun v : ℝ × ℝ => v.1^a) z :=
    continuousAt_fst.rpow_const (Or.inl hu.ne')
  have ca : ContinuousAt (fun v : ℝ × ℝ => v.2^conj p*v.1) z := (cy _).mul continuousAt_fst
  have pa : 0 < y^conj p*u := by positivity
  have ca1 (a : ℝ) : ContinuousAt (fun v : ℝ × ℝ => (1+v.2^conj p*v.1)^a) z :=
    (continuousAt_const.add ca).rpow_const (Or.inl (by change (1+y^conj p*u) ≠ 0; positivity))
  have b : ContinuousAt (fun v : ℝ × ℝ => bB p v.1 v.2) z := ca1 _
  have bpos : 0 < bB p u y := Real.rpow_pos_of_pos (by positivity) _
  have g1 : ContinuousAt (fun v : ℝ × ℝ => gOne p (v.2^conj p*v.1)) z :=
    (continuousAt_const.sub (ca1 _)).div ca pa.ne'
  have g2 : ContinuousAt (fun v : ℝ × ℝ => gTwo p (v.2^conj p*v.1)) z :=
    ((ca1 _).sub continuousAt_const).div ca pa.ne'
  have d : ContinuousAt (fun v : ℝ × ℝ => dD p v.1 v.2) z :=
    continuousAt_const.sub ((cy _).mul g1)
  have e : ContinuousAt (fun v : ℝ × ℝ => eE p v.1 v.2) z :=
    ((cy _).mul (cu _)).div b bpos.ne'
  have n : ContinuousAt (fun v : ℝ × ℝ => nN p v.1 v.2) z :=
    ((((cy _).mul g2).add continuousAt_const).add ((continuousAt_snd.pow 2).mul (cu _)))
  have den : ContinuousAt (fun v : ℝ × ℝ => dDen p v.1 v.2) z :=
    ((((cy _).mul (b.pow 2)).mul ((continuousAt_const.add e).pow 2)).add ((cu _).mul (d.pow 2)))
  have g : ContinuousAt (fun v : ℝ × ℝ => gam p v.1 v.2) z :=
    ((cu _).mul n).div den (dDen_pos hp hu hy).ne'
  have t : ContinuousAt (fun v : ℝ × ℝ => eta p v.1 v.2) z := g.mul d
  have fac : 0 < 1-eta p u y := by linarith
  have ec : 0 ≤ eE p u y := by unfold eE; positivity
  refine ⟨continuousAt_fst.mul (continuousAt_const.sub t),?_⟩
  apply d.div (((((cy _).mul b).mul (continuousAt_const.add e))).mul
    ((continuousAt_const.sub t).rpow_const (Or.inl fac.ne')))
  change y^(conj p-1)*bB p u y*(1+eE p u y)*(1-eta p u y)^((p-1)/p) ≠ 0
  positivity

/-- A common small cap controls clipping, both crossing faces and the radial decrement. -/
theorem uniform_strip {p l r : ℝ} (hp : 2 ≤ p) (hl : 0 < l) (hr : r ≤ 1)
    (hL : r < fMap p l) (hR : fMap p r < l) (hlr : l ≤ r) :
    ∃ cap > 0, ∀ u ∈ Ioc (0:ℝ) cap,
      (r ≤ phiMap p u l ∧ phiMap p u r ≤ l) ∧
      ∀ y ∈ Icc l r, 0 < dD p u y ∧ gam p u y ≤ 1/2 ∧ eta p u y ≤ 1/2 ∧
          u ^ (2*((p-1)/p))/8 ≤ eta p u y := by
  have hp1 : 1 < p := by linarith
  let J := Icc l r
  have jc : IsCompact J := isCompact_Icc
  have jp : ∀ y ∈ J, 0 < y := fun y hy => hl.trans_le hy.1
  have hF : ContinuousOn (fMap p) J := fun y hy =>
    (hasDerivAt_fMap (jp y hy)).continuousAt.continuousWithinAt
  let eps := min (fMap p l-r) (l-fMap p r)
  have heps : 0 < eps := lt_min (by linarith) (by linarith)
  obtain ⟨a,ha,A⟩ := uniform_of_seq jc jp (phiMap p) (fMap p) hF
    (fun _ _ _ s _ _ => s.phi_lim hp1) eps heps
  obtain ⟨b,hb,B⟩ := uniform_of_seq jc jp (gam p) (fun _ => 0) continuousOn_const
    (fun _ _ _ s _ _ => s.gam_lim hp1) (1/2) (by norm_num)
  obtain ⟨c,hc,C⟩ := uniform_of_seq jc jp (eta p) (fun _ => 0) continuousOn_const
    (fun _ _ _ s _ _ => s.eta_lim hp1) (1/2) (by norm_num)
  obtain ⟨d,hd,D⟩ := uniform_of_seq jc jp (dD p) (fun y => 1-y^conj p/p)
    (continuousOn_const.sub ((continuousOn_rpow_J jp _).div_const p))
    (fun _ _ _ s _ _ => s.dD_lim) (1/4) (by norm_num)
  obtain ⟨e,he,E⟩ := uniform_of_seq jc jp (dDen p) (fun y => y^(2*conj p-2))
    (continuousOn_rpow_J jp _) (fun _ _ _ s _ _ => s.dDen_lim hp1) 1 one_pos
  refine ⟨min a (min b (min c (min d e))),by positivity,fun u hu => ?_⟩
  obtain ⟨hu,hcap⟩ := hu
  simp only [le_min_iff] at hcap
  obtain ⟨ua,ub,uc,ud,ue⟩ := hcap
  constructor
  · have aL := (abs_le.mp (A u ⟨hu,ua⟩ l (left_mem_Icc.mpr hlr))).1
    have aR := (abs_le.mp (A u ⟨hu,ua⟩ r (right_mem_Icc.mpr hlr))).2
    dsimp [eps] at aL aR
    constructor <;> linarith [min_le_left (fMap p l-r) (l-fMap p r),
                              min_le_right (fMap p l-r) (l-fMap p r)]
  · intro y hy
    have hy0 := jp y hy
    have hy1 := hy.2.trans hr
    have hq := conj_gt_one hp1
    have pow_le (s : ℝ) (hs : 0 ≤ s) : y^s ≤ 1 := by
      simpa using Real.rpow_le_rpow hy0.le hy1 hs
    have zle : y^conj p / p ≤ 1/2 := (div_le_iff₀ (by linarith)).mpr (by
      linarith [pow_le (conj p) (by linarith)])
    have dh := (abs_le.mp (D u ⟨hu,ud⟩ y hy)).1
    have d1 : 1/4 ≤ dD p u y := by linarith
    have dd : dDen p u y ≤ 2 := by
      linarith [(abs_le.mp (E u ⟨hu,ue⟩ y hy)).2, pow_le (2*conj p-2) (by linarith)]
    have denp := dDen_pos hp1 hu hy0
    have nn := nN_ge_one hp1 hu hy0
    let k := 2*((p-1)/p)
    have up : 0 < u^k := Real.rpow_pos_of_pos hu _
    have gl : u^k/2 ≤ gam p u y := by
      unfold gam; apply (le_div_iff₀ denp).mpr
      nlinarith [mul_le_mul_of_nonneg_left dd up.le,mul_le_mul_of_nonneg_left nn up.le]
    refine ⟨by linarith,by linarith [(abs_le.mp (B u ⟨hu,ub⟩ y hy)).2],
      by linarith [(abs_le.mp (C u ⟨hu,uc⟩ y hy)).2],?_⟩
    change u^k/8 ≤ gam p u y * dD p u y
    nlinarith [mul_le_mul gl d1 (by norm_num : (0:ℝ)≤1/4) (by linarith : 0 ≤ gam p u y)]

end Lemmata.FWSharpRates
