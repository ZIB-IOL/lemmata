module

public import Lemmata.FWSharpRates.HEBAttract
public import Lemmata.FWSharpRates.HEBContinuous
public import Lemmata.FWSharpRates.Cover

@[expose] public section

namespace Lemmata.FWSharpRates
open Lemmata.FWCurvatureLB Set Filter Topology

/-- Uniform strict face crossing from a repelling fixed point. -/
theorem negative_repelling_interval {F : ℝ → ℝ} {d C r : ℝ}
    (hr : 0 < r) (hfix : F C = C) (hder : HasDerivAt F d C) (hval : d < -1) :
    ∃ δ > 0, δ ≤ r ∧ ∃ lam > 1,
      C+δ < F (C-δ) ∧ F (C+δ) < C-δ ∧
      ∀ y ∈ Icc (C-δ) (C+δ), lam*|y-C| ≤ |F y-C| := by
  let lam := (1-d)/2
  have hlam : 1<lam := by dsimp [lam]; linarith
  have hs' : d < -lam := by dsimp [lam]; linarith
  obtain ⟨s,hs,hslope⟩ := Metric.mem_nhdsWithin_iff.mp (hder.tendsto_slope.eventually (gt_mem_nhds hs'))
  let δ := min r s/2
  have hδ : 0<δ := by dsimp [δ]; positivity
  have hds : δ<s := by dsimp [δ]; linarith [min_le_right r s]
  have hdR : δ≤r := by dsimp [δ]; linarith [min_le_left r s]
  have cut (y : ℝ) (hy : y ∈ Icc (C-δ) (C+δ)) (hne : y ≠ C) :
      (F y-C)/(y-C) < -lam := by
    have hd : dist y (C) < s := by
      rw [Real.dist_eq,abs_lt]
      constructor <;> linarith [hy.1,hy.2]
    have hv := hslope (show y ∈ Metric.ball (C) s ∩ {C}ᶜ from ⟨hd,hne⟩)
    change slope (F) (C) y < -lam at hv
    simpa only [slope_def_field,hfix] using hv
  have hle : C-δ ≤ C+δ := by linarith
  refine ⟨δ,hδ,hdR,lam,hlam,?_,?_,?_⟩
  · have e := (div_lt_iff_of_neg (by linarith : (C-δ)-C<0)).mp
              (cut _ (left_mem_Icc.mpr hle) (by linarith))
    nlinarith [mul_pos (sub_pos.mpr hlam) hδ]
  · have e := (div_lt_iff₀ (by linarith : 0<(C+δ)-C)).mp
              (cut _ (right_mem_Icc.mpr hle) (by linarith))
    nlinarith [mul_pos (sub_pos.mpr hlam) hδ]
  · intro y hy
    rcases lt_trichotomy y (C) with ha|rfl|ha
    · have e := (div_lt_iff_of_neg (sub_neg.mpr ha)).mp (cut _ hy ha.ne)
      rw [abs_of_neg (sub_neg.mpr ha)]
      nlinarith [le_abs_self (F y-C)]
    · simp [hfix]
    · have e := (div_lt_iff₀ (sub_pos.mpr ha)).mp (cut _ hy ha.ne')
      rw [abs_of_pos (sub_pos.mpr ha)]
      nlinarith [neg_abs_le (F y-C)]

set_option maxHeartbeats 1400000 in
/-- A horizon-independent tracked orbit for a strictly repelling fixed ordinate. -/
theorem heb_repelling_tracked {p a L C d : ℝ} {short : Bool} (hp : 1<p) (ha : 2≤a) (hL : 0<L)
    (hC : 0<C) (hC1 : C<1) (hA : 0<1-C^conj p/p)
    (hfix : transverseMap p (if short then 2/L else 1) C=C)
    (hder : HasDerivAt (transverseMap p (if short then 2/L else 1)) d C) (hd : d < -1) :
    ∃ cap>0, ∀ u₀ ∈ Ioc (0:ℝ) cap, ∃ u y : ℕ → ℝ,
      u 0=u₀ ∧ 0<y 0 ∧ y 0<1 ∧ HEBRecurrence short p a L u y ∧
      Tendsto u atTop (𝓝 0) ∧ Tendsto y atTop (𝓝 C) := by
  obtain ⟨r,hr,k,hk,safe⟩ := heb_uniform_safe hp ha hL hC hA short
  let m := a-2/p
  let F := transverseMap p (if short then 2/L else 1)
  let P := hebPhi short p a (2/L)
  let R := fun u y => u*(1-hebGamma short p a L u y*dD p u y)
  have hm : 0<m := by
    have := (div_lt_iff₀ (show 0<p by linarith)).mpr (show 2<2*p by linarith)
    dsimp [m]; linarith
  have hreg : ∀ᶠ y in 𝓝 C, 0<1-y^conj p/p :=
    (continuousAt_const.sub ((continuousAt_id.rpow_const (p := conj p) (Or.inl hC.ne')).div_const p)).eventually (lt_mem_nhds hA)
  obtain ⟨w,hw,reg⟩ := Metric.mem_nhds_iff.mp hreg
  let t := min r (min C (min (1-C) w))/2
  have ht : 0<t := half_pos (lt_min hr (lt_min hC (lt_min (sub_pos.mpr hC1) hw)))
  obtain ⟨δ,hδ,hδr,lam,hlam,fl,fr,expand⟩ := negative_repelling_interval ht hfix hder hd
  have ts : δ ≤ min r (min C (min (1-C) w))/2 := hδr
  have b1 := min_le_left r (min C (min (1-C) w))
  have b2 := min_le_right r (min C (min (1-C) w))
  have b3 := min_le_left C (min (1-C) w)
  have b4 := min_le_right C (min (1-C) w)
  have boundr : δ≤r := by linarith only [b1,ts,hδ]
  have smallC : δ<C := by linarith only [ts,hδ,b2,b3]
  have smallw : δ<w := by linarith only [ts,hδ,b2,b4,min_le_right (1-C) w]
  have small1 : C+δ<1 := by linarith only [ts,hδ,b2,b4,min_le_left (1-C) w]
  let J := Icc (C-δ) (C+δ)
  have absJ (y : ℝ) : y ∈ J ↔ |y-C|≤δ := by
    change (C-δ≤y ∧ y≤C+δ) ↔ _
    rw [abs_le]
    constructor <;> rintro ⟨ha',hb'⟩ <;> constructor <;> linarith only [ha',hb']
  have ypos : ∀ y∈J, 0<y := fun y hy => by linarith only [hy.1,smallC]
  have Apos : ∀ y∈J, 0<1-y^conj p/p := fun y hy => reg (show y ∈ Metric.ball C w by
    rw [Metric.mem_ball,Real.dist_eq]
    exact ((absJ y).mp hy).trans_lt smallw)
  have uni := hebPhi_uniform (β := 2/L) hp ha (J := J) isCompact_Icc ypos Apos short
  let l := C-δ
  let b := C+δ
  have hlb : l<b := by dsimp [l,b]; linarith only [hδ]
  have hle : l∈J := left_mem_Icc.mpr hlb.le
  have hbe : b∈J := right_mem_Icc.mpr hlb.le
  have fl' : b < F l := fl
  have fr' : F b < l := fr
  let tol := min (F l-b) (l-F b)
  obtain ⟨z,hz,hzP⟩ := uni tol (lt_min (sub_pos.mpr fl') (sub_pos.mpr fr'))
  let cap := min z r
  have safe' (u y : ℝ) (hu : u ∈ Ioc (0:ℝ) cap) (hy : y∈J) :=
    safe u ⟨hu.1,hu.2.trans (min_le_right _ _)⟩ y (ypos _ hy) (((absJ y).mp hy).trans boundr)
  let X := Ioc (0:ℝ) cap
  have bu (w : X × J) : R w.1 w.2 ∈ X := by
    obtain ⟨hn,hγ,hrat,_⟩ := safe' _ _ w.1.2 w.2.2
    have hn' := mul_pos hγ.1 hn
    exact ⟨mul_pos w.1.2.1 (sub_pos.mpr hrat),
      (mul_le_of_le_one_right w.1.2.1.le (by linarith only [hn'] : 1-hebGamma short p a L w.1 w.2*dD p w.1 w.2≤1)).trans w.1.2.2⟩
  let RR (w : X × J) : X := ⟨_,bu w⟩
  let PP (w : X × J) := P w.1 w.2
  have pairc : Continuous (fun w : X × J => ((w.1:ℝ),(w.2:ℝ))) :=
    (continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)
  have cStep (w : X × J) := hebStep_continuousAt (p := p) (a := a) (L := L) (u := (w.1:ℝ)) (y := (w.2:ℝ)) short (by linarith only [ha] : 1≤a) w.1.2.1 (ypos _ w.2.2)
    (safe' _ _ w.1.2 w.2.2).1 (safe' _ _ w.1.2 w.2.2).2.2.2.2.1 (safe' _ _ w.1.2 w.2.2).2.2.1
  let coord (x : X × J) : ℝ×ℝ := ((x.1:ℝ),(x.2:ℝ))
  have cc : Continuous coord := pairc
  let rMap (v : ℝ×ℝ) := R v.1 v.2
  let pMap (v : ℝ×ℝ) := P v.1 v.2
  have rAt (w : X × J) : ContinuousAt rMap (coord w) := (cStep w).2.1
  have pAt (w : X × J) : ContinuousAt pMap (coord w) := (cStep w).2.2
  have composeR : Continuous (rMap ∘ coord) := continuous_iff_continuousAt.mpr
    (fun w => (rAt w).comp (cc.continuousAt (x := w)))
  have cR : Continuous RR := composeR.subtype_mk bu
  have cP : Continuous PP := continuous_iff_continuousAt.mpr
    (fun w => (pAt w).comp (cc.continuousAt (x := w)))
  have faces (x : X) : b ≤ P x l ∧ P x b ≤ l := by
    have hxu : (x:ℝ) ∈ Ioc (0:ℝ) z := ⟨x.2.1,x.2.2.trans (min_le_left _ _)⟩
    have xl := (abs_le.mp (hzP x hxu l hle)).1
    have xr := (abs_le.mp (hzP x hxu b hbe)).2
    change -tol ≤ P x l-F l at xl
    change P x b-F b ≤ tol at xr
    dsimp only [tol] at xl xr
    constructor <;> linarith only [xl,xr,min_le_left (F l-b) (l-F b),min_le_right (F l-b) (l-F b)]
  refine ⟨cap,lt_min hz hr,fun u₀ hinit => ?_⟩
  obtain ⟨uu,yy,init,rec⟩ := strip_orbit (X := X) (l := l) (r := b) hlb RR PP cR cP (Or.inl faces) (⟨u₀,hinit⟩ : X)
  let u (n : ℕ) := (uu n:ℝ)
  let y (n : ℕ) := (yy n:ℝ)
  have inside (n : ℕ) : u n ∈ X ∧ y n∈J := ⟨(uu n).2,(yy n).2⟩
  have recurU (n : ℕ) : u (n+1)=R (u n) (y n) := congrArg Subtype.val (rec n).1
  have recurY (n : ℕ) : y (n+1)=P (u n) (y n) := (rec n).2
  have up (n:ℕ) := (inside n).1.1
  have st (n:ℕ) := safe' _ _ (inside n).1 (inside n).2
  have rr : HEBRecurrence short p a L u y :=
    ⟨up,fun n => ypos _ (inside n).2,fun n => (st n).1,fun n => (st n).2.1,
      recurU,recurY,fun _ n => (st n).2.2.2.2⟩
  have ul : Tendsto u atTop (𝓝 0) := heb_radial_decay hm hk up (fun n => by
    rw [recurU]
    have lower := (st n).2.2.2.1
    have factor := mul_le_mul_of_nonneg_right lower
      (show 0 ≤ u n*u n^m by have := up n; positivity)
    dsimp [R,hebGamma]
    dsimp [m] at factor ⊢
    linarith only [factor])
  let b (n : ℕ) := |P (u n) (y n)-F (y n)|
  have bl : Tendsto b atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨t,ht,H⟩ := uni (ε/2) (by positivity)
    obtain ⟨N,hN⟩ := eventually_atTop.mp (ul.eventually (gt_mem_nhds ht))
    refine ⟨N,fun n hn => ?_⟩
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (abs_nonneg _)]
    exact (H _ ⟨up _,(hN n hn).le⟩ _ (inside n).2).trans_lt (half_lt_self hε)
  have yl : Tendsto (fun n => |y n-C|) atTop (𝓝 0) :=
    tends_of_expansion (e := fun n => |y n-C|) (b := b) (M := δ) hlam (fun _ => abs_nonneg _) (fun n => (absJ _).mp (inside n).2) bl (fun n => by
      rw [recurY]
      have H := expand _ (inside n).2
      change lam*|y n-C| ≤ |F (y n)-C| at H
      have v := abs_sub_le (F (y n)) (P (u n) (y n)) C
      rw [abs_sub_comm (F (y n)) (P (u n) (y n))] at v
      dsimp only [b]
      linarith only [v,H])
  exact ⟨u,y,congrArg Subtype.val init,ypos _ (inside 0).2,
    lt_of_le_of_lt (inside 0).2.2 small1,rr,ul,tendsto_iff_dist_tendsto_zero.mpr (by simpa only [Real.dist_eq] using yl)⟩

end Lemmata.FWSharpRates
