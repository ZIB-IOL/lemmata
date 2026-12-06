module

public import Lemmata.FWSharpRates.Cover
public import Lemmata.FWSharpRates.Local

@[expose] public section

namespace Lemmata.FWSharpRates
open Lemmata.FWCurvatureLB Set Filter Topology

/-- A radial decrement bounded below at each positive limiting radius forces convergence to zero. -/
theorem radial_limit {u : ℕ → ℝ} {k : ℝ} (hk : 0 < k) (hu : ∀ n, 0 < u n)
    (hd : ∀ n, u n*(u n)^k/8 ≤ u n-u (n+1)) : Tendsto u atTop (𝓝 0) := by
  have anti : Antitone u := antitone_nat_of_succ_le fun n => by
    have := hd n
    have pos : 0 < u n*(u n)^k/8 := by have := hu n; positivity
    linarith
  have bdd : BddBelow (Set.range u) := ⟨0,fun _ ⟨n,hn⟩ => hn ▸ (hu n).le⟩
  let L := ⨅ n, u n
  have hl : Tendsto u atTop (𝓝 L) := tendsto_atTop_ciInf anti bdd
  have hl0 : 0 ≤ L := le_ciInf fun n => (hu n).le
  have hl1 := hl.comp (tendsto_add_atTop_nat 1)
  have lhs := (hl.mul (hl.rpow_const (p := k) (Or.inr hk.le))).div_const 8
  have rhs : Tendsto (fun n => u n - u (n+1)) atTop (𝓝 (L-L)) := hl.sub hl1
  have hle := le_of_tendsto_of_tendsto' lhs rhs hd
  have hL : L = 0 := by
    by_contra h
    have hp : 0 < L := lt_of_le_of_ne hl0 (Ne.symm h)
    have : 0 < L*L^k/8 := by positivity
    linarith
  rwa [hL] at hl

/-- A true trajectory of the original scaled map. All bounds are along one infinite orbit. -/
structure Tracked (p u₀ : ℝ) (u y : ℕ → ℝ) : Prop where
  initial : u 0 = u₀
  radial : ∀ t, 0 < u t ∧ u t ≤ 1
  transverse : ∀ t, 0 < y t ∧ y t ≤ 1
  safe : ∀ t, 0 < dD p (u t) (y t) ∧ gam p (u t) (y t) ≤ 1/2 ∧ eta p (u t) (y t) ≤ 1/2
  nextU : ∀ t, u (t+1) = u t*(1-eta p (u t) (y t))
  nextY : ∀ t, y (t+1) = phiMap p (u t) (y t)
  ulim : Tendsto u atTop (𝓝 0)
  ylim : Tendsto y atTop (𝓝 (cP p))

set_option maxHeartbeats 1200000 in
theorem exists_tracked {p : ℝ} (hp : 2 ≤ p) (h3 : p < 3) :
    ∃ cap > 0, ∀ u₀ ∈ Ioc (0:ℝ) cap, ∃ u y, Tracked p u₀ u y := by
  have hp1 : 1 < p := by linarith
  obtain ⟨δ,hδ,lam,hlam,hl,hr,hlF,hrF,expands⟩ := repelling_interval hp h3
  let l := cP p-δ
  let r := cP p+δ
  have hlr : l < r := by dsimp [l,r]; linarith
  obtain ⟨cap,hcap,safe⟩ := uniform_strip hp hl hr.le hlF hrF hlr.le
  let m := min cap 1
  refine ⟨m,by dsimp [m]; positivity,fun u₀ h₀ => ?_⟩
  let X := Ioc (0:ℝ) m
  let J := Icc l r
  have us (x : X) : (x:ℝ) ∈ Ioc (0:ℝ) cap := ⟨x.2.1,x.2.2.trans (min_le_left _ _)⟩
  have yp (j : J) : 0 < (j:ℝ) := hl.trans_le j.2.1
  have lims (z : X × J) := (safe z.1 (us z.1)).2 z.2 z.2.2
  have bu (z : X × J) :
      (z.1:ℝ)*(1-eta p z.1 z.2) ∈ X := by
    have hpos := z.1.2.1
    have bounds := lims z
    have ep : 0 < eta p z.1 z.2 := lt_of_lt_of_le (by positivity) bounds.2.2.2
    exact ⟨mul_pos hpos (by linarith [bounds.2.2.1]), (show _ ≤ (z.1:ℝ) by
      nlinarith [mul_pos hpos ep]).trans z.1.2.2⟩
  let R (z : X × J) : X := ⟨_,bu z⟩
  let P (z : X × J) := phiMap p z.1 z.2
  have pairc : Continuous (fun z : X × J => ((z.1:ℝ),(z.2:ℝ))) :=
    (continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)
  have localC (z : X × J) := continuous_step hp1 z.1.2.1 (yp z.2)
    (show eta p z.1 z.2 < 1 by linarith [(lims z).2.2.1])
  have cR : Continuous R := Continuous.subtype_mk
    (continuous_iff_continuousAt.mpr (fun z => (localC z).1.comp_of_eq (pairc.continuousAt (x := z)) rfl)) _
  have cP' : Continuous P := continuous_iff_continuousAt.mpr
    (fun z => (localC z).2.comp_of_eq (pairc.continuousAt (x := z)) rfl)
  obtain ⟨uu,yy,init,rec⟩ := strip_orbit hlr R P cR cP'
    (Or.inl fun x => (safe x (us x)).1) (⟨u₀,h₀⟩ : X)
  let u (t : ℕ) := (uu t:ℝ)
  let y (t : ℕ) := (yy t:ℝ)
  have pos (t : ℕ) : 0 < u t := (uu t).2.1
  have ub (t : ℕ) : u t ≤ 1 := (uu t).2.2.trans (min_le_right _ _)
  have sb (t : ℕ) := lims (uu t,yy t)
  have ur (t : ℕ) : u (t+1) = u t*(1-eta p (u t) (y t)) := congrArg Subtype.val (rec t).1
  have yr (t : ℕ) : y (t+1) = phiMap p (u t) (y t) := (rec t).2
  have ul : Tendsto u atTop (𝓝 0) := radial_limit (kappa_pos hp1) pos (fun t => by
    rw [ur]; have he := mul_le_mul_of_nonneg_left (sb t).2.2.2 (pos t).le
    change u t*(u t^(2*((p-1)/p))/8) ≤ u t*eta p (u t) (y t) at he
    linarith)
  have hJp : ∀ v ∈ J, 0 < v := fun v hv => hl.trans_le hv.1
  have hF : ContinuousOn (fMap p) J := fun v hv =>
    (hasDerivAt_fMap (hJp v hv)).continuousAt.continuousWithinAt
  let err (t : ℕ) := |phiMap p (u t) (y t)-fMap p (y t)|
  have err0 : Tendsto err atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨b,hb,B⟩ := uniform_of_seq (J := J) isCompact_Icc hJp (phiMap p) (fMap p) hF
      (fun _ _ _ s _ _ => s.phi_lim hp1) (ε/2) (by positivity)
    obtain ⟨N,hN⟩ := eventually_atTop.mp (ul.eventually (gt_mem_nhds hb))
    refine ⟨N,fun t ht => ?_⟩
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (abs_nonneg _)]
    exact (B _ ⟨pos _,(hN _ ht).le⟩ _ (yy t).2).trans_lt (half_lt_self hε)
  have yl : Tendsto (fun t => |y t-cP p|) atTop (𝓝 0) :=
    tends_of_expansion (M := δ) hlam (fun _ => abs_nonneg _) (fun t => by
      obtain ⟨a,b⟩ := (yy t).2
      apply abs_le.mpr
      change cP p-δ ≤ y t at a
      change y t ≤ cP p+δ at b
      constructor <;> linarith) err0 (fun t => by
        refine (expands _ (yy t).2).trans ?_
        rw [yr]
        have ht := abs_sub_le (fMap p (y t)) (phiMap p (u t) (y t)) (cP p)
        rw [abs_sub_comm (fMap p (y t)) (phiMap p (u t) (y t))] at ht
        dsimp [err]
        linarith)
  refine ⟨u,y,congrArg Subtype.val init,fun t => ⟨pos t,ub t⟩,
    fun t => ⟨yp _,(yy t).2.2.trans hr.le⟩,
    fun t => ⟨(sb t).1,(sb t).2.1,(sb t).2.2.1⟩,ur,yr,ul,?_⟩
  exact tendsto_iff_dist_tendsto_zero.mpr (by simpa only [Real.dist_eq] using yl)

noncomputable def point (n : ℕ) (p u y : ℝ) :=
  (1-u) • e1 n + (y*u^(1+(p-1)/p)) • e2 n

theorem point_feasible (n : ℕ) {p u y : ℝ} (hp : 1 < p) (hu : 0 < u) (hu1 : u ≤ 1)
    (hy : 0 < y) (hy1 : y ≤ 1) : point n p u y ∈ lpBall p (n+2) := by
  let w := y*u^(1+(p-1)/p)
  have a : 0 ≤ (p-1)/p := div_nonneg (by linarith) (by linarith)
  have up : u^(1+(p-1)/p) ≤ u := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hu hu1 (show (1:ℝ)≤1+(p-1)/p by linarith)
  have wp : 0 < w := by dsimp [w]; positivity
  have wu : w ≤ u := (mul_le_of_le_one_left (by positivity) hy1).trans up
  have pw (s : ℝ) (hs : 0 ≤ s) (hs1 : s ≤ 1) : s^p ≤ s := by
    simpa using Real.rpow_le_rpow_of_exponent_ge' hs hs1 (by norm_num : (0:ℝ)≤1) hp.le
  change ∑ i, |point n p u y i|^p ≤ 1
  rw [Finset.sum_eq_add_of_mem (0:Fin (n+2)) 1 (Finset.mem_univ _) (Finset.mem_univ _) (by simp)]
  · rw [point,pt_apply0,pt_apply1,abs_of_nonneg (by linarith)]
    change (1-u)^p+|w|^p≤1
    rw [abs_of_pos wp]
    linarith [pw (1-u) (by linarith) (by linarith),pw w wp.le (wu.trans hu1)]
  · intro i _ hi
    simp [point,e1_apply,e2_apply,hi.1,hi.2,Real.zero_rpow (by linarith : p≠0)]

/-- Every genuine exact-line-search run from the tuned point has the HRP limiting constant. -/
theorem quadratic_lower_bound (n : ℕ) {p : ℝ} (hp : 2 ≤ p) (h3 : p < 3) :
    ∃ cap > 0, ∀ u₀ ∈ Ioc (0:ℝ) cap, ∃ y₀ > 0,
      point n p u₀ y₀ ∈ lpBall p (n+2) ∧
      ∀ (x v : ℕ → EuclideanSpace ℝ (Fin (n+2))) (γ : ℕ → ℝ),
        IsELSRun (lpBall p (n+2)) (projObj n) x v γ → x 0 = point n p u₀ y₀ →
        Tendsto (fun t : ℕ => projObj n (x t)*(t:ℝ)^(p/(p-1))) atTop (𝓝 (lbConst p)) ∧
        ∃ c > 0, ∀ t : ℕ, 1 ≤ t → c*(t:ℝ)^(-(p/(p-1))) ≤ projObj n (x t) := by
  have hp1 : 1 < p := by linarith
  obtain ⟨cap,hcap,H⟩ := exists_tracked hp h3
  refine ⟨cap,hcap,fun u₀ h₀ => ?_⟩
  obtain ⟨u,y,R⟩ := H u₀ h₀
  rw [← R.initial]
  refine ⟨y 0,(R.transverse 0).1,point_feasible n hp1 (R.radial 0).1 (R.radial 0).2
    (R.transverse 0).1 (R.transverse 0).2,fun x v γ run init => ?_⟩
  let S (t : ℕ) (w : ℝ) := x t = (1-u t) • e1 n + w • e2 n ∧ |w| = y t*(u t)^(1+(p-1)/p)
  have facts (t : ℕ) (w : ℝ) (sw : S t w) := step_facts hp1 run sw.1 (R.radial t).1
    (R.transverse t).1 sw.2 (R.safe t).1 (by linarith [(R.safe t).2.2])
    (by linarith [(R.safe t).2.1])
  have realized (t : ℕ) : ∃ w, S t w := by
    induction t with
    | zero =>
      refine ⟨_,init,abs_of_pos (mul_pos (R.transverse 0).1 (Real.rpow_pos_of_pos (R.radial 0).1 _))⟩
    | succ t ih =>
      obtain ⟨w,sw⟩ := ih
      obtain ⟨hx,hw,-,-⟩ := facts t w sw
      refine ⟨w + gammaStar p (u t) w * dTwo p (u t) w,?_⟩
      change x (t+1) = (1-u (t+1)) • e1 n + _ • e2 n ∧ _ = _
      rw [R.nextU,R.nextY]
      exact ⟨hx,hw⟩
  have hd (t : ℕ) := (facts t _ (realized t).choose_spec).2.2
  have lim := rate_of_tracking hp1 (fun t => (R.radial t).1) (fun t => (R.transverse t).1)
    (fun t => (hd t).1) (fun t => (hd t).2) R.ulim R.ylim
  refine ⟨lim,omega_of_tendsto (fun t _ => ?_) (lbConst_pos hp1) lim⟩
  rw [(hd t).1]
  have := (R.radial t).1
  positivity

end Lemmata.FWSharpRates
