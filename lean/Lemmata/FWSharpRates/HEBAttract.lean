module

public import Lemmata.FWSharpRates.HEBSafe

@[expose] public section

namespace Lemmata.FWSharpRates
open Lemmata.FWCurvatureLB Set Filter Topology

/-- Convergence under one-sided contraction and vanishing additive error. -/
theorem tracking_of_contraction {e b : ℕ → ℝ} {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hρ' : ρ < 1) (he : ∀ n, 0 ≤ e n)
    (hb : Tendsto b atTop (𝓝 0)) (step : ∀ n, e (n+1) ≤ ρ*e n+b n) :
    Tendsto e atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have htol : 0 < (1-ρ)*(ε/2) := mul_pos (sub_pos.mpr hρ') (by positivity)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hb.eventually (gt_mem_nhds htol))
  have bound (k : ℕ) : e (N+k) ≤ ε/2 + ρ^k*e N := by
    induction k with
    | zero => simp; positivity
    | succ k ih =>
      have a := mul_le_mul_of_nonneg_left ih hρ
      have b' := hN (N+k) (by omega)
      rw [← Nat.add_assoc, pow_succ]
      nlinarith only [step (N+k),a,b']
  have decay : Tendsto (fun k : ℕ => ρ^k * e N) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ hρ').mul_const (e N)
  obtain ⟨K,hK⟩ := eventually_atTop.mp (decay.eventually (gt_mem_nhds (show 0<ε/2 by positivity)))
  refine ⟨N+K,fun n hn => ?_⟩
  have hv := bound (n-N)
  rw [show N+(n-N)=n by omega] at hv
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (he n)]
  have ht := hK (n-N) (by omega)
  linarith

/-- Positive trajectories with decrement at least k*u*u^m tend to zero. -/
theorem heb_radial_decay {u : ℕ → ℝ} {m k : ℝ} (hm : 0 < m) (hk : 0 < k)
    (hu : ∀ n, 0 < u n) (hd : ∀ n, k*(u n*u n^m) ≤ u n-u (n+1)) :
    Tendsto u atTop (𝓝 0) := by
  have anti := antitone_nat_of_succ_le (f := u) (fun n => by
    have h := hd n
    have u0 := hu n
    have pp : 0 < k*(u n*u n^m) := by positivity
    linarith)
  have bdd : BddBelow (range u) := ⟨0,fun _ ⟨n,hn⟩ => hn ▸ (hu n).le⟩
  let L := ⨅ n, u n
  have ul : Tendsto u atTop (𝓝 L) := tendsto_atTop_ciInf anti bdd
  have nonneg : 0 ≤ L := le_ciInf fun n => (hu n).le
  have lhs := (ul.mul (ul.rpow_const (p := m) (Or.inr hm.le))).const_mul k
  have rhs : Tendsto (fun n => u n-u (n+1)) atTop (𝓝 (L-L)) :=
    ul.sub (ul.comp (tendsto_add_atTop_nat 1))
  have le := le_of_tendsto_of_tendsto' lhs rhs hd
  have hL : L=0 := by
    by_contra hn
    have pos := lt_of_le_of_ne nonneg (Ne.symm hn)
    have : 0 < k*(L*L^m) := by positivity
    linarith
  rwa [hL] at ul

/-- A derivative strictly inside the unit disk produces an interval of strict
    fixed-point contraction, small enough for any prescribed radius. -/
theorem attracting_interval {F : ℝ → ℝ} {d C r : ℝ}
    (hr : 0<r) (hF : F C=C) (hd : HasDerivAt F d C) (hm : |d|<1) :
    ∃ δ > 0, δ ≤ r ∧ ∃ ρ ≥ 0, ρ < 1 ∧
      ∀ y ∈ Icc (C-δ) (C+δ), |F y-C| ≤ ρ*|y-C| := by
  let ρ := (1+|d|)/2
  have hρ : |d| < ρ := by dsimp [ρ]; linarith
  have hρ' : ρ < 1 := by dsimp [ρ]; linarith
  have ht := hd.tendsto_slope.abs.eventually (gt_mem_nhds hρ)
  obtain ⟨s,hs,hcut⟩ := Metric.mem_nhdsWithin_iff.mp ht
  let δ := min s r/2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hs' : δ < s := by dsimp [δ]; linarith [min_le_left s r]
  refine ⟨δ,hδ,by dsimp [δ]; linarith [min_le_right s r],ρ,(abs_nonneg _).trans hρ.le,hρ',?_⟩
  intro y hy
  by_cases h : y=C
  · simp [h,hF]
  have near : dist y C < s := by
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith [hy.1,hy.2]
  have slopeBound := hcut (show y ∈ Metric.ball C s ∩ {C}ᶜ from ⟨near,h⟩)
  change |slope F C y|<ρ at slopeBound
  rw [slope_def_field,hF,abs_div] at slopeBound
  exact ((div_lt_iff₀ (abs_pos.mpr (sub_ne_zero.mpr h))).mp slopeBound).le

/-- Every sufficiently small initial radius on the fixed ordinate gives an actual
    tracked scalar FW recurrence in the attracting regime. Interior safety follows from the uniform multiplier estimates. -/
theorem heb_attracting_tracked {p a L C d : ℝ} {short : Bool} (hp : 1<p) (ha : 2≤a) (hL : 0<L)
    (hC : 0<C) (hA : 0<1-C^conj p/p)
    (hfix : transverseMap p (if short then 2/L else 1) C=C)
    (hder : HasDerivAt (transverseMap p (if short then 2/L else 1)) d C) (hd : |d|<1) :
    ∃ cap>0, ∀ u₀ ∈ Ioc (0:ℝ) cap, ∃ u y : ℕ → ℝ,
      u 0=u₀ ∧ y 0=C ∧ HEBRecurrence short p a L u y ∧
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
  obtain ⟨δ,hδ,hδr,ρ,hρ,hρ',contract⟩ :=
    attracting_interval (r := min r (min C w/2)) (by positivity) hfix hder hd
  have boundr : δ≤r := hδr.trans (min_le_left _ _)
  have boundCW := hδr.trans (min_le_right r (min C w/2))
  have smallC : δ<C := by linarith [min_le_left C w]
  have smallw : δ<w := by linarith [min_le_right C w]
  let J := Icc (C-δ) (C+δ)
  have absJ (y : ℝ) : y ∈ J ↔ |y-C|≤δ := by
    change (C-δ≤y ∧ y≤C+δ) ↔ _
    rw [abs_le]
    constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith
  have ypos : ∀ y∈J, 0<y := fun y hy => by linarith [hy.1]
  have Apos : ∀ y∈J, 0<1-y^conj p/p := fun y hy => reg (show y ∈ Metric.ball C w by
    rw [Metric.mem_ball,Real.dist_eq]
    exact ((absJ y).mp hy).trans_lt smallw)
  have uni := hebPhi_uniform (β := 2/L) hp ha (J := J) isCompact_Icc ypos Apos short
  have tol : 0<(1-ρ)*δ := mul_pos (sub_pos.mpr hρ') hδ
  obtain ⟨z,hz,hzP⟩ := uni _ tol
  let cap := min z r
  have safe' (u y : ℝ) (hu : u ∈ Ioc (0:ℝ) cap) (hy : y∈J) :=
    safe u ⟨hu.1,hu.2.trans (min_le_right _ _)⟩ y (ypos _ hy) (((absJ y).mp hy).trans boundr)
  have stable (u y : ℝ) (hu : u ∈ Ioc (0:ℝ) cap) (hy : y∈J) :
      R u y ∈ Ioc (0:ℝ) cap ∧ P u y ∈ J := by
    obtain ⟨hn,hγ,hratio,_⟩ := safe' u y hu hy
    constructor
    · have fac := mul_pos hγ.1 hn
      exact ⟨mul_pos hu.1 (sub_pos.mpr hratio),
        (mul_le_of_le_one_right hu.1.le (by linarith : 1-hebGamma short p a L u y*dD p u y≤1)).trans hu.2⟩
    · apply (absJ _).mpr
      have hh := abs_sub_le (P u y) (F y) C
      have hsmall := hzP u ⟨hu.1,hu.2.trans (min_le_left _ _)⟩ y hy
      have hnear := (contract y hy).trans (mul_le_mul_of_nonneg_left ((absJ y).mp hy) hρ)
      change |P u y-F y|≤_ at hsmall
      change |F y-C|≤_ at hnear
      linarith
  refine ⟨cap,lt_min hz hr,fun u₀ hinit => ?_⟩
  let step (v : ℝ×ℝ) : ℝ×ℝ := (R v.1 v.2,P v.1 v.2)
  let path (n : ℕ) := step^[n] (u₀,C)
  let u (n : ℕ) := (path n).1
  let y (n : ℕ) := (path n).2
  have update (n : ℕ) : path (n+1) = step (path n) := Function.iterate_succ_apply' ..
  have recurU (n : ℕ) : u (n+1)=R (u n) (y n) := congrArg Prod.fst (update n)
  have recurY (n : ℕ) : y (n+1)=P (u n) (y n) := congrArg Prod.snd (update n)
  have inside (n : ℕ) : u n ∈ Ioc (0:ℝ) cap ∧ y n∈J := by
    induction n with
    | zero => exact ⟨hinit,(absJ _).mpr (by change |C-C|≤δ; simpa using hδ.le)⟩
    | succ n ih => rw [recurU,recurY]; exact stable _ _ ih.1 ih.2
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
    tracking_of_contraction hρ hρ' (fun _ => abs_nonneg _) bl (fun n => by
      rw [recurY]
      have H := contract _ (inside n).2
      change |F (y n)-C|≤_ at H
      have v := abs_sub_le (P (u n) (y n)) (F (y n)) C
      dsimp [b]
      linarith)
  exact ⟨u,y,rfl,rfl,rr,ul,tendsto_iff_dist_tendsto_zero.mpr (by simpa only [Real.dist_eq] using yl)⟩

end Lemmata.FWSharpRates
