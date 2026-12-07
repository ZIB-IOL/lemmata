module

public import Lemmata.FWLogAdaptive.Product
public import Lemmata.FWSharpRates.HEBAttract
public import Lemmata.FWSharpRates.InverseLag
public import Lemmata.FWSharpRates.IntervalCert
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni

@[expose] public section

namespace Lemmata.FWNonstationary.Quartic

open Set Filter Finset Lemmata.FrankWolfe Lemmata.FWCurvatureLB Lemmata.FWSharpRates
open Lemmata.FWSharpRates.IntervalCert Lemmata.FWLogAdaptive
open scoped Topology BigOperators

noncomputable def objective (x : Plane) : ℝ := 1-x 0 + (1/2)*(x 1*x 1)
noncomputable def point (s w : ℝ) : Plane := WithLp.toLp 2 ![s,w]
@[simp] private theorem point_zero (s w : ℝ) : point s w 0 = s := rfl
@[simp] private theorem point_one (s w : ℝ) : point s w 1 = w := rfl

private theorem gradient (x z : Plane) : fderiv ℝ objective x z = -z 0+x 1*z 1 := by
  let P (i : Fin 2) : Plane →L[ℝ] ℝ := EuclideanSpace.proj i
  have der (i : Fin 2) : HasFDerivAt (fun y : Plane => y i) (P i) x := (P i).hasFDerivAt
  have d := ((hasFDerivAt_const (1:ℝ) x).sub (der 0)).add (((der 1).mul (der 1)).const_mul (1/2:ℝ))
  have h : fderiv ℝ objective x = _ := d.fderiv
  rw [h]; simp [P,smul_eq_mul]; ring

private noncomputable abbrev cube (w : ℝ) := cubeArg 1 w
private theorem cube_nonneg (w : ℝ) : 0 ≤ cube w := by unfold cube cubeArg; positivity
private theorem cube_pow (w : ℝ) : cube w ^ 3 = |w| := by
  rw [cube,cubeArg,div_one,← Real.rpow_natCast,← Real.rpow_mul (abs_nonneg _)]
  norm_num
private theorem atom_pow (c : ℝ) : atomX c ^ 4 * (1+c^4) = 1 := by
  have h : 0 < 1+(c*c)*(c*c) := by nlinarith [sq_nonneg (c*c)]
  rw [atomX,div_pow,one_pow,← Real.rpow_natCast,← Real.rpow_mul h.le]
  norm_num
  field_simp

private noncomputable def atom (w : ℝ) : Plane :=
  point (atomX (cube w)) (-(if 0<w then 1 else -1)*(cube w*atomX (cube w)))

private theorem oracle (w : ℝ) :
    atom w ∈ lpBall 4 2 ∧ ∀ z ∈ lpBall 4 2,
      -atom w 0 + w*atom w 1 ≤ -z 0+w*z 1 := by
  let g := point (-1) w
  have nz : g ≠ 0 := by intro h; have h0 := congrArg (fun y : Plane => y 0) h; norm_num [g] at h0
  have weight : |w|^conj 4 = (cube w*cube w)*(cube w*cube w) := by
    rw [show (cube w*cube w)*(cube w*cube w) = cube w ^ 4 by ring,
      cube,cubeArg,div_one,← Real.rpow_natCast,← Real.rpow_mul (abs_nonneg _)]
    norm_num [conj]
  have sg : Real.sign w * cube w = (if 0<w then 1 else -1)*cube w := by
    rcases lt_trichotomy w 0 with h|h|h
    · simp [Real.sign_of_neg h,not_lt.mpr h.le]
    · subst w; norm_num [cube,cubeArg]
    · simp [Real.sign_of_pos h,h]
  have same : lmoVertex 4 g = atom w := by
    ext i
    fin_cases i <;>
      simp only [lmoVertex,g,WithLp.ofLp_toLp,Fin.sum_univ_two,point_zero,point_one,
        abs_neg,abs_one,Real.one_rpow,weight,atom]
    all_goals norm_num [conj,Real.sign_of_neg,atomX,cube,cubeArg] at *
    all_goals split_ifs at * <;> simp_all [Real.sign_of_pos,div_eq_mul_inv]
  obtain ⟨mem,_,opt,_⟩ := lmo_closed_form 2 4 (by norm_num) g nz
  rw [same] at mem opt
  refine ⟨mem,fun z hz => ?_⟩
  simpa [inner_eq_sum,Fin.sum_univ_two,g] using opt z hz

private noncomputable abbrev step := etaG (fun _ => 2)
private theorem step_formula (n : ℕ) : step n = 2/((n:ℝ)+2) := rfl

private noncomputable def orbit : ℕ → ℝ × ℝ
  | 0 => (1,1/2)
  | n+1 => let (u,w) := orbit n
           let c := cube w
           (fourthU (step n) u (atomX c), fourthV (step n) w c (atomX c))

private noncomputable abbrev u (n : ℕ) := (orbit n).1
private noncomputable abbrev w (n : ℕ) := (orbit n).2
private noncomputable abbrev c (n : ℕ) := cube (w n)
private noncomputable abbrev S (n : ℕ) := atomX (c n)
private noncomputable abbrev x (n : ℕ) := point (1-u n) (w n)

private theorem normal (n : ℕ) : u (n+1) = (1-step n)*u n+step n*(1-S n) := rfl
private theorem transverse (n : ℕ) :
    w (n+1) = (1-step n)*w n - (if 0<w n then 1 else -1)*(step n*(c n*S n)) := rfl

private theorem run : IsFWRun (lpBall 4 2) (fderiv ℝ objective) x (fun n => atom (w n)) step := by
  constructor
  · change point (1-1) (1/2) ∈ lpBall 4 2
    norm_num [lpBall,Fin.sum_univ_two, Real.rpow_natCast]
  · intro n
    obtain ⟨hm,ho⟩ := oracle (w n)
    refine ⟨hm,fun z hz => by simpa only [gradient,x,point_one] using ho z hz,etaG_mem (fun _ => le_rfl) n,?_⟩
    ext i
    fin_cases i
    · change 1-u (n+1) = (1-u n)+step n*(S n-(1-u n))
      rw [normal]; ring
    · change w (n+1) = w n+step n*((-(if 0<w n then 1 else -1)*(c n*S n))-w n)
      rw [transverse]; ring


private noncomputable abbrev R (n : ℕ) := Real.sqrt n
private noncomputable abbrev b (n : ℕ) := R n*c n
private noncomputable abbrev k (n : ℕ) := R (n+1)^3 / (((n:ℝ)+2)*R n)
private theorem square (n : ℕ) : R n ^ 2 = (n:ℝ) := Real.sq_sqrt n.cast_nonneg
private theorem b_nonneg (n : ℕ) : 0 ≤ b n := mul_nonneg (Real.sqrt_nonneg _) (cube_nonneg _)

private theorem k_sq (n : ℕ) :
    k n ^ 2 = ((n:ℝ)+1)^3/(((n:ℝ)+2)^2*(n:ℝ)) := by
  dsimp only [k]
  rw [div_pow,mul_pow,show (R (n+1)^3)^2 = (R (n+1)^2)^3 by ring,square,square,Nat.cast_succ]

private theorem k_bounds {n : ℕ} (hn : 1 ≤ n) : 2/3 ≤ k n ∧ k n ≤ 1 := by
  have t : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by linarith
  have hn0 : 0 ≤ k n := by dsimp [k,R]; positivity
  have h := k_sq n
  constructor
  · apply le_of_pow_le_pow_left₀ (n:=2) (by decide) hn0
    rw [h]; apply (le_div_iff₀ (by positivity)).2
    nlinarith only [sq_nonneg (n:ℝ),pow_nonneg hp.le 3,hp.le]
  · apply le_of_pow_le_pow_left₀ (n:=2) (by decide) zero_le_one
    rw [h]; apply (div_le_iff₀ (by positivity)).2
    nlinarith only [sq_nonneg (n:ℝ),t]

private theorem atom_bounds {z : ℝ} (hz : 0 ≤ z) (hu : z ≤ 21/20) :
    3/4 ≤ atomX z ∧ atomX z ≤ 1 := by
  have h : 0 < 1+(z*z)*(z*z) := by nlinarith [sq_nonneg (z*z)]
  have hs : 0 < atomX z := by dsimp [atomX]; positivity
  have id := atom_pow z
  constructor
  · by_contra! hsmall
    have est := mul_le_mul (pow_le_pow_left₀ hs.le hsmall.le 4)
      (add_le_add_right (pow_le_pow_left₀ hz hu 4) 1) (by positivity : 0 ≤ 1+z^4)
      (by norm_num : 0 ≤ (3/4:ℝ)^4)
    nlinarith only [est,id]
  · change 1 / _ ≤ 1
    exact (div_le_one (by positivity)).2 (Real.one_le_rpow (by nlinarith [sq_nonneg (z*z)]) (by norm_num))

/-- The signed transverse update reduces to a perturbed cubic after rescaling. -/
private theorem band_step {n : ℕ} (hn : 1 ≤ n) (hb : 1/2 ≤ b n ∧ b n ≤ 21/20) :
    (1/2 ≤ b (n+1) ∧ b (n+1) ≤ 21/20) ∧
    b (n+1)^3 = k n*(2*b n*S n-b n^3) := by
  have t : (1:ℝ) ≤ n := by exact_mod_cast hn
  have Rp : 0 < R n := Real.sqrt_pos.2 (by linarith)
  have R1 : 1 ≤ R n := Real.one_le_sqrt.2 t
  have cn := cube_nonneg (w n)
  have bn := b_nonneg n
  have c_le : c n ≤ b n := by dsimp only [b]; nlinarith only [mul_nonneg (sub_nonneg.mpr R1) cn]
  have hs := atom_bounds cn (c_le.trans hb.2)
  have hk := k_bounds hn
  have lo : 3/16 ≤ 2*b n*S n-b n^3 := by
    have b2 := pow_le_pow_left₀ bn hb.2 2
    have h := mul_le_mul hb.1 (show 3/8 ≤ 2*S n-b n^2 by linarith only [hs.1,b2])
      (by norm_num : (0:ℝ) ≤ 3/8) bn
    nlinarith only [h]
  have hi : 2*b n*S n-b n^3 ≤ 9/8 := by
    nlinarith only [mul_nonneg (sq_nonneg (b n-4/5)) (show 0 ≤ b n+8/5 by linarith),
      mul_le_mul_of_nonneg_left hs.2 bn,hb.2]
  let d := step n*(c n*S n)-(1-step n)*|w n|
  have id : ((n:ℝ)+2)*R n*d = 2*b n*S n-b n^3 := by
    dsimp only [d,b]; rw [step_formula,← cube_pow (w n)]
    change ((n:ℝ)+2)*R n*(2/((n:ℝ)+2)*(c n*S n)-(1-2/((n:ℝ)+2))*c n^3) = _
    field_simp; rw [← square n]; ring
  have dp : 0 ≤ d := nonneg_of_mul_nonneg_right (id.ge.trans' (by linarith only [lo])) (by positivity)
  have mag : |w (n+1)| = d := by
    by_cases hw : 0<w n
    · have eq : w (n+1) = -d := by rw [transverse]; simp [hw,d,abs_of_pos hw]
      rw [eq,abs_neg,abs_of_nonneg dp]
    · have eq : w (n+1) = d := by rw [transverse]; simp [hw,d,abs_of_nonpos (le_of_not_gt hw)]; ring
      rw [eq,abs_of_nonneg dp]
  have next : b (n+1)^3 = k n*(2*b n*S n-b n^3) := by
    rw [← id]
    dsimp only [b,k,c]
    rw [mul_pow,cube_pow,mag]
    field_simp
  refine ⟨⟨?_,?_⟩,next⟩
  · apply le_of_pow_le_pow_left₀ (n:=3) (by decide) (b_nonneg _)
    rw [next]
    nlinarith only [mul_le_mul hk.1 lo (by norm_num : (0:ℝ)≤3/16) (by linarith only [hk.1] : 0 ≤ k n)]
  · apply le_of_pow_le_pow_left₀ (n:=3) (by decide) (by norm_num)
    rw [next]
    nlinarith only [mul_le_mul hk.2 hi (by linarith only [lo] : 0 ≤ 2*b n*S n-b n^3) zero_le_one]

private theorem band (n : ℕ) (hn : 1 ≤ n) : 1/2 ≤ b n ∧ b n ≤ 21/20 := by
  induction n, hn using Nat.le_induction with
  | base =>
    have first : w 1 = (quarticStep 1 (1,1/2)).2 := by norm_num [w,orbit,step,etaG,quarticStep,cube]
    obtain ⟨l,r⟩ := quartic_first_step_enclosure.2
    change -(3/4:ℝ) ≤ (quarticStep 1 (1,1/2)).2 at l
    change (quarticStep 1 (1,1/2)).2 ≤ -(71/100:ℝ) at r
    rw [← first] at l r
    have val : b 1 ^ 3 = -(w 1) := by
      simp only [b,R,Nat.cast_one,Real.sqrt_one,one_mul,c,cube_pow,abs_of_nonpos (by linarith : w 1 ≤ 0)]
    constructor
    · apply le_of_pow_le_pow_left₀ (n:=3) (by decide) (b_nonneg _); linarith only [val,r]
    · apply le_of_pow_le_pow_left₀ (n:=3) (by decide) (by norm_num); linarith only [val,l]
  | succ n hn ih => exact (band_step hn ih).1


private theorem k_limit : Tendsto k atTop (𝓝 1) := by
  have inv : Tendsto (fun n : ℕ => 1/((n:ℝ)+2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g:=fun n : ℕ => 1-1/((n:ℝ)+2)) (h:=fun _ => (1:ℝ)) (by simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub inv) tendsto_const_nhds _ _
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have t : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
    have rr : R n ≤ R (n+1) := Real.sqrt_le_sqrt (by exact_mod_cast n.le_succ)
    have rp : 0 < R n := Real.sqrt_pos.2 t
    change 1-1/((n:ℝ)+2) ≤ R (n+1)^3/(((n:ℝ)+2)*R n)
    apply (le_div_iff₀ (by positivity)).2
    rw [pow_succ,square,Nat.cast_succ]
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_left rr (show 0 ≤ ((n:ℝ)+1)*((n:ℝ)+2) by positivity)]
  · exact (eventually_ge_atTop 1).mono fun n hn => (k_bounds hn).2

private theorem atom_limit : Tendsto S atTop (𝓝 1) := by
  have Rinf : Tendsto R atTop atTop := Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have ct : Tendsto c atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g:=fun _ => (0:ℝ)) (h:=fun n : ℕ => (21/20:ℝ)/R n)
      tendsto_const_nhds (tendsto_const_nhds.div_atTop Rinf) (.of_forall fun n => cube_nonneg _) _
    filter_upwards [eventually_ge_atTop 1] with n hn
    apply (le_div_iff₀ (Real.sqrt_pos.2 (by exact_mod_cast (show 0<n by omega)))).2
    simpa [b,mul_comm] using (band n hn).2
  have cont : ContinuousAt atomX 0 := by unfold atomX; fun_prop (disch := norm_num)
  change Tendsto (atomX ∘ c) atTop (𝓝 1)
  convert cont.tendsto.comp ct using 2; norm_num [atomX]

private theorem fixed_point {y : ℝ} (low : 1/2 ≤ y) (high : y ≤ 21/20) :
    |2*y-y^3-1| ≤ (1/2)*|y^3-1| := by
  have nn : 0 ≤ y := by linarith
  have h2 := pow_le_pow_left₀ nn high 2
  have h : |1-y-y^2| ≤ (1/2)*(y^2+y+1) := abs_le.mpr ⟨by nlinarith,by nlinarith [sq_nonneg (y-1/2)]⟩
  rw [show 2*y-y^3-1=(y-1)*(1-y-y^2) by ring,show y^3-1=(y-1)*(y^2+y+1) by ring,
    abs_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ y^2+y+1)]
  nlinarith only [mul_le_mul_of_nonneg_left h (abs_nonneg (y-1))]

private theorem transverse_limit : Tendsto b atTop (𝓝 1) := by
  let e (n : ℕ) := |b n^3-1|
  let err (n : ℕ) := 12*|k n-1|+4*|S n-1|
  have err0 : Tendsto err atTop (𝓝 0) := by
    simpa [err] using (((k_limit.sub_const 1).abs.const_mul 12).add ((atom_limit.sub_const 1).abs.const_mul 4))
  have step_e (n : ℕ) (hn : 1 ≤ n) : e (n+1) ≤ (1/2)*e n+err n := by
    obtain ⟨lo,hi⟩ := band n hn
    have bn := b_nonneg n
    have R1 : 1 ≤ R n := Real.one_le_sqrt.2 (by exact_mod_cast hn)
    have cn := cube_nonneg (w n)
    have cle : c n ≤ b n := by dsimp only [b]; nlinarith only [mul_nonneg (sub_nonneg.mpr R1) cn]
    have hs := atom_bounds cn (cle.trans hi)
    have val := (band_step hn ⟨lo,hi⟩).2
    let B := 2*b n*S n-b n^3
    have ab : |B| ≤ 12 := abs_le.mpr ⟨by dsimp [B]; nlinarith only [pow_le_pow_left₀ bn hi 3,mul_nonneg bn (by linarith only [hs.1] : 0 ≤ S n)],
      by dsimp [B]; nlinarith only [mul_le_mul_of_nonneg_left hs.2 bn,hi,pow_nonneg bn 3]⟩
    have ident : b (n+1)^3-1 = (2*b n-b n^3-1)+((k n-1)*B+2*b n*(S n-1)) := by
      rw [val]; dsimp [B]; ring
    dsimp only [e,err]
    rw [ident]
    have a1 := abs_add_le (2*b n-b n^3-1) ((k n-1)*B+2*b n*(S n-1))
    have a2 := abs_add_le ((k n-1)*B) (2*b n*(S n-1))
    rw [abs_mul,abs_mul (2*b n),abs_of_nonneg (by positivity : 0 ≤ 2*b n)] at a2
    nlinarith only [a1,a2,fixed_point lo hi,mul_le_mul_of_nonneg_left ab (abs_nonneg (k n-1)),
      mul_le_mul_of_nonneg_right hi (abs_nonneg (S n-1)),abs_nonneg (S n-1)]
  have shift := tracking_of_contraction (ρ:=1/2) (e:=fun n => e (n+1)) (b:=fun n => err (n+1))
    (by norm_num) (by norm_num) (fun n => abs_nonneg _) (err0.comp (tendsto_add_atTop_nat 1))
    (fun n => step_e (n+1) (by omega))
  have e0 : Tendsto e atTop (𝓝 0) := (tendsto_add_atTop_iff_nat 1).1 shift
  apply tendsto_iff_dist_tendsto_zero.mpr
  rw [show (fun n => dist (b n) 1) = fun n => |b n-1| by rfl]
  apply squeeze_zero (fun n => abs_nonneg _) _ e0
  intro n
  have bn := b_nonneg n
  dsimp only [e]
  rw [show b n^3-1=(b n-1)*(b n^2+b n+1) by ring,abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ b n^2+b n+1)]
  nlinarith only [mul_nonneg (abs_nonneg (b n-1)) (show 0 ≤ b n^2+b n by positivity)]

private theorem normal_force : Tendsto (fun n : ℕ => (n:ℝ)^2*(1-S n)) atTop (𝓝 (1/4)) := by
  have id (n : ℕ) : (n:ℝ)^2*(1-S n) = b n^4*S n^4/(1+S n+S n^2+S n^3) := by
    have hs : 0 ≤ S n := (div_pos one_pos (Real.rpow_pos_of_pos (by nlinarith [sq_nonneg (c n*c n)] : 0 < 1+(c n*c n)*(c n*c n)) _)).le
    apply (eq_div_iff (by positivity)).2
    have atpow := atom_pow (c n)
    have eq : (1-S n)*(1+S n+S n^2+S n^3) = c n^4*S n^4 := by
      change S n^4*(1+c n^4)=1 at atpow
      linarith only [atpow]
    calc _ = (n:ℝ)^2*((1-S n)*(1+S n+S n^2+S n^3)) := by ring
         _ = _ := by rw [eq,← square n]; dsimp only [b]; ring
  simp_rw [id]
  convert ((transverse_limit.pow 4).mul (atom_limit.pow 4)).div
    ((((tendsto_const_nhds (x:=(1:ℝ))).add atom_limit).add (atom_limit.pow 2)).add (atom_limit.pow 3)) (by norm_num) using 1; norm_num


private theorem successor_ratio : Tendsto (fun n : ℕ => ((n:ℝ)+1)/(n:ℝ)) atTop (𝓝 1) := by
  have inv : Tendsto (fun n : ℕ => 1/(n:ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h := (tendsto_const_nhds (x:=(1:ℝ))).add inv
  norm_num at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  change 1+(n:ℝ)⁻¹=_
  field_simp [show (n:ℝ) ≠ 0 by positivity]

private theorem primal_limit :
    Tendsto (fun n : ℕ => (n:ℝ)^2*(objective (x n)-objective (point 1 0))/Real.log n)
      atTop (𝓝 (1/2)) := by
  let weight (i : ℕ) := 1/((i:ℝ)+1)
  let H (n : ℕ) := ∑ i ∈ range n, weight i
  let inc (i : ℕ) := 2*((i:ℝ)+1)*(1-S i)
  have ni : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have li := Real.tendsto_log_atTop.comp ni
  have hi : Tendsto H atTop atTop := Real.tendsto_sum_range_one_div_nat_succ_atTop
  have heq (n : ℕ) : H n = (_root_.harmonic n : ℝ) := by simp [H,weight,_root_.harmonic,one_div]
  have hr : Tendsto (fun n : ℕ => H n/Real.log n) atTop (𝓝 1) := by
    have r := (Real.tendsto_harmonic_sub_log.div_atTop li).add_const 1
    norm_num at r
    apply r.congr'
    filter_upwards [li.eventually_gt_atTop 0] with n hn
    change 0 < Real.log (n:ℝ) at hn
    rw [heq]; change ((_root_.harmonic n : ℝ)-Real.log n)/Real.log n+1=_
    field_simp [hn.ne']; ring
  have wt (n : ℕ) : 0 < weight n := by dsimp [weight]; positivity
  have diag : Tendsto (fun n => (inc n-(1/2)*weight n)/weight n) atTop (𝓝 0) := by
    have d := (((successor_ratio.pow 2).mul normal_force).const_mul 2).sub_const (1/2)
    norm_num at d
    apply d.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    change 2*((((n:ℝ)+1)/(n:ℝ))^2*((n:ℝ)^2*(1-S n)))-1/2 = _
    dsimp only [inc,weight]; field_simp [show (n:ℝ) ≠ 0 by positivity]
  have small : (fun n => inc n-(1/2)*weight n) =o[atTop] weight :=
    (Asymptotics.isLittleO_iff_tendsto (fun n h => (wt n).ne' h |>.elim)).2 diag
  have av := (small.sum_range (fun n => (wt n).le) hi).tendsto_div_nhds_zero
  have radial : Tendsto (fun n : ℕ => (n:ℝ)*(n+1)*u n/H n) atTop (𝓝 (1/2)) := by
    have r := av.add_const (1/2); norm_num at r
    apply r.congr'
    filter_upwards [hi.eventually_gt_atTop 0] with n hn
    rw [harmonic_radial_sum u (fun i => 1-S i) normal]
    change ((∑ i ∈ range n,inc i)-(∑ i ∈ range n,(1/2)*weight i))/H n+1/2 = (∑ i ∈ range n,inc i)/H n
    rw [←mul_sum]; change ((∑ i ∈ range n,inc i)-(1/2)*H n)/H n+1/2=_
    field_simp [hn.ne']; ring
  have rw6 (n : ℕ) : b n^6 = (n:ℝ)^3*(w n)^2 := by
    rw [show b n^6=(b n^3)^2 by ring]
    change ((R n*c n)^3)^2 = _
    rw [mul_pow,show c n^3=|w n| from cube_pow _,mul_pow,sq_abs,
      show (R n^3)^2 = (R n^2)^3 by ring,square]
  have tiny := ((transverse_limit.pow 6).div_atTop ni).div_atTop li
  have main := (radial.mul hr).div successor_ratio one_ne_zero
  have all := main.add (tiny.const_mul (1/2:ℝ))
  norm_num at all
  apply all.congr'
  filter_upwards [eventually_gt_atTop 0, hi.eventually_gt_atTop 0,li.eventually_gt_atTop 0] with n hn hH hlog
  change (n:ℝ)*(n+1)*u n/H n*(H n/Real.log n)/(((n:ℝ)+1)/n)+(1/2)*(b n^6/n/Real.log n) = _
  rw [rw6]; simp only [x,objective,point_zero,point_one]
  field_simp [hH.ne',hlog.ne',show (n:ℝ) ≠ 0 by positivity]; ring

/-- On the unit quartic ball, the classical step from (0, 1/2) attains the critical
logarithm, including the coefficient 1/2 in the primal gap. -/
theorem critical_example :
    point 1 0 ∈ minimizers (lpBall 4 2) objective ∧ fderiv ℝ objective (point 1 0) ≠ 0 ∧
    ∃ x v : ℕ → Plane, x 0 = point 0 (1/2) ∧
      IsFWRun (lpBall 4 2) (fderiv ℝ objective) x v (fun n => 2/((n:ℝ)+2)) ∧
      Tendsto (fun n : ℕ => (n:ℝ)^2*(objective (x n)-objective (point 1 0))/Real.log n)
        atTop (𝓝 (1/2)) := by
  refine ⟨⟨by norm_num [lpBall,Fin.sum_univ_two],?_⟩,?_,x,fun n => atom (w n),?_,run,primal_limit⟩
  · intro y hy
    change (∑ i, |y i|^(4:ℝ)) ≤ 1 at hy
    rw [Fin.sum_univ_two] at hy
    norm_num at hy
    have lo : |y 0| ≤ 1 := le_of_pow_le_pow_left₀ (n:=4) (by decide) zero_le_one
      (by nlinarith only [hy,pow_nonneg (abs_nonneg (y 1)) 4,sq_abs (y 0),sq_abs (y 1)])
    simp [objective]
    nlinarith only [le_abs_self (y 0),lo,sq_nonneg (y 1)]
  · intro zero
    have d := gradient (point 1 0) (point 1 0)
    rw [zero] at d
    norm_num at d
  · change point (1-1) (1/2) = _; norm_num

end Lemmata.FWNonstationary.Quartic
