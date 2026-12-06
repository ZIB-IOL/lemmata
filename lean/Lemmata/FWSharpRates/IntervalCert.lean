module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

@[expose] public section

namespace Lemmata.FWSharpRates.IntervalCert

/-- Endpoints of a closed real interval, including intervals from rational grids. -/
structure Box where
  lo : ℝ
  hi : ℝ

namespace Box

def Has (I : Box) (x : ℝ) : Prop := I.lo ≤ x ∧ x ≤ I.hi
def Fits (I J : Box) : Prop := J.lo ≤ I.lo ∧ I.hi ≤ J.hi

theorem widen {I J : Box} {x : ℝ} (h : I.Has x) (hh : I.Fits J) : J.Has x :=
  ⟨hh.1.trans h.1, h.2.trans hh.2⟩

def point (x : ℝ) : Box := ⟨x, x⟩
def add (I J : Box) : Box := ⟨I.lo + J.lo, I.hi + J.hi⟩
def sub (I J : Box) : Box := ⟨I.lo - J.hi, I.hi - J.lo⟩

theorem has_point (x : ℝ) : (point x).Has x := ⟨le_rfl, le_rfl⟩
theorem has_add {I J : Box} {x y : ℝ} (hx : I.Has x) (hy : J.Has y) :
    (add I J).Has (x+y) := ⟨add_le_add hx.1 hy.1, add_le_add hx.2 hy.2⟩
theorem has_sub {I J : Box} {x y : ℝ} (hx : I.Has x) (hy : J.Has y) :
    (sub I J).Has (x-y) := ⟨sub_le_sub hx.1 hy.2, sub_le_sub hx.2 hy.1⟩

noncomputable def mul (I J : Box) : Box :=
  ⟨min (min (I.lo*J.lo) (I.lo*J.hi)) (min (I.hi*J.lo) (I.hi*J.hi)),
   max (max (I.lo*J.lo) (I.lo*J.hi)) (max (I.hi*J.lo) (I.hi*J.hi))⟩

private theorem linear_enclosure {I K : Box} {x y : ℝ} (h : I.Has x)
    (hl : K.Has (I.lo*y)) (hr : K.Has (I.hi*y)) : K.Has (x*y) := by
  rcases le_total 0 y with hy | hy
  · exact ⟨hl.1.trans (mul_le_mul_of_nonneg_right h.1 hy),
      (mul_le_mul_of_nonneg_right h.2 hy).trans hr.2⟩
  · exact ⟨hr.1.trans (mul_le_mul_of_nonpos_right h.2 hy),
      (mul_le_mul_of_nonpos_right h.1 hy).trans hl.2⟩

theorem has_mul {I J : Box} {x y : ℝ} (hx : I.Has x) (hy : J.Has y) :
    (mul I J).Has (x*y) := by
  have left : (mul I J).Has (x*J.lo) := linear_enclosure hx
    (by simp [Has, mul]) (by simp [Has, mul])
  have right : (mul I J).Has (x*J.hi) := linear_enclosure hx
    (by simp [Has, mul]) (by simp [Has, mul])
  rw [mul_comm x y]
  exact linear_enclosure hy (by simpa only [mul_comm] using left)
    (by simpa only [mul_comm] using right)

noncomputable def recip (J : Box) : Box := ⟨1/J.hi, 1/J.lo⟩
noncomputable def div (I J : Box) : Box := mul I (recip J)

theorem has_div {I J : Box} {x y : ℝ} (hx : I.Has x) (hy : J.Has y) (hp : 0 < J.lo) :
    (div I J).Has (x/y) := by
  have hrec : (recip J).Has (1/y) := ⟨one_div_le_one_div_of_le (hp.trans_le hy.1) hy.2,
    one_div_le_one_div_of_le hp hy.1⟩
  simpa only [div, div_eq_mul_inv, one_mul] using has_mul hx hrec

/-- A certificate for the principal root, using only powers of interval endpoints. -/
def RootBounds (I J : Box) (n : ℕ) : Prop :=
  0 ≤ J.lo ∧ 0 ≤ J.hi ∧ J.lo ^ n ≤ I.lo ∧ I.hi ≤ J.hi ^ n

theorem has_root {I J : Box} {x : ℝ} {n : ℕ} (hn : n ≠ 0) (hx : I.Has x)
    (hb : RootBounds I J n) : J.Has (x ^ ((n:ℝ)⁻¹)) := by
  obtain ⟨hL,hU,hl,hu⟩ := hb
  have hp := (pow_nonneg hL n).trans (hl.trans hx.1)
  have hv := Real.rpow_inv_natCast_pow hp hn
  constructor
  · by_contra! h
    have := pow_lt_pow_left₀ h (Real.rpow_nonneg hp _) hn
    rw [hv] at this
    exact (not_lt_of_ge (hl.trans hx.1)) this
  · by_contra! h
    have := pow_lt_pow_left₀ h hU hn
    rw [hv] at this
    exact (not_lt_of_ge (hx.2.trans hu)) this

/-- An interval represented by integer numerators with a shared positive denominator. -/
noncomputable def grid (d : ℕ) (l h : ℤ) : Box := ⟨(l:ℝ)/d,(h:ℝ)/d⟩

/-- The powers compared by a fixed-denominator integer root checker suffice
    for the real principal root bounds at every degree k+1. -/
theorem grid_root_bounds {d k : ℕ} {l h a b : ℤ} (hd : 0 < d)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hl : a^(k+1) ≤ l*(d:ℤ)^k) (hh : h*(d:ℤ)^k ≤ b^(k+1)) :
    RootBounds (grid d l h) (grid d a b) (k+1) := by
  have hdp : 0 < (d:ℝ) := by exact_mod_cast hd
  have hlo : (a:ℝ)^(k+1) ≤ (l:ℝ)*(d:ℝ)^k := by exact_mod_cast hl
  have hhi : (h:ℝ)*(d:ℝ)^k ≤ (b:ℝ)^(k+1) := by exact_mod_cast hh
  have convert_endpoint (w : ℤ) : (w:ℝ)/(d:ℝ) =
      ((w:ℝ)*(d:ℝ)^k)/(d:ℝ)^(k+1) := by
    rw [pow_succ]
    field_simp
  change 0 ≤ (a:ℝ)/d ∧ 0 ≤ (b:ℝ)/d ∧
    ((a:ℝ)/d)^(k+1) ≤ (l:ℝ)/d ∧ (h:ℝ)/d ≤ ((b:ℝ)/d)^(k+1)
  refine ⟨div_nonneg (by exact_mod_cast ha) hdp.le,
    div_nonneg (by exact_mod_cast hb) hdp.le, ?_, ?_⟩
  · rw [div_pow, convert_endpoint l]
    exact div_le_div_of_nonneg_right hlo (pow_nonneg hdp.le _)
  · rw [div_pow, convert_endpoint h]
    exact div_le_div_of_nonneg_right hhi (pow_nonneg hdp.le _)


end Box

open Box

noncomputable def fourthU (g u S : ℝ) := (1-g)*u + g*(1-S)
noncomputable def fourthV (g v c S : ℝ) := (1-g)*v - (if 0<v then 1 else -1)*(g*(c*S))
noncomputable def cubeArg (u v : ℝ) := (|v|/u)^((3:ℝ)⁻¹)
noncomputable def atomX (c : ℝ) := 1/(1+(c*c)*(c*c))^((4:ℝ)⁻¹)

/-- One signed update for the quartic ball and squared distance to the pole. -/
noncomputable def quarticStep (g : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  let c := cubeArg x.1 x.2
  let S := atomX c
  (fourthU g x.1 S, fourthV g x.2 c S)

noncomputable def absBox (positive : Bool) (V : Box) : Box :=
  if positive then V else sub (point 0) V

noncomputable def quarticRadicand (C : Box) := add (point 1) (mul (mul C C) (mul C C))
noncomputable def nextU (G U S : Box) :=
  add (mul (sub (point 1) G) U) (mul G (sub (point 1) S))
noncomputable def nextV (G V C S : Box) (pos : Bool) :=
  sub (mul (sub (point 1) G) V) (mul (point (if pos then 1 else -1)) (mul G (mul C S)))

/-- Outward witnesses: the two principal root boxes and inclusion of the resulting
    recurrence outputs in the next pair of boxes. -/
structure StepCert (U V G U' V' : Box) where
  positive : Bool
  cube : Box
  fourth : Box
  normal_pos : 0 < U.lo
  sign_known : if positive then 0 < V.lo else V.hi < 0
  cube_bounds : RootBounds (div (absBox positive V) U) cube 3
  fourth_bounds : RootBounds (quarticRadicand cube) fourth 4
  denom_pos : 0 < fourth.lo
  next_u : (nextU G U (div (point 1) fourth)).Fits U'
  next_v : (nextV G V cube (div (point 1) fourth) positive).Fits V'

theorem quartic_step_enclosure {U V G U' V' : Box} {u v g : ℝ}
    (cert : StepCert U V G U' V') (hu : U.Has u) (hv : V.Has v) (hg : G.Has g) :
    U'.Has (quarticStep g (u,v)).1 ∧ V'.Has (quarticStep g (u,v)).2 := by
  have hm : (absBox cert.positive V).Has |v| := by
    cases h : cert.positive with
    | true =>
      have hsg := cert.sign_known
      simp [h] at hsg
      simpa [absBox, h, abs_of_pos (hsg.trans_le hv.1)] using hv
    | false =>
      have hsg := cert.sign_known
      simp [h] at hsg
      have hneg := hv.2.trans_lt hsg
      simpa [absBox, h, abs_of_neg hneg] using has_sub (has_point 0) hv
  have hsign : (if cert.positive then (1:ℝ) else -1) = (if 0<v then 1 else -1) := by
    cases h : cert.positive with
    | true =>
      have hs := cert.sign_known
      simp [h] at hs
      simp [hs.trans_le hv.1]
    | false =>
      have hs := cert.sign_known
      simp [h] at hs
      simp [not_lt.mpr (hv.2.trans_lt hs).le]
  have hc : cert.cube.Has (cubeArg u v) :=
    has_root (by decide) (has_div hm hu cert.normal_pos) cert.cube_bounds
  have hcc := has_mul hc hc
  have hrad := has_add (has_point 1) (has_mul hcc hcc)
  have hrt := has_root (by decide) hrad cert.fourth_bounds
  have hS : (div (point 1) cert.fourth).Has (atomX (cubeArg u v)) :=
    has_div (has_point 1) hrt cert.denom_pos
  have ha := has_sub (has_point 1) hg
  constructor
  · exact widen (has_add (has_mul ha hu) (has_mul hg (has_sub (has_point 1) hS))) cert.next_u
  · have hsg := has_point (if cert.positive then (1:ℝ) else -1)
    rw [hsign] at hsg
    have hsbox : (point (if cert.positive then (1:ℝ) else -1)).Has
        (if 0<v then 1 else -1) := hsign ▸ hsg
    exact widen (has_sub (has_mul ha hv) (has_mul hsbox (has_mul hg (has_mul hc hS)))) cert.next_v

/-- A finite certified prefix of arbitrary length encloses each of its exact
    signed iterates, starting at the canonical point (1,1/2) in (u,v). -/
theorem quartic_prefix_enclosure (N : ℕ) (U V G : ℕ → Box) (γ : ℕ → ℝ)
    (x : ℕ → ℝ × ℝ) (hx : x 0 = (1,1/2)) (hu : (U 0).Has 1) (hv : (V 0).Has (1/2))
    (hγ : ∀ t < N, (G t).Has (γ t))
    (step : ∀ t < N, x (t+1) = quarticStep (γ t) (x t))
    (cert : ∀ t < N, StepCert (U t) (V t) (G t) (U (t+1)) (V (t+1))) :
    ∀ t ≤ N, (U t).Has (x t).1 ∧ (V t).Has (x t).2 := by
  intro t ht
  induction t with
  | zero => simpa [hx] using And.intro hu hv
  | succ t ih =>
    have hlt : t < N := ht
    obtain ⟨hu', hv'⟩ := ih (Nat.le_of_lt hlt)
    simpa only [step t hlt, Prod.eta] using
      quartic_step_enclosure (cert t hlt) hu' hv' (hγ t hlt)

/-- A concrete kernel-checked first transition, shared by the two canonical
    schedules. All endpoint obligations reduce to rational arithmetic. -/
theorem quartic_first_step_enclosure :
    (Box.mk (6/100) (1/10)).Has (quarticStep 1 (1,1/2)).1 ∧
    (Box.mk (-(3/4)) (-(71/100))).Has (quarticStep 1 (1,1/2)).2 := by
  let outU : Box := ⟨6/100,1/10⟩
  let outV : Box := ⟨-(3/4),-(71/100)⟩
  have c : StepCert (point 1) (point (1/2)) (point 1) outU outV := {
    positive := true
    cube := ⟨79/100, 4/5⟩
    fourth := ⟨107/100, 11/10⟩
    normal_pos := by norm_num [point]
    sign_known := by norm_num [point]
    cube_bounds := by norm_num [RootBounds, div, mul, recip, point, absBox, min_def, max_def]
    fourth_bounds := by norm_num [RootBounds, quarticRadicand, add, mul, point, min_def, max_def]
    denom_pos := by norm_num
    next_u := by norm_num [nextU, Fits, outU, div, mul, recip, add, sub, point, min_def, max_def]
    next_v := by norm_num [nextV, Fits, outV, div, mul, recip, sub, point, min_def, max_def] }
  exact quartic_step_enclosure c (has_point _) (has_point _) (has_point _)

end Lemmata.FWSharpRates.IntervalCert
