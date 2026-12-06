module

public import Lemmata.FWSharpRates.Local

@[expose] public section

namespace Lemmata.FWSharpRates
open Lemmata.FWCurvatureLB Set Filter Topology
open Lemmata.FrankWolfe (minimizers IsHolderErrorBound)

abbrev Plane := EuclideanSpace ℝ (Fin 2)

noncomputable def anisotropic (a : ℝ) (x : Plane) : ℝ :=
  (2/a)*|1-x 0|^a+(x 1)^2

theorem anisotropic_heb {p a : ℝ} (hp : 2 ≤ p) (ha : 2 ≤ a) :
    minimizers (lpBall p 2) (anisotropic a) = {e1 0} ∧
    IsHolderErrorBound (lpBall p 2) (anisotropic a) ((a/2)^(1/a)+1) (1/a) := by
  have pa : 0 < a := by linarith
  have pp : 0 < p := by linarith
  have c : 0 < 2/a := by positivity
  have non (x : Plane) : 0 ≤ anisotropic a x := by unfold anisotropic; positivity
  have zeroVal : anisotropic a (e1 0) = 0 := by
    simp [anisotropic,e1_apply,Real.zero_rpow pa.ne']
  have minSet : minimizers (lpBall p 2) (anisotropic a) = {e1 0} := by
    ext x
    constructor
    · intro hx
      have bound := hx.2 (e1 0) (e1_mem_lpBall pp)
      rw [zeroVal] at bound
      change (2/a)*|1-x 0|^a+(x 1)^2 ≤ 0 at bound
      have v0 : |1-x 0|^a = 0 := by
        by_contra hn
        have hpow := (Real.rpow_nonneg (abs_nonneg (1-x 0)) a).lt_of_ne' hn
        nlinarith [sq_nonneg (x 1),mul_pos c hpow]
      have x0 : x 0 = 1 := by
        have := abs_eq_zero.mp ((Real.rpow_eq_zero (abs_nonneg _) pa.ne').mp v0)
        linarith
      have x1 : x 1 = 0 := by rw [v0] at bound; nlinarith [sq_nonneg (x 1)]
      apply mem_singleton_iff.mpr
      ext i
      fin_cases i <;> simp_all [e1_apply]
    · rintro rfl
      exact ⟨e1_mem_lpBall pp,fun x _ => by rw [zeroVal]; exact non x⟩
  refine ⟨minSet,fun x hx xs hxs => ?_⟩
  rw [minSet] at hxs ⊢
  rw [mem_singleton_iff] at hxs
  rw [hxs,zeroVal,sub_zero,Metric.infDist_singleton,dist_eq_norm]
  have hxsum : |x 0|^p+|x 1|^p ≤ 1 := by
    simpa only [lpBall,mem_ofPred_eq,Fin.sum_univ_two] using hx
  have wle : |x 1| ≤ 1 := (Real.rpow_le_rpow_iff (abs_nonneg _) zero_le_one pp).mp (by
    rw [Real.one_rpow]; linarith [Real.rpow_nonneg (abs_nonneg (x 0)) p])
  have fw : |x 1|^a ≤ anisotropic a x := by
    have A := Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg (x 1)) wle
      (by norm_num : (0:ℝ) ≤ 2) ha
    rw [Real.rpow_two,sq_abs] at A
    unfold anisotropic
    linarith [mul_nonneg c.le (Real.rpow_nonneg (abs_nonneg (1-x 0)) a)]
  have fu : |1-x 0|^a ≤ (a/2)*anisotropic a x := by
    unfold anisotropic
    have id : (a/2)*(2/a) = 1 := by field_simp
    rw [mul_add,← mul_assoc,id,one_mul]
    nlinarith [mul_nonneg (show 0 ≤ a/2 by positivity) (sq_nonneg (x 1))]
  have ww := (Real.le_rpow_inv_iff_of_pos (abs_nonneg _) (non x) pa).mpr fw
  have uu := (Real.le_rpow_inv_iff_of_pos (abs_nonneg _)
    (mul_nonneg (show 0 ≤ a/2 by positivity) (non x)) pa).mpr fu
  rw [Real.mul_rpow (by positivity) (non x)] at uu
  have hsq : ‖x-e1 0‖^2 = (1-x 0)^2+(x 1)^2 := by
    rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
    simp [e1_apply]
    ring
  have hdist : ‖x-e1 0‖ ≤ |1-x 0|+|x 1| := by
    nlinarith [sq_abs (1-x 0),sq_abs (x 1),abs_nonneg (1-x 0),abs_nonneg (x 1),
      mul_nonneg (abs_nonneg (1-x 0)) (abs_nonneg (x 1)),norm_nonneg (x-e1 0)]
  rw [one_div]
  linarith

theorem anisotropic_convex {a : ℝ} (ha : 2 ≤ a) : ConvexOn ℝ univ (anisotropic a) := by
  refine ⟨convex_univ,fun x _ z _ s c hs hc sum => ?_⟩
  have A := abs_rpow_convex (by linarith : 1 ≤ a) (a := 1-x 0) (b := 1-z 0) hs hc sum
  have B := abs_rpow_convex (by norm_num : (1:ℝ) ≤ 2) (a := x 1) (b := z 1) hs hc sum
  simp only [Real.rpow_two,sq_abs] at B
  have id : 1-(s*x 0+c*z 0) = s*(1-x 0)+c*(1-z 0) := by linarith
  change 2/a * |1-(s*x 0+c*z 0)|^a+(s*x 1+c*z 1)^2 ≤
    s*(2/a*|1-x 0|^a+(x 1)^2)+c*(2/a*|1-z 0|^a+(z 1)^2)
  rw [id]
  nlinarith [mul_le_mul_of_nonneg_left A (by positivity : (0:ℝ) ≤ 2/a)]

/-- Line-search objective after factoring out the longitudinal scale. -/
noncomputable def profile (a t y A D g : ℝ) : ℝ :=
  2/a*(1-t*g*A)^a+t*(y-g*D)^2

theorem profile_identity {a m s u y A D g : ℝ} (hu : 0 < u) (scale : 2*s = a+m)
    (hr : 0 < 1-u^m*g*A) :
    anisotropic a ((1-u*(1-u^m*g*A)) • e1 0 + ((u^s)*(y-g*D)) • e2 0)
      = u^a*profile a (u^m) y A D g := by
  have eq : (u^s)^2 = u^a*u^m := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hu.le,← Real.rpow_add hu]
    congr 1
    push_cast
    linarith
  unfold anisotropic profile
  rw [pt_apply0,pt_apply1,sub_sub_cancel,abs_of_pos (mul_pos hu hr),
    Real.mul_rpow hu.le hr.le,mul_pow,eq]
  ring

/-- Equation determining the exact line-search multiplier on the positive normal branch. -/
theorem profile_derivative {a t y A D g : ℝ} (ha : 0 < a) (hr : 0 < 1-t*g*A) :
    HasDerivAt (profile a t y A D)
      (2*t*(D^2*g-y*D-A*(1-t*g*A)^(a-1))) g := by
  have h1 := ((hasDerivAt_const g (1:ℝ)).sub (((hasDerivAt_id g).const_mul t).mul_const A)).rpow_const
      (p := a) (Or.inl hr.ne')
  have h2 := ((hasDerivAt_const g y).sub ((hasDerivAt_id g).mul_const D)).pow 2
  convert (h1.const_mul (2/a)).add (h2.const_mul t) using 1
  · rfl
  · simp only [Pi.sub_apply,id_eq,zero_sub,mul_one,Nat.cast_ofNat]
    field_simp
    ring

/-- The signed transverse limit for a fixed Euclidean short-step denominator. -/
noncomputable def transverseMap (p beta y : ℝ) :=
  beta*y^(1-conj p)-(1-beta+beta/p)*y

noncomputable def transverseFixed (p beta : ℝ) :=
  (beta/(2-beta+beta/p))^(1/conj p)

theorem transverse_fixed_deriv {p beta : ℝ} (hp : 2 ≤ p) (hb : 0 < beta) (hb1 : beta ≤ 1) :
    0 < transverseFixed p beta ∧
    transverseMap p beta (transverseFixed p beta) = transverseFixed p beta ∧
    HasDerivAt (transverseMap p beta) (1-2*conj p+beta) (transverseFixed p beta) := by
  have hp1 : 1 < p := by linarith
  let C := transverseFixed p beta
  have dp : 0 < 2-beta+beta/p := by
    have h : 0 < beta/p := by positivity
    linarith
  have co : 0 < C := Real.rpow_pos_of_pos (div_pos hb dp) _
  have cq : C^conj p = beta/(2-beta+beta/p) := by
    dsimp [C,transverseFixed]
    rw [← Real.rpow_mul (div_pos hb dp).le,one_div_mul_cancel (by linarith [conj_gt_one hp1]),
      Real.rpow_one]
  refine ⟨co,?_,?_⟩
  · change beta*C^(1-conj p)-(1-beta+beta/p)*C=C
    rw [Real.rpow_sub co,Real.rpow_one,cq]
    field_simp
    ring
  · have der := ((Real.hasDerivAt_rpow_const (x := C) (p := 1-conj p) (Or.inl co.ne')).const_mul
        beta).sub ((hasDerivAt_id C).const_mul (1-beta+beta/p))
    convert der using 1
    · rfl
    rw [show 1-conj p-1 = -(conj p) by ring,Real.rpow_neg co.le,cq]
    unfold conj
    have d : p-1 ≠ 0 := by linarith
    have pp : p ≠ 0 := by linarith
    field_simp
    ring

/-- Algebra of the neutral third-order coefficient once the two Taylor coefficients are known. -/
theorem neutral_cubic {q C : ℝ} (hC : C ≠ 0) :
    -2*(-(q-1)*(q+1)/(3*C^2)+((q-1)/C)^2) = 4*(q-1)*(2-q)/(3*C^2) := by
  field_simp
  ring

/-- Limit of the normalized ELS root gives the stated signed map. -/
theorem limiting_update {p beta y : ℝ} (hy : 0 < y) :
    beta*((1-y^conj p/p)+y*y^(conj p-1))/(y^(conj p-1))^2*y^(conj p-1)-y =
      transverseMap p beta y := by
  have hd := Real.rpow_pos_of_pos hy (conj p-1)
  have f := fMap_eq (p := p) y hy
  unfold fMap at f
  unfold transverseMap
  calc _ = beta*((1-y^conj p/p)/y^(conj p-1))+beta*y-y := by field_simp
       _ = _ := by rw [f]; ring

end Lemmata.FWSharpRates
