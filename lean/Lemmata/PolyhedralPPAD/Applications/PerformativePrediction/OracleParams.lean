module

public import Lemmata.PolyhedralPPAD.Applications.PerformativePrediction.OracleModel
public import Lemmata.PolyhedralPPAD.Applications.PerformativePrediction.PerfCode

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! Binary computation of the sensitivity, chart bounds, regularization and step length. -/

namespace Lemmata.PolyhedralPPAD.Performative.Oracle

open Superstring.BitCode Superstring.BitCode.Poly Complexity PDDec Module
open scoped RealInnerProductSpace
noncomputable section

def whole (x : List Bool) : Frac := (x, nB 1)
def fadd (x y : Frac) : Frac :=
  (addB (mulB x.1 y.2) (mulB y.1 x.2), mulB x.2 y.2)
def fmul (x y : Frac) : Frac := (mulB x.1 y.1, mulB x.2 y.2)
def fdiv (x y : Frac) : Frac := (mulB x.1 y.2, mulB x.2 y.1)
def above (x : Frac) : List Bool := addB x.1 (nB 1)
def excessC (a b l : Frac) : Frac :=
  let r := fdiv (fmul l b) a
  (subB r.1 r.2, r.2)
def chartK (u b l : Frac) : List Bool :=
  above (fmul (fmul u u) (fmul b (fadd (whole (nB 1)) l)))
def euclK (a b l s : Frac) : List Bool :=
  above (fadd (fadd b (fmul b l)) (fmul a s))
def regC (t : Frac) (D : List Bool) : Frac :=
  fdiv t (whole (addB (mulB (nB 4) (mulB D D)) (nB 1)))
def stepC (t : Frac) (D K : List Bool) : Frac :=
  let μ := regC t D
  let z := fadd (whole K) μ
  fdiv μ (fmul z z)

section Poly
variable {β : Type} [Coded β] {x y z u : β → Frac} {D K : β → List Bool}

@[fun_prop] theorem poly_whole (h : Poly D) : Poly (fun i => whole (D i)) := by
  unfold whole; fun_prop
@[fun_prop] theorem poly_fadd (hx : Poly x) (hy : Poly y) :
    Poly (fun i => fadd (x i) (y i)) := by unfold fadd; fun_prop
@[fun_prop] theorem poly_fmul (hx : Poly x) (hy : Poly y) :
    Poly (fun i => fmul (x i) (y i)) := by unfold fmul; fun_prop
@[fun_prop] theorem poly_fdiv (hx : Poly x) (hy : Poly y) :
    Poly (fun i => fdiv (x i) (y i)) := by unfold fdiv; fun_prop
@[fun_prop] theorem poly_above (h : Poly x) : Poly (fun i => above (x i)) := by
  unfold above; fun_prop
attribute [local irreducible] fdiv fmul fadd above whole
@[fun_prop] theorem poly_excessC (hx : Poly x) (hy : Poly y) (hz : Poly z) :
    Poly (fun i => excessC (x i) (y i) (z i)) := by unfold excessC; fun_prop
@[fun_prop] theorem poly_chartK (hx : Poly x) (hy : Poly y) (hz : Poly z) :
    Poly (fun i => chartK (x i) (y i) (z i)) := by unfold chartK; fun_prop
@[fun_prop] theorem poly_euclK (hx : Poly x) (hy : Poly y) (hz : Poly z) (hu : Poly u) :
    Poly (fun i => euclK (x i) (y i) (z i) (u i)) := by unfold euclK; fun_prop
@[fun_prop] theorem poly_regC (hx : Poly x) (hd : Poly D) :
    Poly (fun i => regC (x i) (D i)) := by unfold regC; fun_prop
@[fun_prop] theorem poly_stepC (hx : Poly x) (hd : Poly D) (hk : Poly K) :
    Poly (fun i => stepC (x i) (D i) (K i)) := by unfold stepC; fun_prop
end Poly

variable {x y z u : Frac} {a b l s : ℝ}

lemma whole_spec (D : List Bool) : Scalar (whole D) (bv D) := by simp [Scalar, whole]

lemma Scalar.npos (h : Scalar x a) (ha : 0 < a) : 0 < bv x.1 := by
  by_contra! h0
  rw [h.2, Nat.eq_zero_of_le_zero h0] at ha
  simp at ha

lemma Scalar.add (hx : Scalar x a) (hy : Scalar y b) : Scalar (fadd x y) (a + b) := by
  have hp := hx.1
  have hq := hy.1
  simp only [Scalar, fadd, bv_mulB, bv_addB, Nat.cast_add, Nat.cast_mul, hx.2, hy.2]
  exact ⟨by positivity, by field_simp⟩

lemma Scalar.mul (hx : Scalar x a) (hy : Scalar y b) : Scalar (fmul x y) (a * b) := by
  simp only [Scalar, fmul, bv_mulB, Nat.cast_mul, hx.2, hy.2]
  exact ⟨Nat.mul_pos hx.1 hy.1, div_mul_div_comm ..⟩

lemma Scalar.div (hx : Scalar x a) (hy : Scalar y b) (hb : 0 < b) :
    Scalar (fdiv x y) (a / b) := by
  simp only [Scalar, fdiv, bv_mulB, Nat.cast_mul, hx.2, hy.2]
  exact ⟨Nat.mul_pos hx.1 (hy.npos hb), by rw [div_eq_mul_inv _ (_ / _), inv_div, div_mul_div_comm]⟩

lemma above_pos (x : Frac) : 0 < bv (above x) := by simp [above, bv_addB]

lemma Scalar.upper (hx : Scalar x a) : a ≤ bv (above x) := by
  rw [hx.2, above, bv_addB, Nat.cast_add]
  exact (div_le_self (by positivity) (by exact_mod_cast hx.1)).trans
    (le_add_of_nonneg_right (by positivity))

lemma excessC_spec (hx : Scalar x a) (hy : Scalar y b) (hz : Scalar z l) (ha : 0 < a) :
    Scalar (excessC x y z) (excess a b l) := by
  let r := fdiv (fmul z y) x
  have h : Scalar r (rperf a b l) := (hz.mul hy).div hx ha
  have hp : (0 : ℝ) < bv r.2 := by exact_mod_cast h.1
  refine ⟨h.1, ?_⟩
  change max (rperf a b l - 1) 0 = (bv (subB r.1 r.2) : ℝ) / bv r.2
  rw [bv_subB, h.2]
  rcases le_total (bv r.1) (bv r.2) with he|he
  · have hh : (bv r.1 : ℝ) / bv r.2 ≤ 1 := (div_le_one hp).2 (by exact_mod_cast he)
    rw [max_eq_right (by linarith), Nat.sub_eq_zero_of_le he]; simp
  · have hh : 1 ≤ (bv r.1 : ℝ) / bv r.2 := (one_le_div hp).2 (by exact_mod_cast he)
    rw [max_eq_left (by linarith), Nat.cast_sub he, sub_div, div_self hp.ne']

lemma chartK_spec (hx : Scalar x a) (hy : Scalar y b) (hz : Scalar z l) (hs : 0 ≤ s) :
    a ^ 2 * (b * (1 + l / (1 + s))) ≤ bv (chartK x y z) := by
  have ho : Scalar (whole (nB 1)) 1 := by simp [Scalar, whole]
  rw [sq]
  refine le_trans ?_ ((hx.mul hx).mul (hy.mul (ho.add hz))).upper
  have := hy.nonneg
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (add_le_add_right (div_le_self hz.nonneg (by linarith : 1 ≤ 1 + s)) _) this)
    (mul_self_nonneg _)

lemma euclK_spec (hx : Scalar x a) (hy : Scalar y b) (hz : Scalar z l) (hu : Scalar u s) :
    b + b * l + a * s ≤ bv (euclK x y z u) :=
  ((hy.add (hy.mul hz)).add (hx.mul hu)).upper

lemma regC_spec (h : Scalar x a) (D : List Bool) :
    Scalar (regC x D) (monoMu a (bv D)) := by
  unfold regC
  have hm := whole_spec (addB (mulB (nB 4) (mulB D D)) (nB 1))
  simp only [bv_addB, bv_mulB, bv_nB, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
    ← sq, Nat.cast_pow] at hm
  exact h.div hm (by positivity)

lemma stepC_spec (h : Scalar x a) (ha : 0 < a) (D K : List Bool) :
    Scalar (stepC x D K) (monoStep a (bv D) (bv K)) := by
  have hm := regC_spec h D
  have hz := (whole_spec K).add hm
  rw [monoStep, sq]
  exact hm.div (hz.mul hz) (by unfold monoMu; positivity)

/-- A precision index is unary. Its denominator is binary. -/
def tolerance (j : ℕ) : Frac := (nB 1, powBits j)

theorem poly_tolerance : Poly tolerance := by unfold tolerance; fun_prop

theorem tolerance_spec (j : ℕ) : Scalar (tolerance j) (1 / 2 ^ j) := by
  simp [Scalar, tolerance, bv_powBits]

theorem precision_exists {η : ℝ} (h : 0 < η) :
    ∃ j : ℕ, 1 / (2 : ℝ) ^ j ≤ η ∧
      (j : ℝ) ≤ Real.log (2 + 1 / η) / Real.log 2 + 1 := by
  let z := Real.log (2 + 1 / η) / Real.log 2
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hz : 0 ≤ z := div_nonneg (Real.log_nonneg (by linarith [one_div_pos.mpr h])) hp.le
  refine ⟨⌈z⌉₊, ?_, (Nat.ceil_lt_add_one hz).le⟩
  have hm := (div_le_iff₀ hp).mp (Nat.le_ceil z)
  have he := Real.exp_le_exp.mpr hm
  rw [Real.exp_log (by positivity), Real.exp_nat_mul, Real.exp_log (by norm_num)] at he
  rw [div_le_iff₀ (by positivity), mul_comm, ← div_le_iff₀ h]
  linarith

end
end Lemmata.PolyhedralPPAD.Performative.Oracle
