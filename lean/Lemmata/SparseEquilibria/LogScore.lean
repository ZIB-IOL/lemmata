module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! Ported from `exploration/verification/LogScore.lean` (namespace `SparseCCE` renamed to `Lemmata.SparseEquilibria.Sparse`).
The statements are unchanged. -/
open Real Finset

/-! Sharp binary relative entropy inequality and a global support for the
concave score. The latter is stated for an argument with the sign absorbed. -/
noncomputable section
namespace Lemmata.SparseEquilibria.Sparse

lemma segment_min (f d : ℝ → ℝ) (c y : ℝ) (S : Set ℝ)
    (seg : ∀ a b, a ∈ S → b ∈ S → Set.Icc a b ⊆ S) (hc : c ∈ S) (hy : y ∈ S)
    (hd : ∀ x ∈ S, HasDerivAt f ((x-c)*d x) x) (hn : ∀ x ∈ S, 0 ≤ d x) :
    f c ≤ f y := by
  let g := fun x => (x-c)*d x
  have mvt : ∀ a b, a ∈ S → b ∈ S → a < b →
      ∃ x ∈ Set.Ioo a b, g x = (f b - f a)/(b-a) := by
    intro a b ha hb hab
    apply exists_hasDerivAt_eq_slope f g hab
    · exact fun x hx => (hd x (seg a b ha hb hx)).continuousAt.continuousWithinAt
    · exact fun x hx => hd x (seg a b ha hb (Set.Ioo_subset_Icc_self hx))
  rcases lt_trichotomy c y with h | h | h
  · obtain ⟨x, hx, ex⟩ := mvt c y hc hy h
    have h₁ := hn x (seg c y hc hy (Set.Ioo_subset_Icc_self hx))
    have h₂ : 0 ≤ g x := mul_nonneg (sub_nonneg.mpr hx.1.le) h₁
    rw [ex] at h₂
    exact sub_nonneg.mp ((le_div_iff₀ (sub_pos.mpr h)).mp h₂ |>.trans' (by simp))
  · exact h ▸ le_rfl
  · obtain ⟨x, hx, ex⟩ := mvt y c hy hc h
    have h₁ := hn x (seg y c hy hc (Set.Ioo_subset_Icc_self hx))
    have h₂ : g x ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx.2.le) h₁
    rw [ex] at h₂
    exact sub_nonpos.mp (((div_le_iff₀ (sub_pos.mpr h)).mp h₂).trans (by simp))

def binaryKL (p q : ℝ) :=
  p*(log p - log q) + (1-p)*(log (1-p) - log (1-q))

theorem binary_bound {p q : ℝ} (hp : p ∈ Set.Ioo (0:ℝ) 1) (hq : q ∈ Set.Ioo (0:ℝ) 1) :
    2*(p-q)^2 ≤ binaryKL p q := by
  let f := fun x => binaryKL p x - 2*(p-x)^2
  let d := fun x : ℝ => (2*x-1)^2/(x*(1-x))
  have hd (x : ℝ) (hx : x ∈ Set.Ioo (0:ℝ) 1) : HasDerivAt f ((x-p)*d x) x := by
    have hi := hasDerivAt_id' x
    have hx₀ := hx.1
    have hx₁ := sub_pos.mpr hx.2
    have hl := ((hasDerivAt_log hx₀.ne').const_sub (log p)).const_mul p
    have hr := ((((hi.const_sub 1).log hx₁.ne').const_sub (log (1-p))).const_mul (1-p))
    have hs := ((hi.const_sub p).fun_pow 2).const_mul 2
    apply ((hl.add hr).sub hs).congr_deriv
    norm_num [d]
    field_simp
    ring
  have hn (x : ℝ) (hx : x ∈ Set.Ioo (0:ℝ) 1) : 0 ≤ d x :=
    div_nonneg (sq_nonneg _) (mul_nonneg hx.1.le (sub_nonneg.mpr hx.2.le))
  have h := segment_min f d p q (Set.Ioo 0 1)
    (fun _ _ ha hb _ hx => ⟨lt_of_lt_of_le ha.1 hx.1,lt_of_le_of_lt hx.2 hb.2⟩) hp hq hd hn
  have hf : f p = 0 := by simp [f, binaryKL]
  rw [hf] at h
  exact sub_nonneg.mp h

def prob (x : ℝ) : ℝ := 1/2+x/16
def logHit (z x : ℝ) : ℝ :=
  prob z * log (1+x/8) + (1-prob z) * log (1-x/8)
def localScore (z x t h : ℝ) : ℝ := logHit z (x+t) + (2/256)*(x*t-h)

lemma prob_in {u : ℝ} (hu : |u| ≤ 4) : prob u ∈ Set.Ioo (0:ℝ) 1 := by
  rw [abs_le] at hu
  unfold prob
  constructor <;> linarith

lemma read_bound {z d : ℝ} (hz : |z| ≤ 4) (hd : |d| ≤ 4) :
    (d-z)^2/128 ≤ binaryKL (prob z) (prob d) := by
  apply le_trans _ (binary_bound (prob_in hz) (prob_in hd))
  unfold prob
  exact le_of_eq (by ring)

theorem score_bound (z x t h : ℝ) (hz : |z| ≤ 4) (hd : |x+t| ≤ 4) :
    ((x+t-z)^2 + 2*(h-x*t))/256 ≤ logHit z z - localScore z x t h := by
  have aux (w : ℝ) (hw : |w| ≤ 4) :
      log (1+w/8) = log 2 + log (prob w) ∧
      log (1-w/8) = log 2 + log (1-prob w) := by
    have h₁ := (prob_in hw).1
    have h₂ := sub_pos.mpr (prob_in hw).2
    constructor
    · rw [← log_mul (by norm_num : (2:ℝ) ≠ 0) h₁.ne']
      congr 1
      unfold prob
      ring
    · rw [← log_mul (by norm_num : (2:ℝ) ≠ 0) h₂.ne']
      congr 1
      unfold prob
      ring
  have hb := read_bound hz hd
  unfold binaryKL at hb
  unfold localScore logHit
  rw [(aux z hz).1, (aux z hz).2, (aux (x+t) hd).1, (aux (x+t) hd).2]
  linarith [sq_nonneg (x+t-z)]

/-- A global supporting affine function on the exact score domain. -/
theorem tangent {u v : ℝ} (hu : |u| ≤ 4) (hv : |v| ≤ 4) :
    log (1+v/8) + v^2/512 ≤
    log (1+u/8) + u^2/512 + (1/(8+u)+u/256)*(v-u) := by
  let k := 1/(8+u)+u/256
  let f := fun x => k*x - (log (1+x/8)+x^2/512)
  let d := fun x : ℝ => 1/((8+x)*(8+u))-1/256
  have hu' := abs_le.mp hu
  have hd (x : ℝ) (hx : x ∈ Set.Icc (-4:ℝ) 4) : HasDerivAt f ((x-u)*d x) x := by
    have hi := hasDerivAt_id' x
    have hx₀ : 0 < 8+x := by linarith [hx.1]
    have hu₀ : 0 < 8+u := by linarith
    have hx₁ : 0 < 1+x/8 := by linarith
    have hl := ((hi.div_const 8).const_add 1).log hx₁.ne'
    have hq := (hi.fun_pow 2).div_const 512
    apply ((hi.const_mul k).sub (hl.add hq)).congr_deriv
    norm_num [k,d]
    field_simp
    ring
  have hn (x : ℝ) (hx : x ∈ Set.Icc (-4:ℝ) 4) : 0 ≤ d x := by
    have hx₀ : 0 < 8+x := by linarith [hx.1]
    have hu₀ : 0 < 8+u := by linarith
    have hx₁ : (8+x)*(8+u) ≤ 12*12 :=
      mul_le_mul (by linarith [hx.2]) (by linarith) hu₀.le (by norm_num)
    unfold d
    field_simp
    linarith
  have h := segment_min f d u v (Set.Icc (-4) 4)
    (fun _ _ ha hb _ hx => ⟨ha.1.trans hx.1,hx.2.trans hb.2⟩) hu' (abs_le.mp hv) hd hn
  unfold f k at h
  linarith

end Lemmata.SparseEquilibria.Sparse
