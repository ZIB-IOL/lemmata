module

public import Lemmata.PolyhedralPPAD.Applications.PerformativePrediction.Frozen

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Performative prediction: the damped field (general norm)

Manuscript: Section 10, proof of `thm:perfupper`, general-norm part.

With `h(x) = (x + sc)/(1+s)` (`damp`) the damped field is `F(x) = A_{h(x)}(x)` (`dfield`).

* `excess_spec`: `s = (ρ_perf − 1)₊` satisfies `s ≥ 0` and `βL ≤ α(1+s)`; all statements below
  take any `s ≥ 0` with `βL ≤ α(1+s)` (in particular the manuscript's `s`);
* `dfield_mono`: `⟨F(x) − F(y), x − y⟩ ≥ (α − βL/(1+s))‖x − y‖² ≥ 0`;
* `dfield_lip`: `‖F(x) − F(y)‖_* ≤ β(1 + L/(1+s)) ‖x − y‖`;
* `dfield_bias`: `‖F(x) − A_x(x)‖_* ≤ αsR`;
* `bounds_core`: `⟨A_x(x), x − T(x)⟩ ≤ η + αt r(x)` implies `r(x) ≤ t + √(η/α)` and
  `reg(x) ≤ η + αt²/2`;
* `perfupper_of_vi`: an `η`-solution of the variational inequality of `F` satisfies the three
  bounds `g ≤ η + αsRD`, `r ≤ sR + √(η/α)`, `reg ≤ η + αs²R²/2` of `thm:perfupper`.
-/

namespace Lemmata.PolyhedralPPAD.Performative

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The sensitivity ratio `ρ_perf = Lβ/α`. -/
noncomputable def rperf (α β L : ℝ) : ℝ := L * β / α

/-- The excess sensitivity `s = (ρ_perf − 1)₊`. -/
noncomputable def excess (α β L : ℝ) : ℝ := max (rperf α β L - 1) 0

lemma excess_spec {α β L : ℝ} (hα : 0 < α) :
    0 ≤ excess α β L ∧ β * L ≤ α * (1 + excess α β L) := by
  refine ⟨le_max_right _ _, ?_⟩
  have h1 : rperf α β L ≤ 1 + excess α β L := by
    have := le_max_left (rperf α β L - 1) 0; unfold excess; linarith
  unfold rperf at h1
  rw [div_le_iff₀ hα] at h1
  linarith

/-- `αρ_perf = βL`. -/
lemma alpha_rperf {α β L : ℝ} (hα : 0 < α) : α * rperf α β L = β * L := by
  unfold rperf; field_simp

/-- The damping map `h(x) = (x + sc)/(1+s)`. -/
noncomputable def damp (s : ℝ) (c x : E) : E := (1 + s)⁻¹ • (x + s • c)

lemma damp_sub (s : ℝ) (c x y : E) : damp s c x - damp s c y = (1 + s)⁻¹ • (x - y) := by
  unfold damp; rw [← smul_sub]; congr 1; abel

lemma damp_sub_self {s : ℝ} (hs : 0 ≤ s) (c x : E) :
    damp s c x - x = (s / (1 + s)) • (c - x) := by
  have h1 : (1 + s) ≠ 0 := by positivity
  have hx : x = (1 + s)⁻¹ • ((1 + s) • x) := by rw [smul_smul, inv_mul_cancel₀ h1, one_smul]
  have e : damp s c x - x = (1 + s)⁻¹ • (x + s • c) - (1 + s)⁻¹ • ((1 + s) • x) := by
    rw [← hx]; rfl
  rw [e, ← smul_sub, div_eq_inv_mul, mul_smul]
  congr 1
  rw [add_smul, one_smul, smul_sub]; abel

lemma damp_mem {X : Set E} (hX : Convex ℝ X) {s : ℝ} (hs : 0 ≤ s) {c x : E} (hc : c ∈ X)
    (hx : x ∈ X) : damp s c x ∈ X := by
  have h1 : 0 < 1 + s := by linarith
  have := hX hx hc (inv_nonneg.2 h1.le) (div_nonneg hs h1.le)
    (by field_simp)
  convert this using 1
  unfold damp; rw [smul_add, div_eq_inv_mul, mul_smul]

namespace Model

variable {m : Model E} {α β L : ℝ}

/-- The damped field `F(x) = A_{h(x)}(x)`. -/
noncomputable def dfield (m : Model E) (s : ℝ) (c x : E) : E →L[ℝ] ℝ := m.A (damp s c x) x

/-- The damped field is monotone: `⟨F(x) − F(y), x − y⟩ ≥ (α − βL/(1+s))‖x − y‖² ≥ 0`. -/
theorem dfield_mono (h : m.Assm α β L) {s : ℝ} (hs : 0 ≤ s) (hk : β * L ≤ α * (1 + s))
    {c x y : E} (hc : c ∈ m.X) (hx : x ∈ m.X) (hy : y ∈ m.X) :
    (α - β * L / (1 + s)) * ‖x - y‖ ^ 2 ≤ (m.dfield s c x - m.dfield s c y) (x - y) ∧
      0 ≤ α - β * L / (1 + s) := by
  have h1 : 0 < 1 + s := by linarith
  have hhx := damp_mem h.convex hs hc hx
  have hhy := damp_mem h.convex hs hc hy
  have hm := smono h hhx hx hy
  have hf := h.flip _ hhx _ hhy y hy
  rw [damp_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 h1.le)] at hf
  have hl := dual_ge (m.A (damp s c x) y - m.A (damp s c y) y) (x - y)
  have e : m.dfield s c x - m.dfield s c y = (m.A (damp s c x) x - m.A (damp s c x) y)
      + (m.A (damp s c x) y - m.A (damp s c y) y) := by unfold dfield; abel
  have hk' : β * L / (1 + s) ≤ α := by rw [div_le_iff₀ h1]; linarith
  refine ⟨?_, by linarith⟩
  rw [e, add_apply]
  have := mul_le_mul_of_nonneg_right hf (norm_nonneg (x - y))
  have e2 : β * L / (1 + s) * ‖x - y‖ ^ 2 = β * L * ((1 + s)⁻¹ * ‖x - y‖) * ‖x - y‖ := by
    rw [div_eq_mul_inv]; ring
  nlinarith

/-- The damped field is Lipschitz: `‖F(x) − F(y)‖_* ≤ β(1 + L/(1+s)) ‖x − y‖`. -/
theorem dfield_lip (h : m.Assm α β L) {s : ℝ} (hs : 0 ≤ s) {c x y : E} (hc : c ∈ m.X)
    (hx : x ∈ m.X) (hy : y ∈ m.X) :
    ‖m.dfield s c x - m.dfield s c y‖ ≤ β * (1 + L / (1 + s)) * ‖x - y‖ := by
  have h1 : 0 < 1 + s := by linarith
  have hhx := damp_mem h.convex hs hc hx
  have hhy := damp_mem h.convex hs hc hy
  have hf := h.flip _ hhx _ hhy y hy
  rw [damp_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 h1.le)] at hf
  have hg := h.glip _ hhx x hx y hy
  have e : m.dfield s c x - m.dfield s c y = (m.A (damp s c x) x - m.A (damp s c x) y)
      + (m.A (damp s c x) y - m.A (damp s c y) y) := by unfold dfield; abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have e2 : β * (1 + L / (1 + s)) * ‖x - y‖ = β * ‖x - y‖ + β * L * ((1 + s)⁻¹ * ‖x - y‖) := by
    rw [div_eq_mul_inv]; ring
  rw [e2]; linarith

/-- The damping costs `‖F(x) − A_x(x)‖_* ≤ αsR` when `‖x − c‖ ≤ R`. -/
theorem dfield_bias (h : m.Assm α β L) {s : ℝ} (hs : 0 ≤ s) (hk : β * L ≤ α * (1 + s))
    {c x : E} {R : ℝ} (hc : c ∈ m.X) (hx : x ∈ m.X) (hR : ‖x - c‖ ≤ R) :
    ‖m.dfield s c x - m.A x x‖ ≤ α * s * R := by
  have h1 : 0 < 1 + s := by linarith
  have hhx := damp_mem h.convex hs hc hx
  have hf := h.flip _ hhx _ hx x hx
  rw [damp_sub_self hs, norm_smul, Real.norm_of_nonneg (div_nonneg hs h1.le),
    norm_sub_rev c x] at hf
  have hk' : β * L / (1 + s) ≤ α := by rw [div_le_iff₀ h1]; linarith
  have e : β * L * (s / (1 + s) * ‖x - c‖) = (β * L / (1 + s)) * (s * ‖x - c‖) := by ring
  rw [e] at hf
  unfold dfield
  calc _ ≤ _ := hf
    _ ≤ α * (s * ‖x - c‖) := mul_le_mul_of_nonneg_right hk' (by positivity)
    _ ≤ α * s * R := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left hR (by nlinarith [h.alpha_pos])

/-- Arithmetic core: `αr² ≤ η + αtr` implies `r ≤ t + √(η/α)`. -/
lemma res_of_quad {α η t r : ℝ} (hα : 0 < α) (hη : 0 ≤ η) (ht : 0 ≤ t)
    (hq : α * r ^ 2 ≤ η + α * t * r) : r ≤ t + √(η / α) := by
  by_contra hc
  push Not at hc
  set q := √(η / α) with hqdef
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hq2 : q ^ 2 = η / α := Real.sq_sqrt (div_nonneg hη hα.le)
  have hηq : η = α * q ^ 2 := by rw [hq2]; field_simp
  have h1 : q < r - t := by linarith
  have h2 : q * q < r * (r - t) := by
    rcases hq0.eq_or_lt with h0 | h0
    · rw [← h0]; simp; nlinarith
    · exact mul_lt_mul'' (by linarith) h1 hq0 hq0
  nlinarith

/-- From `⟨A_x(x), x − T(x)⟩ ≤ η + αt r(x)`: `r(x) ≤ t + √(η/α)` and `reg(x) ≤ η + αt²/2`. -/
theorem bounds_core (h : m.Assm α β L) {x p : E} {η t : ℝ} (hx : x ∈ m.X)
    (hp : m.IsRetrain x p) (hη : 0 ≤ η) (ht : 0 ≤ t)
    (hfo : m.A x x (x - p) ≤ η + α * t * ‖x - p‖) :
    ‖x - p‖ ≤ t + √(η / α) ∧ m.reg x p ≤ η + α / 2 * t ^ 2 := by
  have hα := h.alpha_pos
  have hres := alpha_res_le h hx hp
  have hreg := reg_le h hx hp
  refine ⟨res_of_quad hα hη ht (hres.trans hfo), ?_⟩
  nlinarith [sq_nonneg (t - ‖x - p‖)]

/-- **`thm:perfupper`, general norm, analytic part.** An `η`-solution `x` of the variational
inequality of the damped field `F` satisfies `g(x) ≤ η + αsRD`, `r(x) ≤ sR + √(η/α)` and
`reg(x) ≤ η + αs²R²/2`. -/
theorem perfupper_of_vi (h : m.Assm α β L) {s R D η : ℝ} {c : E} (hs : 0 ≤ s)
    (hk : β * L ≤ α * (1 + s)) (hc : c ∈ m.X) (hR : ∀ x ∈ m.X, ‖x - c‖ ≤ R)
    (hD : ∀ u ∈ m.X, ∀ v ∈ m.X, ‖u - v‖ ≤ D) {x : E} (hx : x ∈ m.X)
    (hvi : ∀ u ∈ m.X, m.dfield s c x (x - u) ≤ η) :
    m.FOLE x (η + α * s * R * D) ∧ ∀ p, m.IsRetrain x p →
      ‖x - p‖ ≤ s * R + √(η / α) ∧ m.reg x p ≤ η + α / 2 * (s * R) ^ 2 := by
  have hb := dfield_bias h hs hk hc hx (hR x hx)
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR x hx)
  have hη : 0 ≤ η := by simpa using hvi x hx
  have key : ∀ u ∈ m.X, m.A x x (x - u) ≤ η + α * s * R * ‖x - u‖ := by
    intro u hu
    have e : m.A x x (x - u) = m.dfield s c x (x - u) + (m.A x x - m.dfield s c x) (x - u) := by
      simp
    have hl := dual_le (m.A x x - m.dfield s c x) (x - u)
    rw [norm_sub_rev] at hl
    have := mul_le_mul_of_nonneg_right hb (norm_nonneg (x - u))
    linarith [hvi u hu]
  refine ⟨fun u hu => ?_, fun p hp => ?_⟩
  · have := key u hu
    have := mul_le_mul_of_nonneg_left (hD x hx u hu)
      (mul_nonneg (mul_nonneg h.alpha_pos.le hs) hR0)
    linarith
  · have := key p hp.1
    exact bounds_core h hx hp hη (mul_nonneg hs hR0) (by rw [← mul_assoc]; exact this)

end Model

end Lemmata.PolyhedralPPAD.Performative
