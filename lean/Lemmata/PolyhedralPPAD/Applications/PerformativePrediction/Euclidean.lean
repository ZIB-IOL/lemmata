module

public import Lemmata.PolyhedralPPAD.Applications.PerformativePrediction.Damping

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Performative prediction: the Euclidean improvement

Manuscript: Section 10, last two sentences of the proof of `thm:perfupper`.

In a real inner product space the field is `F(x) = A_x(x) + αs⟨x − c, ·⟩` (`efield`).

* `efield_mono`: `F` is monotone, because the unmodified field `x ↦ A_x(x)` has monotonicity
  deficit at most `βL − α ≤ αs`;
* `efield_lip`: `‖F(x) − F(y)‖ ≤ (β + βL + αs)‖x − y‖`;
* `inner_quarter`: `⟨x − c, u − x⟩ ≤ ‖u − c‖²/4` (from
  `⟨x−c, u−x⟩ = ¼‖u−c‖² − ‖x − (u+c)/2‖²`);
* `perfupper_eucl_of_vi`: an `η`-solution of the variational inequality of `F` satisfies
  `g(x) ≤ η + αsR²/4` and, for the same point, the other two bounds of `thm:perfupper`.
-/

namespace Lemmata.PolyhedralPPAD.Performative

open Set
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `⟨a, b − a⟩ ≤ ‖b‖²/4`. -/
lemma inner_quarter (a b : E) : ⟪a, b - a⟫ ≤ ‖b‖ ^ 2 / 4 := by
  have h := sq_nonneg ‖a - (1 / 2 : ℝ) • b‖
  rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg (by norm_num)] at h
  rw [inner_sub_right, real_inner_self_eq_norm_sq]
  nlinarith

namespace Model

variable {m : Model E} {α β L : ℝ}

/-- The Euclidean field `F(x) = A_x(x) + αs⟨x − c, ·⟩`. -/
noncomputable def efield (m : Model E) (α s : ℝ) (c x : E) : E →L[ℝ] ℝ :=
  m.A x x + (α * s) • innerSL ℝ (x - c)

/-- The Euclidean field is monotone. -/
theorem efield_mono (h : m.Assm α β L) {s : ℝ} (hk : β * L ≤ α * (1 + s))
    {c x y : E} (hx : x ∈ m.X) (hy : y ∈ m.X) :
    0 ≤ (m.efield α s c x - m.efield α s c y) (x - y) := by
  have hm := smono h hx hx hy
  have hf := h.flip x hx y hy y hy
  have hl := dual_ge (m.A x y - m.A y y) (x - y)
  have e : m.efield α s c x - m.efield α s c y = (m.A x x - m.A x y) + (m.A x y - m.A y y)
      + (α * s) • innerSL ℝ (x - y) := by
    unfold efield
    simp only [map_sub, smul_sub]; abel
  rw [e]
  simp only [add_apply, smul_apply, innerSL_apply_apply, smul_eq_mul,
    real_inner_self_eq_norm_sq]
  have := mul_le_mul_of_nonneg_right hf (norm_nonneg (x - y))
  nlinarith [sq_nonneg ‖x - y‖]

/-- The Euclidean field is `(β + βL + αs)`-Lipschitz. -/
theorem efield_lip (h : m.Assm α β L) {s : ℝ} (hs : 0 ≤ s) {c x y : E} (hx : x ∈ m.X)
    (hy : y ∈ m.X) :
    ‖m.efield α s c x - m.efield α s c y‖ ≤ (β + β * L + α * s) * ‖x - y‖ := by
  have hf := h.flip x hx y hy y hy
  have hg := h.glip x hx x hx y hy
  have e : m.efield α s c x - m.efield α s c y = (m.A x x - m.A x y) + (m.A x y - m.A y y)
      + (α * s) • innerSL ℝ (x - y) := by
    unfold efield
    simp only [map_sub, smul_sub]; abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have h3 : ‖(α * s) • innerSL ℝ (x - y)‖ ≤ α * s * ‖x - y‖ := by
    rw [norm_smul, innerSL_apply_norm, Real.norm_of_nonneg (mul_nonneg h.alpha_pos.le hs)]
  have := norm_add_le (m.A x x - m.A x y) (m.A x y - m.A y y)
  nlinarith

/-- **`thm:perfupper`, Euclidean improvement, analytic part.** An `η`-solution `x` of the
variational inequality of the Euclidean field satisfies `g(x) ≤ η + αsR²/4`,
`r(x) ≤ sR + √(η/α)` and `reg(x) ≤ η + αs²R²/2`. -/
theorem perfupper_eucl_of_vi (h : m.Assm α β L) {s R η : ℝ} {c : E} (hs : 0 ≤ s)
    (hR : ∀ x ∈ m.X, ‖x - c‖ ≤ R) {x : E} (hx : x ∈ m.X)
    (hvi : ∀ u ∈ m.X, m.efield α s c x (x - u) ≤ η) :
    m.FOLE x (η + α * s * R ^ 2 / 4) ∧ ∀ p, m.IsRetrain x p →
      ‖x - p‖ ≤ s * R + √(η / α) ∧ m.reg x p ≤ η + α / 2 * (s * R) ^ 2 := by
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR x hx)
  have has : 0 ≤ α * s := mul_nonneg h.alpha_pos.le hs
  have hη : 0 ≤ η := by simpa using hvi x hx
  have key : ∀ u ∈ m.X, m.A x x (x - u) ≤ η + α * s * ⟪x - c, u - x⟫ := by
    intro u hu
    have := hvi u hu
    unfold efield at this
    simp only [add_apply, smul_apply, innerSL_apply_apply,
      smul_eq_mul] at this
    have e : ⟪x - c, u - x⟫ = -⟪x - c, x - u⟫ := by
      rw [← inner_neg_right, neg_sub]
    rw [e]; linarith
  refine ⟨fun u hu => ?_, fun p hp => ?_⟩
  · have hq := inner_quarter (x - c) (u - c)
    rw [show u - c - (x - c) = u - x by abel] at hq
    have hu2 : ‖u - c‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hR u hu) 2
    have := key u hu
    have := mul_le_mul_of_nonneg_left hq has
    nlinarith
  · have hi := real_inner_le_norm (x - c) (p - x)
    rw [norm_sub_rev p x] at hi
    have := mul_le_mul_of_nonneg_left
      (hi.trans (mul_le_mul_of_nonneg_right (hR x hx) (norm_nonneg _))) has
    refine bounds_core h hx hp hη (mul_nonneg hs hR0) ?_
    have := key p hp.1
    nlinarith

end Model

end Lemmata.PolyhedralPPAD.Performative
