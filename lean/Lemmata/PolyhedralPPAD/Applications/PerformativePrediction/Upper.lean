module

public import Lemmata.PolyhedralPPAD.Applications.PerformativePrediction.Euclidean
public import Lemmata.PolyhedralPPAD.Applications.PerformativePrediction.MonotoneVI

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Performative prediction: `thm:perfupper`, existence of the guaranteed point

Manuscript: Section 10, Theorem `thm:perfupper`.

Combining the damped field (`Damping.lean`), the Euclidean field (`Euclidean.lean`) and the
existence form of `lem:monotone` (`MonotoneVI.lean`):

* `perfupper_exists`: in every finite-dimensional normed space, for every `η > 0` there is
  `x ∈ X` with `g(x) ≤ η + αsRD`, `r(x) ≤ sR + √(η/α)` and `reg(x) ≤ η + αs²R²/2`, for any
  `s ≥ 0` with `βL ≤ α(1+s)`;
* `perfupper_eucl_exists`: in a finite-dimensional inner product space the first bound is
  `η + αsR²/4`, with the other two bounds unchanged and for the same point;
* `perfupper`, `perfupper_eucl`: the same with the manuscript's `s = (ρ_perf − 1)₊`.

`OracleInstance.lean` gives the polynomial-time algorithm in the rational model.
-/

namespace Lemmata.PolyhedralPPAD.Performative

namespace Model

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {m : Model E} {α β L : ℝ}

/-- **`thm:perfupper`, general norm (existence).** -/
theorem perfupper_exists [FiniteDimensional ℝ E] (h : m.Assm α β L) (hcpt : IsCompact m.X)
    {s R D η : ℝ} {c : E} (hs : 0 ≤ s) (hk : β * L ≤ α * (1 + s)) (hc : c ∈ m.X)
    (hR : ∀ x ∈ m.X, ‖x - c‖ ≤ R) (hD : ∀ u ∈ m.X, ∀ v ∈ m.X, ‖u - v‖ ≤ D) (hη : 0 < η) :
    ∃ x ∈ m.X, m.FOLE x (η + α * s * R * D) ∧ ∀ p, m.IsRetrain x p →
      ‖x - p‖ ≤ s * R + √(η / α) ∧ m.reg x p ≤ η + α / 2 * (s * R) ^ 2 := by
  have h1 : 0 < 1 + s := by linarith
  have hK : 0 ≤ β * (1 + L / (1 + s)) :=
    mul_nonneg h.beta_nonneg (by have := div_nonneg h.L_nonneg h1.le; linarith)
  obtain ⟨x, hx, hvi⟩ := exists_vi_findim hcpt h.convex hc hK
    (fun x hx y hy => by
      obtain ⟨h1, h2⟩ := dfield_mono h hs hk hc hx hy
      exact (mul_nonneg h2 (sq_nonneg _)).trans h1)
    (fun x hx y hy => dfield_lip h hs hc hx hy) hη
  exact ⟨x, hx, perfupper_of_vi h hs hk hc hR hD hx hvi⟩

/-- **`thm:perfupper`, general norm**, with the manuscript's `s = (ρ_perf − 1)₊`. -/
theorem perfupper [FiniteDimensional ℝ E] (h : m.Assm α β L) (hcpt : IsCompact m.X)
    {R D η : ℝ} {c : E} (hc : c ∈ m.X) (hR : ∀ x ∈ m.X, ‖x - c‖ ≤ R)
    (hD : ∀ u ∈ m.X, ∀ v ∈ m.X, ‖u - v‖ ≤ D) (hη : 0 < η) :
    ∃ x ∈ m.X, m.FOLE x (η + α * excess α β L * R * D) ∧ ∀ p, m.IsRetrain x p →
      ‖x - p‖ ≤ excess α β L * R + √(η / α) ∧
        m.reg x p ≤ η + α / 2 * (excess α β L * R) ^ 2 :=
  perfupper_exists h hcpt (excess_spec h.alpha_pos).1 (excess_spec h.alpha_pos).2 hc hR hD hη

end Model

namespace Model

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {m : Model E} {α β L : ℝ}

/-- **`thm:perfupper`, Euclidean improvement (existence).** -/
theorem perfupper_eucl_exists [FiniteDimensional ℝ E] (h : m.Assm α β L)
    (hcpt : IsCompact m.X) {s R η : ℝ} {c : E} (hs : 0 ≤ s) (hk : β * L ≤ α * (1 + s))
    (hc : c ∈ m.X) (hR : ∀ x ∈ m.X, ‖x - c‖ ≤ R) (hη : 0 < η) :
    ∃ x ∈ m.X, m.FOLE x (η + α * s * R ^ 2 / 4) ∧ ∀ p, m.IsRetrain x p →
      ‖x - p‖ ≤ s * R + √(η / α) ∧ m.reg x p ≤ η + α / 2 * (s * R) ^ 2 := by
  have hK : 0 ≤ β + β * L + α * s := by
    have := mul_nonneg h.beta_nonneg h.L_nonneg
    have := mul_nonneg h.alpha_pos.le hs
    linarith [h.beta_nonneg]
  obtain ⟨x, hx, hvi⟩ := exists_vi_findim hcpt h.convex hc hK
    (fun x hx y hy => efield_mono h hk hx hy) (fun x hx y hy => efield_lip h hs hx hy) hη
  exact ⟨x, hx, perfupper_eucl_of_vi h hs hR hx hvi⟩

/-- **`thm:perfupper`, Euclidean improvement**, with `s = (ρ_perf − 1)₊`. -/
theorem perfupper_eucl [FiniteDimensional ℝ E] (h : m.Assm α β L) (hcpt : IsCompact m.X)
    {R η : ℝ} {c : E} (hc : c ∈ m.X) (hR : ∀ x ∈ m.X, ‖x - c‖ ≤ R) (hη : 0 < η) :
    ∃ x ∈ m.X, m.FOLE x (η + α * excess α β L * R ^ 2 / 4) ∧ ∀ p, m.IsRetrain x p →
      ‖x - p‖ ≤ excess α β L * R + √(η / α) ∧
        m.reg x p ≤ η + α / 2 * (excess α β L * R) ^ 2 :=
  perfupper_eucl_exists h hcpt (excess_spec h.alpha_pos).1 (excess_spec h.alpha_pos).2 hc hR hη

end Model

end Lemmata.PolyhedralPPAD.Performative
