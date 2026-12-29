module

public import Lemmata.PolyhedralPPAD.Applications.PerformativePrediction.OracleGradient
public import Lemmata.PolyhedralPPAD.Applications.PerformativePrediction.OracleRun
public import Lemmata.PolyhedralPPAD.Applications.PerformativePrediction.OracleRows

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Projection and residuals from the rational half-space input model

Only the field evaluator, rational parameter access and the half-space description
are required. The projector is built here. The interface deliberately stops at
the premises of the nonexpansive code solver.
-/

namespace Lemmata.PolyhedralPPAD.Performative.Oracle

open Superstring.BitCode Superstring.BitCode.Poly Complexity PDDec
open scoped RealInnerProductSpace
noncomputable section

variable {β : Type} {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
variable [FiniteDimensional ℝ W] {d : ℕ} {b : OrthonormalBasis (Fin d) ℝ W}
variable {rows : β → List QRow} {I : β} {X : Set W} {P F : W → W}
variable {Fc : β × ℕ × Vec → Vec} {C : β → Vec} {M L : β → Frac}

def rationalProjector (rows : β → List QRow) := projector (clearRows ∘ rows)

theorem poly_rationalProjector [Coded β] (hr : Poly rows) : Poly (rationalProjector rows) :=
  poly_projector (poly_clearRows.comp hr)

theorem rationalProjector_spec (hr : RationalDescription b (rows I) X)
    (hp : ∀ q, P q ∈ X ∧ ∀ w ∈ X, ⟪q - P q, w - P q⟫ ≤ 0) :
    Project b (rationalProjector rows) I P :=
  projector_spec (rows := clearRows ∘ rows) (I := I) (description_clearRows hr) hp

/-- The mathematical projection and its uniform program from the manuscript domain. -/
theorem exists_projector (hr : RationalDescription b (rows I) X) (hne : X.Nonempty)
    (hc : IsCompact X) (hx : Convex ℝ X) :
    ∃ P : W → W, (∀ q, P q ∈ X ∧ ∀ w ∈ X, ⟪q - P q, w - P q⟫ ≤ 0) ∧
      Project b (rationalProjector rows) I P := by
  obtain ⟨P, hp⟩ := exists_proj hne hc.isComplete hx
  exact ⟨P, hp, rationalProjector_spec hr hp⟩

def cuts (rows : β → List QRow) (Fc : β × ℕ × Vec → Vec)
    (C : β → Vec) (M L : β → Frac) :=
  residual (rationalProjector rows) (step (rationalProjector rows) Fc C M L)

theorem poly_cuts [Coded β] (hr : Poly rows) (hf : Poly Fc) (hc : Poly C)
    (hm : Poly M) (hl : Poly L) : Poly (cuts rows Fc C M L) :=
  poly_residual (poly_rationalProjector hr) (poly_step (poly_rationalProjector hr) hf hc hm hl)

/-- The integer and accuracy contracts for the nonexpansive solver, with both
projections computed from rational rows. -/
theorem cuts_spec (hr : RationalDescription b (rows I) X)
    (hp : ∀ q, P q ∈ X ∧ ∀ w ∈ X, ⟪q - P q, w - P q⟫ ≤ 0)
    (hf : Eval b Fc I X F) {c : W} (hc : Represents b (C I) c)
    {μ l : ℝ} (hm : Scalar (M I) μ) (hl : Scalar (L I) l) :
    let Gc := cuts rows Fc C M L
    let G := answer (d := d) Gc I
    let S := pstep P (vreg F μ c) l
    (∀ n m Y v, RepV Y v → RepV (Gc ((I, n, m), Y)) (G n m v)) ∧
    (∀ n m (Y : Fin d → ℤ),
      ‖toW b (fun j => (G n m Y j : ℚ) / 2 ^ m) - (toW b (fun i => (Y i : ℚ) / 2 ^ n)
          - S (P (toW b (fun i => (Y i : ℚ) / 2 ^ n))))‖ ≤ (d + 1) / 2 ^ m) := by
  unfold cuts
  exact step_spec (rationalProjector_spec hr hp) hp hf hc hm hl

end
end Lemmata.PolyhedralPPAD.Performative.Oracle
