module

public import Lemmata.MinimumSOSBasis.Definitions

@[expose] public section

open Finset Finsupp
open scoped BigOperators Matrix
noncomputable section
namespace Lemmata.MinimumSOSBasis

lemma symmetric {n : ℕ} {Q : Gram n} (hQ : Q.PosSemidef) (a b : Basis n) :
    Q a b = Q b a := by
  have h := congr_fun (congr_fun hQ.isHermitian.eq b) a
  simpa using h

/-- A zero diagonal entry of a PSD matrix kills the entire row. -/
theorem zero_row {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : Matrix ι ι ℝ} (hQ : Q.PosSemidef) (a : ι) (ha : Q a a = 0) :
    ∀ b, Q b a = 0 := by
  have h := hQ.dotProduct_mulVec_zero_iff (x := Pi.single a 1)
  have hx : star (Pi.single a (1 : ℝ)) ⬝ᵥ (Q *ᵥ Pi.single a 1) = 0 := by
    simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using ha
  have hz := h.mp hx
  intro b
  simpa [Matrix.mulVec, Pi.single_apply] using congr_fun hz b

end Lemmata.MinimumSOSBasis
