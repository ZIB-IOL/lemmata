module

public import Lemmata.PolyhedralPPAD.Applications.PerformativePrediction.OracleUpper
public import Lemmata.PolyhedralPPAD.Applications.PerformativePrediction.Loss

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Section 10 on codes from loss-level assumptions

One algorithm takes an instance together with a unary precision. All problem
readers and the primitive evaluator are independent of this extra argument.
-/

namespace Lemmata.PolyhedralPPAD.Performative.Oracle

open Superstring.BitCode Superstring.BitCode.Poly Complexity PDDec Module
open scoped RealInnerProductSpace
noncomputable section

variable {β : Type} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
variable {d : ℕ} {b : OrthonormalBasis (Fin d) ℝ W} {I : β} {C : β → Vec}
variable {m : Model E} {c : E} {α B L s R D η : ℝ}
variable [Coded β] {a : Readers β} {Ac : β × ℕ × Vec × Vec → Vec} {lo hi : β → Frac}
variable {Ξ : Type*} [NormedAddCommGroup Ξ] [MeasurableSpace Ξ]

def Readers.precise (a : Readers β) : Readers (β × ℕ) :=
  ⟨a.rows ∘ Prod.fst, a.center ∘ Prod.fst, a.alpha ∘ Prod.fst, a.beta ∘ Prod.fst,
    a.sensitivity ∘ Prod.fst, a.radius ∘ Prod.fst⟩

theorem Readable.precise (ha : Readable a) : Readable a.precise :=
  ⟨ha.rows.comp fst, ha.center.comp fst, ha.alpha.comp fst, ha.beta.comp fst,
    ha.sensitivity.comp fst, ha.radius.comp fst⟩

omit [Coded β] [FiniteDimensional ℝ W] in
lemma Valid.precise {X : Set W} {z : W} (h : Valid b a I X z α B L R) (n : ℕ) :
    Valid b a.precise (I, n) X z α B L R :=
  ⟨h.rows, h.center, h.alpha, h.beta, h.sensitivity, h.radius⟩

def queryGradient (Ac : β × ℕ × Vec × Vec → Vec) (q : (β × ℕ) × ℕ × Vec × Vec) :=
  Ac (q.1.1, q.2)

theorem poly_queryGradient (hg : Poly Ac) : Poly (queryGradient Ac) :=
  hg.comp ((fst.comp fst).pair snd)

def generalBits (a : Readers β) (Ac : β × ℕ × Vec × Vec → Vec) (lo hi : β → Frac) :=
  general a.precise (queryGradient Ac) (fun u => (hi u.1).1.length)
    (lo ∘ Prod.fst) (hi ∘ Prod.fst) (tolerance ∘ Prod.snd)

def euclideanBits (a : Readers β) (Ac : β × ℕ × Vec × Vec → Vec) :=
  euclidean a.precise (queryGradient Ac) (fun _ => 0) (tolerance ∘ Prod.snd)

theorem poly_generalBits (ha : Readable a) (hg : Poly Ac) (hl : Poly lo) (hu : Poly hi) :
    Poly (generalBits a Ac lo hi) :=
  poly_general ha.precise (poly_queryGradient hg) (by fun_prop)
    (hl.comp fst) (hu.comp fst) (poly_tolerance.comp snd)

theorem poly_euclideanBits (ha : Readable a) (hg : Poly Ac) : Poly (euclideanBits a Ac) :=
  poly_euclidean ha.precise (poly_queryGradient hg) (by fun_prop) (poly_tolerance.comp snd)

set_option maxHeartbeats 1000000 in
/-- General-norm theorem. Absolute error is measured in the original dual norm.
The loss in chart precision is computed from the upper norm-equivalence bound. -/
theorem perfupper_encoded {lm : LossModel E Ξ} {e : E ≃L[ℝ] W} {a₀ b₀ : ℝ}
    (ha : 0 < a₀) (hab : a₀ ≤ b₀) (he : ∀ v, ‖v‖ ≤ b₀ * ‖e v‖)
    (he' : ∀ v, a₀ * ‖e v‖ ≤ ‖v‖) (h : lm.LossAssm α B L)
    (hcpt : IsCompact lm.X) (hx : c ∈ lm.X) (hR : ∀ x ∈ lm.X, ‖x - c‖ ≤ R)
    (hD : ∀ u ∈ lm.X, ∀ v ∈ lm.X, ‖u - v‖ ≤ D)
    (hr : Readable a) (hp : Poly Ac) (hlo : Poly lo) (hhi : Poly hi)
    (hv : Valid b a I (e '' lm.X) (e c) α B L R) (hg : DualExpected b Ac I e lm.toModel)
    (hl : Scalar (lo I) a₀) (hu : Scalar (hi I) b₀) (hη : 0 < η) :
    Poly (generalBits a Ac lo hi) ∧
    ∃ n : ℕ, (n : ℝ) ≤ Real.log (2 + 1 / η) / Real.log 2 + 1 ∧
      ∃ x, Represents b (generalBits a Ac lo hi (I, n)) (e x) ∧
        Guarantees lm.toModel x α (excess α B L) R η (α * excess α B L * R * D) := by
  obtain ⟨n, hn, hn'⟩ := precision_exists hη
  refine ⟨poly_generalBits hr hp hlo hhi, n, hn', ?_⟩
  have hb := ha.le.trans hab
  have hgg := expected_of_dual hg hb he hu.bound
  obtain ⟨x, hrep, hsol⟩ := general_spec (Ac := queryGradient Ac)
    (j := fun u : β × ℕ => (hi u.1).1.length) (lo := lo ∘ Prod.fst) (hi := hi ∘ Prod.fst)
    (t := tolerance ∘ Prod.snd) ha hb he he' (LossModel.assm_ofLoss h) hcpt hx hR hD
    (hv.precise n) hgg hl hu (tolerance_spec n) (by positivity)
  exact ⟨x, hrep, hsol.weaken h.alpha_pos hn⟩

set_option maxHeartbeats 1000000 in
/-- Euclidean theorem with the improved first-order gap. -/
theorem perfupper_euclidean_encoded {lm : LossModel W Ξ} {z : W}
    (h : lm.LossAssm α B L) (hcpt : IsCompact lm.X) (hx : z ∈ lm.X)
    (hR : ∀ x ∈ lm.X, ‖x - z‖ ≤ R) (hr : Readable a) (hp : Poly Ac)
    (hv : Valid b a I lm.X z α B L R)
    (hg : DualExpected b Ac I (ContinuousLinearEquiv.refl ℝ W) lm.toModel) (hη : 0 < η) :
    Poly (euclideanBits a Ac) ∧
    ∃ n : ℕ, (n : ℝ) ≤ Real.log (2 + 1 / η) / Real.log 2 + 1 ∧
      ∃ x, Represents b (euclideanBits a Ac (I, n)) x ∧
        Guarantees lm.toModel x α (excess α B L) R η (α * excess α B L * R^2 / 4) := by
  obtain ⟨n, hn, hn'⟩ := precision_exists hη
  refine ⟨poly_euclideanBits hr hp, n, hn', ?_⟩
  have hgg := expected_of_dual hg (b₀ := 1) (j := 0) zero_le_one (by simp) (by simp)
  have he : Expected b Ac I lm.toModel.X
      (gradient (ContinuousLinearEquiv.refl ℝ W) lm.toModel) 0 := by simpa using hgg
  obtain ⟨x, hrep, hsol⟩ := euclidean_spec (Ac := queryGradient Ac)
    (j := fun _ : β × ℕ => 0) (t := tolerance ∘ Prod.snd) (LossModel.assm_ofLoss h)
    hcpt hx hR (hv.precise n) he (tolerance_spec n) (by positivity)
  exact ⟨x, hrep, hsol.weaken h.alpha_pos hn⟩

end
end Lemmata.PolyhedralPPAD.Performative.Oracle
