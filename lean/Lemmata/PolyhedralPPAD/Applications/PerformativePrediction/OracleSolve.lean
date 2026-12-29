module

public import Lemmata.PolyhedralPPAD.Applications.PerformativePrediction.OracleParams
public import Lemmata.PolyhedralPPAD.Applications.PerformativePrediction.OracleCenter

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# From a centered field evaluator to a projected answer

Both uses of the projector inside the cut, the field norm bound and the final
projection are included in the cost. The field-specific hypotheses are discharged
by the expected-gradient adapters.
-/

namespace Lemmata.PolyhedralPPAD.Performative.Oracle

open Superstring.BitCode Superstring.BitCode.Poly Complexity PDDec Module
open scoped RealInnerProductSpace
noncomputable section

variable {β : Type} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
variable {d : ℕ} {b : OrthonormalBasis (Fin d) ℝ W} {I : β} {C : β → Vec}
variable {m : Model E} {c : E} {α B L s R D η : ℝ}
variable [Coded β]
variable {Pc : β × Vec → Vec} {Fc : β × ℕ × Vec → Vec}
variable {t : β → Frac} {r k : β → List Bool}

def scheduled (Pc : β × Vec → Vec) (Fc : β × ℕ × Vec → Vec) (C : β → Vec)
    (t : β → Frac) (r k : β → List Bool) :=
  residual Pc (step Pc Fc (origin C) (fun i => regC (t i) (r i))
    (fun i => stepC (t i) (r i) (k i)))

def runMono (Pc : β × Vec → Vec) (Fc : β × ℕ × Vec → Vec) (C : β → Vec)
    (t : β → Frac) (r k : β → List Bool) (i : β) :=
  monoC (scheduled Pc Fc C t r k)
    (i, 0, zeros C i, (t i).1, (t i).2, r i, k i, boundAt Fc (origin C) i)

def solve (Pc : β × Vec → Vec) (Fc : β × ℕ × Vec → Vec) (C : β → Vec)
    (t : β → Frac) (r k : β → List Bool) :=
  restore Pc C (runMono Pc Fc C t r k)

theorem poly_scheduled (hp : Poly Pc) (hf : Poly Fc) (hc : Poly C) (ht : Poly t)
    (hr : Poly r) (hk : Poly k) : Poly (scheduled Pc Fc C t r k) :=
  poly_residual hp (poly_step hp hf (poly_origin hc) (poly_regC ht hr) (poly_stepC ht hr hk))

theorem poly_solve (hp : Poly Pc) (hf : Poly Fc) (hc : Poly C) (ht : Poly t)
    (hr : Poly r) (hk : Poly k) : Poly (solve Pc Fc C t r k) := by
  refine poly_restore hp hc ?_
  unfold runMono
  have hz := poly_zeros hc
  have hb := poly_boundAt hf (poly_origin hc)
  exact (poly_monoC (poly_scheduled hp hf hc ht hr hk)).comp (by fun_prop)

variable {P F : W → W} {X : Set W}

omit [Coded β] [FiniteDimensional ℝ W] in
lemma scheduled_spec {x : W} (hp : Project b Pc I P)
    (hP : ∀ a, P a ∈ X ∧ ∀ w ∈ X, ⟪a - P a, w - P a⟫ ≤ 0)
    (hf : Eval b Fc I X F) (hc : Represents b (C I) x)
    (ht : Scalar (t I) η) (hη : 0 < η) (r k : β → List Bool) :
    let Gc := scheduled Pc Fc C t r k
    let G := answer (d := d) Gc I
    let S := pstep P (vreg F (monoMu η (bv (r I))) 0) (monoStep η (bv (r I)) (bv (k I)))
    (∀ n m Y v, RepV Y v → RepV (Gc ((I, n, m), Y)) (G n m v)) ∧
    (∀ n m (Y : Fin d → ℤ),
      ‖toW b (fun j => (G n m Y j : ℚ) / 2 ^ m) - (toW b (fun i => (Y i : ℚ) / 2 ^ n)
          - S (P (toW b (fun i => (Y i : ℚ) / 2 ^ n))))‖ ≤ (d + 1) / 2 ^ m) :=
  step_spec (M := fun i => regC (t i) (r i)) (L := fun i => stepC (t i) (r i) (k i))
    hp hP hf (origin_spec hc) (regC_spec ht _) (stepC_spec ht hη _ _)

set_option maxHeartbeats 1000000 in
theorem solve_general {e : E ≃L[ℝ] W} {a₀ b₀ : ℝ} (ha : 0 < a₀) (hb : 0 ≤ b₀)
    (he : ∀ v, ‖v‖ ≤ b₀ * ‖e v‖) (he' : ∀ v, a₀ * ‖e v‖ ≤ ‖v‖)
    (h : m.Assm α B L) (hcpt : IsCompact m.X) (hx : c ∈ m.X)
    (hR : ∀ x ∈ m.X, ‖x - c‖ ≤ R) (hD : ∀ u ∈ m.X, ∀ v ∈ m.X, ‖u - v‖ ≤ D)
    (hs : 0 ≤ s) (hk : B * L ≤ α * (1 + s))
    (hP : ∀ a, P a ∈ e '' (centered m c).X ∧
        ∀ w ∈ e '' (centered m c).X, ⟪a - P a, w - P a⟫ ≤ 0)
    (hp : Project b Pc I P) (hc : Represents b (C I) (e c))
    (hf : Eval b Fc I (e '' (centered m c).X) (repField e ((centered m c).dfield s 0)))
    (ht : Scalar (t I) η) (hη : 0 < η) (hr : 0 < bv (r I)) (hr' : R / a₀ ≤ bv (r I))
    (hK : b₀ ^ 2 * (B * (1 + L / (1 + s))) ≤ bv (k I)) :
    ∃ x, Represents b (solve Pc Fc C t r k I) (e x) ∧ Guarantees m x α s R η (α*s*R*D) := by
  have ha' := h.alpha_pos
  by_cases hd : d = 0
  · have hR' := (norm_nonneg _).trans (hR c hx)
    have hD' := (norm_nonneg _).trans (hD c hx c hx)
    exact ⟨c, restore_zero hc hd, trivial_guarantees b hd e hx ha' hs hR' hη (by positivity)⟩
  have hcard : d = finrank ℝ W := by simpa using (Module.finrank_eq_card_basis b.toBasis).symm
  have hdim := Nat.pos_of_ne_zero hd
  have h0 := centered_zero hx
  have hz : (0 : W) ∈ e '' (centered m c).X := ⟨0, h0, map_zero e⟩
  have hH := boundAt_spec hf (origin_spec hc) hz
  simp only [repField, map_zero] at hH
  obtain ⟨hg, hacc⟩ := scheduled_spec hp hP hf hc ht hη r k
  rw [ht.2, ← map_zero e] at hacc
  have he0 : e 0 = toW b (fun _ => ((0 : ℤ) : ℚ) / 2 ^ (0 : ℕ)) := by simp [toW]
  obtain ⟨Y, hy, hx'⟩ := Model.perfupper_code b (hcard ▸ hdim) hcard e ha hb he he'
    (centered_assm h c) (centered_compact hcpt c) hP hs hk (scheduled Pc Fc C t r k) I 0
    (zeros_spec hc) he0 h0 (centered_radius hR) (centered_diam hD c)
    (ht.npos hη) ht.1 hr hr' hK hH hg hacc
  let w := P (grid b (runMono Pc Fc C t r k I).1 Y)
  have hrep := restore_rep (raw := runMono Pc Fc C t r k) hp hc hdim hy
  refine ⟨e.symm w + c, ?_, ?_⟩
  · rw [map_add, ContinuousLinearEquiv.apply_symm_apply]; exact hrep
  · rw [ht.2]; exact Guarantees.restore (x := e.symm w) hx'

set_option maxHeartbeats 1000000 in
theorem solve_euclidean {p : Model W} {z : W}
    (h : p.Assm α B L) (hcpt : IsCompact p.X) (hx : z ∈ p.X)
    (hR : ∀ x ∈ p.X, ‖x - z‖ ≤ R) (hs : 0 ≤ s) (hk : B * L ≤ α * (1 + s))
    (hP : ∀ a, P a ∈ (centered p z).X ∧
        ∀ w ∈ (centered p z).X, ⟪a - P a, w - P a⟫ ≤ 0)
    (hp : Project b Pc I P) (hc : Represents b (C I) z)
    (hf : Eval b Fc I (centered p z).X
      (repField (ContinuousLinearEquiv.refl ℝ W) ((centered p z).efield α s 0)))
    (ht : Scalar (t I) η) (hη : 0 < η) (hr : 0 < bv (r I)) (hr' : R ≤ bv (r I))
    (hK : B + B * L + α * s ≤ bv (k I)) :
    ∃ x, Represents b (solve Pc Fc C t r k I) x ∧ Guarantees p x α s R η (α*s*R^2/4) := by
  have ha' := h.alpha_pos
  by_cases hd : d = 0
  · have hR' := (norm_nonneg _).trans (hR z hx)
    exact ⟨z, restore_zero hc hd, trivial_guarantees b hd (ContinuousLinearEquiv.refl ℝ W)
      hx ha' hs hR' hη (by positivity)⟩
  have hcard : d = finrank ℝ W := by simpa using (Module.finrank_eq_card_basis b.toBasis).symm
  have hdim := Nat.pos_of_ne_zero hd
  have h0 := centered_zero hx
  have hH := boundAt_spec hf (origin_spec hc) h0
  simp only [repField, map_zero] at hH
  obtain ⟨hg, hacc⟩ := scheduled_spec hp hP hf hc ht hη r k
  rw [ht.2] at hacc
  have he0 : (0 : W) = toW b (fun _ => ((0 : ℤ) : ℚ) / 2 ^ (0 : ℕ)) := by simp [toW]
  obtain ⟨Y, hy, hx'⟩ := Model.perfupper_eucl_code b (hcard ▸ hdim) hcard
    (centered_assm h z) (centered_compact hcpt z) hP hs hk (scheduled Pc Fc C t r k) I 0
    (zeros_spec hc) he0 h0 (centered_radius hR) (ht.npos hη) ht.1 hr hr' hK hH hg hacc
  let w := P (grid b (runMono Pc Fc C t r k I).1 Y)
  refine ⟨w + z, restore_rep (raw := runMono Pc Fc C t r k) hp hc hdim hy, ?_⟩
  rw [ht.2]; exact Guarantees.restore (x := w) hx'

end
end Lemmata.PolyhedralPPAD.Performative.Oracle
