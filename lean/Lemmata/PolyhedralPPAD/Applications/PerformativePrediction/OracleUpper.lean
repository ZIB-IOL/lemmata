module

public import Lemmata.PolyhedralPPAD.Applications.PerformativePrediction.OracleSolve

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Encoded performative prediction from rational rows and expected gradients

The readers may be ordinary tuple projections or any uniform polynomial-time
input interface. They supply no solver parameters beyond the problem data.
-/

namespace Lemmata.PolyhedralPPAD.Performative.Oracle

open Superstring.BitCode Superstring.BitCode.Poly Complexity PDDec Module
open scoped RealInnerProductSpace
noncomputable section

variable {β : Type} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
variable {d : ℕ} {b : OrthonormalBasis (Fin d) ℝ W} {I : β} {C : β → Vec}
variable {m : Model E} {c : E} {α B L s R D η : ℝ}

/-- Readers for the finite data common to both norms and the retraining variant. -/
structure Readers (β : Type) where
  rows : β → List QRow
  center : β → Vec
  alpha : β → Frac
  beta : β → Frac
  sensitivity : β → Frac
  radius : β → Frac

structure Readable [Coded β] (a : Readers β) : Prop where
  rows : Poly a.rows
  center : Poly a.center
  alpha : Poly a.alpha
  beta : Poly a.beta
  sensitivity : Poly a.sensitivity
  radius : Poly a.radius

structure Valid (b : OrthonormalBasis (Fin d) ℝ W) (a : Readers β) (I : β)
    (X : Set W) (z : W) (α B L R : ℝ) : Prop where
  rows : RationalDescription b (a.rows I) X
  center : Represents b (a.center I) z
  alpha : Scalar (a.alpha I) α
  beta : Scalar (a.beta I) B
  sensitivity : Scalar (a.sensitivity I) L
  radius : Scalar (a.radius I) R

variable [Coded β] {a : Readers β} {Ac : β × ℕ × Vec × Vec → Vec} {j : β → ℕ}
variable {lo hi t : β → Frac}

def Readers.excessBits (a : Readers β) (i : β) :=
  excessC (a.alpha i) (a.beta i) (a.sensitivity i)

theorem Readable.poly_excess (h : Readable a) : Poly a.excessBits :=
  poly_excessC h.alpha h.beta h.sensitivity

omit [Coded β] [FiniteDimensional ℝ W] in
lemma Valid.excess {X : Set W} {z : W} (h : Valid b a I X z α B L R) (ha : 0 < α) :
    Scalar (a.excessBits I) (excess α B L) :=
  excessC_spec h.alpha h.beta h.sensitivity ha

def general (a : Readers β) (Ac : β × ℕ × Vec × Vec → Vec) (j : β → ℕ)
    (lo hi t : β → Frac) :=
  solve (centeredProject a.rows a.center)
    (damped (centeredGradient Ac a.center) j a.excessBits (origin a.center)) a.center t
    (fun i => above (fdiv (a.radius i) (lo i)))
    (fun i => chartK (hi i) (a.beta i) (a.sensitivity i))

def euclidean (a : Readers β) (Ac : β × ℕ × Vec × Vec → Vec) (j : β → ℕ)
    (t : β → Frac) :=
  solve (centeredProject a.rows a.center)
    (diagonal (centeredGradient Ac a.center) j a.alpha a.excessBits (origin a.center)) a.center t
    (fun i => above (a.radius i))
    (fun i => euclK (a.alpha i) (a.beta i) (a.sensitivity i) (a.excessBits i))

theorem poly_general (ha : Readable a) (hg : Poly Ac) (hj : Poly j)
    (hl : Poly lo) (hu : Poly hi) (ht : Poly t) : Poly (general a Ac j lo hi t) :=
  poly_solve (poly_centeredProject ha.rows ha.center)
    (poly_damped (poly_centeredGradient hg ha.center) hj ha.poly_excess (poly_origin ha.center))
    ha.center ht (poly_above (poly_fdiv ha.radius hl)) (poly_chartK hu ha.beta ha.sensitivity)

theorem poly_euclidean (ha : Readable a) (hg : Poly Ac) (hj : Poly j) (ht : Poly t) :
    Poly (euclidean a Ac j t) :=
  poly_solve (poly_centeredProject ha.rows ha.center)
    (poly_diagonal (poly_centeredGradient hg ha.center) hj ha.alpha ha.poly_excess
      (poly_origin ha.center)) ha.center ht (poly_above ha.radius)
    (poly_euclK ha.alpha ha.beta ha.sensitivity ha.poly_excess)

set_option maxHeartbeats 1000000 in
theorem general_spec {e : E ≃L[ℝ] W} {a₀ b₀ : ℝ} (ha : 0 < a₀) (hb : 0 ≤ b₀)
    (he : ∀ v, ‖v‖ ≤ b₀ * ‖e v‖) (he' : ∀ v, a₀ * ‖e v‖ ≤ ‖v‖)
    (h : m.Assm α B L) (hcpt : IsCompact m.X) (hx : c ∈ m.X)
    (hR : ∀ x ∈ m.X, ‖x - c‖ ≤ R) (hD : ∀ u ∈ m.X, ∀ v ∈ m.X, ‖u - v‖ ≤ D)
    (hv : Valid b a I (e '' m.X) (e c) α B L R)
    (hg : Expected b Ac I (e '' m.X) (gradient e m) (j I))
    (hl : Scalar (lo I) a₀) (hu : Scalar (hi I) b₀) (ht : Scalar (t I) η) (hη : 0 < η) :
    ∃ x, Represents b (general a Ac j lo hi t I) (e x) ∧
      Guarantees m x α (excess α B L) R η (α * excess α B L * R * D) := by
  obtain ⟨P, hP, hp⟩ := centered_projector hv.rows hv.center hx hcpt h.convex
  obtain ⟨hs, hk⟩ := excess_spec (β := B) (L := L) h.alpha_pos
  have hc : Represents b (origin a.center I) (e 0) := by rw [map_zero]; exact origin_spec hv.center
  have hf := dfield_eval (D := a.excessBits) (k := j) (C := origin a.center)
    (centered_expected hg hv.center) (centered_assm h c).convex (hv.excess h.alpha_pos)
    hc (centered_zero hx)
  unfold general
  exact solve_general ha hb he he' h hcpt hx hR hD hs hk hP hp hv.center hf ht hη
    (above_pos _) (hv.radius.div hl ha).upper (chartK_spec hu hv.beta hv.sensitivity hs)

set_option maxHeartbeats 1000000 in
theorem euclidean_spec {p : Model W} {z : W}
    (h : p.Assm α B L) (hcpt : IsCompact p.X) (hx : z ∈ p.X)
    (hR : ∀ x ∈ p.X, ‖x - z‖ ≤ R) (hv : Valid b a I p.X z α B L R)
    (hg : Expected b Ac I p.X (gradient (ContinuousLinearEquiv.refl ℝ W) p) (j I))
    (ht : Scalar (t I) η) (hη : 0 < η) :
    ∃ x, Represents b (euclidean a Ac j t I) x ∧
      Guarantees p x α (excess α B L) R η (α * excess α B L * R^2 / 4) := by
  let e := ContinuousLinearEquiv.refl ℝ W
  have hrows : RationalDescription b (a.rows I) (e '' p.X) := by simpa [e] using hv.rows
  obtain ⟨P, hP, hp⟩ := centered_projector (e := e) (m := p) (c := z) hrows hv.center hx hcpt h.convex
  have hg' : Expected b Ac I (e '' p.X) (gradient e p) (j I) := by simpa [e] using hg
  have hgc := centered_expected (C := a.center) (c := z) hg' hv.center
  simp [e] at hP hgc
  obtain ⟨hs, hk⟩ := excess_spec (β := B) (L := L) h.alpha_pos
  have hf := efield_eval (D := a.excessBits) (k := j) (A := a.alpha) (C := origin a.center)
    hgc hv.alpha (hv.excess h.alpha_pos) (origin_spec hv.center)
  unfold euclidean
  exact solve_euclidean h hcpt hx hR hs hk hP hp hv.center hf ht hη (above_pos _)
    hv.radius.upper (euclK_spec hv.alpha hv.beta hv.sensitivity (hv.excess h.alpha_pos))

end
end Lemmata.PolyhedralPPAD.Performative.Oracle
