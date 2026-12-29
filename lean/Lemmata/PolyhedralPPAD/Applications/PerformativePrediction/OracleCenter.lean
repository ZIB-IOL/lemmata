module

public import Lemmata.PolyhedralPPAD.Applications.PerformativePrediction.OracleModel

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Rational centers for the dyadic code solvers

Translate the domain and both arguments of the frozen risk. A query is translated
back before projection or evaluation. No dyadic point in the original polytope
is required, even when it has empty interior.
-/

namespace Lemmata.PolyhedralPPAD.Performative.Oracle

open Superstring.BitCode Superstring.BitCode.Poly Complexity PDDec Module
open scoped RealInnerProductSpace
noncomputable section

variable {β : Type} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
variable {d : ℕ} {b : OrthonormalBasis (Fin d) ℝ W} {I : β} {C : β → Vec}
variable {m : Model E} {c : E} {α B L s R D η : ℝ}

def centered (m : Model E) (c : E) : Model E where
  X := {x | x + c ∈ m.X}
  R x u := m.R (x + c) (u + c)
  A x u := m.A (x + c) (u + c)

theorem centered_assm (h : m.Assm α B L) (c : E) : (centered m c).Assm α B L := by
  refine ⟨h.alpha_pos, h.beta_nonneg, h.L_nonneg, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy a b ha hb hab
    change a • x + b • y + c ∈ m.X
    have hh := h.convex (x := x + c) hx (y := y + c) hy ha hb hab
    rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul] at hh
    exact hh
  · intro x hx u hu
    have ht : HasFDerivWithinAt (fun v => v + c) (ContinuousLinearMap.id ℝ E)
        (centered m c).X u := (hasFDerivAt_id (𝕜 := ℝ) u).add_const c |>.hasFDerivWithinAt
    exact (h.grad (x+c) hx (u+c) hu).comp u ht (fun _ hw => hw)
  · intro x hx u hu v hv
    simpa only [centered, add_sub_add_right_eq_sub] using h.scvx (x+c) hx (u+c) hu (v+c) hv
  · intro x hx u hu v hv
    simpa only [centered, add_sub_add_right_eq_sub] using h.glip (x+c) hx (u+c) hu (v+c) hv
  · intro x hx y hy u hu
    simpa only [centered, add_sub_add_right_eq_sub] using h.flip (x+c) hx (y+c) hy (u+c) hu

lemma centered_compact (h : IsCompact m.X) (c : E) : IsCompact (centered m c).X := by
  have he : (centered m c).X = (fun x => x - c) '' m.X := by
    ext x
    exact ⟨fun hx => ⟨x+c, hx, add_sub_cancel_right _ _⟩, by
      rintro ⟨y, hy, rfl⟩; simpa [centered] using hy⟩
  rw [he]; exact h.image (by fun_prop)

lemma centered_zero (h : c ∈ m.X) : 0 ∈ (centered m c).X := by simpa [centered] using h

lemma centered_radius (h : ∀ x ∈ m.X, ‖x - c‖ ≤ R) :
    ∀ x ∈ (centered m c).X, ‖x - 0‖ ≤ R := by
  intro x hx; simpa using h (x+c) hx

lemma centered_diam (h : ∀ x ∈ m.X, ∀ y ∈ m.X, ‖x - y‖ ≤ D) (c : E) :
    ∀ x ∈ (centered m c).X, ∀ y ∈ (centered m c).X, ‖x - y‖ ≤ D := by
  intro x hx y hy; simpa using h (x+c) hx (y+c) hy

/-- All three conclusions for the same point. The bias term depends on the norm. -/
def Guarantees (m : Model E) (x : E) (α s R η bias : ℝ) : Prop :=
  x ∈ m.X ∧ m.FOLE x (η + bias) ∧ ∀ p, m.IsRetrain x p →
    ‖x - p‖ ≤ s * R + √(η / α) ∧ m.reg x p ≤ η + α / 2 * (s * R) ^ 2

lemma Guarantees.restore {x : E} {δ : ℝ}
    (h : Guarantees (centered m c) x α s R η δ) : Guarantees m (x+c) α s R η δ := by
  refine ⟨h.1, ?_, ?_⟩
  · intro u hu
    have h' := h.2.1 (u-c) (by simpa [centered] using hu)
    rw [show x - (u-c) = x+c-u by abel] at h'
    exact h'
  · intro p hp
    have ht : (centered m c).IsRetrain x (p-c) := by
      refine ⟨by simpa [centered] using hp.1, ?_⟩
      intro v hv
      simpa [centered] using hp.2 (show v+c ∈ m.X from hv)
    have h' := h.2.2 _ ht
    rw [show x - (p-c) = x+c-p by abel] at h'
    simpa [Model.reg, centered] using h'

lemma Guarantees.weaken {x : E} {δ η' : ℝ} (h : Guarantees m x α s R η δ)
    (ha : 0 < α) (he : η ≤ η') : Guarantees m x α s R η' δ := by
  refine ⟨h.1, fun u hu => (h.2.1 u hu).trans (by gcongr), fun p hp => ?_⟩
  obtain ⟨hr, hg⟩ := h.2.2 p hp
  exact ⟨hr.trans (by gcongr), hg.trans (by gcongr)⟩

def centeredProject (rows : β → List QRow) (C : β → Vec) (q : β × Vec) : Vec :=
  minus (rationalProjector rows (q.1, plus q.2 (C q.1))) (C q.1)

def centeredGradient (Ac : β × ℕ × Vec × Vec → Vec) (C : β → Vec)
    (q : β × ℕ × Vec × Vec) : Vec :=
  Ac (q.1, q.2.1, plus q.2.2.1 (C q.1), plus q.2.2.2 (C q.1))

variable {rows : β → List QRow} {Ac : β × ℕ × Vec × Vec → Vec} {e : E ≃L[ℝ] W}

theorem poly_centeredProject [Coded β] (hr : Poly rows) (hc : Poly C) :
    Poly (centeredProject rows C) := by
  have := poly_rationalProjector hr
  unfold centeredProject; fun_prop

theorem poly_centeredGradient [Coded β] (ha : Poly Ac) (hc : Poly C) :
    Poly (centeredGradient Ac C) := by unfold centeredGradient; fun_prop

theorem centered_projector (hr : RationalDescription b (rows I) (e '' m.X))
    (hc : Represents b (C I) (e c)) (hx : c ∈ m.X) (hcpt : IsCompact m.X) (hv : Convex ℝ m.X) :
    ∃ P : W → W, (∀ a, P a ∈ e '' (centered m c).X ∧
        ∀ w ∈ e '' (centered m c).X, ⟪a - P a, w - P a⟫ ≤ 0) ∧
      Project b (centeredProject rows C) I P := by
  obtain ⟨P, hp, hpc⟩ := exists_projector hr ⟨e c, c, hx, rfl⟩
    (hcpt.image e.continuous) (hv.linear_image e.toLinearMap)
  refine ⟨fun q => P (q + e c) - e c, ?_, fun u x hu => (hpc _ _ (hu.add hc)).sub hc⟩
  intro a
  obtain ⟨⟨x, hxx, he⟩, hvi⟩ := hp (a + e c)
  constructor
  · exact ⟨x-c, by simpa [centered] using hxx, by rw [map_sub, he]⟩
  · rintro _ ⟨w, hw, rfl⟩
    have hh := hvi (e (w+c)) ⟨w+c, hw, rfl⟩
    rw [map_add] at hh
    simpa only [sub_sub_eq_add_sub] using hh

theorem centered_expected {j : ℕ} (h : Expected b Ac I (e '' m.X) (gradient e m) j)
    (hc : Represents b (C I) (e c)) :
    Expected b (centeredGradient Ac C) I (e '' (centered m c).X) (gradient e (centered m c)) j := by
  rintro t u v _ _ hu hv ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
  have hh := h t _ _ _ _ (hu.add hc) (hv.add hc) ⟨x+c, hx, map_add ..⟩ ⟨y+c, hy, map_add ..⟩
  simpa [centeredGradient, gradient, centered] using hh

def origin (C : β → Vec) (i : β) := minus (C i) (C i)
def zeros (C : β → Vec) (i : β) := roundDown 0 (origin C i)

theorem poly_origin [Coded β] (hc : Poly C) : Poly (origin C) := poly_minus hc hc
theorem poly_zeros [Coded β] (hc : Poly C) : Poly (zeros C) :=
  poly_roundDown (by fun_prop) (poly_origin hc)

omit [FiniteDimensional ℝ W]

lemma origin_spec {x : W} (hc : Represents b (C I) x) : Represents b (origin C I) 0 := by
  simpa only [origin, sub_self] using hc.sub hc

lemma zeros_spec {x : W} (hc : Represents b (C I) x) : RepV (zeros C I) (fun _ : Fin d => 0) := by
  simpa [zeros] using roundDown_rep (origin_spec hc) 0

lemma grid_zero (b : OrthonormalBasis (Fin d) ℝ W) :
    (0 : W) = toW b (fun _ => (0 : ℚ) / 2 ^ (0 : ℕ)) := by simp [toW]

/-- Finish with an exact projection and translate back. The empty chart has one point. -/
def restore (Pc : β × Vec → Vec) (C : β → Vec) (raw : β → ℕ × List Word) (i : β) : Vec :=
  if decide ((C i).1.length = 0) then C i else plus (output Pc (i, raw i)) (C i)

variable {Pc : β × Vec → Vec} {raw : β → ℕ × List Word} {P : W → W}

theorem poly_restore [Coded β] (hp : Poly Pc) (hc : Poly C) (hr : Poly raw) :
    Poly (restore Pc C raw) := by
  have := poly_output hp
  unfold restore; fun_prop

lemma restore_rep {x : W} (hp : Project b Pc I P) (hc : Represents b (C I) x) (hd : 0 < d)
    {Y : Fin d → ℤ} (hy : RepV (raw I).2 Y) :
    Represents b (restore Pc C raw I) (P (grid b (raw I).1 Y) + x) := by
  have hne : (C I).1.length ≠ 0 := by rw [hc.len]; omega
  unfold restore
  simp only [hne, decide_false, Bool.false_eq_true, ↓reduceIte]
  exact (output_rep hp hy (raw I).1).add hc

lemma restore_zero {x : W} (hc : Represents b (C I) x) (hd : d = 0) :
    Represents b (restore Pc C raw I) x := by
  simpa only [restore, hc.len, hd, decide_true, ↓reduceIte] using hc

lemma trivial_chart (b : OrthonormalBasis (Fin d) ℝ W) (hd : d = 0) (e : E ≃L[ℝ] W)
    (x y : E) : x = y := by
  apply e.injective
  apply b.repr.injective
  ext i
  have := i.isLt
  omega

lemma trivial_guarantees (b : OrthonormalBasis (Fin d) ℝ W) (hd : d = 0) (e : E ≃L[ℝ] W)
    (hc : c ∈ m.X) (ha : 0 < α) (hs : 0 ≤ s) (hr : 0 ≤ R) (ht : 0 < η) {δ : ℝ} (hb : 0 ≤ δ) :
    Guarantees m c α s R η δ := by
  refine ⟨hc, fun u _ => ?_, fun p _ => ?_⟩
  · rw [trivial_chart b hd e u c, sub_self, map_zero]; positivity
  · rw [trivial_chart b hd e p c, Model.reg, sub_self, norm_zero, sub_self]
    constructor <;> positivity

end
end Lemmata.PolyhedralPPAD.Performative.Oracle
