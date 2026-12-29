module

public import Lemmata.PolyhedralPPAD.Field.Datum

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Segments with real gates, and the distance to a segment

Manuscript: Section 6, "Evaluating the field from the lookups": "the presence of a corner is
gated by its flags", "`d` is the distance from `X` to the closed segment".

`SegR` is the formula evaluated by the calculation: corner gates are real numbers `γ_P, γ_Q`
(products of saturated flags), and the corner weights are `γ · w_C`. When the gates are
`0`/`1` and agree with a `Seg`, the foot and tangent coincide (`SegR.eq_seg`); corner
directions behind a zero gate are irrelevant.

`SegR.dist` is the distance to the closed segment, `‖X − (P + clamp(⟨X − P, u⟩, 0, L) u)‖`.
`dist_le` shows that it is at most the distance to every point of the segment, and
`dist_attained` that it is attained.
-/

open scoped RealInnerProductSpace

namespace Lemmata.PolyhedralPPAD.Field

open Lemmata.PolyhedralPPAD.Logical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A segment with real corner gates. -/
structure SegR (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  P : E
  u : E
  L : ℝ
  γP : ℝ
  aP : E
  γQ : ℝ
  bQ : E

namespace SegR

variable (S : SegR E)

def Q : E := S.P + S.L • S.u

noncomputable def wP (h : ℝ) (X : E) : ℝ := S.γP * wC h X S.P
noncomputable def wQ (h : ℝ) (X : E) : ℝ := S.γQ * wC h X S.Q

noncomputable def T (h : ℝ) (X : E) : E :=
  (1 - S.wP h X - S.wQ h X) • S.u + S.wP h X • (S.aP + S.u) + S.wQ h X • (S.u + S.bQ)

noncomputable def Z (h : ℝ) (X : E) : E :=
  (1 - S.wP h X - S.wQ h X) • Z0 X S.P S.u + S.wP h X • ZC X S.P S.aP S.u +
    S.wQ h X • ZC X S.Q S.u S.bQ

/-- The parameter of the nearest point. -/
noncomputable def par (X : E) : ℝ := max 0 (min S.L ⟪X - S.P, S.u⟫)

/-- Distance to the closed segment. -/
noncomputable def dist (X : E) : ℝ := ‖X - (S.P + S.par X • S.u)‖

/-- Agreement with a `Seg` whose gates are the given `0/1` values. -/
structure Matches (S' : Seg E) : Prop where
  P : S.P = S'.P
  u : S.u = S'.u
  L : S.L = S'.L
  γP : S.γP = if S'.gP then 1 else 0
  γQ : S.γQ = if S'.gQ then 1 else 0
  aP : S'.gP = true → S.aP = S'.aP
  bQ : S'.gQ = true → S.bQ = S'.bQ

variable {S}

lemma Matches.wP {S' : Seg E} (hm : S.Matches S') (h : ℝ) (X : E) : S.wP h X = S'.wP h X := by
  unfold SegR.wP Seg.wP; rw [hm.γP, hm.P]; split_ifs <;> simp

lemma Matches.Q {S' : Seg E} (hm : S.Matches S') : S.Q = S'.Q := by
  unfold SegR.Q Seg.Q; rw [hm.P, hm.L, hm.u]

lemma Matches.wQ {S' : Seg E} (hm : S.Matches S') (h : ℝ) (X : E) : S.wQ h X = S'.wQ h X := by
  unfold SegR.wQ Seg.wQ; rw [hm.γQ, hm.Q]; split_ifs <;> simp

lemma Matches.T {S' : Seg E} (hm : S.Matches S') (h : ℝ) (X : E) : S.T h X = S'.T h X := by
  unfold SegR.T Seg.T
  rw [hm.wP, hm.wQ, hm.u]
  have hP : S'.wP h X • (S.aP + S'.u) = S'.wP h X • (S'.aP + S'.u) := by
    by_cases hg : S'.gP
    · rw [hm.aP hg]
    · simp [Seg.wP, hg]
  have hQ : S'.wQ h X • (S'.u + S.bQ) = S'.wQ h X • (S'.u + S'.bQ) := by
    by_cases hg : S'.gQ
    · rw [hm.bQ hg]
    · simp [Seg.wQ, hg]
  rw [hP, hQ]

lemma Matches.Z {S' : Seg E} (hm : S.Matches S') (h : ℝ) (X : E) : S.Z h X = S'.Z h X := by
  unfold SegR.Z Seg.Z
  rw [hm.wP, hm.wQ, hm.u, hm.P, hm.Q]
  have hP : S'.wP h X • ZC X S'.P S.aP S'.u = S'.wP h X • ZC X S'.P S'.aP S'.u := by
    by_cases hg : S'.gP
    · rw [hm.aP hg]
    · simp [Seg.wP, hg]
  have hQ : S'.wQ h X • ZC X S'.Q S'.u S.bQ = S'.wQ h X • ZC X S'.Q S'.u S'.bQ := by
    by_cases hg : S'.gQ
    · rw [hm.bQ hg]
    · simp [Seg.wQ, hg]
  rw [hP, hQ]

lemma Matches.dist {S' : Seg E} (hm : S.Matches S') (X : E) :
    S.dist X = ‖X - (S'.P + (max 0 (min S'.L ⟪X - S'.P, S'.u⟫)) • S'.u)‖ := by
  unfold SegR.dist SegR.par; rw [hm.P, hm.L, hm.u]

end SegR

/-- The distance to a closed segment is at most the distance to each of its points. -/
lemma seg_dist_le {X P u : E} (hu : ‖u‖ = 1) {L s : ℝ} (hL : 0 ≤ L) (hs0 : 0 ≤ s) (hsL : s ≤ L) :
    ‖X - (P + (max 0 (min L ⟪X - P, u⟫)) • u)‖ ≤ ‖X - (P + s • u)‖ := by
  have hu2 := inner_self_one hu
  set α := ⟪X - P, u⟫
  set c := max 0 (min L α)
  have key : ∀ r : ℝ, ‖X - (P + r • u)‖ ^ 2 = ‖X - P‖ ^ 2 - 2 * r * α + r ^ 2 := by
    intro r
    rw [show X - (P + r • u) = (X - P) - r • u by abel, @norm_sub_sq_real, real_inner_smul_right,
      norm_smul, hu, Real.norm_eq_abs, mul_one, sq_abs]; ring
  have : ‖X - (P + c • u)‖ ^ 2 ≤ ‖X - (P + s • u)‖ ^ 2 := by
    rw [key, key]
    -- `(s − α)² ≥ (c − α)²` for `s ∈ [0, L]`
    have hc : (c - α) ^ 2 ≤ (s - α) ^ 2 := by
      simp only [c]
      rcases le_total α 0 with ha | ha
      · rw [min_eq_right (by linarith), max_eq_left ha]; nlinarith
      · rcases le_total α L with ha' | ha'
        · rw [min_eq_right ha', max_eq_right ha]; nlinarith
        · rw [min_eq_left ha', max_eq_right hL]; nlinarith
    nlinarith
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 this

lemma seg_par_mem {L α : ℝ} (hL : 0 ≤ L) : 0 ≤ max 0 (min L α) ∧ max 0 (min L α) ≤ L :=
  ⟨le_max_left _ _, max_le hL (min_le_left _ _)⟩

end Lemmata.PolyhedralPPAD.Field
