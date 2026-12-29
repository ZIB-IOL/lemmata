module

public import Lemmata.PolyhedralPPAD.Logical.Ramp
public import Mathlib.Analysis.InnerProductSpace.Basic

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Projection at a corner

Manuscript: Section 6, "Projection at a corner".

A segment `[P, P + L u]` with unit direction `u` may carry a corner at its start, with
incoming unit direction `aP ⊥ u`, and a corner at its end, with outgoing unit direction
`bQ ⊥ u`. For a point `X` the formula is

  `w_C = clip₀₁(2 − ‖X − C‖/h)`, `z = ⟨X − C, a + b⟩`, `Z_C = C + min(z,0) a + max(z,0) b`,
  `T = (1 − w_P − w_Q) u + w_P (aP + u) + w_Q (u + bQ)`,
  `Z = (1 − w_P − w_Q) Z₀ + w_P Z_P + w_Q Z_Q`,  `Z₀ = P + ⟨X − P, u⟩ u`.

`seg_proj` holds when `X` is within `4τ` of the segment, `h = 100τ`, `L ≥ 1 > 4h`, and every
endpoint without a corner is not overshot by the projection. Its conclusions:
`⟨X − Z, T⟩ = 0`, `1 ≤ ‖T‖² ≤ 2`, and `Z` lies on the segment or within `2h` of a corner on
the adjacent segment. Within `h` of a corner, `(Z, T)` is the corner formula, which does not
depend on the segment (`seg_corner_P`, `seg_corner_Q`).
-/

open scoped RealInnerProductSpace

namespace Lemmata.PolyhedralPPAD.Field

open Lemmata.PolyhedralPPAD.Logical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Corner weight. -/
noncomputable def wC (h : ℝ) (X C : E) : ℝ := clip01 (2 - ‖X - C‖ / h)

/-- Corner foot. -/
noncomputable def ZC (X C a b : E) : E :=
  C + min ⟪X - C, a + b⟫ 0 • a + max ⟪X - C, a + b⟫ 0 • b

/-- Projection onto the supporting line. -/
noncomputable def Z0 (X P u : E) : E := P + ⟪X - P, u⟫ • u

/-- A segment with optional corners. -/
structure Seg (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  P : E
  u : E
  L : ℝ
  gP : Bool
  aP : E
  gQ : Bool
  bQ : E

namespace Seg

variable (S : Seg E)

def Q : E := S.P + S.L • S.u

noncomputable def wP (h : ℝ) (X : E) : ℝ := if S.gP then wC h X S.P else 0
noncomputable def wQ (h : ℝ) (X : E) : ℝ := if S.gQ then wC h X S.Q else 0

/-- The tangent. -/
noncomputable def T (h : ℝ) (X : E) : E :=
  (1 - S.wP h X - S.wQ h X) • S.u + S.wP h X • (S.aP + S.u) + S.wQ h X • (S.u + S.bQ)

/-- The foot. -/
noncomputable def Z (h : ℝ) (X : E) : E :=
  (1 - S.wP h X - S.wQ h X) • Z0 X S.P S.u + S.wP h X • ZC X S.P S.aP S.u +
    S.wQ h X • ZC X S.Q S.u S.bQ

/-- Hypotheses of the projection lemma. -/
structure Good (h τ : ℝ) (X : E) : Prop where
  tau : 0 < τ
  hh : h = 100 * τ
  small : 4 * h < 1
  unit : ‖S.u‖ = 1
  len : 1 ≤ S.L
  cornerP : S.gP → ‖S.aP‖ = 1 ∧ ⟪S.aP, S.u⟫ = 0
  cornerQ : S.gQ → ‖S.bQ‖ = 1 ∧ ⟪S.u, S.bQ⟫ = 0
  near : ∃ s, 0 ≤ s ∧ s ≤ S.L ∧ ‖X - (S.P + s • S.u)‖ ≤ 4 * τ
  endP : S.gP = false → 0 ≤ ⟪X - S.P, S.u⟫
  endQ : S.gQ = false → ⟪X - S.P, S.u⟫ ≤ S.L

/-- Where the foot lies. -/
def OnPath (h : ℝ) (Z : E) : Prop :=
  (∃ s, 0 ≤ s ∧ s ≤ S.L ∧ Z = S.P + s • S.u) ∨
    (S.gP ∧ ∃ s, 0 ≤ s ∧ s ≤ 2 * h ∧ Z = S.P - s • S.aP) ∨
    (S.gQ ∧ ∃ s, 0 ≤ s ∧ s ≤ 2 * h ∧ Z = S.Q + s • S.bQ)

end Seg

lemma wC_zero {h : ℝ} (hh : 0 < h) {X C : E} (hd : 2 * h ≤ ‖X - C‖) : wC h X C = 0 := by
  unfold wC; apply clip01_of_le_zero
  rw [sub_nonpos, le_div_iff₀ hh]; linarith

lemma wC_one {h : ℝ} (hh : 0 < h) {X C : E} (hd : ‖X - C‖ ≤ h) : wC h X C = 1 := by
  unfold wC; apply clip01_of_one_le
  have : ‖X - C‖ / h ≤ 1 := by rw [div_le_one hh]; exact hd
  linarith

lemma wC_mem (h : ℝ) (X C : E) : 0 ≤ wC h X C ∧ wC h X C ≤ 1 := clip01_mem _

/-- Orthogonal decomposition along a unit vector. -/
lemma norm_sq_decomp (v u : E) (hu : ‖u‖ = 1) :
    ‖v‖ ^ 2 = ⟪v, u⟫ ^ 2 + ‖v - ⟪v, u⟫ • u‖ ^ 2 := by
  have hu2 : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
  rw [@norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, hu, mul_one,
    sq_abs]
  ring

/-- Points beyond the start of a segment: the start is nearer than any point. -/
lemma near_start {X P u : E} (hu : ‖u‖ = 1) {s : ℝ} (hs : 0 ≤ s) (hα : ⟪X - P, u⟫ < 0) :
    ‖X - P‖ ≤ ‖X - (P + s • u)‖ := by
  have hu2 : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
  have h1 : X - (P + s • u) = (X - P) - s • u := by abel
  have : ‖X - (P + s • u)‖ ^ 2 = ‖X - P‖ ^ 2 - 2 * s * ⟪X - P, u⟫ + s ^ 2 := by
    rw [h1, @norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, hu, mul_one,
      sq_abs]; ring
  have : ‖X - P‖ ^ 2 ≤ ‖X - (P + s • u)‖ ^ 2 := by nlinarith
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 this

/-- Points beyond the end of a segment: the end is nearer than any point. -/
lemma near_end {X P u : E} (hu : ‖u‖ = 1) {L s : ℝ} (hs : s ≤ L) (hα : L < ⟪X - P, u⟫) :
    ‖X - (P + L • u)‖ ≤ ‖X - (P + s • u)‖ := by
  have hu2 : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
  have h1 : X - (P + s • u) = (X - (P + L • u)) + (L - s) • u := by
    rw [sub_smul]; abel
  have hq : ⟪X - (P + L • u), u⟫ = ⟪X - P, u⟫ - L := by
    rw [show X - (P + L • u) = (X - P) - L • u by abel, inner_sub_left, real_inner_smul_left, hu2]
    ring
  have : ‖X - (P + s • u)‖ ^ 2 =
      ‖X - (P + L • u)‖ ^ 2 + 2 * (L - s) * ⟪X - (P + L • u), u⟫ + (L - s) ^ 2 := by
    rw [h1, @norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, hu, mul_one,
      sq_abs]; ring
  have : ‖X - (P + L • u)‖ ^ 2 ≤ ‖X - (P + s • u)‖ ^ 2 := by
    rw [hq] at this; nlinarith
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 this

end Lemmata.PolyhedralPPAD.Field
