module

public import Lemmata.PolyhedralPPAD.Field.Corner

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The projection lemma `seg_proj`

Manuscript: Section 6, "Projection at a corner", the claim
"`Z ∈ 𝓛`, `⟨X − Z, T⟩ = 0`, `1 ≤ ‖T‖ ≤ √2`, and two segments within `4τ` of `X` give the
same pair `(Z, T)`".

`seg_proj` proves the first three assertions for one segment with optional corners
(`Seg`, `Seg.Good`). The start corner is treated directly (`seg_proj_start`); the end corner
follows by reversing the segment (`Seg.rev`), which leaves `Z` unchanged and negates `T`.
`seg_corner_P`/`seg_corner_Q` give the corner formula within `h` of a corner, and
`corner_near` shows that two orthogonal segments through a common corner `C`, both within
`4τ` of `X`, force `‖X − C‖ ≤ 12τ < h`; then both segments return the corner formula, which
is the agreement statement (`agree_at_corner`).

Deviation from the manuscript: the manuscript bounds `‖X − C‖` by `4√2 τ`, using the nearest
points; the proof here uses arbitrary points within `4τ` and gets `12τ`, which is still
`< h = 100τ`.
-/

open scoped RealInnerProductSpace

namespace Lemmata.PolyhedralPPAD.Field

open Lemmata.PolyhedralPPAD.Logical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma inner_self_one {u : E} (hu : ‖u‖ = 1) : ⟪u, u⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, hu]; norm_num

lemma wC_pos_lt {h : ℝ} (hh : 0 < h) {X C : E} (hw : wC h X C ≠ 0) : ‖X - C‖ < 2 * h := by
  by_contra hc; push Not at hc; exact hw (wC_zero hh hc)

lemma wC_lt_one_gt {h : ℝ} (hh : 0 < h) {X C : E} (hw : wC h X C ≠ 1) : h < ‖X - C‖ := by
  by_contra hc; push Not at hc; exact hw (wC_one hh hc)

/-- `Z_C` is symmetric under reversal of orientation. -/
lemma ZC_neg (X C a b : E) : ZC X C (-b) (-a) = ZC X C a b := by
  unfold ZC
  have : ⟪X - C, -b + -a⟫ = -⟪X - C, a + b⟫ := by
    rw [show -b + -a = -(a + b) by abel, inner_neg_right]
  rw [this]
  rcases le_total ⟪X - C, a + b⟫ 0 with hz | hz
  · rw [min_eq_left hz, max_eq_right hz, min_eq_right (by linarith), max_eq_left (by linarith)]
    module
  · rw [min_eq_right hz, max_eq_left hz, min_eq_left (by linarith), max_eq_right (by linarith)]
    module

namespace Seg

variable {S : Seg E} {h τ : ℝ} {X : E}

lemma Good.h_pos (hg : S.Good h τ X) : 0 < h := by rw [hg.hh]; linarith [hg.tau]

lemma Q_sub_P : S.Q - S.P = S.L • S.u := by unfold Q; abel

lemma Good.norm_Q_sub_P (hg : S.Good h τ X) : ‖S.Q - S.P‖ = S.L := by
  rw [Q_sub_P, norm_smul, hg.unit, mul_one, Real.norm_eq_abs, abs_of_pos]
  linarith [hg.len]

/-- The two corners of one segment are never both within `2h`. -/
lemma Good.far_Q (hg : S.Good h τ X) (hP : ‖X - S.P‖ < 2 * h) : 2 * h ≤ ‖X - S.Q‖ := by
  have h1 := hg.norm_Q_sub_P
  have : ‖S.Q - S.P‖ ≤ ‖X - S.Q‖ + ‖X - S.P‖ := by
    calc ‖S.Q - S.P‖ = ‖(X - S.P) - (X - S.Q)‖ := by congr 1; abel
      _ ≤ ‖X - S.P‖ + ‖X - S.Q‖ := norm_sub_le _ _
      _ = _ := add_comm _ _
  have := hg.small; have := hg.len
  linarith

lemma wP_mem (h : ℝ) (X : E) : 0 ≤ S.wP h X ∧ S.wP h X ≤ 1 := by
  unfold wP; split_ifs
  · exact wC_mem _ _ _
  · norm_num

lemma wQ_mem (h : ℝ) (X : E) : 0 ≤ S.wQ h X ∧ S.wQ h X ≤ 1 := by
  unfold wQ; split_ifs
  · exact wC_mem _ _ _
  · norm_num

/-- The nearby point of the segment. -/
lemma Good.near_bounds (hg : S.Good h τ X) :
    ∃ s, 0 ≤ s ∧ s ≤ S.L ∧ ‖X - S.P‖ ≤ s + 4 * τ ∧ s - 4 * τ ≤ ⟪X - S.P, S.u⟫ ∧
      ⟪X - S.P, S.u⟫ ≤ s + 4 * τ := by
  obtain ⟨s, hs0, hsL, hd⟩ := hg.near
  have hu2 := inner_self_one hg.unit
  set D := X - (S.P + s • S.u)
  have hXP : X - S.P = D + s • S.u := by simp only [D]; abel
  have hα : ⟪X - S.P, S.u⟫ = ⟪D, S.u⟫ + s := by
    rw [hXP, inner_add_left, real_inner_smul_left, hu2, mul_one]
  have hDu : |⟪D, S.u⟫| ≤ 4 * τ := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [hg.unit, mul_one]; exact hd
  refine ⟨s, hs0, hsL, ?_, ?_, ?_⟩
  · rw [hXP]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, hg.unit, mul_one, Real.norm_eq_abs, abs_of_nonneg hs0]
    linarith
  · rw [hα]; linarith [neg_abs_le ⟪D, S.u⟫]
  · rw [hα]; linarith [le_abs_self ⟪D, S.u⟫]

/-- The transverse coordinate at the start corner is at most `4τ`. -/
lemma Good.beta_P (hg : S.Good h τ X) (hgP : S.gP = true) : |⟪X - S.P, S.aP⟫| ≤ 4 * τ := by
  obtain ⟨s, -, -, hd⟩ := hg.near
  obtain ⟨ha, hau⟩ := hg.cornerP hgP
  have : ⟪X - S.P, S.aP⟫ = ⟪X - (S.P + s • S.u), S.aP⟫ := by
    have hua : ⟪S.u, S.aP⟫ = 0 := by rw [real_inner_comm]; exact hau
    rw [show X - S.P = (X - (S.P + s • S.u)) + s • S.u by abel, inner_add_left,
      real_inner_smul_left, hua, mul_zero, add_zero]
  rw [this]
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [ha, mul_one]; exact hd

/-- Case of no active corner. -/
lemma Good.no_corner_onPath (hg : S.Good h τ X) (hP : S.wP h X = 0) (hQ : S.wQ h X = 0) :
    S.OnPath h (Z0 X S.P S.u) := by
  have hh := hg.h_pos
  have htau := hg.tau
  obtain ⟨s, hs0, hsL, hd⟩ := hg.near
  have hα0 : 0 ≤ ⟪X - S.P, S.u⟫ := by
    cases hgP : S.gP
    · exact hg.endP hgP
    · by_contra hneg; push Not at hneg
      have h1 := near_start hg.unit hs0 hneg
      have h2 : 2 * h ≤ ‖X - S.P‖ := by
        by_contra hc; push Not at hc
        have : S.wP h X = wC h X S.P := by simp [wP, hgP]
        rw [this] at hP
        have : wC h X S.P ≠ 0 := by
          unfold wC
          intro h0
          have : 0 < 2 - ‖X - S.P‖ / h := by
            rw [sub_pos, div_lt_iff₀ hh]; linarith
          have h' := clip01_mem (2 - ‖X - S.P‖ / h)
          unfold clip01 at h0
          rcases le_total (2 - ‖X - S.P‖ / h) 1 with hc1 | hc1
          · rw [min_eq_right hc1] at h0; linarith [le_max_right 0 (2 - ‖X - S.P‖ / h)]
          · rw [min_eq_left hc1] at h0; linarith [le_max_right (0 : ℝ) 1]
        exact this hP
      rw [hg.hh] at h2
      linarith
  have hαL : ⟪X - S.P, S.u⟫ ≤ S.L := by
    cases hgQ : S.gQ
    · exact hg.endQ hgQ
    · by_contra hneg; push Not at hneg
      have h1 := near_end hg.unit hsL hneg
      have h2 : 2 * h ≤ ‖X - S.Q‖ := by
        by_contra hc; push Not at hc
        have : S.wQ h X = wC h X S.Q := by simp [wQ, hgQ]
        rw [this] at hQ
        have : 0 < 2 - ‖X - S.Q‖ / h := by
          rw [sub_pos, div_lt_iff₀ hh]; linarith
        unfold wC clip01 at hQ
        rcases le_total (2 - ‖X - S.Q‖ / h) 1 with hc1 | hc1
        · rw [min_eq_right hc1] at hQ; linarith [le_max_right 0 (2 - ‖X - S.Q‖ / h)]
        · rw [min_eq_left hc1] at hQ; linarith [le_max_right (0 : ℝ) 1]
      have : ‖X - S.Q‖ ≤ 4 * τ := by unfold Q; linarith
      rw [hg.hh] at h2
      linarith
  exact Or.inl ⟨_, hα0, hαL, rfl⟩

/-- The start corner is active. -/
theorem seg_proj_start (hg : S.Good h τ X) (hgP : S.gP = true) (hPn : ‖X - S.P‖ < 2 * h) :
    ⟪X - S.Z h X, S.T h X⟫ = 0 ∧ 1 ≤ ‖S.T h X‖ ^ 2 ∧ ‖S.T h X‖ ^ 2 ≤ 2 ∧
      S.OnPath h (S.Z h X) := by
  have hh := hg.h_pos
  have htau := hg.tau
  have hhτ := hg.hh
  have hsmall := hg.small
  obtain ⟨ha, hau⟩ := hg.cornerP hgP
  have hu2 := inner_self_one hg.unit
  have ha2 := inner_self_one ha
  have hua : ⟪S.u, S.aP⟫ = 0 := by rw [real_inner_comm]; exact hau
  have hwQ : S.wQ h X = 0 := by
    unfold wQ; split_ifs
    · exact wC_zero hh (hg.far_Q hPn)
    · rfl
  set w := wC h X S.P with hw_def
  have hwP : S.wP h X = w := by simp [wP, hgP, hw_def]
  have hw := wC_mem h X S.P
  set α := ⟪X - S.P, S.u⟫ with hα_def
  set β := ⟪X - S.P, S.aP⟫ with hβ_def
  have hβ : |β| ≤ 4 * τ := hg.beta_P hgP
  obtain ⟨s, hs0, hsL, hns, hαl, hαu⟩ := hg.near_bounds
  have hz : ⟪X - S.P, S.aP + S.u⟫ = β + α := by rw [inner_add_right]
  have hαabs : |α| ≤ ‖X - S.P‖ := by
    refine (abs_real_inner_le_norm _ _).trans ?_; rw [hg.unit, mul_one]
  have hT : S.T h X = (1 - w) • S.u + w • (S.aP + S.u) := by
    unfold T; rw [hwP, hwQ]; simp
  have hZ : S.Z h X = (1 - w) • Z0 X S.P S.u + w • ZC X S.P S.aP S.u := by
    unfold Z; rw [hwP, hwQ]; simp
  -- when the corner weight is below one, the coordinate along the segment dominates
  have hdom : w ≠ 1 → |β| < α := by
    intro hw1
    have := wC_lt_one_gt hh hw1
    linarith
  rcases le_or_gt 0 (β + α) with hz0 | hz0
  · -- `z ≥ 0`: the foot is on the segment
    have hZC : ZC X S.P S.aP S.u = S.P + (β + α) • S.u := by
      unfold ZC; rw [hz, min_eq_right hz0, max_eq_left hz0]; simp
    have hZ' : S.Z h X = S.P + (α + w * β) • S.u := by
      rw [hZ, hZC]; unfold Z0; rw [← hα_def]; module
    have hT' : S.T h X = S.u + w • S.aP := by rw [hT]; module
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hZ', hT', show X - (S.P + (α + w * β) • S.u) = (X - S.P) - (α + w * β) • S.u by abel,
        inner_sub_left, inner_add_right, inner_add_right, real_inner_smul_right,
        real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, hu2, hua,
        ← hα_def, ← hβ_def]
      ring
    · have : ‖S.T h X‖ ^ 2 = 1 + w ^ 2 := by
        rw [hT', ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
          real_inner_smul_right, real_inner_smul_left, real_inner_smul_left,
          real_inner_smul_right, hu2, hua, real_inner_comm, hua, ha2]; ring
      rw [this]; nlinarith
    · have : ‖S.T h X‖ ^ 2 = 1 + w ^ 2 := by
        rw [hT', ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
          real_inner_smul_right, real_inner_smul_left, real_inner_smul_left,
          real_inner_smul_right, hu2, hua, real_inner_comm, hua, ha2]; ring
      rw [this]; nlinarith
    · refine Or.inl ⟨α + w * β, ?_, ?_, hZ'⟩
      · by_cases hw1 : w = 1
        · rw [hw1]; linarith
        · have := hdom hw1
          have : α + w * β = (1 - w) * α + w * (β + α) := by ring
          rw [this]
          have := abs_nonneg β
          nlinarith
      · have : w * β ≤ 4 * τ := by
          have := le_abs_self β
          nlinarith
        have : α ≤ ‖X - S.P‖ := (le_abs_self α).trans hαabs
        nlinarith [hg.len]
  · -- `z < 0`: only at full corner weight; the foot is on the incoming segment
    have hw1 : w = 1 := by
      by_contra hw1; have := hdom hw1; linarith [neg_abs_le β]
    have hZC : ZC X S.P S.aP S.u = S.P + (β + α) • S.aP := by
      unfold ZC; rw [hz, min_eq_left hz0.le, max_eq_right hz0.le]; simp
    have hZ' : S.Z h X = S.P + (β + α) • S.aP := by rw [hZ, hZC, hw1]; simp
    have hT' : S.T h X = S.aP + S.u := by rw [hT, hw1]; simp
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hZ', hT', show X - (S.P + (β + α) • S.aP) = (X - S.P) - (β + α) • S.aP by abel,
        inner_sub_left, inner_add_right, inner_add_right, real_inner_smul_left,
        real_inner_smul_left, ha2, hau, ← hα_def, ← hβ_def]
      ring
    · have : ‖S.T h X‖ ^ 2 = 2 := by
        rw [hT', ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
          hu2, hua, hau, ha2]; ring
      rw [this]; norm_num
    · have : ‖S.T h X‖ ^ 2 = 2 := by
        rw [hT', ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
          hu2, hua, hau, ha2]; ring
      rw [this]
    · refine Or.inr (Or.inl ⟨hgP, -(β + α), by linarith, ?_, ?_⟩)
      · have hle : ‖X - S.P‖ ≤ h := by
          by_contra hc; push Not at hc
          exact (show w ≠ 1 from by
            rw [hw_def]; unfold wC clip01
            have : 2 - ‖X - S.P‖ / h < 1 := by
              rw [sub_lt_iff_lt_add, ← sub_lt_iff_lt_add', lt_div_iff₀ hh]; linarith
            intro h1
            have := min_le_right (1 : ℝ) (2 - ‖X - S.P‖ / h)
            have := max_le (show (0 : ℝ) ≤ 1 by norm_num) (show min 1 (2 - ‖X - S.P‖ / h) ≤ 1
              from min_le_left _ _)
            rcases le_total 0 (min 1 (2 - ‖X - S.P‖ / h)) with h0 | h0
            · rw [max_eq_right h0] at h1; linarith
            · rw [max_eq_left h0] at h1; linarith) hw1
        have := neg_abs_le α
        linarith [neg_abs_le β]
      · rw [hZ']; module

/-! ### Reversal -/

/-- The reversed segment. -/
def rev (S : Seg E) : Seg E where
  P := S.Q
  u := -S.u
  L := S.L
  gP := S.gQ
  aP := -S.bQ
  gQ := S.gP
  bQ := -S.aP

@[simp] lemma rev_P : S.rev.P = S.Q := rfl
@[simp] lemma rev_gP : S.rev.gP = S.gQ := rfl
@[simp] lemma rev_gQ : S.rev.gQ = S.gP := rfl

lemma rev_Q : S.rev.Q = S.P := by
  unfold rev Q; simp only [smul_neg]; abel

lemma rev_wP (h : ℝ) (X : E) : S.rev.wP h X = S.wQ h X := rfl
lemma rev_wQ (h : ℝ) (X : E) : S.rev.wQ h X = S.wP h X := by
  unfold wQ wP; rw [rev_Q]; rfl

lemma rev_T (h : ℝ) (X : E) : S.rev.T h X = -S.T h X := by
  unfold T; rw [rev_wP, rev_wQ]; simp only [rev]; module

lemma Z0_rev (hu : ‖S.u‖ = 1) (X : E) : Z0 X S.Q (-S.u) = Z0 X S.P S.u := by
  have hu2 := inner_self_one hu
  unfold Z0 Q
  rw [show X - (S.P + S.L • S.u) = (X - S.P) - S.L • S.u by abel, inner_neg_right,
    inner_sub_left, real_inner_smul_left, hu2]
  module

lemma rev_Z (hu : ‖S.u‖ = 1) (h : ℝ) (X : E) : S.rev.Z h X = S.Z h X := by
  unfold Z
  rw [rev_wP, rev_wQ, rev_Q]
  simp only [rev]
  rw [Z0_rev hu, ZC_neg, ZC_neg]
  abel

lemma Good.rev (hg : S.Good h τ X) : S.rev.Good h τ X where
  tau := hg.tau
  hh := hg.hh
  small := hg.small
  unit := by simp only [Seg.rev, norm_neg]; exact hg.unit
  len := hg.len
  cornerP := fun hgQ => by
    obtain ⟨h1, h2⟩ := hg.cornerQ hgQ
    simp only [Seg.rev, norm_neg, inner_neg_left, inner_neg_right, neg_neg]
    exact ⟨h1, by rw [real_inner_comm]; exact h2⟩
  cornerQ := fun hgP => by
    obtain ⟨h1, h2⟩ := hg.cornerP hgP
    simp only [Seg.rev, norm_neg, inner_neg_left, inner_neg_right, neg_neg]
    exact ⟨h1, by rw [real_inner_comm]; exact h2⟩
  near := by
    obtain ⟨s, hs0, hsL, hd⟩ := hg.near
    refine ⟨S.L - s, by linarith, by simp only [Seg.rev]; linarith, ?_⟩
    have : S.rev.P + (S.L - s) • S.rev.u = S.P + s • S.u := by
      simp only [Seg.rev, Q]; module
    rw [this]; exact hd
  endP := fun h0 => by
    have := hg.endQ h0
    simp only [Seg.rev, Q, inner_neg_right]
    rw [show X - (S.P + S.L • S.u) = (X - S.P) - S.L • S.u by abel, inner_sub_left,
      real_inner_smul_left, inner_self_one hg.unit]
    linarith
  endQ := fun h0 => by
    have := hg.endP h0
    simp only [Seg.rev, Q, inner_neg_right]
    rw [show X - (S.P + S.L • S.u) = (X - S.P) - S.L • S.u by abel, inner_sub_left,
      real_inner_smul_left, inner_self_one hg.unit]
    linarith

lemma OnPath.of_rev {Zp : E} (hZ : S.rev.OnPath h Zp) : S.OnPath h Zp := by
  rcases hZ with ⟨s, hs0, hsL, e⟩ | ⟨hg, s, hs0, hs2, e⟩ | ⟨hg, s, hs0, hs2, e⟩
  · refine Or.inl ⟨S.L - s, by simp only [Seg.rev] at hsL; linarith,
      by simp only [Seg.rev] at hsL ⊢; linarith, ?_⟩
    rw [e]; simp only [Seg.rev, Q]; module
  · refine Or.inr (Or.inr ⟨hg, s, hs0, hs2, ?_⟩)
    rw [e]; simp only [Seg.rev]; module
  · refine Or.inr (Or.inl ⟨hg, s, hs0, hs2, ?_⟩)
    rw [e, rev_Q]; simp only [Seg.rev]; module

/-! ### The projection lemma -/

/-- **`seg_proj`**: the foot is normal to the tangent, `1 ≤ ‖T‖² ≤ 2`, and the foot lies on
the segment or within `2h` of a corner on the adjacent segment. -/
theorem seg_proj (hg : S.Good h τ X) :
    ⟪X - S.Z h X, S.T h X⟫ = 0 ∧ 1 ≤ ‖S.T h X‖ ^ 2 ∧ ‖S.T h X‖ ^ 2 ≤ 2 ∧
      S.OnPath h (S.Z h X) := by
  have hh := hg.h_pos
  by_cases hP : S.wP h X = 0
  · by_cases hQ : S.wQ h X = 0
    · have hT : S.T h X = S.u := by unfold T; rw [hP, hQ]; simp
      have hZ : S.Z h X = Z0 X S.P S.u := by unfold Z; rw [hP, hQ]; simp
      have hu2 := inner_self_one hg.unit
      refine ⟨?_, ?_, ?_, hZ ▸ hg.no_corner_onPath hP hQ⟩
      · rw [hT, hZ]; unfold Z0
        rw [show X - (S.P + ⟪X - S.P, S.u⟫ • S.u) = (X - S.P) - ⟪X - S.P, S.u⟫ • S.u by abel,
          inner_sub_left, real_inner_smul_left, hu2]; ring
      · rw [hT, hg.unit]; norm_num
      · rw [hT, hg.unit]; norm_num
    · -- the end corner is active: reverse
      have hgQ : S.gQ = true := by
        by_contra hc; simp only [Bool.not_eq_true] at hc; exact hQ (by simp [wQ, hc])
      have hwQ : wC h X S.Q ≠ 0 := by simpa [wQ, hgQ] using hQ
      have hr := seg_proj_start hg.rev (by simpa using hgQ)
        (by rw [rev_P]; exact wC_pos_lt hh hwQ)
      rw [rev_Z hg.unit, rev_T, inner_neg_right, norm_neg] at hr
      exact ⟨by linarith [hr.1], hr.2.1, hr.2.2.1, hr.2.2.2.of_rev⟩
  · have hgP : S.gP = true := by
      by_contra hc; simp only [Bool.not_eq_true] at hc; exact hP (by simp [wP, hc])
    have hwP : wC h X S.P ≠ 0 := by simpa [wP, hgP] using hP
    exact seg_proj_start hg hgP (wC_pos_lt hh hwP)

/-! ### The corner formula and agreement -/

/-- Within `h` of the start corner, `(Z, T)` is the corner formula. -/
lemma seg_corner_P (hg : S.Good h τ X) (hgP : S.gP = true) (hn : ‖X - S.P‖ ≤ h) :
    S.Z h X = ZC X S.P S.aP S.u ∧ S.T h X = S.aP + S.u := by
  have hh := hg.h_pos
  have hwP : S.wP h X = 1 := by simp [wP, hgP, wC_one hh hn]
  have hwQ : S.wQ h X = 0 := by
    unfold wQ; split_ifs
    · exact wC_zero hh (hg.far_Q (by linarith))
    · rfl
  constructor
  · unfold Z; rw [hwP, hwQ]; simp
  · unfold T; rw [hwP, hwQ]; simp

/-- Within `h` of the end corner, `(Z, T)` is the corner formula. -/
lemma seg_corner_Q (hg : S.Good h τ X) (hgQ : S.gQ = true) (hn : ‖X - S.Q‖ ≤ h) :
    S.Z h X = ZC X S.Q S.u S.bQ ∧ S.T h X = S.u + S.bQ := by
  have h' := seg_corner_P hg.rev (by simpa using hgQ) (by rw [rev_P]; exact hn)
  rw [rev_Z hg.unit, rev_T] at h'
  simp only [Seg.rev] at h'
  rw [ZC_neg] at h'
  refine ⟨h'.1, ?_⟩
  have := congrArg Neg.neg h'.2
  rw [neg_neg] at this
  rw [this]; abel

end Seg

/-- Two orthogonal rays out of a common corner `C`, both with a point within `4τ` of `X`:
then `‖X − C‖ ≤ 12τ`. -/
lemma corner_near {X C a b : E} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a, b⟫ = 0)
    {s s' τ : ℝ} (hs : 0 ≤ s) (hs' : 0 ≤ s') (hτ : 0 ≤ τ)
    (h1 : ‖X - (C + s • a)‖ ≤ 4 * τ) (h2 : ‖X - (C + s' • b)‖ ≤ 4 * τ) :
    ‖X - C‖ ≤ 12 * τ := by
  have hd : ‖s • a - s' • b‖ ≤ 8 * τ := by
    calc ‖s • a - s' • b‖ = ‖(X - (C + s' • b)) - (X - (C + s • a))‖ := by congr 1; abel
      _ ≤ ‖X - (C + s' • b)‖ + ‖X - (C + s • a)‖ := norm_sub_le _ _
      _ ≤ 8 * τ := by linarith
  have hsq : ‖s • a - s' • b‖ ^ 2 = s ^ 2 + s' ^ 2 := by
    rw [@norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
      hab, ha, hb, Real.norm_eq_abs, Real.norm_eq_abs, mul_one, mul_one, sq_abs, sq_abs]
    ring
  have hs8 : s ≤ 8 * τ := by
    have : s ^ 2 ≤ (8 * τ) ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) hd 2
      nlinarith [sq_nonneg s']
    nlinarith
  calc ‖X - C‖ = ‖(X - (C + s • a)) + s • a‖ := by congr 1; abel
    _ ≤ ‖X - (C + s • a)‖ + ‖s • a‖ := norm_add_le _ _
    _ ≤ 4 * τ + s := by rw [norm_smul, ha, mul_one, Real.norm_eq_abs, abs_of_nonneg hs]; linarith
    _ ≤ 12 * τ := by linarith

end Lemmata.PolyhedralPPAD.Field
