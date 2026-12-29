module

public import Lemmata.PolyhedralPPAD.Field.Pieces

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Projection data of the genuine pieces

Manuscript: Section 6, "Projection at a corner" (claims on `(Z, T)`) and the hypotheses used
in `lem:ideal`.

* `Piece.onL` — the foot of a piece within `4τ` lies on a genuine piece (`OnL`);
* `Piece.datum` — foot and tangent satisfy `Datum` (normal, `‖T‖ ≥ 1`, nonpositive height
  of `T`, sup bounds, foot in the box, the vertical case);
* `Piece.agree` — two pieces within `4τ` of `X` give the same `(Z, T)`.
-/

open scoped RealInnerProductSpace

namespace Lemmata.PolyhedralPPAD.Field

open Lemmata.PolyhedralPPAD.Logical

variable {m : ℕ} {G : Graph} {C : Code G m}

/-- Points of the path `𝓛`. -/
def OnL (C : Code G m) (Z : St m) : Prop :=
  ∃ q : Piece G, ∃ s, 0 ≤ s ∧ s ≤ (q.seg C).L ∧ Z = (q.seg C).P + s • (q.seg C).u

/-! ### Conversions to the points of `Field/Path.lean` -/

lemma pt_fst {v w : G.Lb} (h : v ≠ w) (s : ℝ) :
    node C v + s • dy C v w = first C v w (1 - s / len C v w) := by
  have hl := (len_pos C h).ne'
  apply ext'
  · simp
  · funext i; simp [mix, dy]; field_simp; ring
  · simp

lemma pt_snd {v w : G.Lb} (h : v ≠ w) (s : ℝ) :
    midp C v w + s • dx C v w = second C v w (1 - s / len C v w) := by
  have hl := (len_pos C h).ne'
  apply ext'
  · funext i; simp [mix, dx]; field_simp; ring
  · simp
  · simp

lemma pt_vrt (s : ℝ) : top C + s • (-e : St m) = vert C (2 - s) := by
  apply ext' <;> simp <;> ring

lemma frac_mem {s L : ℝ} (hL : 0 < L) (h0 : 0 ≤ s) (h1 : s ≤ L) :
    0 ≤ 1 - s / L ∧ 1 - s / L ≤ 1 := by
  constructor
  · rw [sub_nonneg, div_le_one hL]; exact h1
  · have := div_nonneg h0 hL.le; linarith

lemma conv_abs {a b l : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (h0 : 0 ≤ l) (h1 : l ≤ 1) :
    |a + l * (b - a)| ≤ 1 := by
  rw [show a + l * (b - a) = (1 - l) * a + l * b by ring]
  calc |(1 - l) * a + l * b| ≤ |(1 - l) * a| + |l * b| := abs_add_le _ _
    _ = (1 - l) * |a| + l * |b| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : (0:ℝ) ≤ 1 - l), abs_of_nonneg h0]
    _ ≤ (1 - l) * 1 + l * 1 := by gcongr <;> linarith
    _ = 1 := by ring

/-- Points of the path lie in the box `[-1,1]^m × [-1,1]^m × [0,2]`. -/
lemma OnL.box {Z : St m} (hZ : OnL C Z) :
    (∀ i, |Z.x i| ≤ 1) ∧ (∀ i, |Z.y i| ≤ 1) ∧ 0 ≤ Z.t ∧ Z.t ≤ 2 := by
  obtain ⟨q, s, hs0, hsL, rfl⟩ := hZ
  cases q with
  | fst v w hw =>
      have hl := len_pos C (ne_of_succ hw)
      simp only [Piece.seg, segFirst] at hsL ⊢
      refine ⟨fun i => by simpa using C.abs_le_one v i, fun i => ?_, by simp, by simp⟩
      simp only [add_y, node_y, smul_y, dy_y, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Pi.sub_apply]
      have := conv_abs (C.abs_le_one v i) (C.abs_le_one w i) (div_nonneg hs0 hl.le)
        ((div_le_one hl).2 hsL)
      rw [show s * ((len C v w)⁻¹ * (C.c w i - C.c v i)) = s / len C v w * (C.c w i - C.c v i)
        by ring]
      exact this
  | snd v w hw =>
      have hl := len_pos C (ne_of_succ hw)
      simp only [Piece.seg, segSecond] at hsL ⊢
      refine ⟨fun i => ?_, fun i => by simpa using C.abs_le_one w i, by simp, by simp⟩
      simp only [add_x, midp_x, smul_x, dx_x, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Pi.sub_apply]
      have := conv_abs (C.abs_le_one v i) (C.abs_le_one w i) (div_nonneg hs0 hl.le)
        ((div_le_one hl).2 hsL)
      rw [show s * ((len C v w)⁻¹ * (C.c w i - C.c v i)) = s / len C v w * (C.c w i - C.c v i)
        by ring]
      exact this
  | vrt =>
      simp only [Piece.seg, segVert] at hsL ⊢
      refine ⟨fun i => by simpa using C.abs_le_one G.vs i,
        fun i => by simpa using C.abs_le_one G.vs i, by simp; linarith, by simp; linarith⟩

namespace Piece

variable {h τ : ℝ}

/-- The foot of a piece lies on the path. -/
theorem onL {X : St m} (p : Piece G) (hg : (p.seg C).Good h τ X) {Z : St m}
    (hZ : (p.seg C).OnPath h Z) : OnL C Z := by
  have hh := hg.h_pos
  have h2h : 2 * h ≤ 1 := by linarith [hg.small]
  rcases hZ with ⟨s, hs0, hsL, e⟩ | ⟨hgP, s, hs0, hs2, e⟩ | ⟨hgQ, s, hs0, hs2, e⟩
  · exact ⟨p, s, hs0, hsL, e⟩
  · cases p with
    | fst v w hw =>
        simp only [seg, segFirst] at hgP e
        cases hp : G.pred v with
        | none =>
            have hv : v = G.vs := by simpa [hp] using hgP
            subst hv
            refine ⟨vrt, 2 - s, by linarith, by simp [seg, segVert]; linarith, ?_⟩
            rw [e]; simp only [hp, seg, segVert]
            rw [← top_sub_e C]; module
        | some p0 =>
            have hs := succ_of_pred hp
            have hne := ne_of_succ hs
            have hL := Field.len_ge C hne
            refine ⟨snd p0 v hs, len C p0 v - s, by linarith, by simp [seg, segSecond]; linarith,
              ?_⟩
            rw [e]; simp only [hp, seg, segSecond]
            rw [← midp_add_dx C hne]; module
    | snd v w hw =>
        simp only [seg, segSecond] at e
        have hne := ne_of_succ hw
        have hL := Field.len_ge C hne
        refine ⟨fst v w hw, len C v w - s, by linarith, by simp [seg, segFirst]; linarith, ?_⟩
        rw [e]; simp only [seg, segFirst]
        rw [← node_add_dy C hne]; module
    | vrt => simp [seg, segVert] at hgP
  · have hQ := p.Q_eq C
    cases p with
    | fst v w hw =>
        simp only [seg, segFirst] at e hQ
        have hne := ne_of_succ hw
        have hL := Field.len_ge C hne
        refine ⟨snd v w hw, s, hs0, by simp [seg, segSecond]; linarith, ?_⟩
        rw [e, hQ]; simp only [seg, segSecond]
    | snd v w hw =>
        simp only [seg, segSecond] at hgQ e hQ
        cases hz : G.succ w with
        | none => simp [hz] at hgQ
        | some z =>
            have hne := ne_of_succ hz
            have hL := Field.len_ge C hne
            refine ⟨fst w z hz, s, hs0, by simp [seg, segFirst]; linarith, ?_⟩
            rw [e, hQ]; simp only [hz, seg, segFirst]
    | vrt =>
        simp only [seg, segVert] at e hQ
        have hne := ne_of_succ (succ_vs (G := G))
        have hL := Field.len_ge C hne
        refine ⟨fst G.vs (ws G) succ_vs, s, hs0, by simp [seg, segFirst]; linarith, ?_⟩
        rw [e, hQ]; simp only [seg, segFirst]

end Piece

/-! ### The tangent -/

lemma Seg.T_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (S : Seg E) (h : ℝ)
    (X : E) : S.T h X = S.u + S.wP h X • S.aP + S.wQ h X • S.bQ := by
  unfold Seg.T; module

lemma Seg.Good.wsum {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {S : Seg E}
    {h τ : ℝ} {X : E} (hg : S.Good h τ X) : S.wP h X + S.wQ h X ≤ 1 := by
  have hh := hg.h_pos
  have hP := S.wP_mem h X
  have hQ := S.wQ_mem h X
  by_cases h0 : S.wP h X = 0
  · linarith
  · have hgP : S.gP = true := by
      by_contra hc; simp only [Bool.not_eq_true] at hc; exact h0 (by simp [Seg.wP, hc])
    have hw : wC h X S.P ≠ 0 := by simpa [Seg.wP, hgP] using h0
    have hQ0 : S.wQ h X = 0 := by
      unfold Seg.wQ; split_ifs
      · exact wC_zero hh (hg.far_Q (wC_pos_lt hh hw))
      · rfl
    linarith

lemma entry_bound {a b c wP wQ M : ℝ} (hP : 0 ≤ wP) (hQ : 0 ≤ wQ) (hs : wP + wQ ≤ 1)
    (hb : |b| ≤ M) (hc : |c| ≤ M) (ha : |a| + M ≤ 2) : |a + wP * b + wQ * c| ≤ 2 := by
  have hM : 0 ≤ M := (abs_nonneg b).trans hb
  calc |a + wP * b + wQ * c| ≤ |a| + |wP * b| + |wQ * c| := abs_add_three _ _ _
    _ = |a| + wP * |b| + wQ * |c| := by rw [abs_mul, abs_mul, abs_of_nonneg hP, abs_of_nonneg hQ]
    _ ≤ |a| + wP * M + wQ * M := by gcongr
    _ ≤ |a| + M := by nlinarith
    _ ≤ 2 := ha

namespace Piece

variable {h τ : ℝ}

/-- Sup bounds and the sign of the height of the tangent. -/
lemma T_bounds {X : St m} (p : Piece G) (hg : (p.seg C).Good h τ X) :
    (∀ i, |((p.seg C).T h X).x i| ≤ 2) ∧ (∀ i, |((p.seg C).T h X).y i| ≤ 2) ∧
      |((p.seg C).T h X).t| ≤ 2 ∧ ((p.seg C).T h X).t ≤ 0 := by
  have hP := (p.seg C).wP_mem h X
  have hQ := (p.seg C).wQ_mem h X
  have hs := hg.wsum
  rw [Seg.T_eq]
  set wP := (p.seg C).wP h X
  set wQ := (p.seg C).wQ h X
  cases p with
  | fst v w hw =>
      have hne := ne_of_succ hw
      simp only [seg, segFirst] at *
      cases hp : G.pred v with
      | none =>
          simp only [hp]
          refine ⟨fun i => ?_, fun i => ?_, ?_, ?_⟩
          · simpa using entry_bound (a := 0) hP.1 hQ.1 hs (abs_zero.le.trans (by norm_num : (0:ℝ) ≤ 2))
              (dx_abs C hne i) (by simp)
          · simpa using entry_bound (a := (dy C v w).y i) (b := 0) (c := 0) (M := 0) hP.1 hQ.1 hs
              (by simp) (by simp) (by simpa using dy_abs C hne i)
          · simp; rw [abs_le]; constructor <;> nlinarith
          · simp; nlinarith
      | some p0 =>
          have hne0 := ne_of_succ (succ_of_pred hp)
          simp only [hp]
          refine ⟨fun i => ?_, fun i => ?_, ?_, ?_⟩
          · simpa using entry_bound (a := 0) hP.1 hQ.1 hs (dx_abs C hne0 i) (dx_abs C hne i)
              (by simp)
          · simpa using entry_bound (a := (dy C v w).y i) (b := 0) (c := 0) (M := 0) hP.1 hQ.1 hs
              (by simp) (by simp) (by simpa using dy_abs C hne i)
          · simp
          · simp
  | snd v w hw =>
      have hne := ne_of_succ hw
      simp only [seg, segSecond] at *
      cases hz : G.succ w with
      | none =>
          simp only [hz]
          refine ⟨fun i => ?_, fun i => ?_, ?_, ?_⟩
          · simpa using entry_bound (a := (dx C v w).x i) (b := 0) (c := 0) (M := 0) hP.1 hQ.1 hs
              (by simp) (by simp) (by simpa using dx_abs C hne i)
          · simpa using entry_bound (a := 0) (c := 0) (M := 2) hP.1 hQ.1 hs (dy_abs C hne i)
              (by simp) (by simp)
          · simp
          · simp
      | some z =>
          have hnz := ne_of_succ hz
          simp only [hz]
          refine ⟨fun i => ?_, fun i => ?_, ?_, ?_⟩
          · simpa using entry_bound (a := (dx C v w).x i) (b := 0) (c := 0) (M := 0) hP.1 hQ.1 hs
              (by simp) (by simp) (by simpa using dx_abs C hne i)
          · simpa using entry_bound (a := 0) hP.1 hQ.1 hs (dy_abs C hne i) (dy_abs C hnz i)
              (by simp)
          · simp
          · simp
  | vrt =>
      have hne := ne_of_succ (succ_vs (G := G))
      simp only [seg, segVert] at *
      refine ⟨fun i => by simp, fun i => ?_, ?_, ?_⟩
      · simpa using entry_bound (a := 0) (b := 0) (M := 2) hP.1 hQ.1 hs (by simp) (dy_abs C hne i)
          (by simp)
      · simp
      · simp

/-- Near a piece the height is at most `4τ`, unless the piece is the vertical. -/
lemma t_small {X : St m} (p : Piece G) (hn : p.Near C (4 * τ) X) (hp : p ≠ vrt) :
    X.t ≤ 4 * τ := by
  obtain ⟨s, -, -, hd⟩ := hn
  have := t_sq_le_norm X ((p.seg C).P + s • (p.seg C).u)
  have h0 : ((p.seg C).P + s • (p.seg C).u).t = 0 := by
    cases p with
    | fst v w hw => simp [seg, segFirst]
    | snd v w hw => simp [seg, segSecond]
    | vrt => exact absurd rfl hp
  rw [h0, sub_zero] at this
  have h4 : 0 ≤ 4 * τ := (norm_nonneg _).trans hd
  have := pow_le_pow_left₀ (norm_nonneg _) hd 2
  nlinarith [abs_le_of_sq_le_sq (show X.t ^ 2 ≤ (4 * τ) ^ 2 by nlinarith) h4, le_abs_self X.t]

/-- **Datum**: the foot and the tangent of a piece within `4τ` satisfy the hypotheses of
`lem:ideal`, with `H_* = (c_vs, c_vs)`. -/
theorem datum (hτ : 0 < τ) (hh : h = 100 * τ) (hs : 4 * h < 1) {X : St m} (hX : Box X)
    (hE : Excl C (4 * τ) X) (p : Piece G) (hn : p.Near C (4 * τ) X) :
    Datum τ (C.c G.vs) (C.c G.vs) X ((p.seg C).Z h X) ((p.seg C).T h X) := by
  have hg := good hτ hh hs hX hE p hn
  obtain ⟨horth, hlo, -, hon⟩ := Seg.seg_proj hg
  obtain ⟨hTx, hTy, hTt, hTu⟩ := p.T_bounds hg
  refine ⟨horth, hlo, hTu, ⟨hTx, hTy, hTt⟩, (p.onL hg hon).box, ?_⟩
  intro ht _
  have hτh : 4 * τ < 1 / 2 := by rw [hh] at hs; linarith
  by_cases hpv : p = vrt
  · subst hpv
    have hhp := hg.h_pos
    have hQ : (vrt.seg C).Q = node C G.vs := (vrt (G := G)).Q_eq C
    have hwQ : (vrt.seg C).wQ h X = 0 := by
      have h2 : 2 * h ≤ ‖X - (vrt.seg C).Q‖ := by
        rw [hQ]
        have := t_sq_le_norm X (node C G.vs)
        simp only [node_t, sub_zero] at this
        have h2 : 2 * h < X.t := by linarith
        nlinarith [norm_nonneg (X - node C G.vs)]
      simp only [Seg.wQ]
      rw [if_pos (by simp [seg, segVert])]
      exact wC_zero hhp h2
    have hwP : (vrt.seg C).wP h X = 0 := by simp [Seg.wP, seg, segVert]
    constructor
    · simp only [Seg.Z, hwP, hwQ, sub_zero, one_smul, zero_smul, add_zero]
      simp only [seg, segVert, Z0]
      apply ext'
      · simp
      · simp
      · simp [inner_neg_right, inner_e]
    · rw [Seg.T_eq, hwP, hwQ]; simp [seg, segVert]
  · have := p.t_small hn hpv; linarith

end Piece

/-! ### Agreement of competing segments -/

namespace Piece

variable {h τ : ℝ}

lemma len_pos' (p : Piece G) : 0 < (p.seg C).L := by linarith [p.len_ge C]

/-- Near points of the first segment, as points of `Field/Path.lean`. -/
lemma near_first {X : St m} {v w : G.Lb} (hw : G.succ v = some w) {ρ : ℝ}
    (hn : (fst v w hw).Near C ρ X) : ∃ l, 0 ≤ l ∧ l ≤ 1 ∧ ‖X - first C v w l‖ ≤ ρ := by
  obtain ⟨s, hs0, hsL, hd⟩ := hn
  simp only [seg, segFirst] at hsL hd
  have hne := ne_of_succ hw
  obtain ⟨a, b⟩ := frac_mem (len_pos C hne) hs0 hsL
  exact ⟨_, a, b, by rw [← pt_fst hne]; exact hd⟩

lemma near_second {X : St m} {v w : G.Lb} (hw : G.succ v = some w) {ρ : ℝ}
    (hn : (snd v w hw).Near C ρ X) : ∃ l, 0 ≤ l ∧ l ≤ 1 ∧ ‖X - second C v w l‖ ≤ ρ := by
  obtain ⟨s, hs0, hsL, hd⟩ := hn
  simp only [seg, segSecond] at hsL hd
  have hne := ne_of_succ hw
  obtain ⟨a, b⟩ := frac_mem (len_pos C hne) hs0 hsL
  exact ⟨_, a, b, by rw [← pt_snd hne]; exact hd⟩

lemma near_vert {X : St m} {ρ : ℝ} (hn : (vrt (G := G)).Near C ρ X) :
    ∃ s, ‖X - vert C s‖ ≤ ρ := by
  obtain ⟨s, -, -, hd⟩ := hn
  simp only [seg, segVert] at hd
  exact ⟨_, by rw [← pt_vrt]; exact hd⟩

/-- A near point written as a ray from the start of the segment. -/
lemma ray_start {X : St m} (p : Piece G) {ρ : ℝ} (hn : p.Near C ρ X) :
    ∃ s : ℝ, 0 ≤ s ∧ ‖X - ((p.seg C).P + s • (p.seg C).u)‖ ≤ ρ := by
  obtain ⟨s, hs0, -, hd⟩ := hn; exact ⟨s, hs0, hd⟩

/-- A near point written as a ray from the end of the segment. -/
lemma ray_end {X : St m} (p : Piece G) {ρ : ℝ} (hn : p.Near C ρ X) :
    ∃ s : ℝ, 0 ≤ s ∧ ‖X - ((p.seg C).Q + s • -(p.seg C).u)‖ ≤ ρ := by
  obtain ⟨s, -, hsL, hd⟩ := hn
  refine ⟨(p.seg C).L - s, by linarith, ?_⟩
  have : (p.seg C).Q + ((p.seg C).L - s) • -(p.seg C).u = (p.seg C).P + s • (p.seg C).u := by
    unfold Seg.Q; module
  rw [this]; exact hd

/-- Pieces meeting at a common corner: the corner is within `h` of `X`. -/
lemma corner_close (hτ : 0 < τ) (hh : h = 100 * τ) {X : St m} (p q : Piece G)
    (hp : p.Near C (4 * τ) X) (hq : q.Near C (4 * τ) X) (hc : (p.seg C).P = (q.seg C).Q)
    (horth : ⟪(p.seg C).u, -(q.seg C).u⟫ = 0) : ‖X - (p.seg C).P‖ ≤ h := by
  obtain ⟨s, hs, hd⟩ := p.ray_start hp
  obtain ⟨s', hs', hd'⟩ := q.ray_end hq
  rw [← hc] at hd'
  have := corner_near (p.unit C) (by rw [norm_neg]; exact q.unit C) horth hs hs' hτ.le hd hd'
  rw [hh]; linarith

end Piece

/-- The separation radius. -/
lemma four_tau_lt {h τ : ℝ} (hτ : 0 < τ) (hh : h = 100 * τ) (hs : 4 * h < 1) : 4 * τ < 1 / 4 := by
  rw [hh] at hs; linarith

namespace Piece

variable {h τ : ℝ}

/-- First segment of `v → w` and second segment of `u → v`: they meet at `node v`. -/
lemma agree_fst_snd_node (hτ : 0 < τ) (hh : h = 100 * τ) (hs : 4 * h < 1) {X : St m}
    (hX : Box X) (hE : Excl C (4 * τ) X) {v w u : G.Lb} (hw : G.succ v = some w)
    (hu : G.succ u = some v) (hp : (fst v w hw).Near C (4 * τ) X)
    (hq : (snd u v hu).Near C (4 * τ) X) :
    ((fst v w hw).seg C).Z h X = ((snd u v hu).seg C).Z h X ∧
      ((fst v w hw).seg C).T h X = ((snd u v hu).seg C).T h X := by
  have gp := good hτ hh hs hX hE _ hp
  have gq := good hτ hh hs hX hE _ hq
  have hQ := (snd u v hu).Q_eq C
  have hpred := pred_of_succ hu
  have hc : ((fst v w hw).seg C).P = ((snd u v hu).seg C).Q := by
    rw [hQ]; rfl
  have hnear := corner_close hτ hh _ _ hp hq hc (by
    simp only [seg, segFirst, segSecond, inner_neg_right, inner_dy_dx, neg_zero])
  have hgP : ((fst v w hw).seg C).gP = true := by simp [seg, segFirst, hpred]
  have hgQ : ((snd u v hu).seg C).gQ = true := by simp [seg, segSecond, hw]
  obtain ⟨z1, t1⟩ := Seg.seg_corner_P gp hgP hnear
  obtain ⟨z2, t2⟩ := Seg.seg_corner_Q gq hgQ (by rw [← hc]; exact hnear)
  rw [z1, t1, z2, t2, ← hc]
  simp [seg, segFirst, segSecond, hpred, hw]

/-- The two segments of one edge meet at `midp v w`. -/
lemma agree_fst_snd_mid (hτ : 0 < τ) (hh : h = 100 * τ) (hs : 4 * h < 1) {X : St m}
    (hX : Box X) (hE : Excl C (4 * τ) X) {v w : G.Lb} (hw : G.succ v = some w)
    (hp : (fst v w hw).Near C (4 * τ) X) (hq : (snd v w hw).Near C (4 * τ) X) :
    ((fst v w hw).seg C).Z h X = ((snd v w hw).seg C).Z h X ∧
      ((fst v w hw).seg C).T h X = ((snd v w hw).seg C).T h X := by
  have gp := good hτ hh hs hX hE _ hp
  have gq := good hτ hh hs hX hE _ hq
  have hQ := (fst v w hw).Q_eq C
  have hc : ((snd v w hw).seg C).P = ((fst v w hw).seg C).Q := by rw [hQ]; rfl
  have hnear := corner_close hτ hh _ _ hq hp hc (by
    simp only [seg, segFirst, segSecond, inner_neg_right, inner_dx_dy, neg_zero])
  have hgP : ((snd v w hw).seg C).gP = true := by simp [seg, segSecond]
  have hgQ : ((fst v w hw).seg C).gQ = true := by simp [seg, segFirst]
  obtain ⟨z1, t1⟩ := Seg.seg_corner_P gq hgP hnear
  obtain ⟨z2, t2⟩ := Seg.seg_corner_Q gp hgQ (by rw [← hc]; exact hnear)
  rw [z1, t1, z2, t2, ← hc]
  simp [seg, segFirst, segSecond]

/-- The first segment out of `vs` and the vertical meet at `node vs`. -/
lemma agree_fst_vrt (hτ : 0 < τ) (hh : h = 100 * τ) (hs : 4 * h < 1) {X : St m}
    (hX : Box X) (hE : Excl C (4 * τ) X) {w : G.Lb} (hw : G.succ G.vs = some w)
    (hp : (fst G.vs w hw).Near C (4 * τ) X) (hq : (vrt (G := G)).Near C (4 * τ) X) :
    ((fst G.vs w hw).seg C).Z h X = ((vrt (G := G)).seg C).Z h X ∧
      ((fst G.vs w hw).seg C).T h X = ((vrt (G := G)).seg C).T h X := by
  have gp := good hτ hh hs hX hE _ hp
  have gq := good hτ hh hs hX hE _ hq
  have hQ := (vrt (G := G)).Q_eq C
  have hww : w = ws G := by rw [succ_vs] at hw; exact (Option.some_injective _ hw).symm
  subst hww
  have hc : ((fst G.vs (ws G) hw).seg C).P = ((vrt (G := G)).seg C).Q := by rw [hQ]; rfl
  have hnear := corner_close hτ hh _ _ hp hq hc (by
    simp only [seg, segFirst, segVert, neg_neg, inner_dy_e])
  have hgP : ((fst G.vs (ws G) hw).seg C).gP = true := by simp [seg, segFirst]
  have hgQ : ((vrt (G := G)).seg C).gQ = true := by simp [seg, segVert]
  obtain ⟨z1, t1⟩ := Seg.seg_corner_P gp hgP hnear
  obtain ⟨z2, t2⟩ := Seg.seg_corner_Q gq hgQ (by rw [← hc]; exact hnear)
  rw [z1, t1, z2, t2, ← hc]
  simp [seg, segFirst, segVert, G.vs_src]

/-- **Agreement**: two genuine pieces within `4τ` of an admissible point give the same foot
and tangent. -/
theorem agree (hτ : 0 < τ) (hh : h = 100 * τ) (hs : 4 * h < 1) {X : St m}
    (hX : Box X) (hE : Excl C (4 * τ) X) (p q : Piece G)
    (hp : p.Near C (4 * τ) X) (hq : q.Near C (4 * τ) X) :
    (p.seg C).Z h X = (q.seg C).Z h X ∧ (p.seg C).T h X = (q.seg C).T h X := by
  have h4 := four_tau_lt hτ hh hs
  have h40 : (0 : ℝ) ≤ 4 * τ := by linarith
  -- one ordered case per unordered pair
  have fs : ∀ v w u z (hw : G.succ v = some w) (hz : G.succ u = some z),
      (fst v w hw).Near C (4 * τ) X → (snd u z hz).Near C (4 * τ) X →
      ((fst v w hw).seg C).Z h X = ((snd u z hz).seg C).Z h X ∧
        ((fst v w hw).seg C).T h X = ((snd u z hz).seg C).T h X := by
    intro v w u z hw hz hp hq
    obtain ⟨l, hl0, hl1, hd⟩ := near_first hw hp
    obtain ⟨l', hl0', hl1', hd'⟩ := near_second hz hq
    rcases close_first_second C h40 h4 ⟨hl0, hl1⟩ ⟨hl0', hl1'⟩ hw hz hd hd' with hzv | ⟨huv, hzw⟩
    · subst hzv; exact agree_fst_snd_node hτ hh hs hX hE hw hz hp hq
    · subst huv; subst hzw; exact agree_fst_snd_mid hτ hh hs hX hE hw hp hq
  have fv : ∀ v w (hw : G.succ v = some w), (fst v w hw).Near C (4 * τ) X →
      (vrt (G := G)).Near C (4 * τ) X →
      ((fst v w hw).seg C).Z h X = ((vrt (G := G)).seg C).Z h X ∧
        ((fst v w hw).seg C).T h X = ((vrt (G := G)).seg C).T h X := by
    intro v w hw hp hq
    obtain ⟨l, -, -, hd⟩ := near_first hw hp
    obtain ⟨s, hd'⟩ := near_vert hq
    have hv := close_vertical_first C h40 (by linarith) hd hd'
    subst hv
    exact agree_fst_vrt hτ hh hs hX hE hw hp hq
  have sv : ∀ v w (hw : G.succ v = some w), (snd v w hw).Near C (4 * τ) X →
      (vrt (G := G)).Near C (4 * τ) X → False := by
    intro v w hw hp hq
    obtain ⟨l, -, -, hd⟩ := near_second hw hp
    obtain ⟨s, hd'⟩ := near_vert hq
    exact close_vertical_second C h40 (by linarith) hw hd hd'
  cases p with
  | fst v w hw =>
    cases q with
    | fst v' w' hw' =>
        obtain ⟨l, -, -, hd⟩ := near_first hw hp
        obtain ⟨l', -, -, hd'⟩ := near_first hw' hq
        have hv := close_first_first C h40 (by linarith) hd hd'
        subst hv
        have : w = w' := Option.some_injective _ (hw.symm.trans hw')
        subst this
        exact ⟨rfl, rfl⟩
    | snd u z hz => exact fs v w u z hw hz hp hq
    | vrt => exact fv v w hw hp hq
  | snd u z hz =>
    cases q with
    | fst v w hw => exact ⟨(fs v w u z hw hz hq hp).1.symm, (fs v w u z hw hz hq hp).2.symm⟩
    | snd u' z' hz' =>
        obtain ⟨l, -, -, hd⟩ := near_second hz hp
        obtain ⟨l', -, -, hd'⟩ := near_second hz' hq
        obtain ⟨h1, h2⟩ := close_second_second C h40 (by linarith) hz hz' hd hd'
        subst h1; subst h2
        exact ⟨rfl, rfl⟩
    | vrt => exact (sv u z hz hp hq).elim
  | vrt =>
    cases q with
    | fst v w hw => exact ⟨(fv v w hw hq hp).1.symm, (fv v w hw hq hp).2.symm⟩
    | snd u z hz => exact (sv u z hz hq hp).elim
    | vrt => exact ⟨rfl, rfl⟩

end Piece

end Lemmata.PolyhedralPPAD.Field
