module

public import Lemmata.PolyhedralPPAD.Field.SegR

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Evaluating the field from the lookups, and `lem:field`

Manuscript: Section 6, "Evaluating the field from the lookups", and `lem:field`.

The two lookups are abstracted by their visible outputs `LkOut` (primary, successor and
predecessor sign arrays, successor and predecessor flags) together with a decoded label, and
by the two guarantees of `lem:lookup` (`LookupGuar`). These guarantees are exactly the
statement of `lem:lookup`; they are hypotheses here and are discharged by the lookup
construction (`Lookup/`), not assumed in the final theorem.

From the saturated outputs the field uses three candidate segments (`cand`): the first
segment out of the label of the first lookup, the second segment into the label of the second
lookup, and the vertical. Their weights are lookup weight × flag × `[4τ − d]₊`. The field
(`fieldVal`) averages the values `eq:Phi` with these weights, adds `e` at weight `[τ − Σ]₊`,
divides by `max(τ, Σ)` and adds the correction of `eq:G`.

`field_eq` shows that this field equals `G⋆` for a datum satisfying the hypotheses of
`lem:ideal`, at every box point farther than `4τ` from the endpoints, when both lookups are
responsive. `lem_field` combines this with `ideal_gain` and with the decoding of an endpoint
when the point is near one: either the decoded label of the first lookup is an endpoint
other than `v_*`, or an explicit box point gains at least `τ²/4`.
-/

open scoped RealInnerProductSpace

namespace Lemmata.PolyhedralPPAD.Field

open Lemmata.PolyhedralPPAD.Logical

variable {m : ℕ} {G : Graph} (C : Code G m)

/-- Visible outputs of a lookup. -/
structure LkOut (m : ℕ) where
  cb : Fin m → ℝ
  cp : Fin m → ℝ
  cm : Fin m → ℝ
  fp : ℝ
  fm : ℝ

/-- The code word of a neighbour, or of the label itself if there is none. -/
def nbr (o : Option G.Lb) (v : G.Lb) : Fin m → ℝ :=
  match o with
  | some w => C.c w
  | none => C.c v

/-- A flag. -/
def flag {α : Type} (o : Option α) : ℝ := if o.isSome then 1 else 0

/-- The outputs are within `1/4` of the deterministic lift of `v`. -/
structure CloseLift (o : LkOut m) (v : G.Lb) : Prop where
  cb : ∀ i, |o.cb i - C.c v i| ≤ 1 / 4
  cp : ∀ i, |o.cp i - nbr C (G.succ v) v i| ≤ 1 / 4
  cm : ∀ i, |o.cm i - nbr C (G.pred v) v i| ≤ 1 / 4
  fp : |o.fp - flag (G.succ v)| ≤ 1 / 4
  fm : |o.fm - flag (G.pred v)| ≤ 1 / 4

/-- The two guarantees of `lem:lookup` for an output with decoded label `dec`. -/
structure LookupGuar (σ : ℝ) (o : LkOut m) (dec : Option G.Lb) : Prop where
  part1 : 1 - ndot o.cb o.cb ≤ 2 * σ → ∃ v, dec = some v ∧ CloseLift C o v
  part2 : ∀ (x : Fin m → ℝ) (v : G.Lb), Code.nd2 x (C.c v) ≤ (σ / 16) ^ 2 →
    ndot x (C.c v - o.cb) ≤ σ / 16 → 1 - ndot o.cb o.cb ≤ σ ∧ dec = some v

/-- Responsiveness of a lookup at an array `x`. -/
def Responsive (σ : ℝ) (o : LkOut m) (x : Fin m → ℝ) : Prop :=
  ∀ v : G.Lb, ndot x (C.c v - o.cb) ≤ σ / 16

/-! ### Saturation -/

noncomputable def satc (c : Fin m → ℝ) : Fin m → ℝ := fun i => clip (4 / 3 * c i)
noncomputable def satf (f : ℝ) : ℝ := clip01 (2 * f - 1 / 2)

lemma satc_eq {c : Fin m → ℝ} {d : Fin m → ℝ} (hd : ∀ i, d i = 1 ∨ d i = -1)
    (h : ∀ i, |c i - d i| ≤ 1 / 4) : satc c = d := by
  funext i
  unfold satc clip
  have hi := abs_le.1 (h i)
  rcases hd i with h1 | h1 <;> rw [h1] at hi ⊢
  · rw [min_eq_left (by linarith), max_eq_right (by norm_num)]
  · rw [min_eq_right (by linarith), max_eq_left (by linarith)]

lemma satf_eq {f b : ℝ} (hb : b = 0 ∨ b = 1) (h : |f - b| ≤ 1 / 4) : satf f = b := by
  unfold satf
  have hi := abs_le.1 h
  rcases hb with h1 | h1 <;> rw [h1] at hi ⊢
  · exact clip01_of_le_zero (by linarith)
  · exact clip01_of_one_le (by linarith)

lemma flag_01 {α : Type} (o : Option α) : flag o = 0 ∨ flag o = 1 := by
  unfold flag; split_ifs <;> simp

lemma nbr_sign (o : Option G.Lb) (v : G.Lb) (i : Fin m) :
    nbr C o v i = 1 ∨ nbr C o v i = -1 := by
  cases o <;> exact C.sign _ i

/-- The lookup weight `clip₀₁((2σ − (1 − ‖c̄‖²))/σ)`. -/
noncomputable def lam (σ : ℝ) (o : LkOut m) : ℝ := clip01 ((2 * σ - (1 - ndot o.cb o.cb)) / σ)

/-- Saturated outputs of a lookup close to the lift of `v` are exactly the lift. -/
structure SatLift (o : LkOut m) (v : G.Lb) : Prop where
  cb : satc o.cb = C.c v
  cp : satc o.cp = nbr C (G.succ v) v
  cm : satc o.cm = nbr C (G.pred v) v
  fp : satf o.fp = flag (G.succ v)
  fm : satf o.fm = flag (G.pred v)

lemma CloseLift.sat {o : LkOut m} {v : G.Lb} (h : CloseLift C o v) : SatLift C o v where
  cb := satc_eq (C.sign v) h.cb
  cp := satc_eq (nbr_sign C _ v) h.cp
  cm := satc_eq (nbr_sign C _ v) h.cm
  fp := satf_eq (flag_01 _) h.fp
  fm := satf_eq (flag_01 _) h.fm

/-! ### The candidate segments -/

/-- Normalized direction with denominator bounded below by one. -/
noncomputable def ndir (a : Fin m → ℝ) : ℝ := (max 1 (rms a))⁻¹

/-- The first segment read from the first lookup. -/
noncomputable def seg1 (o : LkOut m) : SegR (St m) :=
  let c := satc o.cb
  let cp := satc o.cp
  let cm := satc o.cm
  let test := clip01 (2 - 4 * rms (c - C.c G.vs))
  { P := mk c c 0
    u := ndir (cp - c) • mk 0 (cp - c) 0
    L := rms (cp - c)
    γP := satf o.fm + test
    aP := satf o.fm • (ndir (c - cm) • mk (c - cm) 0 0) + test • (-e)
    γQ := 1
    bQ := ndir (cp - c) • mk (cp - c) 0 0 }

/-- The second segment read from the second lookup. -/
noncomputable def seg2 (o : LkOut m) : SegR (St m) :=
  let c := satc o.cb
  let cp := satc o.cp
  let cm := satc o.cm
  { P := mk cm c 0
    u := ndir (c - cm) • mk (c - cm) 0 0
    L := rms (c - cm)
    γP := 1
    aP := ndir (c - cm) • mk 0 (c - cm) 0
    γQ := satf o.fp
    bQ := ndir (cp - c) • mk 0 (cp - c) 0 }

/-- The vertical, from the constant arrays `c_vs` and `c_ws`. -/
noncomputable def seg3 : SegR (St m) :=
  { P := mk (C.c G.vs) (C.c G.vs) 2
    u := -e
    L := 2
    γP := 0
    aP := 0
    γQ := 1
    bQ := ndir (C.c (ws G) - C.c G.vs) • mk 0 (C.c (ws G) - C.c G.vs) 0 }

/-- The three candidates. -/
noncomputable def cand (o1 o2 : LkOut m) : Fin 3 → SegR (St m) :=
  ![seg1 C o1, seg2 o2, seg3 C]

/-- Their gates. -/
noncomputable def gate (σ : ℝ) (o1 o2 : LkOut m) : Fin 3 → ℝ :=
  ![lam σ o1 * satf o1.fp, lam σ o2 * satf o2.fm, 1]

/-- Weights `gate · [4τ − d]₊`. -/
noncomputable def wt (σ τ : ℝ) (o1 o2 : LkOut m) (X : St m) (k : Fin 3) : ℝ :=
  gate σ o1 o2 k * max (4 * τ - (cand C o1 o2 k).dist X) 0

/-- The evaluated field. -/
noncomputable def fieldVal (σ τ h : ℝ) (o1 o2 : LkOut m) (X : St m) : St m :=
  (max τ (∑ k, wt C σ τ o1 o2 X k))⁻¹ •
      (∑ k, wt C σ τ o1 o2 X k •
          PhiVal τ X ((cand C o1 o2 k).Z h X) ((cand C o1 o2 k).T h X) +
        max (τ - ∑ k, wt C σ τ o1 o2 X k) 0 • e) +
    corr (C.c G.vs) (C.c G.vs) X

/-! ### Matching the genuine pieces -/

lemma rms_code_sub {v w : G.Lb} (h : v ≠ w) : rms (C.c w - C.c v) = len C v w := rfl

lemma ndir_code {v w : G.Lb} (h : v ≠ w) : ndir (C.c w - C.c v) = (len C v w)⁻¹ := by
  unfold ndir; rw [rms_code_sub C h, max_eq_right (len_ge C h)]

lemma rms_ge_of_ne {v w : G.Lb} (h : v ≠ w) : 1 ≤ rms (C.c w - C.c v) := len_ge C h

lemma test_zero : clip01 (2 - 4 * rms (0 : Fin m → ℝ)) = 1 := by
  unfold rms ndot dot; simp; exact clip01_of_one_le (by norm_num)

lemma test_vs : clip01 (2 - 4 * rms (C.c G.vs - C.c G.vs)) = 1 := by
  rw [sub_self]; exact test_zero

lemma test_ne {v : G.Lb} (h : v ≠ G.vs) : clip01 (2 - 4 * rms (C.c v - C.c G.vs)) = 0 := by
  apply clip01_of_le_zero
  have := rms_ge_of_ne C (Ne.symm h)
  linarith

lemma seg1_matches {o : LkOut m} {v w : G.Lb} (hs : SatLift C o v) (hw : G.succ v = some w) :
    (seg1 C o).Matches ((Piece.fst v w hw).seg C) := by
  have hne := ne_of_succ hw
  have hcp : satc o.cp = C.c w := by rw [hs.cp, hw]; rfl
  have hfp : satf o.fp = 1 := by rw [hs.fp, hw]; simp [flag]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [seg1, Piece.seg, segFirst, hs.cb]; rfl
  · simp only [seg1, Piece.seg, segFirst, hs.cb, hcp, ndir_code C hne]; rfl
  · simp only [seg1, Piece.seg, segFirst, hs.cb, hcp]; rfl
  · simp only [seg1, Piece.seg, segFirst, hs.cb, hs.fm]
    obtain hp | ⟨p, hp⟩ : G.pred v = none ∨ ∃ p, G.pred v = some p := by
      cases G.pred v <;> simp
    · simp only [hp]
      by_cases hv : v = G.vs
      · subst hv; simp [flag, test_zero]
      · simp [flag, test_ne C hv, hv]
    · have hv : v ≠ G.vs := by
        rintro rfl; rw [G.vs_src] at hp; cases hp
      simp only [hp]; simp [flag, test_ne C hv]
  · simp [seg1, Piece.seg, segFirst]
  · intro hg
    simp only [seg1, Piece.seg, segFirst, hs.cb, hs.cm, hs.fm] at hg ⊢
    cases hp : G.pred v with
    | none =>
        have hv : v = G.vs := by simpa [hp] using hg
        subst hv
        simp [flag, nbr, test_zero]
    | some p =>
        have hv : v ≠ G.vs := by
          rintro rfl; rw [G.vs_src] at hp; cases hp
        have hne' := ne_of_succ (succ_of_pred hp)
        simp only [flag, nbr, Option.isSome_some, ite_true, one_smul, test_ne C hv,
          zero_smul, add_zero, ndir_code C hne']
        rfl
  · intro _
    simp only [seg1, Piece.seg, segFirst, hs.cb, hcp, ndir_code C hne]; rfl

lemma seg2_matches {o : LkOut m} {u w : G.Lb} (hs : SatLift C o w) (hu : G.succ u = some w) :
    (seg2 o).Matches ((Piece.snd u w hu).seg C) := by
  have hne := ne_of_succ hu
  have hp := pred_of_succ hu
  have hcm : satc o.cm = C.c u := by rw [hs.cm, hp]; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [seg2, Piece.seg, segSecond, hs.cb, hcm]; rfl
  · simp only [seg2, Piece.seg, segSecond, hs.cb, hcm, ndir_code C hne]; rfl
  · simp only [seg2, Piece.seg, segSecond, hs.cb, hcm]; rfl
  · simp [seg2, Piece.seg, segSecond]
  · show satf o.fp = _
    rw [hs.fp]; unfold flag
    have : ((Piece.snd u w hu).seg C).gQ = (G.succ w).isSome := rfl
    rw [this]
  · intro _
    simp only [seg2, Piece.seg, segSecond, hs.cb, hcm, ndir_code C hne]; rfl
  · intro hg
    simp only [Piece.seg, segSecond] at hg ⊢
    cases hz : G.succ w with
    | none => simp [hz] at hg
    | some z =>
        have hne' := ne_of_succ hz
        have hcp : satc o.cp = C.c z := by rw [hs.cp, hz]; rfl
        simp only [seg2, hs.cb, hcp, ndir_code C hne']
        rfl

lemma seg3_matches : (seg3 C).Matches ((Piece.vrt (G := G)).seg C) := by
  have hne := ne_of_succ (succ_vs (G := G))
  refine ⟨rfl, rfl, rfl, by simp [seg3, Piece.seg, segVert], by simp [seg3, Piece.seg, segVert],
    fun h => by simp [Piece.seg, segVert] at h, fun _ => ?_⟩
  simp only [seg3, Piece.seg, segVert, ndir_code C hne]; rfl

/-! ### Soundness and completeness of the candidates -/

/-- Parameters of the field: `h = 100τ`, `4h < 1`, `τ ≤ 1/1000`, `64τ ≤ σ`. -/
structure Params (σ τ h : ℝ) : Prop where
  tau : 0 < τ
  hh : h = 100 * τ
  small : 4 * h < 1
  taus : τ ≤ 1 / 1000
  sig : 64 * τ ≤ σ

/-- Hypotheses on the two lookups at a state. -/
structure LookupHyp (σ : ℝ) (o1 o2 : LkOut m) (d1 d2 : Option G.Lb) (X : St m) : Prop where
  g1 : LookupGuar C σ o1 d1
  g2 : LookupGuar C σ o2 d2
  r1 : Responsive C σ o1 X.x
  r2 : Responsive C σ o2 X.y

variable {C}

lemma lam_pos {σ : ℝ} (hσ : 0 < σ) {o : LkOut m} (h : 0 < lam σ o) :
    1 - ndot o.cb o.cb ≤ 2 * σ := by
  by_contra hc; push Not at hc
  have : lam σ o = 0 := by
    unfold lam; apply clip01_of_le_zero
    apply div_nonpos_of_nonpos_of_nonneg (by linarith) hσ.le
  linarith

lemma lam_one {σ : ℝ} (hσ : 0 < σ) {o : LkOut m} (h : 1 - ndot o.cb o.cb ≤ σ) : lam σ o = 1 := by
  unfold lam; apply clip01_of_one_le; rw [le_div_iff₀ hσ]; linarith

lemma Piece.dist_eq {o : SegR (St m)} {p : Piece G} (hm : o.Matches (p.seg C)) (X : St m) :
    o.dist X ≤ ‖X - ((p.seg C).P + (max 0 (min (p.seg C).L ⟪X - (p.seg C).P, (p.seg C).u⟫)) •
      (p.seg C).u)‖ := (hm.dist X).le

variable {σ τ h : ℝ} {o1 o2 : LkOut m} {d1 d2 : Option G.Lb} {X : St m}

lemma wt_nonneg (hP : Params σ τ h) (k : Fin 3) : 0 ≤ wt C σ τ o1 o2 X k := by
  unfold wt
  refine mul_nonneg ?_ (le_max_right _ _)
  fin_cases k
  · exact mul_nonneg (clip01_mem _).1 (clip01_mem _).1
  · exact mul_nonneg (clip01_mem _).1 (clip01_mem _).1
  · simp [gate]

/-- Soundness: a candidate of positive weight is a genuine piece within `4τ`. -/
lemma cand_sound (hP : Params σ τ h) (H : LookupHyp C σ o1 o2 d1 d2 X) (k : Fin 3)
    (hk : 0 < wt C σ τ o1 o2 X k) :
    ∃ p : Piece G, (cand C o1 o2 k).Matches (p.seg C) ∧ p.Near C (4 * τ) X := by
  have hσ : 0 < σ := by linarith [hP.sig, hP.tau]
  unfold wt at hk
  have hg := (pos_and_pos_or_neg_and_neg_of_mul_pos hk).resolve_right
    (fun h => absurd h.2 (not_lt.2 (le_max_right _ _)))
  obtain ⟨hgate, hd⟩ := hg
  have hdist : (cand C o1 o2 k).dist X < 4 * τ := by
    by_contra hc; push Not at hc
    rw [max_eq_right (by linarith)] at hd; exact lt_irrefl _ hd
  have near_of : ∀ p : Piece G, (cand C o1 o2 k).Matches (p.seg C) → p.Near C (4 * τ) X := by
    intro p hm
    have hL : 0 ≤ (p.seg C).L := by linarith [p.len_ge C]
    refine ⟨max 0 (min (p.seg C).L ⟪X - (p.seg C).P, (p.seg C).u⟫), (seg_par_mem hL).1,
      (seg_par_mem hL).2, ?_⟩
    rw [← hm.dist]; exact hdist.le
  fin_cases k
  · -- first lookup
    simp only [gate] at hgate
    have hl : 0 < lam σ o1 := (pos_and_pos_or_neg_and_neg_of_mul_pos hgate).resolve_right
      (fun h => absurd h.1 (not_lt.2 (clip01_mem _).1)) |>.1
    have hf : 0 < satf o1.fp := (pos_and_pos_or_neg_and_neg_of_mul_pos hgate).resolve_right
      (fun h => absurd h.1 (not_lt.2 (clip01_mem _).1)) |>.2
    obtain ⟨v, -, hcl⟩ := H.g1.part1 (lam_pos hσ hl)
    have hs := hcl.sat
    cases hw : G.succ v with
    | none => rw [hs.fp, hw] at hf; simp [flag] at hf
    | some w =>
        have hm := seg1_matches C hs hw
        exact ⟨_, hm, near_of _ hm⟩
  · simp only [gate] at hgate
    have hl : 0 < lam σ o2 := (pos_and_pos_or_neg_and_neg_of_mul_pos hgate).resolve_right
      (fun h => absurd h.1 (not_lt.2 (clip01_mem _).1)) |>.1
    have hf : 0 < satf o2.fm := (pos_and_pos_or_neg_and_neg_of_mul_pos hgate).resolve_right
      (fun h => absurd h.1 (not_lt.2 (clip01_mem _).1)) |>.2
    obtain ⟨w, -, hcl⟩ := H.g2.part1 (lam_pos hσ hl)
    have hs := hcl.sat
    cases hu : G.pred w with
    | none => rw [hs.fm, hu] at hf; simp [flag] at hf
    | some u =>
        have hm := seg2_matches C hs (succ_of_pred hu)
        exact ⟨_, hm, near_of _ hm⟩
  · exact ⟨_, seg3_matches C, near_of _ (seg3_matches C)⟩

/-- A near point gives a closeness of code words in one block. -/
lemma nd2_of_near {X Y : St m} {ρ : ℝ} (hρ : 0 ≤ ρ) (h : ‖X - Y‖ ≤ ρ) :
    Code.nd2 X.x Y.x ≤ ρ ^ 2 ∧ Code.nd2 X.y Y.y ≤ ρ ^ 2 :=
  ⟨nd2x_le hρ h, nd2y_le hρ h⟩

/-- Completeness: every genuine piece within `4τ` is a candidate with full weight. -/
lemma cand_complete (hP : Params σ τ h) (H : LookupHyp C σ o1 o2 d1 d2 X) (p : Piece G)
    (hn : p.Near C (4 * τ) X) :
    ∃ k, (cand C o1 o2 k).Matches (p.seg C) ∧
      wt C σ τ o1 o2 X k = max (4 * τ - (cand C o1 o2 k).dist X) 0 := by
  have hσ : 0 < σ := by linarith [hP.sig, hP.tau]
  have h4 : 0 ≤ 4 * τ := by linarith [hP.tau]
  have hρ : (4 * τ) ^ 2 ≤ (σ / 16) ^ 2 := by
    apply pow_le_pow_left₀ h4; linarith [hP.sig]
  obtain ⟨s, hs0, hsL, hd⟩ := hn
  have hb := nd2_of_near h4 hd
  cases p with
  | fst v w hw =>
      simp only [Piece.seg, segFirst] at hb
      have hx : Code.nd2 X.x (C.c v) ≤ (σ / 16) ^ 2 := by
        have := hb.1; simp at this; linarith
      obtain ⟨hu1, hdec⟩ := H.g1.part2 X.x v hx (H.r1 v)
      obtain ⟨v', hv', hcl⟩ := H.g1.part1 (by linarith)
      rw [hdec] at hv'; cases hv'
      have hs := hcl.sat
      refine ⟨0, seg1_matches C hs hw, ?_⟩
      have hf : satf o1.fp = 1 := by rw [hs.fp, hw]; simp [flag]
      simp [wt, gate, lam_one hσ hu1, hf]
  | snd u w hu =>
      simp only [Piece.seg, segSecond] at hb
      have hy : Code.nd2 X.y (C.c w) ≤ (σ / 16) ^ 2 := by
        have := hb.2; simp at this; linarith
      obtain ⟨hu1, hdec⟩ := H.g2.part2 X.y w hy (H.r2 w)
      obtain ⟨w', hw', hcl⟩ := H.g2.part1 (by linarith)
      rw [hdec] at hw'; cases hw'
      have hs := hcl.sat
      refine ⟨1, seg2_matches C hs hu, ?_⟩
      have hf : satf o2.fm = 1 := by rw [hs.fm, pred_of_succ hu]; simp [flag]
      simp [wt, gate, lam_one hσ hu1, hf]
  | vrt => exact ⟨2, seg3_matches C, by simp [wt, gate]⟩

end Lemmata.PolyhedralPPAD.Field
