module

public import Lemmata.PolyhedralPPAD.Field.Eval

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# `lem:field`

Manuscript: Section 6, `lem:field`, and the last paragraph of "Evaluating the field from the
lookups".

`field_eq`: at a box point farther than `4τ` from all endpoints other than `v_*`, with both
lookups satisfying `lem:lookup` and responsive, the evaluated field equals `G⋆` for a datum
satisfying the hypotheses of `lem:ideal` (or for no datum).

`lem_field`: either the label decoded from the first lookup is an endpoint other than `v_*`,
or an explicit box point `X'` has `⟨X' − X, G⟩ ≥ τ²/4 = g₀`.
-/

open scoped RealInnerProductSpace

namespace Lemmata.PolyhedralPPAD.Field

open Lemmata.PolyhedralPPAD.Logical

variable {m : ℕ} {G : Graph} {C : Code G m}
variable {σ τ h : ℝ} {o1 o2 : LkOut m} {d1 d2 : Option G.Lb} {X : St m}

lemma vrt_point (s : ℝ) : ((Piece.vrt (G := G)).seg C).P + s • ((Piece.vrt (G := G)).seg C).u =
    mk (C.c G.vs) (C.c G.vs) (2 - s) := by
  simp only [Piece.seg, segVert]; apply ext' <;> simp; ring

lemma sub_H (X : St m) (a : Fin m → ℝ) :
    X - mk a a X.t = (mk (X.x - a) (X.y - a) 0 : St m) := by
  apply ext' <;> simp

/-- The distance from `X` to a candidate matching a piece is at most the distance to any point
of the piece. -/
lemma cand_dist_le {k : Fin 3} {p : Piece G} (hm : (cand C o1 o2 k).Matches (p.seg C)) {s : ℝ}
    (hs0 : 0 ≤ s) (hsL : s ≤ (p.seg C).L) :
    (cand C o1 o2 k).dist X ≤ ‖X - ((p.seg C).P + s • (p.seg C).u)‖ := by
  rw [hm.dist]
  exact seg_dist_le (p.unit C) (by linarith [p.len_ge C]) hs0 hsL

/-- **The evaluated field is `G⋆`.** -/
theorem field_eq (hP : Params σ τ h) (hX : Box X) (hE : Excl C (4 * τ) X)
    (H : LookupHyp C σ o1 o2 d1 d2 X) :
    ∃ D : Option (St m × St m), fieldVal C σ τ h o1 o2 X = Gstar τ (C.c G.vs) (C.c G.vs) X D ∧
      (match D with
        | none => NoDatum τ (C.c G.vs) (C.c G.vs) X
        | some (Z, T) => Datum τ (C.c G.vs) (C.c G.vs) X Z T) := by
  have hτ := hP.tau
  have hw0 : ∀ k, 0 ≤ wt C σ τ o1 o2 X k := wt_nonneg hP
  set Sw := ∑ k, wt C σ τ o1 o2 X k with hS
  have hS0 : 0 ≤ Sw := Finset.sum_nonneg fun k _ => hw0 k
  have hle : ∀ k, wt C σ τ o1 o2 X k ≤ Sw := fun k =>
    Finset.single_le_sum (fun k _ => hw0 k) (Finset.mem_univ k)
  by_cases hex : ∃ k, 0 < wt C σ τ o1 o2 X k
  · obtain ⟨k0, hk0⟩ := hex
    obtain ⟨p0, hm0, hn0⟩ := cand_sound hP H k0 hk0
    set Z0 := (p0.seg C).Z h X
    set T0 := (p0.seg C).T h X
    refine ⟨some (Z0, T0), ?_, Piece.datum hτ hP.hh hP.small hX hE p0 hn0⟩
    have hΦ : ∀ k, wt C σ τ o1 o2 X k •
        PhiVal τ X ((cand C o1 o2 k).Z h X) ((cand C o1 o2 k).T h X) =
        wt C σ τ o1 o2 X k • PhiVal τ X Z0 T0 := by
      intro k
      rcases (hw0 k).lt_or_eq with hk | hk
      · obtain ⟨p, hm, hn⟩ := cand_sound hP H k hk
        obtain ⟨hz, ht⟩ := Piece.agree hτ hP.hh hP.small hX hE p p0 hn hn0
        rw [hm.Z, hm.T, hz, ht]
      · rw [← hk, zero_smul, zero_smul]
    have hsum : ∑ k, wt C σ τ o1 o2 X k •
        PhiVal τ X ((cand C o1 o2 k).Z h X) ((cand C o1 o2 k).T h X) = Sw • PhiVal τ X Z0 T0 := by
      rw [Finset.sum_congr rfl fun k _ => hΦ k, ← Finset.sum_smul]
    have hpos : 0 < Sw := lt_of_lt_of_le hk0 (hle k0)
    unfold fieldVal
    rw [hsum, ← hS]
    show _ = PhiVal τ X Z0 T0 + corr (C.c G.vs) (C.c G.vs) X
    rcases le_or_gt τ Sw with hτS | hτS
    · rw [max_eq_right hτS, max_eq_right (by linarith), zero_smul, add_zero, smul_smul,
        inv_mul_cancel₀ hpos.ne', one_smul]
    · -- the total weight is small: the datum is far and `Φ = e`
      have hfar : 3 * τ ≤ ‖X - Z0‖ := by
        by_contra hc; push Not at hc
        have hg := Piece.good hτ hP.hh hP.small hX hE p0 hn0
        obtain ⟨-, -, -, hon⟩ := Seg.seg_proj hg
        obtain ⟨q, s, hs0, hsL, hZ⟩ := p0.onL hg hon
        have hqn : q.Near C (4 * τ) X := ⟨s, hs0, hsL, by rw [← hZ]; linarith⟩
        obtain ⟨k, hm, hk⟩ := cand_complete hP H q hqn
        have hd := cand_dist_le (X := X) hm hs0 hsL
        rw [← hZ] at hd
        have : τ < wt C σ τ o1 o2 X k := by
          rw [hk]; exact lt_of_lt_of_le (by linarith) (le_max_left _ _)
        linarith [hle k]
      rw [PhiVal_far hτ hfar, max_eq_left hτS.le, max_eq_left (by linarith), ← add_smul,
        show Sw + (τ - Sw) = τ by ring, smul_smul, inv_mul_cancel₀ hτ.ne', one_smul]
  · push Not at hex
    have hz : ∀ k, wt C σ τ o1 o2 X k = 0 := fun k => le_antisymm (hex k) (hw0 k)
    have hSz : Sw = 0 := Finset.sum_eq_zero fun k _ => hz k
    refine ⟨none, ?_, ?_⟩
    · unfold fieldVal
      rw [← hS, hSz, Finset.sum_eq_zero fun k _ => by rw [hz k, zero_smul], zero_add,
        max_eq_left hτ.le, sub_zero, max_eq_left hτ.le, smul_smul, inv_mul_cancel₀ hτ.ne',
        one_smul]
      rfl
    · intro ht
      by_contra hc; push Not at hc
      have hXt := (abs_le.1 hX.2.2).2
      have hpt : ‖X - (((Piece.vrt (G := G)).seg C).P +
          (2 - X.t) • ((Piece.vrt (G := G)).seg C).u)‖ = rh (C.c G.vs) (C.c G.vs) X := by
        rw [vrt_point, show 2 - (2 - X.t) = X.t by ring, sub_H]; rfl
      have hL : (2 - X.t) ≤ ((Piece.vrt (G := G)).seg C).L := by
        simp only [Piece.seg, segVert]; linarith
      have hqn : (Piece.vrt (G := G)).Near C (4 * τ) X :=
        ⟨2 - X.t, by linarith, hL, by rw [hpt]; linarith⟩
      obtain ⟨k, hm, hk⟩ := cand_complete hP H _ hqn
      have hd := cand_dist_le (X := X) hm (by linarith : (0:ℝ) ≤ 2 - X.t) hL
      rw [hpt] at hd
      have : 0 < wt C σ τ o1 o2 X k := by
        rw [hk]; exact lt_of_lt_of_le (by linarith) (le_max_left _ _)
      linarith [hz k]

/-- **`lem:field`**: either the first lookup decodes an endpoint other than `v_*`, or an
explicit point of the box gains at least `g₀ = τ²/4` against the evaluated field. -/
theorem lem_field (hP : Params σ τ h) (hX : Box X) (H : LookupHyp C σ o1 o2 d1 d2 X) :
    (∃ v, d1 = some v ∧ ((G.pred v = none ∧ v ≠ G.vs) ∨ G.succ v = none)) ∨
      ∃ X', Box X' ∧ τ ^ 2 / 4 ≤ ⟪X' - X, fieldVal C σ τ h o1 o2 X⟫ := by
  by_cases hE : Excl C (4 * τ) X
  · right
    obtain ⟨D, hF, hD⟩ := field_eq hP hX hE H
    rw [hF]
    exact ideal_gain hP.tau hP.taus (C.abs_le_one G.vs) (C.abs_le_one G.vs) hX D hD
  · left
    unfold Excl at hE; push Not at hE
    obtain ⟨v, hv, hd⟩ := hE
    have h4 : 0 ≤ 4 * τ := by linarith [hP.tau]
    have hx : Code.nd2 X.x (C.c v) ≤ (σ / 16) ^ 2 := by
      have := nd2x_le h4 hd
      simp only [node_x] at this
      exact this.trans (pow_le_pow_left₀ h4 (by linarith [hP.sig]) 2)
    exact ⟨v, (H.g1.part2 X.x v hx (H.r1 v)).2, hv⟩

end Lemmata.PolyhedralPPAD.Field
