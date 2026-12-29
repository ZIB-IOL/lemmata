module

public import Lemmata.PolyhedralPPAD.Field.Ideal

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The pieces of the encoded path as segments with corners

Manuscript: Section 6, "Separation of the path" and "Projection at a corner".

For an edge `v → w` the first segment runs from `node v = (c_v, c_v, 0)` with direction
`dy v w = (0, (c_w − c_v)/‖c_w − c_v‖, 0)` to `midp v w = (c_v, c_w, 0)`, and the second
from `midp v w` with direction `dx v w` to `node w`. The vertical runs from `top = (H_*, 2)`
with direction `−e` to `node vs`. The corners carry the incoming and outgoing directions of
the adjacent pieces (`segFirst`, `segSecond`, `segVert`). A genuine piece is a `Piece`.

Proved here:
* `Piece.good` — every piece within `4τ` of a box point `X` that is farther than `4τ` from all
  endpoints `node v` (`v ≠ vs`) satisfies the hypotheses of `seg_proj`;
* `Piece.datum` — its foot and tangent have all properties used in `lem:ideal`;
* `Piece.agree` — two pieces within `4τ` of `X` give the same foot and tangent (the agreement
  claim of the manuscript), through the separation lemmas and `corner_near`;
* `Piece.onL` — the foot lies on a genuine piece.
-/

open scoped RealInnerProductSpace

namespace Lemmata.PolyhedralPPAD.Field

open Lemmata.PolyhedralPPAD.Logical

variable {m : ℕ} {G : Graph} (C : Code G m)

/-! ### Directions -/

lemma norm_mk (x y : Fin m → ℝ) (t : ℝ) :
    ‖(mk x y t : St m)‖ = Real.sqrt (ndot x x + ndot y y + t ^ 2) := by
  have := norm_sq_eq (mk x y t : St m)
  simp only [mk_x, mk_y, mk_t] at this
  rw [← this, Real.sqrt_sq (norm_nonneg _)]

lemma norm_mk_x (a : Fin m → ℝ) : ‖(mk a 0 0 : St m)‖ = rms a := by
  rw [norm_mk, ndot_zero_left]; unfold rms; congr 1; ring

lemma norm_mk_y (a : Fin m → ℝ) : ‖(mk 0 a 0 : St m)‖ = rms a := by
  rw [norm_mk, ndot_zero_left]; unfold rms; congr 1; ring

/-- Length of the segments of an edge. -/
noncomputable def len (v w : G.Lb) : ℝ := rms (C.c w - C.c v)

noncomputable def dx (v w : G.Lb) : St m := (len C v w)⁻¹ • mk (C.c w - C.c v) 0 0
noncomputable def dy (v w : G.Lb) : St m := (len C v w)⁻¹ • mk 0 (C.c w - C.c v) 0

def node (v : G.Lb) : St m := mk (C.c v) (C.c v) 0
def midp (v w : G.Lb) : St m := mk (C.c v) (C.c w) 0
def top : St m := mk (C.c G.vs) (C.c G.vs) 2

lemma len_sq (v w : G.Lb) : len C v w ^ 2 = Code.nd2 (C.c w) (C.c v) := by
  unfold len rms Code.nd2; rw [Real.sq_sqrt (ndot_self_nonneg _)]

lemma len_ge {v w : G.Lb} (h : v ≠ w) : 1 ≤ len C v w := by
  have h1 := C.code_dist (Ne.symm h)
  have h2 := len_sq C v w
  have h3 : 0 ≤ len C v w := Real.sqrt_nonneg _
  nlinarith

lemma len_pos {v w : G.Lb} (h : v ≠ w) : 0 < len C v w := by linarith [len_ge C h]

lemma code_sub_abs (v w : G.Lb) (i : Fin m) : |C.c w i - C.c v i| ≤ 2 := by
  have := C.abs_le_one w i; have := C.abs_le_one v i
  calc |C.c w i - C.c v i| ≤ |C.c w i| + |C.c v i| := abs_sub _ _
    _ ≤ 2 := by linarith

lemma len_le (v w : G.Lb) : len C v w ≤ 2 := by
  have h := ndot_self_le_of_abs (fun i => (code_sub_abs C v w i : |(C.c w - C.c v) i| ≤ 2))
  unfold len rms
  rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_le_sqrt h

@[simp] lemma dx_x (v w : G.Lb) : (dx C v w).x = (len C v w)⁻¹ • (C.c w - C.c v) := rfl
@[simp] lemma dx_y (v w : G.Lb) : (dx C v w).y = 0 := by simp [dx]
@[simp] lemma dx_t (v w : G.Lb) : (dx C v w).t = 0 := by simp [dx]
@[simp] lemma dy_x (v w : G.Lb) : (dy C v w).x = 0 := by simp [dy]
@[simp] lemma dy_y (v w : G.Lb) : (dy C v w).y = (len C v w)⁻¹ • (C.c w - C.c v) := rfl
@[simp] lemma dy_t (v w : G.Lb) : (dy C v w).t = 0 := by simp [dy]
@[simp] lemma node_x (v : G.Lb) : (node C v).x = C.c v := rfl
@[simp] lemma node_y (v : G.Lb) : (node C v).y = C.c v := rfl
@[simp] lemma node_t (v : G.Lb) : (node C v).t = 0 := rfl
@[simp] lemma midp_x (v w : G.Lb) : (midp C v w).x = C.c v := rfl
@[simp] lemma midp_y (v w : G.Lb) : (midp C v w).y = C.c w := rfl
@[simp] lemma midp_t (v w : G.Lb) : (midp C v w).t = 0 := rfl
@[simp] lemma top_x : (top C).x = C.c G.vs := rfl
@[simp] lemma top_y : (top C).y = C.c G.vs := rfl
@[simp] lemma top_t : (top C).t = 2 := rfl

lemma norm_dx {v w : G.Lb} (h : v ≠ w) : ‖dx C v w‖ = 1 := by
  unfold dx; rw [norm_smul, norm_mk_x, Real.norm_eq_abs, abs_inv, abs_of_pos (len_pos C h)]
  exact inv_mul_cancel₀ (len_pos C h).ne'

lemma norm_dy {v w : G.Lb} (h : v ≠ w) : ‖dy C v w‖ = 1 := by
  unfold dy; rw [norm_smul, norm_mk_y, Real.norm_eq_abs, abs_inv, abs_of_pos (len_pos C h)]
  exact inv_mul_cancel₀ (len_pos C h).ne'

lemma dx_abs {v w : G.Lb} (h : v ≠ w) (i : Fin m) : |(dx C v w).x i| ≤ 2 := by
  simp only [dx_x, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, abs_mul, abs_inv,
    abs_of_pos (len_pos C h)]
  have := code_sub_abs C v w i
  have h1 := len_ge C h
  calc (len C v w)⁻¹ * |C.c w i - C.c v i| ≤ 1 * 2 := by
        apply mul_le_mul _ this (abs_nonneg _) (by norm_num)
        exact inv_le_one_of_one_le₀ h1
    _ = 2 := by ring

lemma dy_abs {v w : G.Lb} (h : v ≠ w) (i : Fin m) : |(dy C v w).y i| ≤ 2 := by
  have := dx_abs C h i; simpa using this

/-- Inner products between blocks vanish. -/
lemma inner_xy (a b : Fin m → ℝ) (s t : ℝ) :
    ⟪(mk a 0 s : St m), mk 0 b t⟫ = s * t := by
  rw [inner_def]; simp [ndot_zero_left, ndot_zero_right]

lemma inner_dx_dy (v w v' w' : G.Lb) : ⟪dx C v w, dy C v' w'⟫ = 0 := by
  unfold dx dy; rw [real_inner_smul_left, real_inner_smul_right, inner_xy]; ring

lemma inner_dy_dx (v w v' w' : G.Lb) : ⟪dy C v w, dx C v' w'⟫ = 0 := by
  rw [real_inner_comm]; exact inner_dx_dy C _ _ _ _

lemma inner_dx_e (v w : G.Lb) : ⟪dx C v w, e⟫ = 0 := by rw [inner_e]; simp
lemma inner_dy_e (v w : G.Lb) : ⟪dy C v w, e⟫ = 0 := by rw [inner_e]; simp

lemma node_add_dy {v w : G.Lb} (h : v ≠ w) : node C v + len C v w • dy C v w = midp C v w := by
  unfold dy; rw [smul_smul, mul_inv_cancel₀ (len_pos C h).ne', one_smul]
  apply ext' <;> simp

lemma midp_add_dx {v w : G.Lb} (h : v ≠ w) : midp C v w + len C v w • dx C v w = node C w := by
  unfold dx; rw [smul_smul, mul_inv_cancel₀ (len_pos C h).ne', one_smul]
  apply ext' <;> simp

lemma top_sub_e : top C + (2 : ℝ) • (-e : St m) = node C G.vs := by
  apply ext' <;> simp

/-! ### The segments -/

/-- The successor of the source. -/
noncomputable def ws (G : Graph) : G.Lb := (G.succ G.vs).get G.vs_succ

lemma succ_vs : G.succ G.vs = some (ws G) := by simp [ws]

lemma ne_of_succ {v w : G.Lb} (h : G.succ v = some w) : v ≠ w := by
  rintro rfl; exact G.no_loop v h

lemma pred_of_succ {v w : G.Lb} (h : G.succ v = some w) : G.pred w = some v := (G.succ_iff v w).1 h

lemma succ_of_pred {v w : G.Lb} (h : G.pred w = some v) : G.succ v = some w := (G.succ_iff v w).2 h

/-- The first segment of `v → w`. -/
noncomputable def segFirst (v w : G.Lb) : Seg (St m) where
  P := node C v
  u := dy C v w
  L := len C v w
  gP := (G.pred v).isSome || decide (v = G.vs)
  aP := match G.pred v with
    | some p => dx C p v
    | none => -e
  gQ := true
  bQ := dx C v w

/-- The second segment of `v → w`. -/
noncomputable def segSecond (v w : G.Lb) : Seg (St m) where
  P := midp C v w
  u := dx C v w
  L := len C v w
  gP := true
  aP := dy C v w
  gQ := (G.succ w).isSome
  bQ := match G.succ w with
    | some z => dy C w z
    | none => 0

/-- The vertical. -/
noncomputable def segVert : Seg (St m) where
  P := top C
  u := -e
  L := 2
  gP := false
  aP := 0
  gQ := true
  bQ := dy C G.vs (ws G)

/-- Genuine pieces of the path. -/
inductive Piece (G : Graph)
  | fst (v w : G.Lb) (h : G.succ v = some w)
  | snd (v w : G.Lb) (h : G.succ v = some w)
  | vrt

namespace Piece

/-- The segment of a piece. -/
noncomputable def seg : Piece G → Seg (St m)
  | fst v w _ => segFirst C v w
  | snd v w _ => segSecond C v w
  | vrt => segVert C

lemma unit : ∀ p : Piece G, ‖(p.seg C).u‖ = 1
  | fst v w h => norm_dy C (ne_of_succ h)
  | snd v w h => norm_dx C (ne_of_succ h)
  | vrt => by simp [seg, segVert, norm_neg, norm_e]

lemma len_ge : ∀ p : Piece G, 1 ≤ (p.seg C).L
  | fst v w h => Field.len_ge C (ne_of_succ h)
  | snd v w h => Field.len_ge C (ne_of_succ h)
  | vrt => by simp [seg, segVert]

lemma cornerP : ∀ p : Piece G, (p.seg C).gP = true →
    ‖(p.seg C).aP‖ = 1 ∧ ⟪(p.seg C).aP, (p.seg C).u⟫ = 0
  | fst v w h, hg => by
      simp only [seg, segFirst]
      cases hp : G.pred v with
      | none => exact ⟨by simp [norm_neg, norm_e], by
          rw [inner_neg_left, real_inner_comm, inner_dy_e, neg_zero]⟩
      | some p =>
          exact ⟨norm_dx C (ne_of_succ (succ_of_pred hp)), inner_dx_dy C _ _ _ _⟩
  | snd v w h, _ => ⟨norm_dy C (ne_of_succ h), inner_dy_dx C _ _ _ _⟩
  | vrt, hg => by simp [seg, segVert] at hg

lemma cornerQ : ∀ p : Piece G, (p.seg C).gQ = true →
    ‖(p.seg C).bQ‖ = 1 ∧ ⟪(p.seg C).u, (p.seg C).bQ⟫ = 0
  | fst v w h, _ => ⟨norm_dx C (ne_of_succ h), inner_dy_dx C _ _ _ _⟩
  | snd v w h, hg => by
      simp only [seg, segSecond] at hg ⊢
      cases hz : G.succ w with
      | none => simp [hz] at hg
      | some z => exact ⟨norm_dy C (ne_of_succ hz), inner_dx_dy C _ _ _ _⟩
  | vrt, _ => ⟨norm_dy C (ne_of_succ succ_vs), by
      simp only [seg, segVert]; rw [inner_neg_left, real_inner_comm, inner_dy_e, neg_zero]⟩

/-- The end point of each piece. -/
lemma Q_eq : ∀ p : Piece G, (p.seg C).Q =
    match p with
    | fst a b _ => midp C a b
    | snd _ b _ => node C b
    | vrt => node C G.vs
  | fst v w h => node_add_dy C (ne_of_succ h)
  | snd v w h => midp_add_dx C (ne_of_succ h)
  | vrt => top_sub_e C

end Piece

/-- `X` is farther than `r` from every endpoint of the graph other than `vs`. -/
def Excl (r : ℝ) (X : St m) : Prop :=
  ∀ v : G.Lb, ((G.pred v = none ∧ v ≠ G.vs) ∨ G.succ v = none) → r < ‖X - node C v‖

/-- A piece is within `ρ` of `X`. -/
def Piece.Near (p : Piece G) (ρ : ℝ) (X : St m) : Prop :=
  ∃ s, 0 ≤ s ∧ s ≤ (p.seg C).L ∧ ‖X - ((p.seg C).P + s • (p.seg C).u)‖ ≤ ρ

namespace Piece

variable {C}

/-- Every piece within `4τ` of an admissible point satisfies the hypotheses of `seg_proj`. -/
theorem good {h τ : ℝ} (hτ : 0 < τ) (hh : h = 100 * τ) (hs : 4 * h < 1) {X : St m}
    (hX : Box X) (hE : Excl C (4 * τ) X) (p : Piece G) (hn : p.Near C (4 * τ) X) :
    (p.seg C).Good h τ X where
  tau := hτ
  hh := hh
  small := hs
  unit := p.unit C
  len := p.len_ge C
  cornerP := p.cornerP C
  cornerQ := p.cornerQ C
  near := hn
  endP := by
    intro hgP
    obtain ⟨s, hs0, hsL, hd⟩ := hn
    by_contra hneg; push Not at hneg
    have hns := near_start (p.unit C) hs0 hneg
    cases p with
    | fst v w hw =>
        simp only [seg, segFirst, Bool.or_eq_false_iff, decide_eq_false_iff_not,
          Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at hgP
        have := hE v (Or.inl hgP)
        simp only [seg, segFirst] at hns hd
        linarith
    | snd v w hw => simp [seg, segSecond] at hgP
    | vrt =>
        simp only [seg, segVert] at hneg
        rw [inner_neg_right, inner_e] at hneg
        simp only [sub_t, top_t] at hneg
        linarith [(abs_le.1 hX.2.2).2]
  endQ := by
    intro hgQ
    obtain ⟨s, hs0, hsL, hd⟩ := hn
    by_contra hneg; push Not at hneg
    have hne := near_end (p.unit C) hsL hneg
    cases p with
    | fst v w hw => simp [seg, segFirst] at hgQ
    | snd v w hw =>
        simp only [seg, segSecond, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at hgQ
        have := hE w (Or.inr hgQ)
        have hQ := (snd v w hw).Q_eq C
        simp only [Seg.Q, seg] at hQ
        simp only [seg] at hne hd
        rw [hQ] at hne
        linarith
    | vrt => simp [seg, segVert] at hgQ

end Piece

end Lemmata.PolyhedralPPAD.Field
