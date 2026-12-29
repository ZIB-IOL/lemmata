module

public import Lemmata.PolyhedralPPAD.Field.State

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The encoded path and its separation

Manuscript: Section 6, "Separation of the path".

A `Graph` is the abstract output of `lem:graph`: valid labels with partial successor and
predecessor maps that are mutually inverse, no loops, and an explicit source `vs`. A `Code`
assigns to every label a sign word `c_v ∈ {±1}^m` with `⟨c_v, c_w⟩_m ≤ 1/8` for distinct
labels, as produced by `lem:walsh` and the tensor code.

For an edge `v → w` the first segment runs from `(c_v, c_v, 0)` to `(c_v, c_w, 0)`, and the
second from `(c_v, c_w, 0)` to `(c_w, c_w, 0)`. The vertical runs from `(H_*, 2)` down to
`(H_*, 0)`, where `H_* = (c_vs, c_vs)`.

Proved here:
* `code_sep` — a code word is at normalized distance at least `√3/2` from every convex
  combination of two other code words;
* `close_first_first` — two first segments within `1/4` of a common point belong to the
  same edge, and `close_second_second` is the same for second segments;
* `close_first_second` — a first and a second segment within `1/4` of a common point are
  incident: a common vertex, or the middle of one edge;
* `close_vertical` — only the first segment out of `vs` comes near the vertical.
-/

open Finset

namespace Lemmata.PolyhedralPPAD.Field

/-- The abstract local graph. -/
structure Graph where
  Lb : Type
  [dec : DecidableEq Lb]
  succ : Lb → Option Lb
  pred : Lb → Option Lb
  succ_iff : ∀ v w, succ v = some w ↔ pred w = some v
  no_loop : ∀ v, succ v ≠ some v
  vs : Lb
  vs_src : pred vs = none
  vs_succ : (succ vs).isSome

attribute [instance] Graph.dec

variable {m : ℕ}

/-- Code words. -/
structure Code (G : Graph) (m : ℕ) where
  c : G.Lb → Fin m → ℝ
  sign : ∀ v i, c v i = 1 ∨ c v i = -1
  corr : ∀ v w, v ≠ w → ndot (c v) (c w) ≤ 1 / 8
  pos : 0 < m

namespace Code

variable {G : Graph} (C : Code G m)

lemma sq_one (v : G.Lb) (i : Fin m) : C.c v i * C.c v i = 1 := by
  rcases C.sign v i with h | h <;> rw [h] <;> norm_num

lemma ndot_self (v : G.Lb) : ndot (C.c v) (C.c v) = 1 := by
  have hm : (0 : ℝ) < m := by exact_mod_cast C.pos
  unfold ndot dot
  simp only [C.sq_one, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  field_simp

lemma abs_le_one (v : G.Lb) (i : Fin m) : |C.c v i| ≤ 1 := by
  rcases C.sign v i with h | h <;> rw [h] <;> norm_num

/-- Normalized squared distance. -/
noncomputable def nd2 (x y : Fin m → ℝ) : ℝ := ndot (x - y) (x - y)

lemma nd2_expand (x y : Fin m → ℝ) : nd2 x y = ndot x x - 2 * ndot x y + ndot y y := by
  unfold nd2 ndot
  rw [dot_sub_left, dot_sub_right, dot_sub_right, dot_comm y x]
  ring

lemma ndot_sub_right (x y z : Fin m → ℝ) : ndot x (y - z) = ndot x y - ndot x z := by
  unfold ndot; rw [dot_sub_right, sub_div]

lemma ndot_add_right' (x y z : Fin m → ℝ) : ndot x (y + z) = ndot x y + ndot x z := by
  unfold ndot; rw [dot_add_right, add_div]

lemma ndot_smul_right' (c : ℝ) (x y : Fin m → ℝ) : ndot x (c • y) = c * ndot x y := by
  unfold ndot; rw [dot_smul_right, mul_div_assoc]

/-- `code_sep`: `‖c_a − (λ c_b + (1 − λ) c_c)‖²_m ≥ 3/4` for `a ∉ {b, c}`. -/
lemma code_sep {a b c : G.Lb} (hab : a ≠ b) (hac : a ≠ c) {l : ℝ} (h0 : 0 ≤ l) (h1 : l ≤ 1) :
    3 / 4 ≤ nd2 (C.c a) (l • C.c b + (1 - l) • C.c c) := by
  rw [nd2_expand, C.ndot_self, ndot_add_right', ndot_smul_right', ndot_smul_right']
  have hb := C.corr a b hab
  have hc := C.corr a c hac
  have hp := ndot_self_nonneg (l • C.c b + (1 - l) • C.c c)
  nlinarith

/-- Distinct code words are at normalized squared distance at least `7/4`. -/
lemma code_dist {a b : G.Lb} (hab : a ≠ b) : 7 / 4 ≤ nd2 (C.c a) (C.c b) := by
  rw [nd2_expand, C.ndot_self, C.ndot_self]
  have := C.corr a b hab
  linarith

end Code

/-! ### Norm bounds on blocks -/

lemma nd2_le_norm_x (X Y : St m) : Code.nd2 X.x Y.x ≤ ‖X - Y‖ ^ 2 := by
  rw [norm_sq_eq]; unfold Code.nd2
  simp only [sub_x, sub_y, sub_t]
  have := ndot_self_nonneg (X.y - Y.y)
  nlinarith [sq_nonneg (X.t - Y.t)]

lemma nd2_le_norm_y (X Y : St m) : Code.nd2 X.y Y.y ≤ ‖X - Y‖ ^ 2 := by
  rw [norm_sq_eq]; unfold Code.nd2
  simp only [sub_x, sub_y, sub_t]
  have := ndot_self_nonneg (X.x - Y.x)
  nlinarith [sq_nonneg (X.t - Y.t)]

lemma t_sq_le_norm (X Y : St m) : (X.t - Y.t) ^ 2 ≤ ‖X - Y‖ ^ 2 := by
  rw [norm_sq_eq]
  simp only [sub_x, sub_y, sub_t]
  have := ndot_self_nonneg (X.x - Y.x)
  have := ndot_self_nonneg (X.y - Y.y)
  linarith

/-- The normalized distance satisfies the triangle inequality (through `St`). -/
lemma nd2_tri {x y z : Fin m → ℝ} {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (h1 : Code.nd2 x y ≤ r ^ 2) (h2 : Code.nd2 y z ≤ s ^ 2) : Code.nd2 x z ≤ (r + s) ^ 2 := by
  have key : ∀ u v : Fin m → ℝ, Code.nd2 u v = ‖mk u 0 0 - mk v 0 0‖ ^ 2 := by
    intro u v
    rw [norm_sq_eq]; unfold Code.nd2
    simp [ndot_zero_left]
  rw [key] at h1 h2 ⊢
  have a1 : ‖mk x 0 0 - mk y 0 0‖ ≤ r := by
    nlinarith [norm_nonneg (mk x 0 0 - mk y 0 0 : St m)]
  have a2 : ‖mk y 0 0 - mk z 0 0‖ ≤ s := by
    nlinarith [norm_nonneg (mk y 0 0 - mk z 0 0 : St m)]
  have : ‖mk x 0 0 - mk z 0 0‖ ≤ r + s := by
    calc ‖(mk x 0 0 : St m) - mk z 0 0‖ = ‖(mk x 0 0 - mk y 0 0) + (mk y 0 0 - mk z 0 0)‖ := by
          congr 1; abel
      _ ≤ _ := norm_add_le _ _
      _ ≤ r + s := add_le_add a1 a2
  exact pow_le_pow_left₀ (norm_nonneg _) this 2

/-! ### Pieces of the path -/

variable {G : Graph} (C : Code G m)

/-- Convex combination of two arrays. -/
def mix (l : ℝ) (p q : Fin m → ℝ) : Fin m → ℝ := l • p + (1 - l) • q

/-- A point of the first segment of `v → w`. -/
def first (v w : G.Lb) (l : ℝ) : St m := mk (C.c v) (mix l (C.c v) (C.c w)) 0

/-- A point of the second segment of `v → w`. -/
def second (v w : G.Lb) (l : ℝ) : St m := mk (mix l (C.c v) (C.c w)) (C.c w) 0

/-- A point of the vertical. -/
def vert (s : ℝ) : St m := mk (C.c G.vs) (C.c G.vs) s

@[simp] lemma first_x (v w : G.Lb) (l : ℝ) : (first C v w l).x = C.c v := rfl
@[simp] lemma first_y (v w : G.Lb) (l : ℝ) : (first C v w l).y = mix l (C.c v) (C.c w) := rfl
@[simp] lemma first_t (v w : G.Lb) (l : ℝ) : (first C v w l).t = 0 := rfl
@[simp] lemma second_x (v w : G.Lb) (l : ℝ) : (second C v w l).x = mix l (C.c v) (C.c w) := rfl
@[simp] lemma second_y (v w : G.Lb) (l : ℝ) : (second C v w l).y = C.c w := rfl
@[simp] lemma second_t (v w : G.Lb) (l : ℝ) : (second C v w l).t = 0 := rfl
@[simp] lemma vert_x (s : ℝ) : (vert C s).x = C.c G.vs := rfl
@[simp] lemma vert_y (s : ℝ) : (vert C s).y = C.c G.vs := rfl
@[simp] lemma vert_t (s : ℝ) : (vert C s).t = s := rfl

lemma nd2_comm (x y : Fin m → ℝ) : Code.nd2 x y = Code.nd2 y x := by
  unfold Code.nd2 ndot dot
  congr 1
  refine sum_congr rfl fun i _ => ?_
  simp only [Pi.sub_apply]; ring

lemma nd2x_le {X Y : St m} {r : ℝ} (hr : 0 ≤ r) (h : ‖X - Y‖ ≤ r) : Code.nd2 X.x Y.x ≤ r ^ 2 :=
  (nd2_le_norm_x X Y).trans (pow_le_pow_left₀ (norm_nonneg _) h 2)

lemma nd2y_le {X Y : St m} {r : ℝ} (hr : 0 ≤ r) (h : ‖X - Y‖ ≤ r) : Code.nd2 X.y Y.y ≤ r ^ 2 :=
  (nd2_le_norm_y X Y).trans (pow_le_pow_left₀ (norm_nonneg _) h 2)

/-- Two points within `r` of a common point are within `2r` in a block. -/
lemma nd2_two {x y z : Fin m → ℝ} {r : ℝ} (hr : 0 ≤ r) (h1 : Code.nd2 z x ≤ r ^ 2)
    (h2 : Code.nd2 z y ≤ r ^ 2) : Code.nd2 x y ≤ (2 * r) ^ 2 := by
  rw [nd2_comm] at h1
  have := nd2_tri hr hr h1 h2
  rw [show r + r = 2 * r by ring] at this; exact this

lemma mix_mem_cases {a b c : G.Lb} {l : ℝ} (h0 : 0 ≤ l) (h1 : l ≤ 1) {r : ℝ} (hr : 0 ≤ r)
    (hr4 : r < 1 / 4) (h : Code.nd2 (C.c a) (mix l (C.c b) (C.c c)) ≤ (2 * r) ^ 2) :
    a = b ∨ a = c := by
  by_contra hne
  push_neg at hne
  have := C.code_sep hne.1 hne.2 h0 h1
  unfold mix at h
  nlinarith

lemma code_eq_of_close {a b : G.Lb} {r : ℝ} (hr : 0 ≤ r) (hr4 : r < 1 / 2)
    (h : Code.nd2 (C.c a) (C.c b) ≤ (2 * r) ^ 2) : a = b := by
  by_contra hne
  have := C.code_dist hne
  nlinarith

/-- `close_first_first`. -/
lemma close_first_first {X : St m} {v w v' w' : G.Lb} {l l' r : ℝ} (hr : 0 ≤ r) (hr4 : r < 1 / 2)
    (h : ‖X - first C v w l‖ ≤ r) (h' : ‖X - first C v' w' l'‖ ≤ r) : v = v' := by
  have a := nd2x_le hr h
  have b := nd2x_le hr h'
  simp only [first_x] at a b
  exact code_eq_of_close C hr hr4 (nd2_two hr a b)

/-- `close_second_second`. -/
lemma close_second_second {X : St m} {v w v' w' : G.Lb} {l l' r : ℝ} (hr : 0 ≤ r)
    (hr4 : r < 1 / 2)
    (hw : G.succ v = some w) (hw' : G.succ v' = some w')
    (h : ‖X - second C v w l‖ ≤ r) (h' : ‖X - second C v' w' l'‖ ≤ r) : v = v' ∧ w = w' := by
  have a := nd2y_le hr h
  have b := nd2y_le hr h'
  simp only [second_y] at a b
  have hww : w = w' := code_eq_of_close C hr hr4 (nd2_two hr a b)
  subst hww
  have p1 := (G.succ_iff v w).1 hw
  have p2 := (G.succ_iff v' w).1 hw'
  rw [p1] at p2
  exact ⟨Option.some_injective _ p2, rfl⟩

/-- `close_first_second`: a first segment of `v → w` and a second segment of `u → z` within
`r < 1/4` of a common point share the vertex `z = v`, or are the two halves of one edge. -/
lemma close_first_second {X : St m} {v w u z : G.Lb} {l l' r : ℝ} (hr : 0 ≤ r) (hr4 : r < 1 / 4)
    (hl : 0 ≤ l ∧ l ≤ 1) (hl' : 0 ≤ l' ∧ l' ≤ 1)
    (hw : G.succ v = some w) (hz : G.succ u = some z)
    (h : ‖X - first C v w l‖ ≤ r) (h' : ‖X - second C u z l'‖ ≤ r) :
    z = v ∨ (u = v ∧ z = w) := by
  have ax := nd2x_le hr h
  have bx := nd2x_le hr h'
  have ay := nd2y_le hr h
  have by' := nd2y_le hr h'
  simp only [first_x, first_y, second_x, second_y] at ax bx ay by'
  have h1 : v = u ∨ v = z := mix_mem_cases C hl'.1 hl'.2 hr hr4 (nd2_two hr ax bx)
  have h2 : z = v ∨ z = w := mix_mem_cases C hl.1 hl.2 hr hr4 (nd2_two hr by' ay)
  rcases h2 with h2 | h2
  · exact Or.inl h2
  · rcases h1 with h1 | h1
    · exact Or.inr ⟨h1.symm, h2⟩
    · -- `v = z = w` would be a loop
      have : G.succ v = some v := by rw [hw, ← h2, h1]
      exact absurd this (G.no_loop v)

/-- `close_vertical`: near the vertical, a first segment starts at `vs`, and no second
segment comes close. -/
lemma close_vertical_first {X : St m} {v w : G.Lb} {l s r : ℝ} (hr : 0 ≤ r) (hr4 : r < 1 / 2)
    (h : ‖X - first C v w l‖ ≤ r) (h' : ‖X - vert C s‖ ≤ r) : v = G.vs := by
  have a := nd2x_le hr h
  have b := nd2x_le hr h'
  simp only [first_x, vert_x] at a b
  exact code_eq_of_close C hr hr4 (nd2_two hr a b)

lemma close_vertical_second {X : St m} {u z : G.Lb} {l s r : ℝ} (hr : 0 ≤ r) (hr4 : r < 1 / 2)
    (hz : G.succ u = some z) (h : ‖X - second C u z l‖ ≤ r) (h' : ‖X - vert C s‖ ≤ r) : False := by
  have a := nd2y_le hr h
  have b := nd2y_le hr h'
  simp only [second_y, vert_y] at a b
  have hzv := code_eq_of_close C hr hr4 (nd2_two hr a b)
  rw [hzv] at hz
  have := (G.succ_iff u G.vs).1 hz
  rw [G.vs_src] at this
  cases this

end Lemmata.PolyhedralPPAD.Field
