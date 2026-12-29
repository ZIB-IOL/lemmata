module

public import Lemmata.PolyhedralPPAD.Basic.Membership

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Weak fixed points: colouring and the residual of a fully coloured simplex

Manuscript: `lem:weakfp` (appendix `membership.tex`), first and last paragraphs of the proof.
"Colour each grid point `x` of mesh `1/N` by the least `i` with `x_i = 0` or `T_i(x) > x_i`, and
by `0` if there is none. … In a fully coloured `n`-simplex each component of `T(x) − x` is
nonpositive at the vertex of colour zero and nonnegative at the vertex of the corresponding
colour, and these vertices are within `1/N` in sup norm. Hence the vertex of colour zero has sup
residual at most `(1 + L_T)/N ≤ η`."

This file is purely geometric: real points, a real map `T` and the Kuhn simplices of the grid.
The oriented End-of-Line graph, its circuits, rational evaluation and bit costs are separate.

* `residual_of_near`: the coordinatewise residual estimate `(1 + L)δ`.
* `colour`, with `colour_eq_zero_iff`, `bad_of_colour`, `not_bad_of_lt_colour`, `colour_le`;
  the sign conditions `le_of_colour_zero`, `le_T_of_colour` (including the case `y_i = 0`);
  the colour restrictions `colour_ne_zero_of_zero`, `colour_ne_of_one`, `colour_le_of_face`.
* `vtx`: the Kuhn simplex vertices `(q + ∑_{j<k} e_{π j})/N`, `vtx_near`, `vtx_cube`.
* **`weakfp_residual`**: a fully coloured simplex with `N ≥ (1 + L)/η` has a colour-zero vertex
  of sup residual at most `η`. `weakfp_dim_zero`: the case `n = 0`.
-/

open Finset

namespace Lemmata.PolyhedralPPAD
namespace WeakFP

section Residual

variable {ι : Type*}

/-- Sup-norm Lipschitz bound `L` on the cube, stated without a supremum. -/
def SupLip (T : (ι → ℝ) → (ι → ℝ)) (L : ℝ) : Prop :=
  ∀ a ∈ cube ι, ∀ b ∈ cube ι, ∀ δ : ℝ, SupLE (a - b) δ → SupLE (T a - T b) (L * δ)

/-- The residual estimate. If `T x ≤ x` coordinatewise and every coordinate `i` has a point
`y` within `δ` of `x` with `y_i ≤ T_i(y)`, then `‖T x − x‖_∞ ≤ (1 + L)δ`. No sign condition on
`L` is needed: the conclusion forces `(1 + L)δ ≥ 0` coordinatewise. -/
theorem residual_of_near {T : (ι → ℝ) → (ι → ℝ)} {L δ : ℝ} (hT : SupLip T L) {x : ι → ℝ}
    (hx : x ∈ cube ι) (h0 : ∀ i, T x i ≤ x i)
    (hy : ∀ i, ∃ y ∈ cube ι, y i ≤ T y i ∧ SupLE (x - y) δ) :
    SupLE (T x - x) ((1 + L) * δ) := by
  intro i
  obtain ⟨y, hyc, hyi, hxy⟩ := hy i
  have h1 : |x i - y i| ≤ δ := hxy i
  have h2 : |T y i - T x i| ≤ L * δ := hT y hyc x hx δ (supLE_sub_comm hxy) i
  have h3 := (abs_le.mp h1).2
  have h4 := (abs_le.mp h2).2
  have h5 := h0 i
  simp only [Pi.sub_apply]
  rw [abs_of_nonpos (by linarith)]
  nlinarith

end Residual

section Colour

variable {n : ℕ}

/-- The colouring condition at coordinate `i`: `x_i = 0` or `T_i(x) > x_i`. -/
def Bad (T : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) (i : Fin n) : Prop :=
  x i = 0 ∨ x i < T x i

/-- The colour of `x`: `i + 1` for the least `i` with `Bad T x i`, and `0` if there is none. -/
noncomputable def colour (T : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) : ℕ := by
  classical
  exact if h : (univ.filter (Bad T x)).Nonempty then ((univ.filter (Bad T x)).min' h).val + 1
    else 0

variable {T : (Fin n → ℝ) → (Fin n → ℝ)} {x : Fin n → ℝ}

lemma colour_eq_zero_iff : colour T x = 0 ↔ ∀ i, ¬ Bad T x i := by
  classical
  unfold colour
  split_ifs with h
  · simp only [false_iff, not_forall, not_not]
    obtain ⟨i, hi⟩ := h
    exact ⟨i, (mem_filter.mp hi).2⟩
  · simp only [true_iff]
    intro i hi
    exact h ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩

lemma colour_spec {i : Fin n} (h : colour T x = i.val + 1) :
    Bad T x i ∧ ∀ j < i, ¬ Bad T x j := by
  classical
  unfold colour at h
  split_ifs at h with hne
  · have hi : (univ.filter (Bad T x)).min' hne = i := Fin.ext (by omega)
    refine ⟨(mem_filter.mp (hi ▸ min'_mem _ hne)).2, fun j hj hb => ?_⟩
    have := min'_le _ j (mem_filter.mpr ⟨mem_univ _, hb⟩)
    rw [hi] at this
    exact absurd hj (not_lt.mpr this)

lemma bad_of_colour {i : Fin n} (h : colour T x = i.val + 1) : Bad T x i := (colour_spec h).1

lemma not_bad_of_lt_colour {i j : Fin n} (h : colour T x = i.val + 1) (hj : j < i) :
    ¬ Bad T x j := (colour_spec h).2 j hj

lemma colour_le : colour T x ≤ n := by
  classical
  unfold colour
  split_ifs with h
  · exact Nat.succ_le_of_lt (Fin.isLt _)
  · exact Nat.zero_le _

/-- Every positive colour is `i + 1` for some coordinate `i`. -/
lemma exists_of_colour_pos (h : 0 < colour T x) : ∃ i : Fin n, colour T x = i.val + 1 :=
  ⟨⟨colour T x - 1, by have := colour_le (T := T) (x := x); omega⟩, by simp; omega⟩

/-- Sign condition at colour zero: every coordinate is positive and `T_i(x) ≤ x_i`. -/
lemma le_of_colour_zero (hx : x ∈ cube (Fin n)) (h : colour T x = 0) (i : Fin n) :
    0 < x i ∧ T x i ≤ x i := by
  have hb := colour_eq_zero_iff.mp h i
  simp only [Bad, not_or, not_lt] at hb
  exact ⟨lt_of_le_of_ne (hx i).1 (Ne.symm hb.1), hb.2⟩

/-- Sign condition at colour `i + 1`: `x_i ≤ T_i(x)`, also when the colour comes from `x_i = 0`
(this uses `T x ∈ [0,1]^n`). -/
lemma le_T_of_colour (hTx : T x ∈ cube (Fin n)) {i : Fin n} (h : colour T x = i.val + 1) :
    x i ≤ T x i := by
  rcases bad_of_colour h with h0 | hlt
  · rw [h0]; exact (hTx i).1
  · exact hlt.le

/-- Colour `0` cannot occur where some coordinate vanishes. -/
lemma colour_ne_zero_of_zero {i : Fin n} (hi : x i = 0) : colour T x ≠ 0 := fun h =>
  colour_eq_zero_iff.mp h i (Or.inl hi)

/-- No coordinate with `x_i = 1` is bad, since `T_i(x) ≤ 1`. -/
lemma not_bad_of_one (hTx : T x ∈ cube (Fin n)) {i : Fin n} (hi : x i = 1) : ¬ Bad T x i := by
  rintro (h | h)
  · rw [hi] at h; exact one_ne_zero h
  · rw [hi] at h; exact absurd (hTx i).2 (not_le.mpr h)

/-- Colour `i + 1` cannot occur where `x_i = 1`. -/
lemma colour_ne_of_one (hTx : T x ∈ cube (Fin n)) {i : Fin n} (hi : x i = 1) :
    colour T x ≠ i.val + 1 := fun h => not_bad_of_one hTx hi (bad_of_colour h)

/-- On the face `[0,1]^e × {1}^{n−e}` the colours lie in `{0, …, e}`. -/
lemma colour_le_of_face (hTx : T x ∈ cube (Fin n)) {e : ℕ} (hface : ∀ j : Fin n, e ≤ j.val → x j = 1) :
    colour T x ≤ e := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨i, hi⟩ := exists_of_colour_pos (T := T) (x := x) (by omega)
  exact not_bad_of_one hTx (hface i (by omega)) (bad_of_colour hi)

end Colour

section Simplex

variable {n : ℕ}

/-- Vertex `k` of the Kuhn simplex with base `q` and permutation `π` in the grid of mesh `1/N`:
`(q + ∑_{j<k} e_{π j}) / N`. Coordinate `i` is incremented exactly when `π⁻¹ i < k`. -/
noncomputable def vtx (N : ℕ) (q : Fin n → ℕ) (π : Equiv.Perm (Fin n)) (k : ℕ) : Fin n → ℝ :=
  fun i => ((q i : ℝ) + if (π.symm i).val < k then 1 else 0) / N

/-- Any two vertices of a Kuhn simplex are within `1/N` in sup norm. -/
lemma vtx_near {N : ℕ} (hN : 0 < N) (q : Fin n → ℕ) (π : Equiv.Perm (Fin n)) (k l : ℕ) :
    SupLE (vtx N q π k - vtx N q π l) (1 / N) := by
  intro i
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  simp only [Pi.sub_apply, vtx, ← sub_div, abs_div, abs_of_pos hN']
  apply div_le_div_of_nonneg_right _ hN'.le
  split_ifs <;> norm_num

/-- The vertices of a Kuhn simplex with base `q < N` lie in the cube. -/
lemma vtx_cube {N : ℕ} {q : Fin n → ℕ} (hq : ∀ i, q i < N) (π : Equiv.Perm (Fin n)) (k : ℕ) :
    vtx N q π k ∈ cube (Fin n) := by
  intro i
  have hN : (0 : ℝ) < N := by exact_mod_cast (Nat.zero_lt_of_lt (hq i))
  have hqi : (q i : ℝ) + 1 ≤ N := by exact_mod_cast hq i
  have hq0 : (0 : ℝ) ≤ q i := Nat.cast_nonneg _
  simp only [vtx]
  constructor
  · apply div_nonneg _ hN.le; split_ifs <;> linarith
  · rw [div_le_one hN]; split_ifs <;> linarith

/-- A Kuhn simplex is fully coloured if every colour `0, …, n` occurs at one of its vertices. -/
def FullyColoured (T : (Fin n → ℝ) → (Fin n → ℝ)) (N : ℕ) (q : Fin n → ℕ)
    (π : Equiv.Perm (Fin n)) : Prop :=
  ∀ c ≤ n, ∃ k ≤ n, colour T (vtx N q π k) = c

variable {T : (Fin n → ℝ) → (Fin n → ℝ)} {L : ℝ}

/-- **`lem:weakfp`, last paragraph.** In a fully coloured Kuhn simplex the vertex of colour zero
has sup residual at most `(1 + L)/N`. -/
theorem fully_coloured_residual (hT : SupLip T L) (hTc : ∀ x ∈ cube (Fin n), T x ∈ cube (Fin n))
    {N : ℕ} {q : Fin n → ℕ} (hq : ∀ i, q i < N) {π : Equiv.Perm (Fin n)}
    (hfull : FullyColoured T N q π) :
    ∃ k ≤ n, colour T (vtx N q π k) = 0 ∧
      SupLE (T (vtx N q π k) - vtx N q π k) ((1 + L) * (1 / N)) := by
  obtain ⟨k, hk, hk0⟩ := hfull 0 (Nat.zero_le _)
  refine ⟨k, hk, hk0, ?_⟩
  have hxc := vtx_cube hq π k
  refine residual_of_near hT hxc (fun i => (le_of_colour_zero hxc hk0 i).2) fun i => ?_
  have hN : 0 < N := Nat.zero_lt_of_lt (hq i)
  obtain ⟨l, -, hl⟩ := hfull (i.val + 1) (Nat.succ_le_of_lt i.isLt)
  exact ⟨vtx N q π l, vtx_cube hq π l, le_T_of_colour (hTc _ (vtx_cube hq π l)) hl,
    vtx_near hN q π k l⟩

/-- **`lem:weakfp`, residual.** With `η > 0` and `N ≥ (1 + L)/η`, a fully coloured Kuhn simplex
has a colour-zero vertex of sup residual at most `η`. -/
theorem weakfp_residual (hT : SupLip T L) (hTc : ∀ x ∈ cube (Fin n), T x ∈ cube (Fin n))
    {N : ℕ} {q : Fin n → ℕ} (hq : ∀ i, q i < N) {π : Equiv.Perm (Fin n)}
    (hfull : FullyColoured T N q π) {η : ℝ} (hη : 0 < η) (hNη : (1 + L) / η ≤ N) :
    ∃ k ≤ n, colour T (vtx N q π k) = 0 ∧ SupLE (T (vtx N q π k) - vtx N q π k) η := by
  obtain ⟨k, hk, hk0, hres⟩ := fully_coloured_residual hT hTc hq hfull
  refine ⟨k, hk, hk0, ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact fun i => i.elim0
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.zero_lt_of_lt (hq ⟨0, hn⟩)
  refine supLE_mono hres ?_
  rw [div_le_iff₀ hη] at hNη
  rw [mul_one_div, div_le_iff₀ hN]
  linarith

/-- The zero-dimensional case: on `Fin 0 → ℝ` every point has residual `0`, and every Kuhn
simplex (a single vertex of colour `0`) is fully coloured. -/
theorem weakfp_dim_zero (T : (Fin 0 → ℝ) → (Fin 0 → ℝ)) (N : ℕ) (q : Fin 0 → ℕ)
    (π : Equiv.Perm (Fin 0)) :
    FullyColoured T N q π ∧ ∀ x : Fin 0 → ℝ, colour T x = 0 ∧ SupLE (T x - x) 0 := by
  have h0 : ∀ x : Fin 0 → ℝ, colour T x = 0 := fun x =>
    colour_eq_zero_iff.mpr fun i => i.elim0
  exact ⟨fun c hc => ⟨0, le_rfl, by rw [h0]; omega⟩, fun x => ⟨h0 x, fun i => i.elim0⟩⟩

end Simplex

end WeakFP
end Lemmata.PolyhedralPPAD
