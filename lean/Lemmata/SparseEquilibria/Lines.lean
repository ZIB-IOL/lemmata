module

public import Mathlib.Analysis.Convex.Slope
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Algebra.Order.Floor.Semiring

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Rational lines below a concave function (`app:score`, linear implementation)

The linear implementation replaces each concave scalar score `f` on a compact interval `[l, r]`
by the minimum of finitely many rational affine functions lying within `ε` below it. Here:
`exists_lines`: if `f` is concave and `L`-Lipschitz on `[l, r]`, `l < r`, `ε > 0`, there are
finitely many rational lines `α u + β` such that at every `u ∈ [l, r]` some line is `≤ f(u)` and
every line is `≥ f(u) − ε`; so their minimum lies in `[f − ε, f]` on `[l, r]`
(`min_lines_mem`).

Construction: the chords of `f` on a uniform net of mesh `δ ≤ ε/(4L)` (each chord lies below
`f` on its cell and above `f` elsewhere on `[l, r]` by concavity, within `2Lδ` of `f` on its
cell), with rounded rational coefficients and a common rational downward shift. The manuscript
uses tangents on a fine net, rounded and shifted; chords avoid derivatives and give the same
conclusion. For fixed `H` every family is a fixed finite list (no size bound is needed).
-/

open Real Set Finset

noncomputable section
namespace Lemmata.SparseEquilibria.Exchange

/-- The value of the rational line `p = (α, β)` at `u`. -/
def lineEval (p : ℚ × ℚ) (u : ℝ) : ℝ := p.1 * u + p.2

/-- The chord of `f` through `x` and `y`. -/
def chord (f : ℝ → ℝ) (x y u : ℝ) : ℝ := f x + (f y - f x) / (y - x) * (u - x)

lemma chord_right (f : ℝ → ℝ) {x y : ℝ} (hxy : x < y) : chord f x y y = f y := by
  unfold chord
  field_simp
  ring

lemma chord_shift (f : ℝ → ℝ) {x y : ℝ} (hxy : x < y) (u : ℝ) :
    chord f x y u = f y + (f y - f x) / (y - x) * (u - y) := by
  unfold chord
  have : y - x ≠ 0 := by linarith
  field_simp
  ring

variable {f : ℝ → ℝ} {l r : ℝ}

/-- A chord lies below a concave function on its cell. -/
lemma chord_le (hf : ConcaveOn ℝ (Icc l r) f) {x y u : ℝ} (hx : x ∈ Icc l r) (hy : y ∈ Icc l r)
    (hxy : x < y) (hxu : x ≤ u) (huy : u ≤ y) : chord f x y u ≤ f u := by
  rcases hxu.lt_or_eq with hxu | rfl
  · rcases huy.lt_or_eq with huy | rfl
    · have h := hf.slope_anti_adjacent hx hy hxu huy
      rw [div_le_div_iff₀ (by linarith) (by linarith)] at h
      unfold chord
      have : (f y - f x) * (u - x) / (y - x) ≤ f u - f x := by
        rw [div_le_iff₀ (by linarith)]; nlinarith
      rw [div_mul_eq_mul_div]
      linarith
    · rw [chord_right f hxy]
  · simp [chord]

/-- A chord lies above a concave function off its cell. -/
lemma le_chord (hf : ConcaveOn ℝ (Icc l r) f) {x y u : ℝ} (hx : x ∈ Icc l r) (hy : y ∈ Icc l r)
    (hu : u ∈ Icc l r) (hxy : x < y) (hout : u ≤ x ∨ y ≤ u) : f u ≤ chord f x y u := by
  rcases hout with h | h
  · rcases h.lt_or_eq with h | rfl
    · have hs := hf.slope_anti_adjacent hu hy h hxy
      unfold chord
      have e : (f y - f x) / (y - x) * (u - x) = -((f y - f x) / (y - x) * (x - u)) := by ring
      rw [e]
      have : (f y - f x) / (y - x) * (x - u) ≤ f x - f u := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
        rw [div_le_div_iff₀ (by linarith) (by linarith)] at hs
        nlinarith
      linarith
    · simp [chord]
  · rcases h.lt_or_eq with h | rfl
    · have hs := hf.slope_anti_adjacent hx hu hxy h
      rw [chord_shift f hxy]
      have : f u - f y ≤ (f y - f x) / (y - x) * (u - y) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
        rw [div_le_div_iff₀ (by linarith) (by linarith)] at hs
        nlinarith
      linarith
    · rw [chord_right f hxy]

/-- On its cell a chord is within `2L(y − x)` of an `L`-Lipschitz function. -/
lemma chord_close {L : ℝ} (hLip : ∀ x ∈ Icc l r, ∀ y ∈ Icc l r, |f x - f y| ≤ L * |x - y|)
    {x y u : ℝ} (hx : x ∈ Icc l r) (hy : y ∈ Icc l r) (hu : u ∈ Icc l r) (hxy : x < y)
    (hxu : x ≤ u) (huy : u ≤ y) : f u - 2 * L * (y - x) ≤ chord f x y u := by
  have h1 := hLip u hu x hx
  have h2 := hLip y hy x hx
  rw [abs_of_nonneg (by linarith : 0 ≤ u - x)] at h1
  rw [abs_of_pos (by linarith : 0 < y - x)] at h2
  have hα : |(f y - f x) / (y - x)| ≤ L := by
    rw [abs_div, abs_of_pos (by linarith : 0 < y - x), div_le_iff₀ (by linarith)]
    exact h2
  have h3 : -(L * (u - x)) ≤ (f y - f x) / (y - x) * (u - x) := by
    have := neg_abs_le ((f y - f x) / (y - x))
    nlinarith [abs_nonneg ((f y - f x) / (y - x))]
  have h4 := (abs_le.mp h1).2
  have hL0 : 0 ≤ L := by
    by_contra hneg
    push Not at hneg
    have : L * (y - x) < 0 := mul_neg_of_neg_of_pos hneg (by linarith)
    linarith [abs_nonneg (f y - f x)]
  have h5 := mul_le_mul_of_nonneg_left (sub_le_sub_right huy x) hL0
  unfold chord
  linarith

/-- Rounding a real line to a rational one and shifting it down by `s`: the result lies in
`[line − 2s, line]` on `|u| ≤ M`. -/
lemma round_line (α β : ℝ) {s M : ℚ} (hs : 0 < s) (hM : 0 ≤ M) :
    ∃ p : ℚ × ℚ, ∀ u : ℝ, |u| ≤ M →
      α * u + β - 2 * s ≤ lineEval p u ∧ lineEval p u ≤ α * u + β := by
  set η : ℝ := s / (M + 1)
  have hη : 0 < η := div_pos (by exact_mod_cast hs) (by positivity)
  obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show α - η < α + η by linarith)
  obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (show β - η < β + η by linarith)
  refine ⟨(a, b - s), fun u hu => ?_⟩
  have hηM : η * (M + 1) = s := by
    simp only [η]; field_simp
  have ha : |(a : ℝ) - α| ≤ η := abs_le.mpr ⟨by linarith, by linarith⟩
  have hb : |(b : ℝ) - β| ≤ η := abs_le.mpr ⟨by linarith, by linarith⟩
  have hau : |((a : ℝ) - α) * u| ≤ η * M := by
    rw [abs_mul]; exact mul_le_mul ha hu (abs_nonneg _) hη.le
  have e : lineEval (a, b - s) u = α * u + β + (((a : ℝ) - α) * u + ((b : ℝ) - β)) - s := by
    simp only [lineEval]; push_cast; ring
  rw [e]
  have h1 := (abs_le.mp hau)
  have h2 := (abs_le.mp hb)
  constructor <;> nlinarith

/-- `exists_lines`: finitely many rational lines within `ε` below a concave Lipschitz function. -/
theorem exists_lines {L ε : ℝ} (hlr : l < r) (hε : 0 < ε)
    (hf : ConcaveOn ℝ (Icc l r) f)
    (hLip : ∀ x ∈ Icc l r, ∀ y ∈ Icc l r, |f x - f y| ≤ L * |x - y|) :
    ∃ (N : ℕ) (A : Fin N → ℚ × ℚ),
      (∀ u ∈ Icc l r, ∃ j, lineEval (A j) u ≤ f u) ∧
      (∀ u ∈ Icc l r, ∀ j, f u - ε ≤ lineEval (A j) u) := by
  -- the net
  set N : ℕ := ⌈4 * L * (r - l) / ε⌉₊ + 1
  have hN : (0 : ℝ) < N := by positivity
  set δ : ℝ := (r - l) / N
  have hδ : 0 < δ := div_pos (by linarith) hN
  have hδε : 2 * L * δ ≤ ε / 2 := by
    have h1 : 4 * L * (r - l) / ε ≤ N := by
      have := Nat.le_ceil (4 * L * (r - l) / ε)
      simp only [N]; push_cast; linarith
    have h2 : 4 * L * (r - l) ≤ N * ε := by rwa [div_le_iff₀ hε] at h1
    simp only [δ]
    rw [mul_div_assoc', div_le_div_iff₀ hN (by norm_num)]
    nlinarith
  set node : ℕ → ℝ := fun j => l + j * δ
  have hnode_mem (j : ℕ) (hj : j ≤ N) : node j ∈ Icc l r := by
    simp only [node, Set.mem_Icc]
    constructor
    · have : (0 : ℝ) ≤ j * δ := by positivity
      linarith
    · have : (j : ℝ) * δ ≤ N * δ := mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hδ.le
      have hNd : (N : ℝ) * δ = r - l := by simp only [δ]; field_simp
      linarith
  have hnode_lt (j : ℕ) : node j < node (j + 1) := by
    simp only [node]; push_cast; linarith
  -- the rational shift
  obtain ⟨s, hs1, hs2⟩ := exists_rat_btwn (show ε / 8 < ε / 4 by linarith)
  have hs : (0 : ℚ) < s := by exact_mod_cast (show (0 : ℝ) < s by linarith)
  obtain ⟨M, hM⟩ := exists_rat_gt (|l| + |r|)
  have hM0 : (0 : ℚ) ≤ M := by
    exact_mod_cast (show (0 : ℝ) ≤ M from le_of_lt (lt_of_le_of_lt (by positivity) hM))
  have hu_M (u : ℝ) (hu : u ∈ Icc l r) : |u| ≤ M := by
    rw [abs_le]; constructor <;> cases abs_cases l <;> cases abs_cases r <;> linarith [hu.1, hu.2]
  -- round every chord
  have hround (j : Fin N) := round_line ((f (node (j + 1)) - f (node j)) / (node (j + 1) - node j))
    (f (node j) - (f (node (j + 1)) - f (node j)) / (node (j + 1) - node j) * node j) hs hM0
  choose A hA using hround
  have hchord (j : Fin N) (u : ℝ) :
      (f (node (j + 1)) - f (node j)) / (node (j + 1) - node j) * u +
        (f (node j) - (f (node (j + 1)) - f (node j)) / (node (j + 1) - node j) * node j) =
      chord f (node j) (node (j + 1)) u := by
    unfold chord; ring
  refine ⟨N, A, fun u hu => ?_, fun u hu j => ?_⟩
  · -- the cell of `u`
    set j0 : ℕ := min ⌊(u - l) / δ⌋₊ (N - 1)
    have hj0 : j0 < N := by
      have : 1 ≤ N := by simp [N]
      omega
    have hlo : node j0 ≤ u := by
      simp only [node]
      have h1 : (j0 : ℝ) ≤ (u - l) / δ :=
        le_trans (by exact_mod_cast min_le_left _ _) (Nat.floor_le (div_nonneg (by linarith [hu.1])
          hδ.le))
      rw [le_div_iff₀ hδ] at h1
      linarith
    have hhi : u ≤ node (j0 + 1) := by
      simp only [node]
      rcases le_total ⌊(u - l) / δ⌋₊ (N - 1) with h | h
      · have hj : j0 = ⌊(u - l) / δ⌋₊ := min_eq_left h
        have h1 := Nat.lt_floor_add_one ((u - l) / δ)
        rw [← hj, div_lt_iff₀ hδ] at h1
        push_cast
        linarith
      · have hj : j0 = N - 1 := min_eq_right h
        have : ((j0 + 1 : ℕ) : ℝ) = N := by rw [hj]; exact_mod_cast Nat.sub_add_cancel (by simp [N])
        rw [this]
        have hNd : (N : ℝ) * δ = r - l := by simp only [δ]; field_simp
        linarith [hu.2]
    refine ⟨⟨j0, hj0⟩, ?_⟩
    have h := (hA ⟨j0, hj0⟩ u (hu_M u hu)).2
    rw [hchord] at h
    exact le_trans h (chord_le hf (hnode_mem _ hj0.le) (hnode_mem _ hj0) (hnode_lt _) hlo hhi)
  · have h := (hA j u (hu_M u hu)).1
    rw [hchord] at h
    have hx := hnode_mem j j.isLt.le
    have hy := hnode_mem (j + 1) j.isLt
    have hcell : node (j + 1) - node j = δ := by simp only [node]; push_cast; ring
    have hc : f u - ε / 2 ≤ chord f (node j) (node (j + 1)) u := by
      by_cases hin : node j ≤ u ∧ u ≤ node (j + 1)
      · have := chord_close hLip hx hy hu (hnode_lt _) hin.1 hin.2
        rw [hcell] at this
        linarith
      · have hout : u ≤ node j ∨ node (j + 1) ≤ u := by
          by_contra hc
          push Not at hc
          exact hin ⟨hc.1.le, hc.2.le⟩
        have := le_chord hf hx hy hu (hnode_lt _) hout
        linarith
    linarith

/-- The minimum of the lines lies in `[f − ε, f]`: an implemented score bounded by every line
is at most `f(u)`, and the tight value is at least `f(u) − ε`. -/
theorem min_lines_mem {N : ℕ} (hN : 0 < N) {A : Fin N → ℚ × ℚ} {ε : ℝ}
    (h1 : ∀ u ∈ Icc l r, ∃ j, lineEval (A j) u ≤ f u)
    (h2 : ∀ u ∈ Icc l r, ∀ j, f u - ε ≤ lineEval (A j) u) (u : ℝ) (hu : u ∈ Icc l r) :
    f u - ε ≤ univ.inf' ⟨⟨0, hN⟩, mem_univ _⟩ (fun j => lineEval (A j) u) ∧
      ∀ v : ℝ, (∀ j, v ≤ lineEval (A j) u) → v ≤ f u := by
  refine ⟨(le_inf'_iff _ _).mpr fun j _ => h2 u hu j, fun v hv => ?_⟩
  obtain ⟨j, hj⟩ := h1 u hu
  exact le_trans (hv j) hj

end Lemmata.SparseEquilibria.Exchange
