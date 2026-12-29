module

public import Lemmata.PolyhedralPPAD.Basic.VariationalInequality
public import Mathlib.Tactic.Module

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Coupled min–max optimization: the transfer

Manuscript: Section 8 (`sec:minmax`): equation `eq:instance`, Lemma `lem:exact`,
equation `eq:gain`, and the soundness half of Theorem `thm:minmax`.

The instance is `f(x,y) = γ (y−x)ᵀ M x` on `K = {(x,y) ∈ P² : ‖x−y‖_∞ ≤ a}`.
We prove, for an *arbitrary* convex `P ⊆ [0,1]^d` and matching matrix `M`, that the
minimizing block `x` of every `(ε,δ)`-local min–max equilibrium with `ε = 4aγqδ`,
`0 < δ ≤ 2aq` and `q ≥ √d` satisfies `gap_P(x;M) ≤ 16 a q²/d + a/2`; with
`q = ⌈√d⌉` this is at most `64a + a/2`, and with `a = ρ/128` it is `(129/256) ρ`.
No perfect-square padding of `d` is used.
-/

open Finset

namespace Lemmata.PolyhedralPPAD.MinMax

variable {ι : Type*} [Fintype ι]

/-- The payoff `γ (y − x)ᵀ F` for a field value `F`; `payoff γ M x y = γ (y−x)ᵀ M x`. -/
def payoff (γ : ℝ) (M : Matching ι) (x y : ι → ℝ) : ℝ := γ * dot (y - x) (M.apply x)

/-- The payoff `γ (y − x)ᵀ F(x)` for an arbitrary field `F` (used in `lem:exact`). -/
def payoffF (γ : ℝ) (F : (ι → ℝ) → (ι → ℝ)) (x y : ι → ℝ) : ℝ := γ * dot (y - x) (F x)

/-- The jointly convex band `K = {(x,y) ∈ P × P : ‖x − y‖_∞ ≤ a}`. -/
def band (P : Set (ι → ℝ)) (a : ℝ) : Set ((ι → ℝ) × (ι → ℝ)) :=
  {p | p.1 ∈ P ∧ p.2 ∈ P ∧ SupLE (p.1 - p.2) a}

/-- `(ε,δ)`-local min–max equilibrium (manuscript `eq:local`, BCCF conventions): `x`
minimizes and `y` maximizes; deviations are feasible and of Euclidean length `≤ δ`. -/
def IsLocalMinMax (f : (ι → ℝ) → (ι → ℝ) → ℝ) (K : Set ((ι → ℝ) × (ι → ℝ)))
    (ε δ : ℝ) (x y : ι → ℝ) : Prop :=
  (x, y) ∈ K ∧
  (∀ u, (u, y) ∈ K → l2 (u - x) ≤ δ → f x y - f u y ≤ ε) ∧
  (∀ v, (x, v) ∈ K → l2 (v - y) ≤ δ → f x v - f x y ≤ ε)

/-- Lemma `lem:exact` (cancellation), for an arbitrary field `F`. The deviations `u = y`
and `v = (1−a)x + a z` are feasible and their gains sum to `γ a (z − x)ᵀ F(x)`. -/
theorem cancellation {P : Set (ι → ℝ)} (hconv : Convex ℝ P) (hcube : P ⊆ cube ι)
    (γ : ℝ) (F : (ι → ℝ) → (ι → ℝ)) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    {x y z : ι → ℝ} (hxy : (x, y) ∈ band P a) (hz : z ∈ P) :
    (y, y) ∈ band P a ∧ (x, (1 - a) • x + a • z) ∈ band P a ∧
    (payoffF γ F x y - payoffF γ F y y) + (payoffF γ F x ((1 - a) • x + a • z) - payoffF γ F x y)
      = γ * a * dot (z - x) (F x) := by
  obtain ⟨hx, hy, -⟩ := hxy
  refine ⟨⟨hy, hy, fun i => by simpa using ha0⟩, ⟨hx, hconv hx hz (by linarith) ha0 (by ring), ?_⟩, ?_⟩
  · have e : x - ((1 - a) • x + a • z) = a • (x - z) := by module
    rw [e]
    have := supLE_smul (cube_sub_supLE (hcube hz) (hcube hx)) ha0
    simpa using this
  · have e : (1 - a) • x + a • z - x = a • (z - x) := by module
    simp only [payoffF, sub_self, e, dot_smul_left]
    simp [dot]
    ring

/-- Equation `eq:gain`: with `h = y − x`, `w = z − x`, `u = x + λh`, `v = y + λ(aw − h)`,
`f(x,v) − f(u,y) = γλ[a wᵀMx − (1−λ) hᵀMh]`. -/
theorem gain_identity (γ : ℝ) (M : Matching ι) (a lam : ℝ) (x h w : ι → ℝ) :
    payoff γ M x (x + h + lam • (a • w - h)) - payoff γ M (x + lam • h) (x + h)
      = γ * lam * (a * dot w (M.apply x) - (1 - lam) * dot h (M.apply h)) := by
  have e1 : x + h + lam • (a • w - h) - x = h + (lam * a) • w - lam • h := by module
  have e2 : x + h - (x + lam • h) = (1 - lam) • h := by module
  simp only [payoff, e1, e2, M.apply_add, M.apply_smul, dot_add_left, dot_sub_left,
    dot_smul_left, dot_add_right, dot_smul_right]
  ring

/-- The soundness half of Theorem `thm:minmax`, for an arbitrary convex `P ⊆ [0,1]^ι`,
`ι` nonempty, and any real `q ≥ √|ι|`. -/
theorem transfer {P : Set (ι → ℝ)} (hconv : Convex ℝ P) (hcube : P ⊆ cube ι)
    (M : Matching ι) {a γ δ q : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hγ : 0 < γ) (hδ : 0 < δ)
    (hq : Real.sqrt (Fintype.card ι) ≤ q) (hδq : δ ≤ 2 * a * q) (hd : 0 < Fintype.card ι)
    {x y : ι → ℝ} (heq : IsLocalMinMax (payoff γ M) (band P a) (4 * a * γ * q * δ) δ x y) :
    GapLE P M x (16 * a * q ^ 2 / Fintype.card ι + a / 2) := by
  obtain ⟨hxy, hmin, hmax⟩ := heq
  obtain ⟨hx, hy, hband⟩ := hxy
  intro z hz
  set d : ℝ := (Fintype.card ι : ℝ) with hd_def
  have hdpos : (0 : ℝ) < d := by rw [hd_def]; exact_mod_cast hd
  have hsq : 0 < Real.sqrt d := Real.sqrt_pos.mpr hdpos
  have hqpos : 0 < q := hsq.trans_le hq
  set lam : ℝ := δ / (2 * a * q) with hlam
  have hlam0 : 0 < lam := by positivity
  have hlam1 : lam ≤ 1 := by rw [hlam, div_le_one (by positivity)]; exact hδq
  set h : ι → ℝ := y - x
  set w : ι → ℝ := z - x
  have hh : SupLE h a := supLE_sub_comm hband
  have hw : SupLE w 1 := cube_sub_supLE (hcube hx) (hcube hz)
  -- the minimizer's deviation
  set u : ι → ℝ := x + lam • h
  have hu_eq : u = (1 - lam) • x + lam • y := by simp only [u, h]; module
  have huP : u ∈ P := by rw [hu_eq]; exact hconv hx hy (by linarith) hlam0.le (by ring)
  have huK : (u, y) ∈ band P a := by
    refine ⟨huP, hy, ?_⟩
    have e : u - y = (1 - lam) • (x - y) := by simp only [u, h]; module
    rw [e]
    exact supLE_mono (supLE_smul hband (by linarith)) (by nlinarith)
  have hl2h : l2 h ≤ a * Real.sqrt d := l2_le_of_supLE ha.le hh
  have hl2w : l2 w ≤ 1 * Real.sqrt d := l2_le_of_supLE zero_le_one hw
  have hlam_a : lam * (a * Real.sqrt d) ≤ δ / 2 := by
    rw [hlam]
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [mul_le_mul_of_nonneg_left hq (by positivity : (0:ℝ) ≤ δ * a)]
  have hu_len : l2 (u - x) ≤ δ := by
    have e : u - x = lam • h := by simp only [u]; abel
    rw [e, l2_smul, abs_of_pos hlam0]
    nlinarith [mul_le_mul_of_nonneg_left hl2h hlam0.le]
  -- the maximizer's deviation
  set v : ι → ℝ := x + h + lam • (a • w - h)
  have hv_eq : v = (1 - lam) • y + lam • ((1 - a) • x + a • z) := by
    simp only [v, h, w]; module
  have hvP : v ∈ P := by
    rw [hv_eq]
    exact hconv hy (hconv hx hz (by linarith) ha.le (by ring)) (by linarith) hlam0.le (by ring)
  have hvK : (x, v) ∈ band P a := by
    refine ⟨hx, hvP, ?_⟩
    have e : x - v = -((1 - lam) • h + (lam * a) • w) := by simp only [v]; module
    rw [e]
    refine supLE_neg (supLE_mono (supLE_add (supLE_smul hh (by linarith))
      (supLE_smul hw (by positivity))) (le_of_eq (by ring)))
  have hv_len : l2 (v - y) ≤ δ := by
    have e : v - y = lam • (a • w - h) := by simp only [v, h]; abel
    rw [e, l2_smul, abs_of_pos hlam0]
    have h1 : l2 (a • w - h) ≤ a * l2 w + l2 h := by
      have := l2_add_le (a • w) (-h)
      rw [l2_smul, abs_of_pos ha, l2_neg, ← sub_eq_add_neg] at this
      exact this
    have h2 : l2 (a • w - h) ≤ 2 * (a * Real.sqrt d) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h2 hlam0.le]
  -- add the two local equilibrium inequalities
  have h1 := hmin u huK hu_len
  have h2 := hmax v hvK hv_len
  have hy_eq : y = x + h := by simp only [h]; abel
  have hid : payoff γ M x v - payoff γ M u y
      = γ * lam * (a * dot w (M.apply x) - (1 - lam) * dot h (M.apply h)) := by
    rw [hy_eq]; exact gain_identity γ M a lam x h w
  have hsum : γ * lam * (a * dot w (M.apply x) - (1 - lam) * dot h (M.apply h))
      ≤ 2 * (4 * a * γ * q * δ) := by
    rw [← hid]
    linarith
  have hHh : (1 - lam) * dot h (M.apply h) ≤ d / 2 * a ^ 2 := by
    have hb := M.abs_dot_apply_self_le hh
    have hl : 0 ≤ 1 - lam := by linarith
    have : (1 - lam) * dot h (M.apply h) ≤ (1 - lam) * |dot h (M.apply h)| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) hl
    nlinarith [abs_nonneg (dot h (M.apply h))]
  have key : dot w (M.apply x) ≤ 16 * a * q ^ 2 + d * a / 2 := by
    have hpos : 0 < γ * lam * a := by positivity
    have e2 : 2 * (4 * a * γ * q * δ) = γ * lam * a * (16 * a * q ^ 2) := by
      rw [hlam]; field_simp; ring
    have : γ * lam * a * dot w (M.apply x) ≤ γ * lam * a * (16 * a * q ^ 2 + d * a / 2) := by
      have hgl : 0 < γ * lam := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hHh hgl.le]
    exact le_of_mul_le_mul_left this hpos
  show ndot (z - x) (M.apply x) ≤ _
  unfold ndot
  rw [← hd_def, div_le_iff₀ hdpos]
  have : (16 * a * q ^ 2 / d + a / 2) * d = 16 * a * q ^ 2 + d * a / 2 := by
    field_simp
  rw [this]
  exact key

/-- `q = ⌈√d⌉` satisfies `√d ≤ q` and `q² ≤ 4d` for `d ≥ 1`. -/
lemma ceil_sqrt_bounds {d : ℕ} (hd : 0 < d) :
    Real.sqrt d ≤ (⌈Real.sqrt d⌉₊ : ℝ) ∧ ((⌈Real.sqrt d⌉₊ : ℝ)) ^ 2 ≤ 4 * d := by
  have hs : 1 ≤ Real.sqrt d := by
    rw [Real.one_le_sqrt]; exact_mod_cast hd
  refine ⟨Nat.le_ceil _, ?_⟩
  have h1 : (⌈Real.sqrt d⌉₊ : ℝ) < Real.sqrt d + 1 := Nat.ceil_lt_add_one (by positivity)
  have h2 : (⌈Real.sqrt d⌉₊ : ℝ) ≤ 2 * Real.sqrt d := by linarith
  have h3 : (2 * Real.sqrt d) ^ 2 = 4 * d := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; ring
  rw [← h3]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) h2 2

/-- Theorem `thm:minmax`, soundness with the corrected bound: for `q = ⌈√d⌉` and
`a = ρ/128`, every local equilibrium yields `gap ≤ 16aq²/d + a/2 ≤ 64a + a/2 = (129/256)ρ`. -/
theorem transfer_ceil {P : Set (ι → ℝ)} (hconv : Convex ℝ P) (hcube : P ⊆ cube ι)
    (M : Matching ι) {ρ γ δ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 128) (hγ : 0 < γ) (hδ : 0 < δ)
    (hd : 0 < Fintype.card ι)
    (hδq : δ ≤ 2 * (ρ / 128) * ⌈Real.sqrt (Fintype.card ι)⌉₊)
    {x y : ι → ℝ}
    (heq : IsLocalMinMax (payoff γ M) (band P (ρ / 128))
      (4 * (ρ / 128) * γ * ⌈Real.sqrt (Fintype.card ι)⌉₊ * δ) δ x y) :
    GapLE P M x (129 / 256 * ρ) := by
  obtain ⟨hq1, hq2⟩ := ceil_sqrt_bounds hd
  have h := transfer hconv hcube M (by positivity) (by linarith) hγ hδ hq1 hδq hd heq
  refine h.mono ?_
  have hdpos : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hd
  have : 16 * (ρ / 128) * (⌈Real.sqrt (Fintype.card ι)⌉₊ : ℝ) ^ 2 / Fintype.card ι
      ≤ 64 * (ρ / 128) := by
    rw [div_le_iff₀ hdpos]; nlinarith
  linarith

end Lemmata.PolyhedralPPAD.MinMax
