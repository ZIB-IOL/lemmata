module

public import Lemmata.PolyhedralPPAD.Basic.VariationalInequality

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Membership: the analytic core of `prop:membership`

Manuscript: `prop:membership` and its proof. "Let `T(x) = Π_P(x + Mx)` … finding a rational
`x̃ ∈ [0,1]^n` with `‖T(x̃) − x̃‖_∞ ≤ η` … Put `q = Π_P(x̃)` … `‖T(q) − q‖_n ≤ 4η` … `lem:projection`
at `q ∈ P` gives `gap_P(T(q); M) ≤ 2·4η = ρ`."

The projection is given by its variational characterization (`IsProj P Π`: `Π z ∈ P` and
`⟨y − Π z, z − Π z⟩ ≤ 0` for `y ∈ P`). For a matching matrix `M` and `P ⊆ [0,1]^n`:

* `proj_near`: `‖Π z − z‖ ≤ ‖y − z‖` for `y ∈ P`;
* `proj_nonexp`: `‖Π a − Π b‖ ≤ ‖a − b‖`;
* `T_lip`: `‖T a − T b‖ ≤ 2‖a − b‖`;
* **`membership_core`**: if `‖T(x̃) − x̃‖_∞ ≤ η` then `T(Π x̃) ∈ P` and
  `gap_P(T(Π x̃); M) ≤ 8η`.

This is the mathematical content of membership. The colouring of `lem:weakfp` and the residual
of a fully coloured simplex are in `Basic/WeakFP.lean`. For the uniform constructions see
`Complexity/WeakReduction.lean` and `Complexity/PaperMembership.lean`.
-/

open Finset

namespace Lemmata.PolyhedralPPAD

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `pr` is the Euclidean projection onto `P`, by its variational characterization. -/
def IsProj (P : Set (ι → ℝ)) (pr : (ι → ℝ) → (ι → ℝ)) : Prop :=
  ∀ z, pr z ∈ P ∧ ∀ y ∈ P, dot (y - pr z) (z - pr z) ≤ 0

variable {P : Set (ι → ℝ)} {pr : (ι → ℝ) → (ι → ℝ)}

omit [DecidableEq ι] in
lemma dot_self_eq_l2_sq (x : ι → ℝ) : dot x x = l2 x ^ 2 := (l2_sq x).symm

omit [DecidableEq ι] in
/-- The projection is a nearest point. -/
lemma proj_near (hpr : IsProj P pr) (z : ι → ℝ) {y : ι → ℝ} (hy : y ∈ P) :
    l2 (pr z - z) ≤ l2 (y - z) := by
  have h := (hpr z).2 y hy
  have e : y - z = (y - pr z) + (pr z - z) := by abel
  have hsq : l2 (pr z - z) ^ 2 ≤ l2 (y - z) ^ 2 := by
    rw [← dot_self_eq_l2_sq, ← dot_self_eq_l2_sq, e]
    simp only [dot_add_left, dot_add_right]
    have h1 : dot (y - pr z) (pr z - z) = - dot (y - pr z) (z - pr z) := by
      rw [show pr z - z = -(z - pr z) by abel, show -(z - pr z) = (-1 : ℝ) • (z - pr z) by simp,
        dot_smul_right]; ring
    have h2 : dot (pr z - z) (y - pr z) = dot (y - pr z) (pr z - z) := dot_comm _ _
    have := dot_self_nonneg (y - pr z)
    linarith
  exact (pow_le_pow_iff_left₀ (l2_nonneg _) (l2_nonneg _) two_ne_zero).1 hsq

omit [DecidableEq ι] in
/-- The projection is nonexpansive. -/
lemma proj_nonexp (hpr : IsProj P pr) (a b : ι → ℝ) : l2 (pr a - pr b) ≤ l2 (a - b) := by
  have ha := (hpr a).2 (pr b) (hpr b).1
  have hb := (hpr b).2 (pr a) (hpr a).1
  -- `‖pra − prb‖² ≤ ⟨pra − prb, a − b⟩`
  have key : dot (pr a - pr b) (pr a - pr b) ≤ dot (pr a - pr b) (a - b) := by
    have e1 : dot (pr b - pr a) (a - pr a) = - dot (pr a - pr b) (a - pr a) := by
      rw [show pr b - pr a = (-1 : ℝ) • (pr a - pr b) by simp, dot_smul_left]; ring
    have e2 : a - b = (a - pr a) + (pr a - pr b) + (pr b - b) := by abel
    rw [e2, dot_add_right, dot_add_right]
    have e3 : dot (pr a - pr b) (pr b - b) = dot (pr a - pr b) (-(b - pr b)) := by
      congr 1; abel
    rw [e3, show -(b - pr b) = (-1 : ℝ) • (b - pr b) by simp, dot_smul_right]
    linarith
  have hcs := dot_le_l2_mul (pr a - pr b) (a - b)
  rw [dot_self_eq_l2_sq] at key
  have h0 := l2_nonneg (pr a - pr b)
  have h1 := l2_nonneg (a - b)
  nlinarith

/-- The map `T(x) = pr(x + Mx)`. -/
def Tmap (M : Matching ι) (pr : (ι → ℝ) → (ι → ℝ)) (x : ι → ℝ) : ι → ℝ := pr (x + M.apply x)

lemma T_lip (hpr : IsProj P pr) (M : Matching ι) (a b : ι → ℝ) :
    l2 (Tmap M pr a - Tmap M pr b) ≤ 2 * l2 (a - b) := by
  refine (proj_nonexp hpr _ _).trans ?_
  have e : a + M.apply a - (b + M.apply b) = (a - b) + M.apply (a - b) := by
    rw [Matching.apply_sub]; abel
  rw [e]
  have := Matching.l2_apply_le M (a - b)
  linarith [l2_add_le (a - b) (M.apply (a - b))]

/-- **The analytic core of `prop:membership`.** If `P ⊆ [0,1]^ι`, `pr` is the projection onto
`P` and `x̃` is an approximate fixed point of `T` in the maximum norm, `‖T(x̃) − x̃‖_∞ ≤ η`,
then `T(pr x̃)` lies in `P` and has normalized gap at most `8η`. -/
theorem membership_core (hP : P ⊆ cube ι) (hpr : IsProj P pr) (M : Matching ι)
    {x : ι → ℝ} {η : ℝ} (hη : 0 ≤ η) (hfix : SupLE (Tmap M pr x - x) η) :
    Tmap M pr (pr x) ∈ P ∧ GapLE P M (Tmap M pr (pr x)) (8 * η) := by
  set n := Fintype.card ι
  set q := pr x
  set p := Tmap M pr q
  have hpP : p ∈ P := (hpr _).1
  refine ⟨hpP, fun y hy => ?_⟩
  -- the diameter
  have hdiam : ∀ y ∈ P, ∀ y' ∈ P, l2 (y - y') ≤ Real.sqrt n := fun y hy y' hy' => by
    have := l2_le_of_supLE zero_le_one (cube_sub_supLE (hP hy') (hP hy))
    simpa using this
  -- `e = ‖T x̃ − x̃‖ ≤ η √n`
  set e := l2 (Tmap M pr x - x)
  have he : e ≤ η * Real.sqrt n := l2_le_of_supLE hη hfix
  -- `‖q − x̃‖ ≤ e`
  have hq : l2 (q - x) ≤ e := proj_near hpr x (hpr _).1
  -- `r = ‖T q − q‖ ≤ 4e`
  have hr : l2 (p - q) ≤ 4 * e := by
    have e1 : p - q = (p - Tmap M pr x) + (Tmap M pr x - x) + (x - q) := by abel
    have t1 := T_lip hpr M q x
    have t2 : l2 (x - q) = l2 (q - x) := l2_sub_comm _ _
    calc l2 (p - q) ≤ l2 (p - Tmap M pr x) + l2 (Tmap M pr x - x) + l2 (x - q) := by
          rw [e1]; linarith [l2_add_le (p - Tmap M pr x + (Tmap M pr x - x)) (x - q),
            l2_add_le (p - Tmap M pr x) (Tmap M pr x - x)]
      _ ≤ 2 * l2 (q - x) + e + l2 (q - x) := by rw [t2]; linarith
      _ ≤ 4 * e := by linarith
  -- the projection inequality at `z = q + M q`
  have hvi := (hpr (q + M.apply q)).2 y hy
  have hkey : dot (y - p) (M.apply q) ≤ dot (y - p) (p - q) := by
    have e2 : q + M.apply q - p = M.apply q - (p - q) := by abel
    change dot (y - p) (q + M.apply q - p) ≤ 0 at hvi
    rw [e2, dot_sub_right] at hvi
    linarith
  have hsplit : dot (y - p) (M.apply p) =
      dot (y - p) (M.apply q) + dot (y - p) (M.apply (p - q)) := by
    rw [Matching.apply_sub, dot_sub_right]; ring
  have hD := hdiam y hy p hpP
  have c1 := dot_le_l2_mul (y - p) (p - q)
  have c2 := dot_le_l2_mul (y - p) (M.apply (p - q))
  have hM := Matching.l2_apply_le M (p - q)
  have h0 := l2_nonneg (y - p)
  have h1 := l2_nonneg (p - q)
  have hs := Real.sqrt_nonneg (n : ℝ)
  have hG : dot (y - p) (M.apply p) ≤ 8 * η * (Real.sqrt n * Real.sqrt n) := by
    have a1 : l2 (y - p) * l2 (p - q) ≤ Real.sqrt n * (4 * (η * Real.sqrt n)) :=
      mul_le_mul hD (hr.trans (by linarith)) h1 hs
    have a2 : l2 (y - p) * l2 (M.apply (p - q)) ≤ Real.sqrt n * (4 * (η * Real.sqrt n)) :=
      mul_le_mul hD (hM.trans (hr.trans (by linarith))) (l2_nonneg _) hs
    nlinarith
  rw [Real.mul_self_sqrt (Nat.cast_nonneg _)] at hG
  unfold gain ndot
  rcases Nat.eq_zero_or_pos n with hn | hn
  · simp only [n] at hn; rw [hn]; simp; positivity
  · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [div_le_iff₀ hn']
    linarith

end Lemmata.PolyhedralPPAD
