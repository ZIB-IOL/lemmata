module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Normalized inner products and coordinate vectors

Manuscript: Section 2 (`sec:prelim`), paragraph "Normalized inner products".

Vectors are functions `ι → ℝ` on a finite index type. We keep the Euclidean
pairing `dot` and the normalized pairing `ndot = dot / |ι|` as plain functions,
so that both can be used on the same type without competing instances.
`rms` is the root mean square norm `‖·‖_n` and `l2` the Euclidean norm `‖·‖₂`.
-/

open Finset

namespace Lemmata.PolyhedralPPAD

variable {ι : Type*} [Fintype ι]

/-- Euclidean pairing `xᵀy`. -/
def dot (x y : ι → ℝ) : ℝ := ∑ i, x i * y i

/-- Normalized pairing `⟨x,y⟩_n = xᵀy / n` with `n = |ι|`. -/
noncomputable def ndot (x y : ι → ℝ) : ℝ := dot x y / Fintype.card ι

/-- Euclidean norm `‖x‖₂`. -/
noncomputable def l2 (x : ι → ℝ) : ℝ := Real.sqrt (dot x x)

/-- Root mean square norm `‖x‖_n`. -/
noncomputable def rms (x : ι → ℝ) : ℝ := Real.sqrt (ndot x x)

/-- The box `[0,1]^ι`. -/
def cube (ι : Type*) : Set (ι → ℝ) := {x | ∀ i, 0 ≤ x i ∧ x i ≤ 1}

/-- Coordinatewise bound `‖x‖_∞ ≤ a`, stated without a supremum. -/
def SupLE (x : ι → ℝ) (a : ℝ) : Prop := ∀ i, |x i| ≤ a

lemma dot_comm (x y : ι → ℝ) : dot x y = dot y x := by
  simp only [dot, mul_comm]

lemma dot_add_left (x x' y : ι → ℝ) : dot (x + x') y = dot x y + dot x' y := by
  simp only [dot, Pi.add_apply, add_mul, sum_add_distrib]

lemma dot_add_right (x y y' : ι → ℝ) : dot x (y + y') = dot x y + dot x y' := by
  simp only [dot, Pi.add_apply, mul_add, sum_add_distrib]

lemma dot_sub_left (x x' y : ι → ℝ) : dot (x - x') y = dot x y - dot x' y := by
  simp only [dot, Pi.sub_apply, sub_mul, sum_sub_distrib]

lemma dot_sub_right (x y y' : ι → ℝ) : dot x (y - y') = dot x y - dot x y' := by
  simp only [dot, Pi.sub_apply, mul_sub, sum_sub_distrib]

lemma dot_smul_left (c : ℝ) (x y : ι → ℝ) : dot (c • x) y = c * dot x y := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, mul_sum, mul_assoc]

lemma dot_smul_right (c : ℝ) (x y : ι → ℝ) : dot x (c • y) = c * dot x y := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun i _ => by ring

lemma dot_self_nonneg (x : ι → ℝ) : 0 ≤ dot x x :=
  sum_nonneg fun i _ => mul_self_nonneg (x i)

lemma l2_nonneg (x : ι → ℝ) : 0 ≤ l2 x := Real.sqrt_nonneg _

lemma l2_sq (x : ι → ℝ) : l2 x ^ 2 = dot x x := Real.sq_sqrt (dot_self_nonneg x)

/-- `‖x‖₂ ≤ r` iff `xᵀx ≤ r²`, for `r ≥ 0`. -/
lemma l2_le_iff {x : ι → ℝ} {r : ℝ} (hr : 0 ≤ r) : l2 x ≤ r ↔ dot x x ≤ r ^ 2 := by
  unfold l2
  rw [Real.sqrt_le_iff]
  exact ⟨fun h => h.2, fun h => ⟨hr, h⟩⟩

/-- A coordinatewise bound gives `xᵀx ≤ |ι| a²`. -/
lemma dot_self_le_of_supLE {x : ι → ℝ} {a : ℝ} (hx : SupLE x a) :
    dot x x ≤ Fintype.card ι * a ^ 2 := by
  have h : ∀ i, x i * x i ≤ a ^ 2 := fun i => by
    have := hx i
    have h0 : 0 ≤ |x i| := abs_nonneg _
    nlinarith [abs_mul_abs_self (x i)]
  calc dot x x ≤ ∑ _i : ι, a ^ 2 := sum_le_sum fun i _ => h i
    _ = Fintype.card ι * a ^ 2 := by simp

/-- A coordinatewise bound gives `‖x‖₂ ≤ a √|ι|`. -/
lemma l2_le_of_supLE {x : ι → ℝ} {a : ℝ} (ha : 0 ≤ a) (hx : SupLE x a) :
    l2 x ≤ a * Real.sqrt (Fintype.card ι) := by
  have hr : 0 ≤ a * Real.sqrt (Fintype.card ι) := mul_nonneg ha (Real.sqrt_nonneg _)
  rw [l2_le_iff hr, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  linarith [dot_self_le_of_supLE hx]

/-- Cauchy–Schwarz for `dot`. -/
lemma abs_dot_le (x y : ι → ℝ) : |dot x y| ≤ l2 x * l2 y := by
  unfold l2
  rw [← Real.sqrt_mul (dot_self_nonneg x)]
  apply Real.abs_le_sqrt
  have h := sum_mul_sq_le_sq_mul_sq univ x y
  simp only [dot, ← sq]
  exact h

lemma dot_le_l2_mul (x y : ι → ℝ) : dot x y ≤ l2 x * l2 y :=
  (le_abs_self _).trans (abs_dot_le x y)

/-- Triangle inequality for `‖·‖₂`. -/
lemma l2_add_le (x y : ι → ℝ) : l2 (x + y) ≤ l2 x + l2 y := by
  have h0 : 0 ≤ l2 x + l2 y := add_nonneg (l2_nonneg x) (l2_nonneg y)
  rw [l2_le_iff h0, dot_add_left, dot_add_right, dot_add_right, dot_comm y x, add_sq,
    l2_sq, l2_sq]
  linarith [dot_le_l2_mul x y]

lemma l2_smul (c : ℝ) (x : ι → ℝ) : l2 (c • x) = |c| * l2 x := by
  unfold l2
  rw [dot_smul_left, dot_smul_right, ← mul_assoc, ← sq, Real.sqrt_mul (sq_nonneg c),
    Real.sqrt_sq_eq_abs]

lemma l2_neg (x : ι → ℝ) : l2 (-x) = l2 x := by
  have : -x = (-1 : ℝ) • x := by simp
  rw [this, l2_smul]; simp

lemma l2_sub_comm (x y : ι → ℝ) : l2 (x - y) = l2 (y - x) := by
  rw [← neg_sub, l2_neg]

omit [Fintype ι] in
lemma cube_convex : Convex ℝ (cube ι) := by
  intro x hx y hy a b ha hb hab i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  constructor
  · nlinarith [hx i, hy i]
  · nlinarith [hx i, hy i]

omit [Fintype ι] in
/-- Coordinates of two points of the cube differ by at most one. -/
lemma cube_sub_supLE {x z : ι → ℝ} (hx : x ∈ cube ι) (hz : z ∈ cube ι) :
    SupLE (z - x) 1 := fun i => by
  simp only [Pi.sub_apply, abs_le]
  constructor <;> linarith [hx i, hz i]

omit [Fintype ι] in
lemma supLE_smul {x : ι → ℝ} {a c : ℝ} (hx : SupLE x a) (hc : 0 ≤ c) : SupLE (c • x) (c * a) :=
  fun i => by
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left (hx i) hc

omit [Fintype ι] in
lemma supLE_add {x y : ι → ℝ} {a b : ℝ} (hx : SupLE x a) (hy : SupLE y b) :
    SupLE (x + y) (a + b) := fun i => (abs_add_le _ _).trans (add_le_add (hx i) (hy i))

omit [Fintype ι] in
lemma supLE_neg {x : ι → ℝ} {a : ℝ} (hx : SupLE x a) : SupLE (-x) a := fun i => by
  simpa using hx i

omit [Fintype ι] in
lemma supLE_mono {x : ι → ℝ} {a b : ℝ} (hx : SupLE x a) (h : a ≤ b) : SupLE x b :=
  fun i => (hx i).trans h

omit [Fintype ι] in
lemma supLE_sub_comm {x y : ι → ℝ} {a : ℝ} (h : SupLE (x - y) a) : SupLE (y - x) a :=
  fun i => by simpa [abs_sub_comm] using h i

end Lemmata.PolyhedralPPAD
