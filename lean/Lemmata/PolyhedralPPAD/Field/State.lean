module

public import Lemmata.PolyhedralPPAD.Basic.Normalized
public import Mathlib.Analysis.InnerProductSpace.Basic

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The state space of the field

Manuscript: Section 6, "The state is `X = (x, y, t)` in the box `B = [-2,2]^m × [-2,2]^m ×
[-2,2]`, with the inner product `⟨X, X'⟩ = ⟨x, x'⟩_m + ⟨y, y'⟩_m + t t'`."

`St m` is a type synonym of `(Fin m → ℝ) × (Fin m → ℝ) × ℝ` carrying this inner product, so
all of Mathlib's inner product geometry applies. The box, the upward vector `e` and the
diameter bound `‖X − X'‖ ≤ 4√3` on the box are proved here.
-/

open Finset

namespace Lemmata.PolyhedralPPAD.Field

/-- The state space. -/
def St (m : ℕ) : Type := (Fin m → ℝ) × (Fin m → ℝ) × ℝ

variable {m : ℕ}

instance : AddCommGroup (St m) := inferInstanceAs (AddCommGroup ((Fin m → ℝ) × (Fin m → ℝ) × ℝ))
instance : Module ℝ (St m) := inferInstanceAs (Module ℝ ((Fin m → ℝ) × (Fin m → ℝ) × ℝ))

/-- Constructor and projections. -/
def mk (x y : Fin m → ℝ) (t : ℝ) : St m := (x, y, t)
def St.x (X : St m) : Fin m → ℝ := X.1
def St.y (X : St m) : Fin m → ℝ := X.2.1
def St.t (X : St m) : ℝ := X.2.2

@[simp] lemma mk_x (x y : Fin m → ℝ) (t : ℝ) : (mk x y t).x = x := rfl
@[simp] lemma mk_y (x y : Fin m → ℝ) (t : ℝ) : (mk x y t).y = y := rfl
@[simp] lemma mk_t (x y : Fin m → ℝ) (t : ℝ) : (mk x y t).t = t := rfl
@[simp] lemma add_x (X Y : St m) : (X + Y).x = X.x + Y.x := rfl
@[simp] lemma add_y (X Y : St m) : (X + Y).y = X.y + Y.y := rfl
@[simp] lemma add_t (X Y : St m) : (X + Y).t = X.t + Y.t := rfl
@[simp] lemma sub_x (X Y : St m) : (X - Y).x = X.x - Y.x := rfl
@[simp] lemma sub_y (X Y : St m) : (X - Y).y = X.y - Y.y := rfl
@[simp] lemma sub_t (X Y : St m) : (X - Y).t = X.t - Y.t := rfl
@[simp] lemma neg_x (X : St m) : (-X).x = -X.x := rfl
@[simp] lemma neg_y (X : St m) : (-X).y = -X.y := rfl
@[simp] lemma neg_t (X : St m) : (-X).t = -X.t := rfl
@[simp] lemma smul_x (c : ℝ) (X : St m) : (c • X).x = c • X.x := rfl
@[simp] lemma smul_y (c : ℝ) (X : St m) : (c • X).y = c • X.y := rfl
@[simp] lemma smul_t (c : ℝ) (X : St m) : (c • X).t = c * X.t := rfl
@[simp] lemma zero_x : (0 : St m).x = 0 := rfl
@[simp] lemma zero_y : (0 : St m).y = 0 := rfl
@[simp] lemma zero_t : (0 : St m).t = 0 := rfl

lemma ext' {X Y : St m} (hx : X.x = Y.x) (hy : X.y = Y.y) (ht : X.t = Y.t) : X = Y := by
  obtain ⟨x, y, t⟩ := X; obtain ⟨x', y', t'⟩ := Y
  simp only [St.x, St.y, St.t] at hx hy ht
  rw [hx, hy, ht]

lemma eta (X : St m) : mk X.x X.y X.t = X := rfl

/-- The inner product. -/
noncomputable def ip (X Y : St m) : ℝ := ndot X.x Y.x + ndot X.y Y.y + X.t * Y.t

lemma ndot_self_nonneg (x : Fin m → ℝ) : 0 ≤ ndot x x :=
  div_nonneg (dot_self_nonneg x) (Nat.cast_nonneg _)

lemma ndot_add_left (x x' y : Fin m → ℝ) : ndot (x + x') y = ndot x y + ndot x' y := by
  unfold ndot; rw [dot_add_left, add_div]

lemma ndot_smul_left (c : ℝ) (x y : Fin m → ℝ) : ndot (c • x) y = c * ndot x y := by
  unfold ndot; rw [dot_smul_left, mul_div_assoc]

lemma ndot_comm (x y : Fin m → ℝ) : ndot x y = ndot y x := by unfold ndot; rw [dot_comm]

lemma ndot_self_eq_zero {x : Fin m → ℝ} (h : ndot x x = 0) : x = 0 := by
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm; funext i; exact Fin.elim0 i
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have : dot x x = 0 := by
    unfold ndot at h; rw [Fintype.card_fin] at h
    rcases (div_eq_zero_iff.1 h) with h | h
    · exact h
    · exact absurd h hm'.ne'
  unfold dot at this
  funext i
  have := (sum_eq_zero_iff_of_nonneg (fun i _ => mul_self_nonneg (x i))).1 this i (mem_univ _)
  simpa using this

noncomputable instance : Inner ℝ (St m) := ⟨ip⟩

lemma inner_def (X Y : St m) : (inner ℝ X Y : ℝ) = ndot X.x Y.x + ndot X.y Y.y + X.t * Y.t := rfl

noncomputable instance coreSt : InnerProductSpace.Core ℝ (St m) where
  conj_inner_symm X Y := by
    simp only [inner_def, conj_trivial]
    rw [ndot_comm X.x, ndot_comm X.y, mul_comm]
  re_inner_nonneg X := by
    simp only [inner_def, RCLike.re_to_real]
    have := ndot_self_nonneg X.x; have := ndot_self_nonneg X.y; nlinarith [sq_nonneg X.t]
  add_left X Y Z := by
    simp only [inner_def, add_x, add_y, add_t, ndot_add_left]; ring
  smul_left X Y c := by
    simp only [inner_def, smul_x, smul_y, smul_t, ndot_smul_left, conj_trivial]; ring
  definite X h := by
    simp only [inner_def] at h
    have h1 := ndot_self_nonneg X.x; have h2 := ndot_self_nonneg X.y
    have h3 := sq_nonneg X.t
    have ex : ndot X.x X.x = 0 := by nlinarith
    have ey : ndot X.y X.y = 0 := by nlinarith
    have et : X.t = 0 := by nlinarith
    exact ext' (ndot_self_eq_zero ex) (ndot_self_eq_zero ey) et

noncomputable instance : NormedAddCommGroup (St m) :=
  InnerProductSpace.Core.toNormedAddCommGroup (cd := coreSt)

noncomputable instance : InnerProductSpace ℝ (St m) := InnerProductSpace.ofCore coreSt.toCore

lemma norm_sq_eq (X : St m) : ‖X‖ ^ 2 = ndot X.x X.x + ndot X.y X.y + X.t ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_def, sq]

/-- The upward unit vector. -/
def e : St m := mk 0 0 1

@[simp] lemma e_x : (e : St m).x = 0 := rfl
@[simp] lemma e_y : (e : St m).y = 0 := rfl
@[simp] lemma e_t : (e : St m).t = 1 := rfl

lemma ndot_zero_left (y : Fin m → ℝ) : ndot (0 : Fin m → ℝ) y = 0 := by simp [ndot, dot]
lemma ndot_zero_right (y : Fin m → ℝ) : ndot y (0 : Fin m → ℝ) = 0 := by simp [ndot, dot]

lemma inner_e (X : St m) : (inner ℝ X e : ℝ) = X.t := by
  rw [inner_def]; simp [ndot_zero_right]

lemma norm_e : ‖(e : St m)‖ = 1 := by
  have h := norm_sq_eq (e : St m)
  simp only [e_x, e_y, e_t, ndot_zero_left, one_pow] at h
  nlinarith [norm_nonneg (e : St m)]

/-- The box `B`. -/
def Box (X : St m) : Prop := (∀ i, |X.x i| ≤ 2) ∧ (∀ i, |X.y i| ≤ 2) ∧ |X.t| ≤ 2

lemma ndot_self_le_of_abs {x : Fin m → ℝ} {a : ℝ} (h : ∀ i, |x i| ≤ a) : ndot x x ≤ a ^ 2 := by
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm; simp [ndot, dot]; positivity
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  unfold ndot dot
  rw [Fintype.card_fin, div_le_iff₀ hm']
  calc ∑ i, x i * x i ≤ ∑ _i : Fin m, a ^ 2 := sum_le_sum fun i _ => by
        have := h i
        nlinarith [abs_nonneg (x i), sq_abs (x i), abs_mul_abs_self (x i)]
    _ = a ^ 2 * m := by simp [mul_comm]

/-- The box has diameter at most `4√3`. -/
lemma box_diam {X Y : St m} (hX : Box X) (hY : Box Y) : ‖X - Y‖ ≤ 4 * Real.sqrt 3 := by
  have hsq : ‖X - Y‖ ^ 2 ≤ 48 := by
    rw [norm_sq_eq]
    have hx : ndot (X - Y).x (X - Y).x ≤ 4 ^ 2 := ndot_self_le_of_abs fun i => by
      simp only [sub_x, Pi.sub_apply]
      have := hX.1 i; have := hY.1 i
      calc |X.x i - Y.x i| ≤ |X.x i| + |Y.x i| := abs_sub _ _
        _ ≤ 4 := by linarith
    have hy : ndot (X - Y).y (X - Y).y ≤ 4 ^ 2 := ndot_self_le_of_abs fun i => by
      simp only [sub_y, Pi.sub_apply]
      have := hX.2.1 i; have := hY.2.1 i
      calc |X.y i - Y.y i| ≤ |X.y i| + |Y.y i| := abs_sub _ _
        _ ≤ 4 := by linarith
    have ht : (X - Y).t ^ 2 ≤ 4 ^ 2 := by
      simp only [sub_t]
      have h1 := hX.2.2; have h2 := hY.2.2
      rw [abs_le] at h1 h2
      nlinarith
    linarith
  have h48 : Real.sqrt 48 = 4 * Real.sqrt 3 := by
    rw [show (48 : ℝ) = 4 ^ 2 * 3 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  rw [← h48]
  exact Real.le_sqrt_of_sq_le hsq

end Lemmata.PolyhedralPPAD.Field
