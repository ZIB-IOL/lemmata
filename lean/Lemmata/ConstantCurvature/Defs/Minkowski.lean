module

public import Mathlib.Analysis.InnerProductSpace.Basic

@[expose] public section

/-!
# The Minkowski form and the hyperboloid

Hyperbolic space of curvature `-1` is formalized in the hyperboloid model, over an arbitrary real
inner product space `V`. The ambient space is `ℝ × V` with the Minkowski form
`mink ξ η = ⟪ξ.2, η.2⟫ - ξ.1 * η.1`; the first component is the time coordinate. The points of
hyperbolic space are the vectors `ξ` with `mink ξ ξ = -1` and positive time coordinate. Such a
vector is determined by its spatial part, so a point is a structure with one field `space : V`,
and its time coordinate is `√(1 + ‖space‖²)`.

The tangent space at a point `x` consists of the vectors `ξ` with `mink x ξ = 0`. On these the
Minkowski form is positive definite. The maps `push x : V → ℝ × V` and `pull x : ℝ × V → V`
identify the tangent space at `x` with `V`, isometrically. They are the restrictions of the
Lorentz boost that takes the point with spatial part `0` to `x`, and of its inverse. In this way
the tangent space at every point is the inner product space `V` itself.
-/

namespace Lemmata.ConstantCurvature

open scoped RealInnerProductSpace

universe u

variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- **The Minkowski form** on `ℝ × V`: `mink ξ η = ⟪ξ.2, η.2⟫ - ξ.1 * η.1`. The first component
is the time coordinate. -/
noncomputable def mink (ξ η : ℝ × V) : ℝ := ⟪ξ.2, η.2⟫ - ξ.1 * η.1

theorem mink_comm (ξ η : ℝ × V) : mink ξ η = mink η ξ := by
  simp only [mink, real_inner_comm ξ.2 η.2, mul_comm]

theorem mink_add_left (ξ ξ' η : ℝ × V) : mink (ξ + ξ') η = mink ξ η + mink ξ' η := by
  simp only [mink, Prod.fst_add, Prod.snd_add, inner_add_left]
  ring

theorem mink_add_right (ξ η η' : ℝ × V) : mink ξ (η + η') = mink ξ η + mink ξ η' := by
  simp only [mink, Prod.fst_add, Prod.snd_add, inner_add_right]
  ring

theorem mink_smul_left (c : ℝ) (ξ η : ℝ × V) : mink (c • ξ) η = c * mink ξ η := by
  simp only [mink, Prod.smul_fst, Prod.smul_snd, real_inner_smul_left, smul_eq_mul]
  ring

theorem mink_smul_right (c : ℝ) (ξ η : ℝ × V) : mink ξ (c • η) = c * mink ξ η := by
  simp only [mink, Prod.smul_fst, Prod.smul_snd, real_inner_smul_right, smul_eq_mul]
  ring

theorem mink_neg_left (ξ η : ℝ × V) : mink (-ξ) η = -mink ξ η := by
  simp only [mink, Prod.fst_neg, Prod.snd_neg, inner_neg_left]
  ring

theorem mink_neg_right (ξ η : ℝ × V) : mink ξ (-η) = -mink ξ η := by
  simp only [mink, Prod.fst_neg, Prod.snd_neg, inner_neg_right]
  ring

theorem mink_sub_left (ξ ξ' η : ℝ × V) : mink (ξ - ξ') η = mink ξ η - mink ξ' η := by
  simp only [mink, Prod.fst_sub, Prod.snd_sub, inner_sub_left]
  ring

theorem mink_sub_right (ξ η η' : ℝ × V) : mink ξ (η - η') = mink ξ η - mink ξ η' := by
  simp only [mink, Prod.fst_sub, Prod.snd_sub, inner_sub_right]
  ring

theorem mink_zero_left (η : ℝ × V) : mink 0 η = 0 := by
  simp [mink]

theorem mink_zero_right (ξ : ℝ × V) : mink ξ 0 = 0 := by
  simp [mink]

/-- **Hyperbolic space** over `V` in the hyperboloid model. A point is given by its spatial part
`space`; its time coordinate is `√(1 + ‖space‖²)`. -/
structure Hyperbolic (V : Type u) where
  /-- The spatial part of the point. -/
  space : V

namespace Hyperbolic

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] in
theorem ext' {x y : Hyperbolic V} (h : x.space = y.space) : x = y := by
  cases x
  cases y
  simp_all

/-- The time coordinate of a point, `√(1 + ‖space‖²)`. -/
noncomputable def time (x : Hyperbolic V) : ℝ := √(1 + ‖x.space‖ ^ 2)

/-- The point as a vector of `ℝ × V`. -/
noncomputable def vec (x : Hyperbolic V) : ℝ × V := (x.time, x.space)

omit [InnerProductSpace ℝ V] in
theorem time_sq (x : Hyperbolic V) : x.time ^ 2 = 1 + ‖x.space‖ ^ 2 :=
  Real.sq_sqrt (by positivity)

omit [InnerProductSpace ℝ V] in
theorem one_le_time (x : Hyperbolic V) : 1 ≤ x.time := by
  rw [time, Real.le_sqrt' one_pos, one_pow]
  nlinarith [sq_nonneg ‖x.space‖]

omit [InnerProductSpace ℝ V] in
theorem time_pos (x : Hyperbolic V) : 0 < x.time := lt_of_lt_of_le one_pos x.one_le_time

omit [InnerProductSpace ℝ V] in
theorem norm_space_le_time (x : Hyperbolic V) : ‖x.space‖ ≤ x.time := by
  rw [time, Real.le_sqrt (norm_nonneg _) (by positivity)]
  linarith

omit [InnerProductSpace ℝ V] in
theorem vec_fst (x : Hyperbolic V) : x.vec.1 = x.time := rfl

omit [InnerProductSpace ℝ V] in
theorem vec_snd (x : Hyperbolic V) : x.vec.2 = x.space := rfl

omit [InnerProductSpace ℝ V] in
theorem vec_injective : Function.Injective (vec : Hyperbolic V → ℝ × V) := fun _ _ h =>
  ext' (congrArg Prod.snd h)

/-- A point lies on the hyperboloid. -/
theorem mink_vec_self (x : Hyperbolic V) : mink x.vec x.vec = -1 := by
  simp only [mink, vec_fst, vec_snd, real_inner_self_eq_norm_sq]
  nlinarith [x.time_sq]

/-- A vector with `mink ξ ξ = -1` and positive time coordinate is the vector of the point with
its spatial part. -/
theorem vec_mk {ξ : ℝ × V} (h : mink ξ ξ = -1) (hpos : 0 < ξ.1) :
    (⟨ξ.2⟩ : Hyperbolic V).vec = ξ := by
  have h1 : 1 + ‖ξ.2‖ ^ 2 = ξ.1 ^ 2 := by
    simp only [mink, real_inner_self_eq_norm_sq] at h
    nlinarith
  refine Prod.ext ?_ rfl
  change √(1 + ‖ξ.2‖ ^ 2) = ξ.1
  rw [h1, Real.sqrt_sq hpos.le]

/-- A vector `ξ` with `mink ξ ξ = -1` that has a negative Minkowski product with a point has a
positive time coordinate. -/
theorem pos_of_mink_neg (x : Hyperbolic V) {ξ : ℝ × V} (h : mink ξ ξ = -1)
    (hx : mink ξ x.vec < 0) : 0 < ξ.1 := by
  by_contra hneg
  rw [not_lt] at hneg
  have h1 : ‖ξ.2‖ ^ 2 = ξ.1 ^ 2 - 1 := by
    simp only [mink, real_inner_self_eq_norm_sq] at h
    nlinarith
  have h2 : ‖x.space‖ ^ 2 = x.time ^ 2 - 1 := by
    rw [x.time_sq]
    ring
  have h3 : ⟪ξ.2, x.space⟫ * ⟪ξ.2, x.space⟫ ≤ ‖ξ.2‖ ^ 2 * ‖x.space‖ ^ 2 := by
    have := real_inner_mul_inner_self_le ξ.2 x.space
    rwa [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at this
  have h4 : ⟪ξ.2, x.space⟫ < ξ.1 * x.time := by
    simp only [mink, vec_fst, vec_snd] at hx
    linarith
  have h5 : ξ.1 * x.time ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hneg x.time_pos.le
  have h6 : (ξ.1 * x.time) ^ 2 < ⟪ξ.2, x.space⟫ * ⟪ξ.2, x.space⟫ := by nlinarith
  rw [h1, h2] at h3
  nlinarith [sq_nonneg ξ.1, sq_nonneg x.time, x.one_le_time]

/-- The map from the ambient space to `V` that identifies the tangent space at `x` with `V`. -/
noncomputable def pull (x : Hyperbolic V) : (ℝ × V) →ₗ[ℝ] V where
  toFun ξ := ξ.2 - (ξ.1 / (1 + x.time)) • x.space
  map_add' ξ η := by
    simp only [Prod.fst_add, Prod.snd_add, add_div, add_smul]
    abel
  map_smul' c ξ := by
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply, smul_sub,
      mul_div_assoc, mul_smul]

/-- The map from `V` onto the tangent space at `x`, inverse to `pull x` there. -/
noncomputable def push (x : Hyperbolic V) : V →ₗ[ℝ] (ℝ × V) where
  toFun w := (⟪x.space, w⟫, w + (⟪x.space, w⟫ / (1 + x.time)) • x.space)
  map_add' w w' := by
    refine Prod.ext ?_ ?_
    · simp only [inner_add_right, Prod.fst_add]
    · simp only [inner_add_right, Prod.snd_add, add_div, add_smul]
      abel
  map_smul' c w := by
    refine Prod.ext ?_ ?_
    · simp only [real_inner_smul_right, Prod.smul_fst, smul_eq_mul, RingHom.id_apply]
    · simp only [real_inner_smul_right, Prod.smul_snd, RingHom.id_apply, smul_add,
        mul_div_assoc, mul_smul]

theorem pull_apply (x : Hyperbolic V) (ξ : ℝ × V) :
    pull x ξ = ξ.2 - (ξ.1 / (1 + x.time)) • x.space := rfl

theorem push_apply (x : Hyperbolic V) (w : V) :
    push x w = (⟪x.space, w⟫, w + (⟪x.space, w⟫ / (1 + x.time)) • x.space) := rfl

omit [InnerProductSpace ℝ V] in
theorem one_add_time_ne (x : Hyperbolic V) : 1 + x.time ≠ 0 := by
  have := x.time_pos
  positivity

/-- `push x w` is tangent at `x`. -/
theorem mink_vec_push (x : Hyperbolic V) (w : V) : mink x.vec (push x w) = 0 := by
  have h := x.one_add_time_ne
  have h2 : ‖x.space‖ ^ 2 = x.time ^ 2 - 1 := by
    rw [x.time_sq]
    ring
  simp only [mink, push_apply, vec_fst, vec_snd, inner_add_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, h2]
  field_simp
  ring

theorem pull_push (x : Hyperbolic V) (w : V) : pull x (push x w) = w := by
  simp only [pull_apply, push_apply]
  abel

/-- On tangent vectors at `x`, `push x` inverts `pull x`. -/
theorem push_pull (x : Hyperbolic V) {ξ : ℝ × V} (h : mink x.vec ξ = 0) :
    push x (pull x ξ) = ξ := by
  have h0 := x.one_add_time_ne
  have h1 : ⟪x.space, ξ.2⟫ = x.time * ξ.1 := by
    simp only [mink, vec_fst, vec_snd] at h
    linarith
  have h2 : ‖x.space‖ ^ 2 = x.time ^ 2 - 1 := by
    rw [x.time_sq]
    ring
  have h3 : ⟪x.space, pull x ξ⟫ = ξ.1 := by
    simp only [pull_apply, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      h1, h2]
    field_simp
    ring
  refine Prod.ext ?_ ?_
  · simp only [push_apply, h3]
  · simp only [push_apply, h3]
    simp only [pull_apply]
    abel

/-- On tangent vectors at `x`, `pull x` turns the Minkowski form into the inner product. -/
theorem inner_pull (x : Hyperbolic V) {ξ η : ℝ × V} (hξ : mink x.vec ξ = 0)
    (hη : mink x.vec η = 0) : ⟪pull x ξ, pull x η⟫ = mink ξ η := by
  have h0 := x.one_add_time_ne
  have h1 : ⟪x.space, ξ.2⟫ = x.time * ξ.1 := by
    simp only [mink, vec_fst, vec_snd] at hξ
    linarith
  have h1' : ⟪x.space, η.2⟫ = x.time * η.1 := by
    simp only [mink, vec_fst, vec_snd] at hη
    linarith
  have h2 : ‖x.space‖ ^ 2 = x.time ^ 2 - 1 := by
    rw [x.time_sq]
    ring
  simp only [pull_apply, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm x.space ξ.2, h1, h1', h2,
    mink]
  field_simp
  ring

theorem norm_pull_sq (x : Hyperbolic V) {ξ : ℝ × V} (hξ : mink x.vec ξ = 0) :
    ‖pull x ξ‖ ^ 2 = mink ξ ξ := by
  rw [← real_inner_self_eq_norm_sq, inner_pull x hξ hξ]

/-- The Minkowski form is nonnegative on tangent vectors. -/
theorem mink_self_nonneg (x : Hyperbolic V) {ξ : ℝ × V} (hξ : mink x.vec ξ = 0) :
    0 ≤ mink ξ ξ := by
  rw [← norm_pull_sq x hξ]
  positivity

/-- A tangent vector with `mink ξ ξ = 0` is zero. -/
theorem eq_zero_of_mink_self (x : Hyperbolic V) {ξ : ℝ × V} (hξ : mink x.vec ξ = 0)
    (h : mink ξ ξ = 0) : ξ = 0 := by
  have h1 : pull x ξ = 0 := by
    rw [← norm_eq_zero, ← sq_eq_zero_iff, norm_pull_sq x hξ, h]
  rw [← push_pull x hξ, h1, map_zero]

theorem mink_push (x : Hyperbolic V) (w w' : V) : mink (push x w) (push x w') = ⟪w, w'⟫ := by
  rw [← inner_pull x (mink_vec_push x w) (mink_vec_push x w'), pull_push, pull_push]

/-- The Cauchy–Schwarz inequality for tangent vectors. -/
theorem mink_mul_mink_le (x : Hyperbolic V) {ξ η : ℝ × V} (hξ : mink x.vec ξ = 0)
    (hη : mink x.vec η = 0) : mink ξ η * mink ξ η ≤ mink ξ ξ * mink η η := by
  rw [← inner_pull x hξ hη, ← inner_pull x hξ hξ, ← inner_pull x hη hη]
  exact real_inner_mul_inner_self_le _ _

/-- **The reverse Cauchy–Schwarz inequality**: two points have Minkowski product at most
`-1`. -/
theorem mink_vec_le (x y : Hyperbolic V) : mink x.vec y.vec ≤ -1 := by
  obtain ⟨c, hc⟩ : ∃ c, c = mink x.vec y.vec := ⟨_, rfl⟩
  have ht : mink x.vec (y.vec + c • x.vec) = 0 := by
    rw [mink_add_right, mink_smul_right, mink_vec_self, ← hc]
    ring
  have h1 : mink (y.vec + c • x.vec) (y.vec + c • x.vec) = c ^ 2 - 1 := by
    simp only [mink_add_left, mink_add_right, mink_smul_left, mink_smul_right, mink_vec_self,
      mink_comm y.vec x.vec, ← hc]
    ring
  have h2 := mink_self_nonneg x ht
  rw [h1] at h2
  have h3 : c ≤ 0 := by
    have h4 : ⟪x.space, y.space⟫ ≤ ‖x.space‖ * ‖y.space‖ := real_inner_le_norm _ _
    have h7 : ‖x.space‖ * ‖y.space‖ ≤ x.time * y.time :=
      mul_le_mul x.norm_space_le_time y.norm_space_le_time (norm_nonneg _) x.time_pos.le
    rw [hc]
    simp only [mink, vec_fst, vec_snd]
    linarith
  rw [← hc]
  nlinarith

/-- Two points with Minkowski product `-1` are equal. -/
theorem eq_of_mink_vec (x y : Hyperbolic V) (h : mink x.vec y.vec = -1) : x = y := by
  have ht : mink x.vec (y.vec - x.vec) = 0 := by
    rw [mink_sub_right, mink_vec_self, h]
    ring
  have h1 : mink (y.vec - x.vec) (y.vec - x.vec) = 0 := by
    simp only [mink_sub_left, mink_sub_right, mink_vec_self, mink_comm y.vec x.vec, h]
    ring
  have h2 := eq_zero_of_mink_self x ht h1
  exact (vec_injective (sub_eq_zero.mp h2)).symm

end Hyperbolic

end Lemmata.ConstantCurvature
