module

public import Lemmata.ConstantCurvature.Proof.Hyperboloid
public import Lemmata.ConstantCurvature.Proof.Trig
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

/-!
# The comparison inequalities in hyperbolic space

Let `x`, `y`, `p` be points of hyperbolic space with `x ≠ y`, and let `γ` be the line through `x`
and `y`, parametrized by arc length, with `γ 0 = x` and the unit tangent vector `u` at `x`. Write
`p = α x + β u + n` with `n` orthogonal to `x` and `u`. Then the hyperbolic cosine of the distance
from `p` to `γ t` is `α cosh t - β sinh t`, and the logarithm of `p` at `γ t`, transported to `x`
along `γ`, is `ψ(t) n - j(t) u` with the functions `ψ` and `j` of the file `Trig`. So the three
comparison inequalities of the core, for the points `x`, `y`, `p`, are statements about these
two functions of one variable.
-/

namespace Lemmata.ConstantCurvature

open scoped RealInnerProductSpace
open Lemmata.Riemannian

universe u

variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The identity of vectors behind the transport of a logarithm along a line. -/
theorem frame_identity {E : Type*} [AddCommGroup E] [Module ℝ E] (x u p : E)
    (ψ C C' ch sh α β k : ℝ) (hk1 : k * (1 + ch) = C * ch - α)
    (hk2 : k * sh = C * sh - β - C') :
    ψ • (p - C • (ch • x + sh • u)) + (ψ * k) • (ch • x + sh • u + x) =
      ψ • (p - α • x - β • u) - (ψ * C') • u := by
  have hα : α = C * ch - k * (1 + ch) := by linarith
  have hC' : C' = C * sh - β - k * sh := by linarith
  subst hα hC'
  module

theorem zeta_neg_one (r : ℝ) : zeta (-1) r = xcoth r := by
  rw [zeta_eq]
  simp

namespace Hyperbolic

/-- The part of `p` that is orthogonal to `x` and to the tangent vector `u` at `x`. -/
noncomputable def normalPart (x p : Hyperbolic V) (u : ℝ × V) : ℝ × V :=
  p.vec - (-mink x.vec p.vec) • x.vec - mink u p.vec • u

section Frame

variable (x p : Hyperbolic V) {u : ℝ × V} (hu : mink x.vec u = 0) (hu1 : mink u u = 1)

include hu hu1

omit hu1 in
theorem mink_vec_normalPart : mink x.vec (normalPart x p u) = 0 := by
  rw [normalPart, mink_sub_right, mink_sub_right, mink_smul_right, mink_smul_right,
    mink_vec_self, hu]
  ring

theorem mink_dir_normalPart : mink u (normalPart x p u) = 0 := by
  rw [normalPart, mink_sub_right, mink_sub_right, mink_smul_right, mink_smul_right,
    mink_comm u x.vec, hu, hu1]
  ring

theorem mink_normalPart_self :
    mink (normalPart x p u) (normalPart x p u) =
      (-mink x.vec p.vec) ^ 2 - mink u p.vec ^ 2 - 1 := by
  have h1 := mink_vec_normalPart x p hu
  have h2 := mink_dir_normalPart x p hu hu1
  nth_rewrite 1 [normalPart]
  rw [mink_sub_left, mink_sub_left, mink_smul_left, mink_smul_left, h1, h2, normalPart,
    mink_sub_right, mink_sub_right, mink_smul_right, mink_smul_right, mink_vec_self,
    mink_comm p.vec x.vec, mink_comm p.vec u]
  ring

theorem one_add_sq_le : 1 + mink u p.vec ^ 2 ≤ (-mink x.vec p.vec) ^ 2 := by
  have h := mink_self_nonneg x (mink_vec_normalPart x p hu)
  rw [mink_normalPart_self x p hu hu1] at h
  linarith

/-- The distance from `p` to the points of the line. -/
theorem dist_linePt_eq (t : ℝ) :
    dist (linePt x u t) p = lineDist (-mink x.vec p.vec) (mink u p.vec) t := by
  rw [dist_eq, vec_linePt x hu hu1, mink_add_left, mink_smul_left, mink_smul_left, lineDist,
    lineCosh]
  congr 1
  ring

/-- **The transported logarithm along a line.** The logarithm of `p` at the point `γ t` of the
line, transported to `x`, is `ψ(t) n - j(t) u`. -/
theorem ambTransport_ambLog_linePt (t : ℝ) :
    ambTransport (linePt x u t) x (ambLog (linePt x u t) p) =
      linePsi (-mink x.vec p.vec) (mink u p.vec) t • normalPart x p u -
        lineJ (-mink x.vec p.vec) (mink u p.vec) t • u := by
  have h1 := one_le_neg_mink x p
  have h2 := one_add_sq_le x p hu hu1
  have hz := vec_linePt x hu hu1 t
  have hd := dist_linePt_eq x p hu hu1 t
  have hc := cosh_lineDist h1 h2 t
  have hlog : ambLog (linePt x u t) p = linePsi (-mink x.vec p.vec) (mink u p.vec) t •
      (p.vec - lineCosh (-mink x.vec p.vec) (mink u p.vec) t • (linePt x u t).vec) := by
    rw [ambLog, hd, hc, linePsi]
  have hm2 : mink (linePt x u t).vec x.vec = -Real.cosh t := by
    rw [hz, mink_add_left, mink_smul_left, mink_smul_left, mink_vec_self, mink_comm u x.vec, hu]
    ring
  have hm1 : mink x.vec
      (p.vec - lineCosh (-mink x.vec p.vec) (mink u p.vec) t • (linePt x u t).vec) =
      lineCosh (-mink x.vec p.vec) (mink u p.vec) t * Real.cosh t - -mink x.vec p.vec := by
    rw [mink_sub_right, mink_smul_right, mink_comm x.vec (linePt x u t).vec, hm2]
    ring
  have hch : 1 + Real.cosh t ≠ 0 := by
    have := Real.cosh_pos t
    positivity
  have hk1 : (lineCosh (-mink x.vec p.vec) (mink u p.vec) t * Real.cosh t - -mink x.vec p.vec) /
      (1 + Real.cosh t) * (1 + Real.cosh t) =
      lineCosh (-mink x.vec p.vec) (mink u p.vec) t * Real.cosh t - -mink x.vec p.vec :=
    div_mul_cancel₀ _ hch
  have hk2 : (lineCosh (-mink x.vec p.vec) (mink u p.vec) t * Real.cosh t - -mink x.vec p.vec) /
      (1 + Real.cosh t) * Real.sinh t =
      lineCosh (-mink x.vec p.vec) (mink u p.vec) t * Real.sinh t - mink u p.vec -
        lineSinh (-mink x.vec p.vec) (mink u p.vec) t := by
    rw [div_mul_eq_mul_div, div_eq_iff hch, lineCosh, lineSinh]
    linear_combination (-mink u p.vec) * Real.cosh_sq t
  have h := frame_identity x.vec u p.vec (linePsi (-mink x.vec p.vec) (mink u p.vec) t)
    (lineCosh (-mink x.vec p.vec) (mink u p.vec) t)
    (lineSinh (-mink x.vec p.vec) (mink u p.vec) t) (Real.cosh t) (Real.sinh t)
    (-mink x.vec p.vec) (mink u p.vec) _ hk1 hk2
  rw [ambTransport_apply, hlog, mink_smul_right, hm1, hm2, hz, lineJ, normalPart, ← h]
  congr 2
  ring

/-- The logarithm of `p` at `x` in the frame of the line. -/
theorem ambLog_eq_frame :
    ambLog x p = linePsi (-mink x.vec p.vec) (mink u p.vec) 0 • normalPart x p u -
      lineJ (-mink x.vec p.vec) (mink u p.vec) 0 • u := by
  have h := ambTransport_ambLog_linePt x p hu hu1 0
  rwa [linePt_zero x hu hu1, ambTransport_self x (mink_vec_ambLog x p)] at h

end Frame

/-- The inner product of the two logarithms at `x`, for points on a line through `x`. -/
theorem inner_logVec_line (x y p : Hyperbolic V) {u : ℝ × V} (hu : mink x.vec u = 0)
    (hu1 : mink u u = 1) (hlog : ambLog x y = dist x y • u) :
    ⟪logVec x y, logVec x p⟫ =
      -(dist x y * lineJ (-mink x.vec p.vec) (mink u p.vec) 0) := by
  rw [inner_logVec, hlog, ambLog_eq_frame x p hu hu1, mink_smul_left, mink_sub_right,
    mink_smul_right, mink_smul_right, mink_dir_normalPart x p hu hu1, hu1]
  ring

/-- **The upper cosine inequality in hyperbolic space** (the trigonometric distance bound of
Zhang and Sra), with the constant `d(x, p) coth d(x, p)`. -/
theorem cosineUpper_aux (x y p : Hyperbolic V) :
    2 * ⟪logVec x y, logVec x p⟫ ≤
      xcoth (dist x p) * dist x y ^ 2 + dist x p ^ 2 - dist y p ^ 2 := by
  by_cases hd : dist x y = 0
  · rw [dist_eq_zero.mp hd, logVec_self, inner_zero_left, dist_self]
    simp
  obtain ⟨u, hu, hu1, hy, hlog, -⟩ := exists_line x y hd
  have h1 := one_le_neg_mink x p
  have h2 := one_add_sq_le x p hu hu1
  have hx0 := dist_linePt_eq x p hu hu1 0
  have hya := dist_linePt_eq x p hu hu1 (dist x y)
  rw [linePt_zero x hu hu1] at hx0
  rw [hy] at hya
  have h := lineDist_sq_upper h1 h2 (dist_nonneg (x := x) (y := y))
  rw [inner_logVec_line x y p hu hu1 hlog, hx0, hya]
  linarith

/-- **The lower cosine inequality in hyperbolic space**: the comparison with the Euclidean
plane. -/
theorem cosineLower_aux (x y p : Hyperbolic V) :
    dist x y ^ 2 + dist x p ^ 2 - dist y p ^ 2 ≤ 2 * ⟪logVec x y, logVec x p⟫ := by
  by_cases hd : dist x y = 0
  · rw [dist_eq_zero.mp hd, logVec_self, inner_zero_left, dist_self]
    simp
  obtain ⟨u, hu, hu1, hy, hlog, -⟩ := exists_line x y hd
  have h1 := one_le_neg_mink x p
  have h2 := one_add_sq_le x p hu hu1
  have hx0 := dist_linePt_eq x p hu hu1 0
  have hya := dist_linePt_eq x p hu hu1 (dist x y)
  rw [linePt_zero x hu hu1] at hx0
  rw [hy] at hya
  have h := lineDist_sq_lower h1 h2 (dist_nonneg (x := x) (y := y))
  rw [inner_logVec_line x y p hu hu1 hlog, hx0, hya]
  linarith

/-- The norm of a combination of two orthogonal vectors, the second of norm one. -/
theorem norm_smul_add_smul_sq {n u : V} (hnu : ⟪n, u⟫ = 0) (hu : ⟪u, u⟫ = 1) (A B : ℝ) :
    ‖A • n + B • u‖ ^ 2 = A ^ 2 * ‖n‖ ^ 2 + B ^ 2 := by
  rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right, hnu,
    mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
    ← real_inner_self_eq_norm_sq u, hu]
  ring

/-- **The Hessian bound in hyperbolic space.** -/
theorem hessianBound_aux (x y p : Hyperbolic V) {D : ℝ}
    (hD : ∀ t ∈ Set.Icc (0 : ℝ) 1, dist p (expPt x (t • logVec x y)) ≤ D) :
    ‖transportMap y x (logVec y p) - logVec x p + ((xcoth D + 1) / 2) • logVec x y‖ ≤
      (xcoth D - 1) / 2 * dist x y := by
  have hD0 : 0 ≤ D := by
    have h := hD 0 ⟨le_rfl, zero_le_one⟩
    exact le_trans dist_nonneg h
  have hh : 0 ≤ (xcoth D - 1) / 2 := by
    have := one_le_xcoth hD0
    linarith
  by_cases hd : dist x y = 0
  · rw [dist_eq_zero.mp hd, transportMap_self, logVec_self, smul_zero, add_zero, sub_self,
      norm_zero, dist_self, mul_zero]
  obtain ⟨u, hu, hu1, hy, hlog, hg⟩ := exists_line x y hd
  have h1 := one_le_neg_mink x p
  have h2 := one_add_sq_le x p hu hu1
  have ha : 0 ≤ dist x y := dist_nonneg
  -- the three vectors in the frame of the line
  have e1 : transportMap y x (logVec y p) =
      linePsi (-mink x.vec p.vec) (mink u p.vec) (dist x y) • pull x (normalPart x p u) -
        lineJ (-mink x.vec p.vec) (mink u p.vec) (dist x y) • pull x u := by
    have h := ambTransport_ambLog_linePt x p hu hu1 (dist x y)
    rw [hy] at h
    rw [transportMap_apply, push_logVec, h, map_sub, map_smul, map_smul]
  have e2 : logVec x p =
      linePsi (-mink x.vec p.vec) (mink u p.vec) 0 • pull x (normalPart x p u) -
        lineJ (-mink x.vec p.vec) (mink u p.vec) 0 • pull x u := by
    rw [logVec, ambLog_eq_frame x p hu hu1, map_sub, map_smul, map_smul]
  have e3 : logVec x y = dist x y • pull x u := by
    rw [logVec, hlog, map_smul]
  have hnu : ⟪pull x (normalPart x p u), pull x u⟫ = 0 := by
    rw [inner_pull x (mink_vec_normalPart x p hu) hu, mink_comm,
      mink_dir_normalPart x p hu hu1]
  have huu : ⟪pull x u, pull x u⟫ = 1 := by
    rw [inner_pull x hu hu, hu1]
  have hnn : ‖pull x (normalPart x p u)‖ ^ 2 =
      (-mink x.vec p.vec) ^ 2 - mink u p.vec ^ 2 - 1 := by
    rw [norm_pull_sq x (mink_vec_normalPart x p hu), mink_normalPart_self x p hu hu1]
  -- the distances along the line are at most `D`
  have hDt : ∀ t ∈ Set.Icc 0 (dist x y),
      lineDist (-mink x.vec p.vec) (mink u p.vec) t ≤ D := by
    intro t ht
    have h3 : t / dist x y ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg ht.1 ha, (div_le_one (lt_of_le_of_ne ha (Ne.symm hd))).mpr ht.2⟩
    have h4 := hD _ h3
    rwa [hg _ h3.1, div_mul_cancel₀ _ hd, dist_comm, dist_linePt_eq x p hu hu1] at h4
  rcases h2.lt_or_eq with h3 | h4
  · -- a point off the line: the mean value inequality
    have hf : ∀ t ∈ Set.Icc 0 (dist x y), HasDerivWithinAt
        (fun t => linePsi (-mink x.vec p.vec) (mink u p.vec) t • pull x (normalPart x p u) +
          ((xcoth D + 1) / 2 * t - lineJ (-mink x.vec p.vec) (mink u p.vec) t) • pull x u)
        ((-(hessF (lineDist (-mink x.vec p.vec) (mink u p.vec) t) *
            lineSinh (-mink x.vec p.vec) (mink u p.vec) t)) • pull x (normalPart x p u) +
          ((xcoth D + 1) / 2 * 1 -
            (1 + hessF (lineDist (-mink x.vec p.vec) (mink u p.vec) t) *
              ((-mink x.vec p.vec) ^ 2 - mink u p.vec ^ 2 - 1))) • pull x u)
        (Set.Icc 0 (dist x y)) t := fun t _ =>
      (((hasDerivAt_linePsi h1 h3 t).smul_const _).add
        ((((hasDerivAt_id' t).const_mul _).sub (hasDerivAt_lineJ h1 h3 t)).smul_const
          _)).hasDerivWithinAt
    have hbound : ∀ t ∈ Set.Ico 0 (dist x y),
        ‖(-(hessF (lineDist (-mink x.vec p.vec) (mink u p.vec) t) *
            lineSinh (-mink x.vec p.vec) (mink u p.vec) t)) • pull x (normalPart x p u) +
          ((xcoth D + 1) / 2 * 1 -
            (1 + hessF (lineDist (-mink x.vec p.vec) (mink u p.vec) t) *
              ((-mink x.vec p.vec) ^ 2 - mink u p.vec ^ 2 - 1))) • pull x u‖ ≤
          (xcoth D - 1) / 2 := by
      intro t ht
      have h5 := hessian_pointwise h1 h3 (hDt t (Set.Ico_subset_Icc_self ht))
      have h6 := norm_smul_add_smul_sq hnu huu
        (-(hessF (lineDist (-mink x.vec p.vec) (mink u p.vec) t) *
            lineSinh (-mink x.vec p.vec) (mink u p.vec) t))
        ((xcoth D + 1) / 2 * 1 -
            (1 + hessF (lineDist (-mink x.vec p.vec) (mink u p.vec) t) *
              ((-mink x.vec p.vec) ^ 2 - mink u p.vec ^ 2 - 1)))
      rw [hnn] at h6
      refine (pow_le_pow_iff_left₀ (norm_nonneg _) hh two_ne_zero).mp ?_
      rw [h6]
      linarith
    have h := norm_image_sub_le_of_norm_deriv_le_segment' hf hbound (dist x y)
      (Set.right_mem_Icc.mpr ha)
    rw [sub_zero] at h
    convert h using 2
    rw [e1, e2, e3]
    module
  · -- a point on the line
    have hn0 : pull x (normalPart x p u) = 0 := by
      rw [← norm_eq_zero, ← sq_eq_zero_iff, hnn, ← h4]
      ring
    obtain ⟨s, hα, hβ⟩ := exists_shift h1 h4.symm
    rw [e1, e2, e3, hn0, hα, hβ, lineJ_cosh_sinh, lineJ_cosh_sinh]
    have h5 : linePsi (Real.cosh s) (Real.sinh s) (dist x y) • (0 : V) -
        (dist x y - s) • pull x u -
        (linePsi (Real.cosh s) (Real.sinh s) 0 • (0 : V) - (0 - s) • pull x u) +
        ((xcoth D + 1) / 2) • dist x y • pull x u =
        ((xcoth D - 1) / 2 * dist x y) • pull x u := by
      module
    have hun : ‖pull x u‖ = 1 := by
      have : ‖pull x u‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, huu]
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp this
    rw [h5, norm_smul, hun, mul_one, Real.norm_of_nonneg (mul_nonneg hh ha)]

/-! ### The three comparison inequalities -/

/-- **Hyperbolic space satisfies the upper cosine inequality** for the curvature `-1`. -/
theorem cosineUpper : CosineUpper (Hyperbolic V) (-1) := fun x y p => by
  rw [zeta_neg_one]
  exact cosineUpper_aux x y p

/-- **Hyperbolic space satisfies the lower cosine inequality** for the curvature `-1`. -/
theorem cosineLower : CosineLower (Hyperbolic V) (-1) := fun x y p D _ _ => by
  rw [delta_of_nonpos (by norm_num) D, one_mul]
  exact cosineLower_aux x y p

/-- **Hyperbolic space satisfies the Hessian bound** for the curvature bounds `-1` and `-1`. -/
theorem hessianBound : HessianBound (Hyperbolic V) (-1) (-1) := fun x y p D hD _ => by
  rw [zeta_neg_one, delta_of_nonpos (by norm_num) D]
  exact hessianBound_aux x y p hD

end Hyperbolic

end Lemmata.ConstantCurvature
