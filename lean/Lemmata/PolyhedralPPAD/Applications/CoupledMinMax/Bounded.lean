module

public import Lemmata.PolyhedralPPAD.Applications.CoupledMinMax.Promises
public import Lemmata.PolyhedralPPAD.Applications.CoupledMinMax.Saturation

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Coupled min–max with all parameters constant: the saturated payoff

Manuscript: Theorem `thm:bounded` and its proof. For `q > 0` and a matching matrix `M`,
`f'(x,y) = (1/(2q²)) ∑_{i←j} (h(q yᵢ) − h(q xᵢ)) h(q xⱼ)` with the saturation `h = sat`.
We give its explicit gradient and prove, on the whole cube `[0,1]^ι × [0,1]^ι`:
* the second-order Taylor bound `|f'(p') − f'(p) − ⟨∇f'(p), p'−p⟩| ≤ (7/8)‖p'−p‖²`
  (so the explicit gradient is the gradient, with constant below `L/2 = 1`);
* `|f'| ≤ 1` when `|ι| ≤ q²` (range `B = 1`);
* `|f'(p) − f'(p')| ≤ ‖p − p'‖` when `|ι| ≤ q²` (`G = 1`);
* `‖∇f'(p) − ∇f'(p')‖² ≤ 4 ‖p − p'‖²` (`L = 2`), by absolute row bounds on each disjoint
  triple `(xᵢ, xⱼ, yᵢ)` of a pair `i ← j`, without piecewise Hessians;
* concavity of `f'(x,·)` for `x ≥ 0`.
On points with `q x, q y ∈ [0,1]^ι` the payoff equals `½ (y−x)ᵀ M x`, with its gradient.
-/

open Finset

namespace Lemmata.PolyhedralPPAD.MinMax

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Pointwise lemmas on one pair -/

section Pair

/-- First-order expansion of one pair summand `(h(w) − h(u)) h(v)`, with
`u = q xᵢ`, `v = q xⱼ`, `w = q yᵢ`. -/
lemma pair_taylor {u v w u' v' w' : ℝ} (hu' : 0 ≤ u') (hv : 0 ≤ v) (hw' : 0 ≤ w') :
    |(sat w' - sat u') * sat v' - (sat w - sat u) * sat v
      - ((sat w - sat u) * dsat v * (v' - v) - dsat u * (u' - u) * sat v
        + dsat w * (w' - w) * sat v)|
      ≤ 7 / 4 * ((u' - u) ^ 2 + (v' - v) ^ 2 + (w' - w) ^ 2) := by
  obtain ⟨tu1, tu2⟩ := sat_tangent u' u
  obtain ⟨tv1, tv2⟩ := sat_tangent v' v
  obtain ⟨tw1, tw2⟩ := sat_tangent w' w
  have hE : (sat w' - sat u') * sat v' - (sat w - sat u) * sat v
      - ((sat w - sat u) * dsat v * (v' - v) - dsat u * (u' - u) * sat v
        + dsat w * (w' - w) * sat v)
      = ((sat w' - sat w - dsat w * (w' - w)) - (sat u' - sat u - dsat u * (u' - u))) * sat v
        + ((sat w' - sat w) - (sat u' - sat u)) * dsat v * (v' - v)
        + (sat w' - sat u') * (sat v' - sat v - dsat v * (v' - v)) := by ring
  rw [hE]
  have b1 : |((sat w' - sat w - dsat w * (w' - w)) - (sat u' - sat u - dsat u * (u' - u)))
      * sat v| ≤ ((w' - w) ^ 2 + (u' - u) ^ 2) / 2 * (3 / 2) := by
    rw [abs_mul]
    exact mul_le_mul (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_sat_le hv) (abs_nonneg _)
      (by positivity)
  have hA : |(sat w' - sat w) - (sat u' - sat u)| ≤ |w' - w| + |u' - u| :=
    (abs_sub _ _).trans (add_le_add (sat_lip w' w) (sat_lip u' u))
  have b2 : |((sat w' - sat w) - (sat u' - sat u)) * dsat v * (v' - v)|
      ≤ (|w' - w| + |u' - u|) * 1 * |v' - v| := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul hA (abs_dsat_le v) (abs_nonneg _)
      (by positivity)) (abs_nonneg _)
  have hA' : |sat w' - sat u'| ≤ 3 / 2 := by
    have := sat_nonneg hw'; have := sat_nonneg hu'; have := sat_le w'; have := sat_le u'
    rw [abs_le]; constructor <;> linarith
  have b3 : |(sat w' - sat u') * (sat v' - sat v - dsat v * (v' - v))|
      ≤ 3 / 2 * ((v' - v) ^ 2 / 2) := by
    rw [abs_mul]
    exact mul_le_mul hA' (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_nonneg _) (by norm_num)
  have h3 := abs_add_three
    (((sat w' - sat w - dsat w * (w' - w)) - (sat u' - sat u - dsat u * (u' - u))) * sat v)
    (((sat w' - sat w) - (sat u' - sat u)) * dsat v * (v' - v))
    ((sat w' - sat u') * (sat v' - sat v - dsat v * (v' - v)))
  nlinarith [sq_abs (w' - w), sq_abs (u' - u), sq_abs (v' - v),
    sq_nonneg (|w' - w| - |v' - v|), sq_nonneg (|u' - u| - |v' - v|)]

/-- Change of one pair summand: `|Δ((h(w) − h(u)) h(v))|² ≤ (27/4)(Δu² + Δv² + Δw²)`. -/
lemma pair_lip_sq {u v w u' v' w' : ℝ} (hv : 0 ≤ v) (hu' : 0 ≤ u') (hw' : 0 ≤ w') :
    ((sat w' - sat u') * sat v' - (sat w - sat u) * sat v) ^ 2
      ≤ 27 / 4 * ((u' - u) ^ 2 + (v' - v) ^ 2 + (w' - w) ^ 2) := by
  have hE : (sat w' - sat u') * sat v' - (sat w - sat u) * sat v
      = (sat w' - sat u') * (sat v' - sat v) + ((sat w' - sat w) - (sat u' - sat u)) * sat v := by
    ring
  have hA : |(sat w' - sat w) - (sat u' - sat u)| ≤ |w' - w| + |u' - u| :=
    (abs_sub _ _).trans (add_le_add (sat_lip w' w) (sat_lip u' u))
  have hA' : |sat w' - sat u'| ≤ 3 / 2 := by
    have := sat_nonneg hw'; have := sat_nonneg hu'; have := sat_le w'; have := sat_le u'
    rw [abs_le]; constructor <;> linarith
  have b : |(sat w' - sat u') * sat v' - (sat w - sat u) * sat v|
      ≤ 3 / 2 * (|u' - u| + |v' - v| + |w' - w|) := by
    rw [hE]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have := mul_le_mul hA' (sat_lip v' v) (abs_nonneg _) (by norm_num)
    have := mul_le_mul hA (abs_sat_le hv) (abs_nonneg _) (by positivity)
    linarith
  have hb0 : 0 ≤ 3 / 2 * (|u' - u| + |v' - v| + |w' - w|) := by positivity
  have := pow_le_pow_left₀ (abs_nonneg _) b 2
  rw [sq_abs] at this
  refine this.trans ?_
  nlinarith [sq_abs (w' - w), sq_abs (u' - u), sq_abs (v' - v),
    sq_nonneg (|w' - w| - |v' - v|), sq_nonneg (|u' - u| - |v' - v|),
    sq_nonneg (|u' - u| - |w' - w|)]

/-- Gradient change on one disjoint triple `(xᵢ, xⱼ, yᵢ)`: the three nonzero partial
derivatives (up to the common factor `1/(2q)`) change by at most `(43/4)` times the squared
displacement, from absolute row bounds. -/
lemma pair_grad_sq {u v w u' v' w' : ℝ} (hv : 0 ≤ v) (hu' : 0 ≤ u') (hw' : 0 ≤ w') :
    ((sat w - sat u) * dsat v - (sat w' - sat u') * dsat v') ^ 2
      + (dsat u * sat v - dsat u' * sat v') ^ 2 + (dsat w * sat v - dsat w' * sat v') ^ 2
      ≤ 43 / 4 * ((u' - u) ^ 2 + (v' - v) ^ 2 + (w' - w) ^ 2) := by
  have hA : |(sat w - sat w') - (sat u - sat u')| ≤ |w' - w| + |u' - u| := by
    have e : (sat w - sat w') - (sat u - sat u') = -((sat w' - sat w) - (sat u' - sat u)) := by ring
    rw [e, abs_neg]; exact (abs_sub _ _).trans (add_le_add (sat_lip w' w) (sat_lip u' u))
  have hA' : |sat w' - sat u'| ≤ 3 / 2 := by
    have := sat_nonneg hw'; have := sat_nonneg hu'; have := sat_le w'; have := sat_le u'
    rw [abs_le]; constructor <;> linarith
  have lv : |dsat v - dsat v'| ≤ |v' - v| := by rw [abs_sub_comm v']; exact dsat_lip v v'
  have lu : |dsat u - dsat u'| ≤ |u' - u| := by rw [abs_sub_comm u']; exact dsat_lip u u'
  have lw : |dsat w - dsat w'| ≤ |w' - w| := by rw [abs_sub_comm w']; exact dsat_lip w w'
  have sv : |sat v - sat v'| ≤ |v' - v| := by rw [abs_sub_comm v']; exact sat_lip v v'
  -- the three rows
  have bS : |(sat w - sat u) * dsat v - (sat w' - sat u') * dsat v'|
      ≤ |w' - w| + |u' - u| + 3 / 2 * |v' - v| := by
    have e : (sat w - sat u) * dsat v - (sat w' - sat u') * dsat v'
        = ((sat w - sat w') - (sat u - sat u')) * dsat v + (sat w' - sat u') * (dsat v - dsat v') := by
      ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have := mul_le_mul hA (abs_dsat_le v) (abs_nonneg _) (by positivity)
    have := mul_le_mul hA' lv (abs_nonneg _) (by norm_num)
    linarith
  have bT : |dsat u * sat v - dsat u' * sat v'| ≤ 3 / 2 * |u' - u| + |v' - v| := by
    have e : dsat u * sat v - dsat u' * sat v' = (dsat u - dsat u') * sat v + dsat u' * (sat v - sat v') := by
      ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have := mul_le_mul lu (abs_sat_le hv) (abs_nonneg _) (abs_nonneg _)
    have := mul_le_mul (abs_dsat_le u') sv (abs_nonneg _) (by norm_num)
    linarith
  have bY : |dsat w * sat v - dsat w' * sat v'| ≤ 3 / 2 * |w' - w| + |v' - v| := by
    have e : dsat w * sat v - dsat w' * sat v' = (dsat w - dsat w') * sat v + dsat w' * (sat v - sat v') := by
      ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have := mul_le_mul lw (abs_sat_le hv) (abs_nonneg _) (abs_nonneg _)
    have := mul_le_mul (abs_dsat_le w') sv (abs_nonneg _) (by norm_num)
    linarith
  have sq_of {X Y : ℝ} (h : |X| ≤ Y) : X ^ 2 ≤ Y ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg _) h 2; rwa [sq_abs] at this
  have h1 := sq_of bS; have h2 := sq_of bT; have h3 := sq_of bY
  nlinarith [sq_abs (w' - w), sq_abs (u' - u), sq_abs (v' - v),
    sq_nonneg (|w' - w| - |v' - v|), sq_nonneg (|u' - u| - |v' - v|),
    sq_nonneg (|u' - u| - |w' - w|), sq_nonneg (|w' - w| - 3 / 2 * |v' - v|),
    sq_nonneg (|u' - u| - 3 / 2 * |v' - v|), sq_nonneg (3 / 2 * |u' - u| - |v' - v|),
    sq_nonneg (3 / 2 * |w' - w| - |v' - v|)]

end Pair

end Lemmata.PolyhedralPPAD.MinMax

/-! ### Matching bookkeeping for coordinatewise products -/

namespace Lemmata.PolyhedralPPAD.Matching

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
lemma apply_eq_zero_of_not_mem (M : Matching ι) {k : ι} (hk : k ∉ M.targets) (w : ι → ℝ) :
    M.apply w k = 0 := by
  simp only [Matching.targets, mem_filter, mem_univ, true_and, Option.not_isSome_iff_eq_none]
    at hk
  simp [Matching.apply, hk]

/-- `u ⊙ Mᵀ v = Mᵀ ((M u) ⊙ v)`. -/
lemma mul_applyT (M : Matching ι) (u v : ι → ℝ) :
    u * M.applyT v = M.applyT (M.apply u * v) := by
  funext j
  simp only [Pi.mul_apply, Matching.applyT, Matching.entry, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  split_ifs with h
  · simp [Matching.apply, h]
  · simp

omit [Fintype ι] [DecidableEq ι] in
/-- `M (u ⊙ M w) = 0`, from `M² = 0`. -/
lemma apply_mul_apply (M : Matching ι) (u w : ι → ℝ) : M.apply (u * M.apply w) = 0 := by
  funext i
  cases h : M.src i with
  | none => simp [Matching.apply, h]
  | some j => simp [Matching.apply, h, M.sq_zero i j h]

end Lemmata.PolyhedralPPAD.Matching

namespace Lemmata.PolyhedralPPAD.MinMax

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
lemma dot_mul_left (u v w : ι → ℝ) : dot (u * v) w = dot v (u * w) := by
  simp only [dot, Pi.mul_apply]; exact sum_congr rfl fun i _ => by ring

omit [DecidableEq ι] in
/-- A vector vanishing off the targets has its squared norm on the targets. -/
lemma dot_self_of_targets (M : Matching ι) {T : ι → ℝ} (hT : ∀ k ∉ M.targets, T k = 0) :
    dot T T = ∑ i ∈ M.targets, T i ^ 2 := by
  unfold dot
  rw [← sum_subset (subset_univ M.targets) fun k _ hk => by simp [hT k hk]]
  exact sum_congr rfl fun i _ => by ring

omit [DecidableEq ι] in
/-- `∑_{i target} (aᵢ² + a_{s(i)}² + bᵢ²) ≤ ‖a‖² + ‖b‖²`. -/
lemma sum_triples_le (M : Matching ι) (a b : ι → ℝ) :
    ∑ i ∈ M.targets, (a i ^ 2 + a (M.s i) ^ 2 + b i ^ 2) ≤ dot a a + dot b b := by
  have h2 := M.sum_targets_add_sum_sources_le (fun i => a i ^ 2 + b i ^ 2)
    (fun i => by positivity)
  simp only [sum_add_distrib] at h2 ⊢
  have hb : ∑ i ∈ M.targets, b (M.s i) ^ 2 ≥ 0 := sum_nonneg fun i _ => by positivity
  have ha : dot a a = ∑ i, a i ^ 2 := by simp [dot, sq]
  have hb' : dot b b = ∑ i, b i ^ 2 := by simp [dot, sq]
  rw [ha, hb']
  linarith

/-! ### The saturated payoff and its gradient -/

/-- Coordinatewise `h(q xₖ)`. -/
noncomputable def satV (q : ℝ) (x : ι → ℝ) : ι → ℝ := fun k => sat (q * x k)

/-- Coordinatewise `h'(q xₖ)`. -/
noncomputable def dsatV (q : ℝ) (x : ι → ℝ) : ι → ℝ := fun k => dsat (q * x k)

/-- The saturated payoff `f'(x,y) = (1/(2q²)) (h(qy) − h(qx))ᵀ M h(qx)` of `thm:bounded`. -/
noncomputable def bpayoff (q : ℝ) (M : Matching ι) (x y : ι → ℝ) : ℝ :=
  1 / (2 * q ^ 2) * dot (satV q y - satV q x) (M.apply (satV q x))

/-- `x`-block of the gradient of `f'`:
`(1/(2q)) (h'(qx) ⊙ Mᵀ(h(qy) − h(qx)) − h'(qx) ⊙ M h(qx))`. -/
noncomputable def bgradX (q : ℝ) (M : Matching ι) (x y : ι → ℝ) : ι → ℝ :=
  (1 / (2 * q)) • (dsatV q x * M.applyT (satV q y - satV q x) - dsatV q x * M.apply (satV q x))

/-- `y`-block of the gradient of `f'`: `(1/(2q)) h'(qy) ⊙ M h(qx)`. -/
noncomputable def bgradY (q : ℝ) (M : Matching ι) (x y : ι → ℝ) : ι → ℝ :=
  (1 / (2 * q)) • (dsatV q y * M.apply (satV q x))

omit [DecidableEq ι] in
/-- The payoff as a sum over the pairs `i ← s(i)`. -/
lemma bpayoff_sum (q : ℝ) (M : Matching ι) (x y : ι → ℝ) :
    bpayoff q M x y = 1 / (2 * q ^ 2) * ∑ i ∈ M.targets,
      (sat (q * y i) - sat (q * x i)) * sat (q * x (M.s i)) := by
  simp only [bpayoff, M.dot_apply', Pi.sub_apply, satV]

/-- The gradient paired with a displacement `(a,b)`, as a sum over the pairs. -/
lemma bgrad_dot (q : ℝ) (M : Matching ι) (x y a b : ι → ℝ) :
    dot (bgradX q M x y) a + dot (bgradY q M x y) b = 1 / (2 * q) * ∑ i ∈ M.targets,
      ((sat (q * y i) - sat (q * x i)) * dsat (q * x (M.s i)) * a (M.s i)
        - dsat (q * x i) * a i * sat (q * x (M.s i))
        + dsat (q * y i) * b i * sat (q * x (M.s i))) := by
  simp only [bgradX, bgradY, dot_smul_left, dot_sub_left, dot_mul_left, M.dot_applyT]
  rw [dot_comm (M.apply (satV q x)) (dsatV q x * a), dot_comm (M.apply (satV q x)) (dsatV q y * b)]
  simp only [M.dot_apply', Pi.mul_apply, satV, dsatV]
  rw [← mul_add]
  congr 1
  rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

/-! ### The promises -/

omit [Fintype ι] [DecidableEq ι] in
lemma smul_nonneg_of_cube {q : ℝ} (hq : 0 ≤ q) {x : ι → ℝ} (hx : x ∈ cube ι) (k : ι) :
    0 ≤ q * x k := mul_nonneg hq (hx k).1

/-- Second-order Taylor bound on the cube: the explicit gradient is the gradient of `f'`,
with remainder at most `(7/8)‖p' − p‖²`. -/
theorem bpayoff_taylor {q : ℝ} (hq : 0 < q) (M : Matching ι) {x y x' y' : ι → ℝ}
    (hx : x ∈ cube ι) (hx' : x' ∈ cube ι) (hy' : y' ∈ cube ι) :
    |bpayoff q M x' y' - bpayoff q M x y
        - (dot (bgradX q M x y) (x' - x) + dot (bgradY q M x y) (y' - y))|
      ≤ 7 / 8 * (dot (x' - x) (x' - x) + dot (y' - y) (y' - y)) := by
  set E : ι → ℝ := fun i =>
    (sat (q * y' i) - sat (q * x' i)) * sat (q * x' (M.s i))
      - (sat (q * y i) - sat (q * x i)) * sat (q * x (M.s i))
      - ((sat (q * y i) - sat (q * x i)) * dsat (q * x (M.s i)) * (q * x' (M.s i) - q * x (M.s i))
        - dsat (q * x i) * (q * x' i - q * x i) * sat (q * x (M.s i))
        + dsat (q * y i) * (q * y' i - q * y i) * sat (q * x (M.s i)))
  have hq2 : (0 : ℝ) < 2 * q ^ 2 := by positivity
  have hsum : bpayoff q M x' y' - bpayoff q M x y
        - (dot (bgradX q M x y) (x' - x) + dot (bgradY q M x y) (y' - y))
      = 1 / (2 * q ^ 2) * ∑ i ∈ M.targets, E i := by
    rw [bpayoff_sum, bpayoff_sum, bgrad_dot]
    have e : 1 / (2 * q) = 1 / (2 * q ^ 2) * q := by field_simp
    rw [e, mul_assoc, mul_sum _ _ q, ← mul_sub, ← mul_sub, ← sum_sub_distrib, ← sum_sub_distrib]
    congr 1
    exact sum_congr rfl fun i _ => by simp only [E, Pi.sub_apply]; ring
  rw [hsum, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 1 / (2 * q ^ 2))]
  have hq0 := hq.le
  have hE : ∀ i ∈ M.targets, |E i| ≤ 7 / 4 * q ^ 2 *
      ((x' - x) i ^ 2 + (x' - x) (M.s i) ^ 2 + (y' - y) i ^ 2) := by
    intro i _
    have := pair_taylor (smul_nonneg_of_cube hq0 hx' i) (smul_nonneg_of_cube hq0 hx (M.s i))
      (smul_nonneg_of_cube hq0 hy' i) (u := q * x i) (w := q * y i) (v' := q * x' (M.s i))
    refine this.trans (le_of_eq ?_)
    simp only [Pi.sub_apply]; ring
  calc 1 / (2 * q ^ 2) * |∑ i ∈ M.targets, E i|
      ≤ 1 / (2 * q ^ 2) * ∑ i ∈ M.targets, 7 / 4 * q ^ 2 *
          ((x' - x) i ^ 2 + (x' - x) (M.s i) ^ 2 + (y' - y) i ^ 2) :=
        mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum hE)) (by positivity)
    _ = 7 / 8 * ∑ i ∈ M.targets, ((x' - x) i ^ 2 + (x' - x) (M.s i) ^ 2 + (y' - y) i ^ 2) := by
        rw [← mul_sum]; field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_triples_le M _ _) (by norm_num)

omit [DecidableEq ι] in
/-- Range: `|f'| ≤ 1` on the cube when `|ι| ≤ q²`. -/
theorem bpayoff_abs_le {q : ℝ} (hq : 0 < q) (hd : (Fintype.card ι : ℝ) ≤ q ^ 2)
    (M : Matching ι) {x y : ι → ℝ} (hx : x ∈ cube ι) (hy : y ∈ cube ι) :
    |bpayoff q M x y| ≤ 1 := by
  rw [bpayoff_sum, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 1 / (2 * q ^ 2))]
  have hterm : ∀ i ∈ M.targets,
      |(sat (q * y i) - sat (q * x i)) * sat (q * x (M.s i))| ≤ 9 / 4 := by
    intro i _
    have h1 := sat_nonneg (smul_nonneg_of_cube hq.le hy i)
    have h2 := sat_nonneg (smul_nonneg_of_cube hq.le hx i)
    have h3 := sat_le (q * y i); have h4 := sat_le (q * x i)
    rw [abs_mul]
    refine (mul_le_mul (abs_le.mpr ⟨by linarith, by linarith⟩ :
      |sat (q * y i) - sat (q * x i)| ≤ 3 / 2)
      (abs_sat_le (smul_nonneg_of_cube hq.le hx (M.s i))) (abs_nonneg _) (by norm_num)).trans ?_
    norm_num
  have hcard : (M.targets.card : ℝ) ≤ Fintype.card ι / 2 := by
    have := M.two_mul_card_targets_le
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
    exact_mod_cast (by omega : M.targets.card * 2 ≤ Fintype.card ι)
  calc 1 / (2 * q ^ 2) * |∑ i ∈ M.targets, _|
      ≤ 1 / (2 * q ^ 2) * (M.targets.card * (9 / 4)) := by
        refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans ?_) (by positivity)
        simpa using sum_le_sum hterm
    _ ≤ 1 := by
        rw [div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
        nlinarith

omit [DecidableEq ι] in
/-- Lipschitz bound `G = 1` on the cube when `|ι| ≤ q²`:
`|f'(p) − f'(p')|² ≤ (27/32) ‖p − p'‖²`. -/
theorem bpayoff_lipschitz_sq {q : ℝ} (hq : 0 < q) (hd : (Fintype.card ι : ℝ) ≤ q ^ 2)
    (M : Matching ι) {x y x' y' : ι → ℝ}
    (hx : x ∈ cube ι) (hy : y ∈ cube ι) (hx' : x' ∈ cube ι) :
    (bpayoff q M x y - bpayoff q M x' y') ^ 2
      ≤ 27 / 32 * (dot (x - x') (x - x') + dot (y - y') (y - y')) := by
  set D : ι → ℝ := fun i => (sat (q * y i) - sat (q * x i)) * sat (q * x (M.s i))
      - (sat (q * y' i) - sat (q * x' i)) * sat (q * x' (M.s i))
  have hdiff : bpayoff q M x y - bpayoff q M x' y' = 1 / (2 * q ^ 2) * ∑ i ∈ M.targets, D i := by
    rw [bpayoff_sum, bpayoff_sum, ← mul_sub, ← sum_sub_distrib]
  have hq0 := hq.le
  have hD : ∀ i, D i ^ 2 ≤ 27 / 4 * q ^ 2 *
      ((x - x') i ^ 2 + (x - x') (M.s i) ^ 2 + (y - y') i ^ 2) := by
    intro i
    have := pair_lip_sq (smul_nonneg_of_cube hq0 hx' (M.s i)) (smul_nonneg_of_cube hq0 hx i)
      (smul_nonneg_of_cube hq0 hy i) (u := q * x' i) (w := q * y' i) (v' := q * x (M.s i))
    refine this.trans (le_of_eq ?_)
    simp only [Pi.sub_apply]; ring
  have hcard : (M.targets.card : ℝ) ≤ Fintype.card ι / 2 := by
    have := M.two_mul_card_targets_le
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
    exact_mod_cast (by omega : M.targets.card * 2 ≤ Fintype.card ι)
  have hcs := sq_sum_le_card_mul_sum_sq (s := M.targets) (f := D)
  have hS : ∑ i ∈ M.targets, D i ^ 2
      ≤ 27 / 4 * q ^ 2 * (dot (x - x') (x - x') + dot (y - y') (y - y')) := by
    refine (sum_le_sum fun i _ => hD i).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_triples_le M _ _) (by positivity)
  have hnn : 0 ≤ dot (x - x') (x - x') + dot (y - y') (y - y') :=
    add_nonneg (dot_self_nonneg _) (dot_self_nonneg _)
  set r := dot (x - x') (x - x') + dot (y - y') (y - y')
  rw [hdiff, mul_pow]
  calc (1 / (2 * q ^ 2)) ^ 2 * (∑ i ∈ M.targets, D i) ^ 2
      ≤ (1 / (2 * q ^ 2)) ^ 2 * (Fintype.card ι / 2 * (27 / 4 * q ^ 2 * r)) := by
        refine mul_le_mul_of_nonneg_left (hcs.trans ?_) (by positivity)
        exact mul_le_mul hcard hS (sum_nonneg fun i _ => sq_nonneg _) (by positivity)
    _ ≤ (1 / (2 * q ^ 2)) ^ 2 * (q ^ 2 / 2 * (27 / 4 * q ^ 2 * r)) := by
        gcongr
    _ = 27 / 32 * r := by field_simp; ring

omit [DecidableEq ι] in
/-- `G = 1` is a valid Lipschitz constant on the cube when `|ι| ≤ q²`. -/
theorem bpayoff_lipschitz {q : ℝ} (hq : 0 < q) (hd : (Fintype.card ι : ℝ) ≤ q ^ 2)
    (M : Matching ι) {x y x' y' : ι → ℝ}
    (hx : x ∈ cube ι) (hy : y ∈ cube ι) (hx' : x' ∈ cube ι) :
    |bpayoff q M x y - bpayoff q M x' y'|
      ≤ 1 * Real.sqrt (dot (x - x') (x - x') + dot (y - y') (y - y')) := by
  have h := bpayoff_lipschitz_sq hq hd M hx hy hx' (y' := y')
  rw [one_mul, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (h.trans (by
    have := add_nonneg (dot_self_nonneg (x - x')) (dot_self_nonneg (y - y')); linarith))

/-- Gradient Lipschitz bound `L = 2` on the cube:
`‖∇f'(p) − ∇f'(p')‖² ≤ (43/16)‖p − p'‖² ≤ 4‖p − p'‖²`. -/
theorem bgrad_lipschitz_sq {q : ℝ} (hq : 0 < q) (M : Matching ι) {x y x' y' : ι → ℝ}
    (hx : x ∈ cube ι) (hx' : x' ∈ cube ι) (hy' : y' ∈ cube ι) :
    dot (bgradX q M x y - bgradX q M x' y') (bgradX q M x y - bgradX q M x' y')
      + dot (bgradY q M x y - bgradY q M x' y') (bgradY q M x y - bgradY q M x' y')
      ≤ 4 * (dot (x - x') (x - x') + dot (y - y') (y - y')) := by
  set c : ℝ := 1 / (2 * q)
  -- the source part, the target part and the `y` part
  set S : ι → ℝ := M.applyT (M.apply (dsatV q x) * (satV q y - satV q x)
    - M.apply (dsatV q x') * (satV q y' - satV q x'))
  set T : ι → ℝ := dsatV q x * M.apply (satV q x) - dsatV q x' * M.apply (satV q x')
  set Y : ι → ℝ := dsatV q y * M.apply (satV q x) - dsatV q y' * M.apply (satV q x')
  have hS' : S = dsatV q x * M.applyT (satV q y - satV q x)
      - dsatV q x' * M.applyT (satV q y' - satV q x') := by
    simp only [S]; rw [M.mul_applyT, M.mul_applyT, M.applyT_sub]
  have hX : bgradX q M x y - bgradX q M x' y' = c • (S - T) := by
    simp only [bgradX, hS', T, c, ← smul_sub]
    congr 1; abel
  have hY : bgradY q M x y - bgradY q M x' y' = c • Y := by
    simp only [bgradY, Y, c, ← smul_sub]
  have hST : dot S T = 0 := by
    simp only [S, M.dot_applyT, T, M.apply_sub, M.apply_mul_apply, sub_self]; simp [dot]
  have hTt : ∀ k ∉ M.targets, T k = 0 := fun k hk => by
    simp [T, M.apply_eq_zero_of_not_mem hk]
  have hYt : ∀ k ∉ M.targets, Y k = 0 := fun k hk => by
    simp [Y, M.apply_eq_zero_of_not_mem hk]
  have hSS : dot S S = ∑ i ∈ M.targets,
      ((sat (q * y i) - sat (q * x i)) * dsat (q * x (M.s i))
        - (sat (q * y' i) - sat (q * x' i)) * dsat (q * x' (M.s i))) ^ 2 := by
    rw [M.dot_applyT_applyT]
    exact sum_congr rfl fun i hi => by
      simp only [Pi.sub_apply, Pi.mul_apply, M.apply_of_mem_targets hi, satV, dsatV]; ring
  have hTT : dot T T = ∑ i ∈ M.targets,
      (dsat (q * x i) * sat (q * x (M.s i)) - dsat (q * x' i) * sat (q * x' (M.s i))) ^ 2 := by
    rw [dot_self_of_targets M hTt]
    exact sum_congr rfl fun i hi => by
      simp only [T, Pi.sub_apply, Pi.mul_apply, M.apply_of_mem_targets hi, satV, dsatV]
  have hYY : dot Y Y = ∑ i ∈ M.targets,
      (dsat (q * y i) * sat (q * x (M.s i)) - dsat (q * y' i) * sat (q * x' (M.s i))) ^ 2 := by
    rw [dot_self_of_targets M hYt]
    exact sum_congr rfl fun i hi => by
      simp only [Y, Pi.sub_apply, Pi.mul_apply, M.apply_of_mem_targets hi, satV, dsatV]
  have hq0 := hq.le
  have htrip : ∀ i ∈ M.targets,
      ((sat (q * y i) - sat (q * x i)) * dsat (q * x (M.s i))
        - (sat (q * y' i) - sat (q * x' i)) * dsat (q * x' (M.s i))) ^ 2
      + (dsat (q * x i) * sat (q * x (M.s i)) - dsat (q * x' i) * sat (q * x' (M.s i))) ^ 2
      + (dsat (q * y i) * sat (q * x (M.s i)) - dsat (q * y' i) * sat (q * x' (M.s i))) ^ 2
      ≤ 43 / 4 * q ^ 2 * ((x - x') i ^ 2 + (x - x') (M.s i) ^ 2 + (y - y') i ^ 2) := by
    intro i _
    have := pair_grad_sq (smul_nonneg_of_cube hq0 hx (M.s i)) (smul_nonneg_of_cube hq0 hx' i)
      (smul_nonneg_of_cube hq0 hy' i) (u := q * x i) (w := q * y i) (v' := q * x' (M.s i))
    refine this.trans (le_of_eq ?_)
    simp only [Pi.sub_apply]; ring
  have hsum0 : ∑ i ∈ M.targets,
      43 / 4 * q ^ 2 * ((x - x') i ^ 2 + (x - x') (M.s i) ^ 2 + (y - y') i ^ 2)
      ≤ 43 / 4 * q ^ 2 * (dot (x - x') (x - x') + dot (y - y') (y - y')) := by
    rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (sum_triples_le M _ _) (by positivity)
  have hsum := (sum_le_sum htrip).trans hsum0
  simp only [sum_add_distrib] at hsum
  have hnn : 0 ≤ dot (x - x') (x - x') + dot (y - y') (y - y') :=
    add_nonneg (dot_self_nonneg _) (dot_self_nonneg _)
  set r := dot (x - x') (x - x') + dot (y - y') (y - y') with hr
  have hc : c * c = 1 / (4 * q ^ 2) := by simp only [c]; field_simp; try ring
  clear_value S T Y
  rw [hX, hY, dot_smul_left, dot_smul_right, dot_smul_left, dot_smul_right, dot_sub_left,
    dot_sub_right, dot_sub_right, dot_comm T S, hST, hSS, hTT, hYY]
  set A := ∑ i ∈ M.targets, ((sat (q * y i) - sat (q * x i)) * dsat (q * x (M.s i))
        - (sat (q * y' i) - sat (q * x' i)) * dsat (q * x' (M.s i))) ^ 2
  set B := ∑ i ∈ M.targets,
        (dsat (q * x i) * sat (q * x (M.s i)) - dsat (q * x' i) * sat (q * x' (M.s i))) ^ 2
  set C := ∑ i ∈ M.targets,
        (dsat (q * y i) * sat (q * x (M.s i)) - dsat (q * y' i) * sat (q * x' (M.s i))) ^ 2
  have e : c * (c * (A - 0 - (0 - B))) + c * (c * C) = (c * c) * (A + B + C) := by ring
  rw [e, hc, div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
  nlinarith

omit [DecidableEq ι] in
/-- Concavity in the maximizing player: `y ↦ f'(x,y)` is concave for `x ≥ 0`. -/
theorem bpayoff_concave_y {q : ℝ} (hq : 0 ≤ q) (M : Matching ι) {x : ι → ℝ}
    (hx : ∀ k, 0 ≤ x k) : ConcaveOn ℝ Set.univ (fun y => bpayoff q M x y) := by
  refine ⟨convex_univ, fun y _ y' _ θ φ hθ hφ hsum => ?_⟩
  simp only [smul_eq_mul, bpayoff_sum]
  have hc : (0 : ℝ) ≤ 1 / (2 * q ^ 2) := by positivity
  rw [mul_left_comm θ, mul_left_comm φ, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ hc
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have hB := sat_nonneg (mul_nonneg hq (hx (M.s i)))
  have hcon := sat_concave.2 (Set.mem_univ (q * y i)) (Set.mem_univ (q * y' i)) hθ hφ hsum
  simp only [smul_eq_mul] at hcon
  have e : q * (θ • y + φ • y') i = θ * (q * y i) + φ * (q * y' i) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [e]
  have e2 : θ * sat (q * x i) + φ * sat (q * x i) = sat (q * x i) := by
    linear_combination sat (q * x i) * hsum
  nlinarith [mul_le_mul_of_nonneg_right hcon hB]

omit [Fintype ι] [DecidableEq ι] in
lemma satV_of_smul_mem_cube {q : ℝ} {x : ι → ℝ} (hx : q • x ∈ cube ι) : satV q x = q • x := by
  funext k
  have := (hx k).2
  simp only [Pi.smul_apply, smul_eq_mul] at this ⊢
  exact sat_of_le_one this

omit [Fintype ι] [DecidableEq ι] in
lemma dsatV_of_smul_mem_cube {q : ℝ} {x : ι → ℝ} (hx : q • x ∈ cube ι) : dsatV q x = 1 := by
  funext k
  have := (hx k).2
  simp only [Pi.smul_apply, smul_eq_mul] at this
  exact dsat_of_le_one this

omit [DecidableEq ι] in
/-- Where `q x, q y ∈ [0,1]^ι`, `f'(x,y) = (1/(2q²)) (qy − qx)ᵀ M (qx)`: the payoff of
`thm:minmax` with `γ = 1/(2q²)` at the scaled point. -/
theorem bpayoff_eq_scaled {q : ℝ} (M : Matching ι) {x y : ι → ℝ}
    (hx : q • x ∈ cube ι) (hy : q • y ∈ cube ι) :
    bpayoff q M x y = payoff (1 / (2 * q ^ 2)) M (q • x) (q • y) := by
  simp only [bpayoff, payoff, satV_of_smul_mem_cube hx, satV_of_smul_mem_cube hy]

omit [DecidableEq ι] in
lemma payoff_scaled {q : ℝ} (hq : q ≠ 0) (M : Matching ι) (x y : ι → ℝ) :
    payoff (1 / (2 * q ^ 2)) M (q • x) (q • y) = payoff (1 / 2) M x y := by
  simp only [payoff, ← smul_sub, M.apply_smul, dot_smul_left, dot_smul_right]
  field_simp

/-- Where `q x, q y ∈ [0,1]^ι` the payoff and its gradient coincide with those of the
quadratic-linear polynomial `½ (y−x)ᵀ M x`. -/
theorem bpayoff_agree {q : ℝ} (hq : 0 < q) (M : Matching ι) {x y : ι → ℝ}
    (hx : q • x ∈ cube ι) (hy : q • y ∈ cube ι) :
    bpayoff q M x y = payoff (1 / 2) M x y ∧
    bgradX q M x y = gradX (1 / 2) M x y ∧ bgradY q M x y = gradY (1 / 2) M x := by
  refine ⟨by rw [bpayoff_eq_scaled M hx hy, payoff_scaled hq.ne'], ?_, ?_⟩
  · simp only [bgradX, gradX, satV_of_smul_mem_cube hx, satV_of_smul_mem_cube hy,
      dsatV_of_smul_mem_cube hx, one_mul, ← smul_sub, M.applyT_smul, M.apply_smul, smul_smul]
    congr 1; field_simp
  · simp only [bgradY, gradY, satV_of_smul_mem_cube hx, dsatV_of_smul_mem_cube hy, one_mul,
      M.apply_smul, smul_smul]
    congr 1; field_simp

end Lemmata.PolyhedralPPAD.MinMax
