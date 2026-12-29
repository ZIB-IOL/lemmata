module

public import Lemmata.PolyhedralPPAD.Applications.CoupledMinMax.Transfer

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Coupled min–max: the promises of the constructed instances

Manuscript: proof of Theorem `thm:minmax`, paragraph "It remains to check the promises".

For `f(x,y) = γ (y−x)ᵀ M x` we prove, on the whole cube:
* the exact second-order expansion with the explicit gradient
  `∇ₓf = γ(Mᵀ(y−x) − Mx)`, `∇_y f = γ Mx` (so the gradient circuit computes the gradient);
* the global Lipschitz bound `|f(p) − f(p')|² ≤ (3d/2) γ² ‖p−p'‖²`, hence `G = 2γq` is valid
  for `q ≥ √d`;
* the gradient Lipschitz bound `‖∇f(p) − ∇f(p')‖² ≤ 2γ²‖p−p'‖²`, hence `L = 2γ` is valid;
* `|f| ≤ γ d/2`;
* the local regime `L δ² /(2ε) = δ/(4aq) ≤ 1/2` and `δ < √(2ε/L)`.
Squared Euclidean norms of pairs are `‖(a,b)‖² = aᵀa + bᵀb`.
-/

open Finset

namespace Lemmata.PolyhedralPPAD.MinMax

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `x`-block of the gradient of `f(x,y) = γ (y−x)ᵀ M x`. -/
def gradX (γ : ℝ) (M : Matching ι) (x y : ι → ℝ) : ι → ℝ :=
  γ • (M.applyT (y - x) - M.apply x)

/-- `y`-block of the gradient. -/
def gradY (γ : ℝ) (M : Matching ι) (x : ι → ℝ) : ι → ℝ := γ • M.apply x

/-- Exact expansion: `f(x+a, y+b) = f(x,y) + ⟨∇f(x,y),(a,b)⟩ + γ (b−a)ᵀ M a`. -/
theorem payoff_expand (γ : ℝ) (M : Matching ι) (x y a b : ι → ℝ) :
    payoff γ M (x + a) (y + b) = payoff γ M x y + dot (gradX γ M x y) a
      + dot (gradY γ M x) b + γ * dot (b - a) (M.apply a) := by
  have e : y + b - (x + a) = (y - x) + (b - a) := by abel
  simp only [payoff, gradX, gradY, e, M.apply_add, dot_add_left, dot_add_right, dot_smul_left,
    dot_sub_left, Matching.dot_applyT]
  rw [dot_comm (M.apply x) a, dot_comm (M.apply x) b]
  ring

/-- The quadratic remainder is at most `2γ‖(a,b)‖²` in absolute value, so the explicit
gradient is the Fréchet gradient. -/
theorem remainder_bound {γ : ℝ} (hγ : 0 ≤ γ) (M : Matching ι) (a b : ι → ℝ) :
    |γ * dot (b - a) (M.apply a)| ≤ 2 * γ * (dot a a + dot b b) := by
  rw [abs_mul, abs_of_nonneg hγ]
  suffices hin : |dot (b - a) (M.apply a)| ≤ 2 * (dot a a + dot b b) by
    nlinarith [mul_le_mul_of_nonneg_left hin hγ]
  rw [M.dot_apply']
  have h1 : ∀ i, |(b - a) i * a (M.s i)| ≤ (b i ^ 2 + a i ^ 2 + a (M.s i) ^ 2) := by
    intro i
    simp only [Pi.sub_apply, abs_le]
    constructor <;> nlinarith [sq_nonneg (b i - a i + a (M.s i)), sq_nonneg (b i - a i - a (M.s i)),
      sq_nonneg (b i + a i)]
  have h2 := M.sum_targets_add_sum_sources_le (fun i => a i ^ 2 + b i ^ 2)
    (fun i => by positivity)
  calc |∑ i ∈ M.targets, (b - a) i * a (M.s i)|
      ≤ ∑ i ∈ M.targets, (b i ^ 2 + a i ^ 2 + a (M.s i) ^ 2) :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => h1 i)
    _ ≤ 2 * (dot a a + dot b b) := by
        simp only [sum_add_distrib] at h2 ⊢
        have hb : ∑ i ∈ M.targets, b (M.s i) ^ 2 ≥ 0 := sum_nonneg fun i _ => by positivity
        have ha : dot a a = ∑ i, a i ^ 2 := by simp [dot, sq]
        have hb' : dot b b = ∑ i, b i ^ 2 := by simp [dot, sq]
        rw [ha, hb']
        have : 0 ≤ ∑ i, a i ^ 2 := sum_nonneg fun i _ => sq_nonneg _
        have : 0 ≤ ∑ i, b i ^ 2 := sum_nonneg fun i _ => sq_nonneg _
        linarith

omit [DecidableEq ι] in
/-- Per-pair Cauchy–Schwarz with the vectors `(−m, m, n)` and `(a, b, c)`. -/
lemma pair_cs {m n a b c : ℝ} (hm : m ^ 2 ≤ 1) (hn : n ^ 2 ≤ 1) :
    (m * (b - a) + n * c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  have hcs : (m * (b - a) + n * c) ^ 2 ≤ (2 * m ^ 2 + n ^ 2) * (a ^ 2 + b ^ 2 + c ^ 2) := by
    nlinarith [sq_nonneg (m * b + m * a), sq_nonneg (m * c + n * a), sq_nonneg (m * c - n * b)]
  have : (2 * m ^ 2 + n ^ 2) * (a ^ 2 + b ^ 2 + c ^ 2) ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  linarith

omit [DecidableEq ι] in
/-- Global Lipschitz bound on the cube: `|f(p) − f(p')|² ≤ (3d/2) γ² ‖p − p'‖²`. -/
theorem payoff_lipschitz_sq (γ : ℝ) (M : Matching ι) {x y x' y' : ι → ℝ}
    (hx : x ∈ cube ι) (hy : y ∈ cube ι) (hx' : x' ∈ cube ι) (hy' : y' ∈ cube ι) :
    (payoff γ M x y - payoff γ M x' y') ^ 2
      ≤ 3 * (Fintype.card ι / 2) * γ ^ 2 * (dot (x - x') (x - x') + dot (y - y') (y - y')) := by
  set a := x - x'
  set b := y - y'
  have hdiff : payoff γ M x y - payoff γ M x' y' = γ * ∑ i ∈ M.targets,
      (((x (M.s i) + x' (M.s i)) / 2) * (b i - a i)
        + (((y i - x i) + (y' i - x' i)) / 2) * a (M.s i)) := by
    simp only [payoff, M.dot_apply', ← mul_sub, ← sum_sub_distrib]
    congr 1
    exact sum_congr rfl fun i _ => by simp only [a, b, Pi.sub_apply]; ring
  have hterm : ∀ i, ((((x (M.s i) + x' (M.s i)) / 2) * (b i - a i)
        + (((y i - x i) + (y' i - x' i)) / 2) * a (M.s i))) ^ 2
      ≤ 3 * (a i ^ 2 + b i ^ 2 + a (M.s i) ^ 2) := by
    intro i
    apply pair_cs
    · have := hx (M.s i); have := hx' (M.s i); nlinarith
    · have := hx i; have := hy i; have := hx' i; have := hy' i; nlinarith
  rw [hdiff, mul_pow]
  have hcs := sq_sum_le_card_mul_sum_sq (s := M.targets) (f := fun i =>
    ((x (M.s i) + x' (M.s i)) / 2) * (b i - a i)
      + (((y i - x i) + (y' i - x' i)) / 2) * a (M.s i))
  have hsum : ∑ i ∈ M.targets, (a i ^ 2 + b i ^ 2 + a (M.s i) ^ 2) ≤ dot a a + dot b b := by
    have h2 := M.sum_targets_add_sum_sources_le (fun i => a i ^ 2 + b i ^ 2)
      (fun i => by positivity)
    simp only [sum_add_distrib] at h2 ⊢
    have hb : ∑ i ∈ M.targets, b (M.s i) ^ 2 ≥ 0 := sum_nonneg fun i _ => by positivity
    have ha : dot a a = ∑ i, a i ^ 2 := by simp [dot, sq]
    have hb' : dot b b = ∑ i, b i ^ 2 := by simp [dot, sq]
    rw [ha, hb']
    linarith
  have hcard : (M.targets.card : ℝ) ≤ Fintype.card ι / 2 := by
    have := M.two_mul_card_targets_le
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
    exact_mod_cast (by omega : M.targets.card * 2 ≤ Fintype.card ι)
  have hS : ∑ i ∈ M.targets, ((((x (M.s i) + x' (M.s i)) / 2) * (b i - a i)
        + (((y i - x i) + (y' i - x' i)) / 2) * a (M.s i))) ^ 2
      ≤ 3 * (dot a a + dot b b) :=
    (sum_le_sum fun i _ => hterm i).trans (by rw [← mul_sum]; linarith)
  have hnn : 0 ≤ dot a a + dot b b := add_nonneg (dot_self_nonneg a) (dot_self_nonneg b)
  calc γ ^ 2 * (∑ i ∈ M.targets, _) ^ 2 ≤ γ ^ 2 * (M.targets.card * (3 * (dot a a + dot b b))) :=
        mul_le_mul_of_nonneg_left (hcs.trans (mul_le_mul_of_nonneg_left hS (by positivity)))
          (sq_nonneg γ)
    _ ≤ γ ^ 2 * (Fintype.card ι / 2 * (3 * (dot a a + dot b b))) := by
        gcongr
    _ = _ := by ring

omit [DecidableEq ι] in
/-- `G = 2γq` is a valid Lipschitz constant on the cube when `q ≥ √d`. -/
theorem payoff_lipschitz {γ q : ℝ} (hγ : 0 ≤ γ) (hq : Real.sqrt (Fintype.card ι) ≤ q)
    (M : Matching ι) {x y x' y' : ι → ℝ}
    (hx : x ∈ cube ι) (hy : y ∈ cube ι) (hx' : x' ∈ cube ι) (hy' : y' ∈ cube ι) :
    |payoff γ M x y - payoff γ M x' y'|
      ≤ 2 * γ * q * Real.sqrt (dot (x - x') (x - x') + dot (y - y') (y - y')) := by
  have h := payoff_lipschitz_sq γ M hx hy hx' hy'
  set r := dot (x - x') (x - x') + dot (y - y') (y - y')
  have hr : 0 ≤ r := add_nonneg (dot_self_nonneg _) (dot_self_nonneg _)
  have hq0 : 0 ≤ q := (Real.sqrt_nonneg _).trans hq
  have hd : (Fintype.card ι : ℝ) ≤ q ^ 2 := by
    have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hq 2
    rwa [Real.sq_sqrt (Nat.cast_nonneg _)] at this
  rw [← Real.sqrt_sq_eq_abs]
  have hrhs : 0 ≤ 2 * γ * q * Real.sqrt r := by positivity
  apply Real.sqrt_le_iff.mpr
  refine ⟨hrhs, ?_⟩
  rw [mul_pow, Real.sq_sqrt hr]
  calc _ ≤ 3 * (Fintype.card ι / 2) * γ ^ 2 * r := h
    _ ≤ (2 * γ * q) ^ 2 * r := by
        apply mul_le_mul_of_nonneg_right _ hr
        nlinarith [sq_nonneg γ]

/-- Gradient Lipschitz bound: `‖∇f(p) − ∇f(p')‖² ≤ 2γ²‖p − p'‖²` (valid everywhere). -/
theorem grad_lipschitz_sq (γ : ℝ) (M : Matching ι) (x y x' y' : ι → ℝ) :
    dot (gradX γ M x y - gradX γ M x' y') (gradX γ M x y - gradX γ M x' y')
      + dot (gradY γ M x - gradY γ M x') (gradY γ M x - gradY γ M x')
      ≤ 2 * γ ^ 2 * (dot (x - x') (x - x') + dot (y - y') (y - y')) := by
  set a := x - x'
  set b := y - y'
  have hX : gradX γ M x y - gradX γ M x' y' = γ • (M.applyT (b - a) - M.apply a) := by
    simp only [gradX, a, b, ← smul_sub, M.applyT_sub, M.apply_sub]
    congr 1; abel
  have hY : gradY γ M x - gradY γ M x' = γ • M.apply a := by
    simp only [gradY, a, ← smul_sub, M.apply_sub]
  rw [hX, hY]
  simp only [dot_smul_left, dot_smul_right, dot_sub_left, dot_sub_right, M.dot_applyT_applyT,
    M.dot_applyT_apply, M.dot_apply_apply]
  rw [dot_comm (M.apply a) (M.applyT (b - a)), M.dot_applyT_apply]
  have h2 := M.sum_targets_add_sum_sources_le (fun i => a i ^ 2 + b i ^ 2)
    (fun i => by positivity)
  simp only [sum_add_distrib] at h2
  have hb : ∑ i ∈ M.targets, b (M.s i) ^ 2 ≥ 0 := sum_nonneg fun i _ => by positivity
  have ha : dot a a = ∑ i, a i ^ 2 := by simp [dot, sq]
  have hb' : dot b b = ∑ i, b i ^ 2 := by simp [dot, sq]
  have hba : ∑ i ∈ M.targets, (b - a) i ^ 2 ≤ ∑ i ∈ M.targets, 2 * (a i ^ 2 + b i ^ 2) :=
    sum_le_sum fun i _ => by simp only [Pi.sub_apply]; nlinarith [sq_nonneg (b i + a i)]
  rw [← mul_sum, sum_add_distrib] at hba
  rw [ha, hb']
  nlinarith [sq_nonneg γ]

omit [DecidableEq ι] in
/-- `|f| ≤ γ d / 2` on the cube. -/
theorem payoff_abs_le {γ : ℝ} (hγ : 0 ≤ γ) (M : Matching ι) {x y : ι → ℝ}
    (hx : x ∈ cube ι) (hy : y ∈ cube ι) : |payoff γ M x y| ≤ γ * (Fintype.card ι / 2) := by
  have h := M.abs_dot_apply_self_le (h := y - x) (a := 1) (cube_sub_supLE hx hy)
  simp only [payoff, abs_mul, abs_of_nonneg hγ]
  refine mul_le_mul_of_nonneg_left ?_ hγ
  -- `(y − x)ᵀ M x` with entries of `y − x` and of `M x` in `[−1,1]`
  rw [M.dot_apply']
  have hc := M.two_mul_card_targets_le
  calc |∑ i ∈ M.targets, (y - x) i * x (M.s i)| ≤ ∑ _i ∈ M.targets, (1 : ℝ) := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
        rw [abs_mul]
        have h1 := cube_sub_supLE hx hy i
        have h2 : |x (M.s i)| ≤ 1 := by
          rw [abs_le]; constructor <;> linarith [hx (M.s i)]
        nlinarith [abs_nonneg ((y - x) i), abs_nonneg (x (M.s i))]
    _ = M.targets.card := by simp
    _ ≤ Fintype.card ι / 2 := by
        rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
        exact_mod_cast (by omega : M.targets.card * 2 ≤ Fintype.card ι)

/-- The local regime of `thm:minmax`: with `L = 2γ` and `ε = 4aγqδ`, `0 < δ ≤ 2aq`, one has
`L δ² /(2ε) ≤ 1/2`, i.e. `δ² ≤ ε/L`, in particular `δ < √(2ε/L)`. -/
theorem local_regime {a γ q δ : ℝ} (ha : 0 < a) (hγ : 0 < γ) (hq : 0 < q) (hδ : 0 < δ)
    (hδq : δ ≤ 2 * a * q) :
    (2 * γ) * δ ^ 2 / (2 * (4 * a * γ * q * δ)) ≤ 1 / 2 ∧
    δ < Real.sqrt (2 * (4 * a * γ * q * δ) / (2 * γ)) := by
  constructor
  · rw [div_le_iff₀ (by positivity)]; nlinarith [mul_pos hγ hδ]
  · rw [Real.lt_sqrt hδ.le]
    have : 2 * (4 * a * γ * q * δ) / (2 * γ) = 4 * a * q * δ := by field_simp; try ring
    rw [this]; nlinarith

/-- The numerical example of `thm:minmax`: `γ = 1/q`, `δ = a`, `ε = 4a²`, `G = 2`, `L = 2`
satisfy `G δ = C_* ε` with `C_* = 1/(2a)` and the local regime `L δ²/(2ε) = 1/4`. -/
theorem example_parameters {a q : ℝ} (ha : 0 < a) (hq : 0 < q) :
    4 * a * (1 / q) * q * a = 4 * a ^ 2 ∧ 2 * (1 / q) * q = 2 ∧
    2 * a = (1 / (2 * a)) * (4 * a ^ 2) ∧ 2 * a ^ 2 / (2 * (4 * a ^ 2)) = 1 / 4 := by
  refine ⟨by field_simp, by field_simp, by field_simp; try ring, by field_simp; try ring⟩

end Lemmata.PolyhedralPPAD.MinMax
