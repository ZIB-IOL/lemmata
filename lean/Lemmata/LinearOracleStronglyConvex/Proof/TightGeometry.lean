module

public import Lemmata.LinearOracleStronglyConvex.Proof.TightDefs
public import Lemmata.LinearOracleStronglyConvex.Proof.LiftedBody
public import Mathlib.Tactic

/-! Geometry of the lifted body with a weight on the `z`-coordinate of the hidden summand
(`hiddenSummandZ`, `liftedBodyZ`), in parametric form over `BaseFacts`:

* `hiddenSummandZ_eq_iInter`: an intersection of balls of radius `√(1+c²)` (for `a²+b² = 1`);
* `hiddenZ_supports`, `liftedZ_optimizer_loss`: the optimizer `(s u, t₀, 0)` and the loss
  inequality, with the same normal `(a q, b, 0)` and the same objective as in `thm:lower`;
* `hiddenZ_norm_le`, `liftedZ_diam`: the largest norm of the hidden summand is
  `ζ = √(c² + 2a²C²) - c` (on the `z`-axis) when `c` is at most every other weight, and the
  diameter of the lifted body is `2R(ηζ + (1-η)b)`;
* `hiddenZ_curved`, `liftedZ_curved`: curvature. -/

@[expose] public section
open scoped InnerProductSpace Pointwise
namespace Lemmata.LinearOracleStronglyConvex.Proof
section Ball
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A closed ball of radius `r` is `1/r`-strongly convex. -/
lemma closedBall_curved_gen (c : E) {r : ℝ} (hr : 0 < r) :
    Curved (Metric.closedBall c r) (1 / r) := by
  have h := curved_smul hr (closedBall_one_curved (r⁻¹ • c))
  rw [smul_closedBall _ _ zero_le_one, smul_smul, mul_inv_cancel₀ hr.ne', one_smul,
    Real.norm_eq_abs, abs_of_pos hr, mul_one] at h
  simpa using h

/-- A smaller constant keeps strong convexity. -/
lemma curved_mono_gen {S : Set E} {α β : ℝ} (h : Curved S α) (hβ : β ≤ α) : Curved S β := by
  intro x hx z hz θ hθ
  refine (Metric.closedBall_subset_closedBall ?_).trans (h x hx z hz θ hθ)
  have : 0 ≤ θ * (1 - θ) * ‖x - z‖ ^ 2 := by
    have := hθ.1; have := hθ.2; have : 0 ≤ 1 - θ := by linarith
    positivity
  nlinarith

end Ball

/-! ### The hidden summand as an intersection of balls -/

/-- Centers of the balls whose intersection is the weighted hidden summand. -/
noncomputable def hiddenCenterZ {d : ℕ} (w : Fin d → ℝ) (a b c : ℝ)
    (σ : (Fin d → Bool) × Bool × Bool) : Lifted d :=
  mkL (fun i => -(a * sgnB (σ.1 i) * w i)) (-(sgnB σ.2.1 * b)) (-(sgnB σ.2.2 * c))

lemma dist_hiddenCenterZ_sq {d : ℕ} (w : Fin d → ℝ) (a b c : ℝ)
    (σ : (Fin d → Bool) × Bool × Bool) (y : Lifted d) :
    ‖y - hiddenCenterZ w a b c σ‖ ^ 2 = ‖y‖ ^ 2 + 2 * a * ∑ i, sgnB (σ.1 i) * w i * hor y i
      + 2 * sgnB σ.2.1 * b * tco y + 2 * sgnB σ.2.2 * c * zco y
      + a ^ 2 * ∑ i, w i ^ 2 + b ^ 2 + c ^ 2 := by
  rw [norm_sq_lifted, norm_sq_lifted]
  simp only [hiddenCenterZ, hor_sub, tco_sub, zco_sub, hor_mkL, tco_mkL, zco_mkL]
  have h1 : ∀ i, (hor y i - -(a * sgnB (σ.1 i) * w i)) ^ 2 =
      hor y i ^ 2 + 2 * a * (sgnB (σ.1 i) * w i * hor y i) + a ^ 2 * w i ^ 2 := by
    intro i
    have := sgnB_sq (σ.1 i)
    linear_combination (a ^ 2 * w i ^ 2) * this
  have h2 : (tco y - -(sgnB σ.2.1 * b)) ^ 2 = tco y ^ 2 + 2 * sgnB σ.2.1 * b * tco y + b ^ 2 := by
    have := sgnB_sq σ.2.1
    linear_combination b ^ 2 * this
  have h3 : (zco y - -(sgnB σ.2.2 * c)) ^ 2 = zco y ^ 2 + 2 * sgnB σ.2.2 * c * zco y + c ^ 2 := by
    have := sgnB_sq σ.2.2
    linear_combination c ^ 2 * this
  simp only [h1, h2, h3, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- The weighted hidden summand is an intersection of closed balls of radius `√(1+c²)`. -/
theorem hiddenSummandZ_eq_iInter {d : ℕ} {w : Fin d → ℝ} {a b c C : ℝ}
    (hw : ∀ i, 0 ≤ w i) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hab : a ^ 2 + b ^ 2 = 1)
    (hnorm : ∑ i, w i ^ 2 + 2 * C ^ 2 = 1) :
    hiddenSummandZ w a b c C =
      ⋂ σ, Metric.closedBall (hiddenCenterZ w a b c σ) (Real.sqrt (1 + c ^ 2)) := by
  have hr : 0 ≤ Real.sqrt (1 + c ^ 2) := Real.sqrt_nonneg _
  have hr2 : Real.sqrt (1 + c ^ 2) ^ 2 = 1 + c ^ 2 := Real.sq_sqrt (by positivity)
  ext y
  simp only [hiddenSummandZ, Set.mem_ofPred_eq, Set.mem_iInter, Metric.mem_closedBall,
    dist_eq_norm]
  have key : ∀ σ, ‖y - hiddenCenterZ w a b c σ‖ ≤ Real.sqrt (1 + c ^ 2) ↔
      ‖y - hiddenCenterZ w a b c σ‖ ^ 2 ≤ 1 + c ^ 2 := by
    intro σ
    have := (pow_le_pow_iff_left₀ (norm_nonneg (y - hiddenCenterZ w a b c σ)) hr two_ne_zero).symm
    rwa [hr2] at this
  simp only [key, dist_hiddenCenterZ_sq]
  have h5 : a ^ 2 * ∑ i, w i ^ 2 + b ^ 2 = 1 - 2 * a ^ 2 * C ^ 2 := by
    linear_combination a ^ 2 * hnorm + hab
  constructor
  · intro hy σ
    have h1 : ∑ i, sgnB (σ.1 i) * w i * hor y i ≤ ∑ i, w i * |hor y i| := by
      apply Finset.sum_le_sum; intro i _
      have := mul_le_mul_of_nonneg_left (sgnB_mul_le_abs (σ.1 i) (hor y i)) (hw i)
      linarith [show sgnB (σ.1 i) * w i * hor y i = w i * (sgnB (σ.1 i) * hor y i) by ring]
    have h2 : sgnB σ.2.1 * b * tco y ≤ b * |tco y| := by
      have := mul_le_mul_of_nonneg_left (sgnB_mul_le_abs σ.2.1 (tco y)) hb
      linarith [show sgnB σ.2.1 * b * tco y = b * (sgnB σ.2.1 * tco y) by ring]
    have h3 : sgnB σ.2.2 * c * zco y ≤ c * |zco y| := by
      have := mul_le_mul_of_nonneg_left (sgnB_mul_le_abs σ.2.2 (zco y)) hc
      linarith [show sgnB σ.2.2 * c * zco y = c * (sgnB σ.2.2 * zco y) by ring]
    nlinarith [mul_le_mul_of_nonneg_left h1 ha]
  · intro hy
    have h := hy (fun i => decide (0 ≤ hor y i), decide (0 ≤ tco y), decide (0 ≤ zco y))
    dsimp only at h
    have h1 : ∑ i, sgnB (decide (0 ≤ hor y i)) * w i * hor y i = ∑ i, w i * |hor y i| := by
      apply Finset.sum_congr rfl; intro i _
      rw [mul_comm (sgnB _) (w i), mul_assoc, sgnB_decide_mul]
    have h2 : 2 * sgnB (decide (0 ≤ tco y)) * b * tco y = 2 * (b * |tco y|) := by
      rw [← sgnB_decide_mul (tco y)]; ring
    have h3 : 2 * sgnB (decide (0 ≤ zco y)) * c * zco y = 2 * (c * |zco y|) := by
      rw [← sgnB_decide_mul (zco y)]; ring
    rw [h1] at h
    linarith

/-- The weighted hidden summand is `1/√(1+c²)`-strongly convex. -/
theorem hiddenZ_curved {d : ℕ} {w : Fin d → ℝ} {a b c C : ℝ}
    (hw : ∀ i, 0 ≤ w i) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hab : a ^ 2 + b ^ 2 = 1)
    (hnorm : ∑ i, w i ^ 2 + 2 * C ^ 2 = 1) :
    Curved (hiddenSummandZ w a b c C) (1 / Real.sqrt (1 + c ^ 2)) := by
  rw [hiddenSummandZ_eq_iInter hw ha hb hc hab hnorm]
  exact curved_iInter fun σ => closedBall_curved_gen _ (Real.sqrt_pos.2 (by positivity))

/-- For `c ≤ 1` the weighted hidden summand is `1/2`-strongly convex. -/
theorem hiddenZ_curved_half {d : ℕ} {w : Fin d → ℝ} {a b c C : ℝ}
    (hw : ∀ i, 0 ≤ w i) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hc1 : c ≤ 1)
    (hab : a ^ 2 + b ^ 2 = 1) (hnorm : ∑ i, w i ^ 2 + 2 * C ^ 2 = 1) :
    Curved (hiddenSummandZ w a b c C) (1 / 2) := by
  apply curved_mono_gen (hiddenZ_curved hw ha hb hc hab hnorm)
  have h1 : Real.sqrt (1 + c ^ 2) ≤ 2 := by
    rw [show (2:ℝ) = Real.sqrt (2 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by nlinarith)
  exact one_div_le_one_div_of_le (Real.sqrt_pos.2 (by positivity)) h1

theorem hiddenZ_convex {d : ℕ} {w : Fin d → ℝ} {a b c C : ℝ}
    (hw : ∀ i, 0 ≤ w i) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hab : a ^ 2 + b ^ 2 = 1)
    (hnorm : ∑ i, w i ^ 2 + 2 * C ^ 2 = 1) : Convex ℝ (hiddenSummandZ w a b c C) := by
  rw [hiddenSummandZ_eq_iInter hw ha hb hc hab hnorm]
  exact convex_iInter fun σ => convex_closedBall _ _

/-! ### Support point, optimizer and loss -/

/-- `(a u, 0, 0)` supports the weighted hidden summand in the direction `n = (a q, b, 0)`. -/
theorem hiddenZ_supports {d : ℕ} {w u : Fin d → ℝ} {C a b c : ℝ} (h : BaseFacts w u C)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    Supports (hiddenSummandZ w a b c C) (liftNormal u w a b) (mkL (fun i => a * u i) 0 0) := by
  have e1 : ∑ i, (a * u i) ^ 2 = a ^ 2 * ∑ i, u i ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  constructor
  · simp only [hiddenSummandZ, Set.mem_ofPred_eq, norm_sq_lifted, hor_mkL, tco_mkL, zco_mkL,
      abs_zero, mul_zero, add_zero]
    have e2 : ∑ i, w i * |a * u i| = a * ∑ i, w i * u i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [abs_of_nonneg (mul_nonneg ha (h.u_nonneg i))]; ring
    rw [e1, e2]; norm_num
    nlinarith [h.boundary]
  · intro y hy
    simp only [hiddenSummandZ, Set.mem_ofPred_eq] at hy
    rw [inner_lifted, inner_lifted]
    simp only [liftNormal, hor_mkL, tco_mkL, zco_mkL, mul_zero, add_zero, zero_mul]
    -- `∑ w x ≤ ∑ w |x|`, `t ≤ |t|`, `0 ≤ c|z|`, and `‖y - (a u,0,0)‖² ≥ 0`
    have hwx : ∑ i, w i * hor y i ≤ ∑ i, w i * |hor y i| :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (le_abs_self _) (h.w_nonneg i)
    have ht : b * tco y ≤ b * |tco y| := mul_le_mul_of_nonneg_left (le_abs_self _) hb
    have hz : 0 ≤ c * |zco y| := mul_nonneg hc (abs_nonneg _)
    have hsq : 0 ≤ ∑ i, (hor y i - a * u i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have hexp : ∑ i, (hor y i - a * u i) ^ 2
        = ∑ i, hor y i ^ 2 - 2 * a * ∑ i, u i * hor y i + a ^ 2 * ∑ i, u i ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hny : ‖y‖ ^ 2 = ∑ i, hor y i ^ 2 + tco y ^ 2 + zco y ^ 2 := norm_sq_lifted y
    have hl : ∑ i, a * (u i + w i) * hor y i
        = a * ∑ i, u i * hor y i + a * ∑ i, w i * hor y i := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hr : ∑ i, a * (u i + w i) * (a * u i)
        = a ^ 2 * ∑ i, u i ^ 2 + a ^ 2 * ∑ i, w i * u i := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hl, hr]
    have hb' := h.boundary
    nlinarith [mul_le_mul_of_nonneg_left hwx ha, sq_nonneg (tco y), sq_nonneg (zco y)]

theorem liftedZ_supports {d : ℕ} (hd : 0 < d) {w u : Fin d → ℝ} {C a b c η R : ℝ}
    (h : BaseFacts w u C) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hab : a ^ 2 + b ^ 2 = 1)
    (hη : η ∈ Set.Icc (0:ℝ) 1) (hR : 0 ≤ R) :
    Supports (liftedBodyZ w a b c C η R) (liftNormal u w a b)
      (mkL (fun i => R * η * a * u i) (R * (1 - η) * b) 0) := by
  have hs := supports_smul hR
    (mix_support hη (hiddenZ_supports h ha hb hc) (public_supports hd h ha hab))
  have e : R • (η • mkL (fun i => a * u i) 0 0 + (1 - η) • mkL (fun _ => (0:ℝ)) b 0 : Lifted d) =
      mkL (fun i => R * η * a * u i) (R * (1 - η) * b) 0 := by
    apply lifted_ext
    · intro i; simp; ring
    · simp; ring
    · simp
  rw [e] at hs
  exact hs

/-- Optimizer and loss inequality on any set supported at `(s u, t₀, 0)` in the direction
`n = (a q, b, 0)`: the argument of `lifted_optimizer_loss`. -/
theorem loss_of_supports {d : ℕ} {K : Set (Lifted d)} {w u : Fin d → ℝ}
    {a b η R L μ M lam : ℝ} (hstat : ∀ i, M - u i = lam * (u i + w i)) (hlam : 0 ≤ lam)
    (hη : η ∈ Set.Icc (0:ℝ) 1) (hR : 0 ≤ R) (hL : 0 ≤ L) (hμ : 0 < μ)
    (hsup : Supports K (liftNormal u w a b) (mkL (fun i => R * η * a * u i) (R * (1 - η) * b) 0)) :
    let s := R * η * a
    let t₀ := R * (1 - η) * b
    let tc := t₀ + L * R * η * lam * b / μ
    let ystar : Lifted d := mkL (fun i => s * u i) t₀ 0
    ystar ∈ K ∧
      ∀ y ∈ K,
        L / 2 * ∑ i, (hor y i - s * u i) ^ 2 ≤
          liftObjective L μ (s * M) tc y - liftObjective L μ (s * M) tc ystar := by
  intro s t₀ tc ystar
  have hy : ystar = mkL (fun i => R * η * a * u i) (R * (1 - η) * b) 0 := rfl
  refine ⟨hy ▸ hsup.1, fun y hyK => ?_⟩
  have hin := hsup.2 y hyK
  rw [← hy] at hin
  have hsum : ∑ i, (hor y i - s * M) ^ 2 - ∑ i, (s * u i - s * M) ^ 2 - ∑ i, (hor y i - s * u i) ^ 2
      = -2 * s * lam * ∑ i, (u i + w i) * (hor y i - s * u i) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by
      linear_combination (-2 * s * (hor y i - s * u i)) * hstat i
  have hinner : ⟪liftNormal u w a b, ystar⟫_ℝ - ⟪liftNormal u w a b, y⟫_ℝ
      = -a * ∑ i, (u i + w i) * (hor y i - s * u i) - b * (tco y - t₀) := by
    rw [inner_lifted, inner_lifted]
    simp only [liftNormal, ystar, hor_mkL, tco_mkL, zco_mkL]
    rw [Finset.mul_sum]
    have : ∑ i, a * (u i + w i) * (s * u i) - ∑ i, a * (u i + w i) * hor y i
        = ∑ i, -a * ((u i + w i) * (hor y i - s * u i)) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
    linear_combination this
  have hobj : liftObjective L μ (s * M) tc y - liftObjective L μ (s * M) tc ystar
      - L / 2 * ∑ i, (hor y i - s * u i) ^ 2
      = L * R * η * lam * (⟪liftNormal u w a b, ystar⟫_ℝ - ⟪liftNormal u w a b, y⟫_ℝ)
        + μ / 2 * ((tco y - t₀) ^ 2 + zco y ^ 2) := by
    rw [hinner]
    simp only [liftObjective, ystar, hor_mkL, tco_mkL, zco_mkL]
    have hμ' : μ ≠ 0 := hμ.ne'
    have e : L / 2 * ∑ i, (hor y i - s * M) ^ 2 - L / 2 * ∑ i, (s * u i - s * M) ^ 2
        - L / 2 * ∑ i, (hor y i - s * u i) ^ 2
        = L / 2 * (-2 * s * lam * ∑ i, (u i + w i) * (hor y i - s * u i)) := by
      rw [← hsum]; ring
    have ht : μ / 2 * ((tco y - tc) ^ 2 + zco y ^ 2) - μ / 2 * ((t₀ - tc) ^ 2 + 0 ^ 2)
        = μ / 2 * ((tco y - t₀) ^ 2 + zco y ^ 2) - L * R * η * lam * b * (tco y - t₀) := by
      simp only [tc]; field_simp; ring
    have hs : s = R * η * a := rfl
    rw [hs] at e ⊢
    linear_combination e + ht
  have hcross : 0 ≤ L * R * η * lam * (⟪liftNormal u w a b, ystar⟫_ℝ - ⟪liftNormal u w a b, y⟫_ℝ) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hL hR) hη.1) hlam) (sub_nonneg.2 hin)
  have hrest : 0 ≤ μ / 2 * ((tco y - t₀) ^ 2 + zco y ^ 2) := by positivity
  linarith

/-- Optimizer and loss inequality on the lifted body with the weighted hidden summand. -/
theorem liftedZ_optimizer_loss {d : ℕ} (hd : 0 < d) {w u : Fin d → ℝ}
    {C a b c η R L μ M lam : ℝ} (h : BaseFacts w u C)
    (hstat : ∀ i, M - u i = lam * (u i + w i)) (hlam : 0 ≤ lam)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hab : a ^ 2 + b ^ 2 = 1) (hη : η ∈ Set.Icc (0:ℝ) 1)
    (hR : 0 ≤ R) (hL : 0 ≤ L) (hμ : 0 < μ) :
    let s := R * η * a
    let t₀ := R * (1 - η) * b
    let tc := t₀ + L * R * η * lam * b / μ
    let ystar : Lifted d := mkL (fun i => s * u i) t₀ 0
    ystar ∈ liftedBodyZ w a b c C η R ∧
      ∀ y ∈ liftedBodyZ w a b c C η R,
        L / 2 * ∑ i, (hor y i - s * u i) ^ 2 ≤
          liftObjective L μ (s * M) tc y - liftObjective L μ (s * M) tc ystar :=
  loss_of_supports hstat hlam hη hR hL hμ (liftedZ_supports hd h ha hb hc hab hη hR)

/-! ### Largest norm and diameter -/

/-- The Euclidean norm is at most the sum of the absolute values of the coordinates. -/
lemma lifted_norm_le_l1 {d : ℕ} (y : Lifted d) :
    ‖y‖ ≤ ∑ i, |hor y i| + |tco y| + |zco y| := by
  have hS : 0 ≤ ∑ i, |hor y i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  have h1 : ∑ i, hor y i ^ 2 ≤ (∑ i, |hor y i|) ^ 2 := by
    have := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := fun i => |hor y i|)
      (fun i _ => abs_nonneg _)
    simpa [sq_abs] using this
  have hsq : ‖y‖ ^ 2 ≤ (∑ i, |hor y i| + |tco y| + |zco y|) ^ 2 := by
    rw [norm_sq_lifted]
    have ht := abs_nonneg (tco y); have hz := abs_nonneg (zco y)
    have e1 : tco y ^ 2 = |tco y| ^ 2 := (sq_abs _).symm
    have e2 : zco y ^ 2 = |zco y| ^ 2 := (sq_abs _).symm
    rw [e1, e2]
    nlinarith [mul_nonneg hS ht, mul_nonneg hS hz, mul_nonneg ht hz]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq

/-- If `c` is at most every other weight, every point of the weighted hidden summand has norm at
most `ζ = √(c² + 2a²C²) - c`. -/
lemma hiddenZ_norm_le {d : ℕ} {w : Fin d → ℝ} {a b c C : ℝ} (hc : 0 ≤ c)
    (hcw : ∀ i, c ≤ a * w i) (hcb : c ≤ b) {y : Lifted d} (hy : y ∈ hiddenSummandZ w a b c C) :
    ‖y‖ ≤ Real.sqrt (c ^ 2 + 2 * a ^ 2 * C ^ 2) - c := by
  simp only [hiddenSummandZ, Set.mem_ofPred_eq] at hy
  have hl1 := lifted_norm_le_l1 y
  have hx : c * ∑ i, |hor y i| ≤ a * ∑ i, w i * |hor y i| := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have := mul_le_mul_of_nonneg_right (hcw i) (abs_nonneg (hor y i))
    linarith
  have ht : c * |tco y| ≤ b * |tco y| := mul_le_mul_of_nonneg_right hcb (abs_nonneg _)
  have hcn : c * ‖y‖ ≤ a * ∑ i, w i * |hor y i| + b * |tco y| + c * |zco y| := by
    have := mul_le_mul_of_nonneg_left hl1 hc
    nlinarith
  have hsq : (‖y‖ + c) ^ 2 ≤ c ^ 2 + 2 * a ^ 2 * C ^ 2 := by nlinarith
  have := Real.le_sqrt_of_sq_le hsq
  linarith

/-- The two poles `(0, 0, ±ζ)` of the weighted hidden summand. -/
lemma hiddenZ_pole_mem {d : ℕ} {w : Fin d → ℝ} {a b c C : ℝ} {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) :
    mkL (fun _ => (0:ℝ)) 0 (σ * (Real.sqrt (c ^ 2 + 2 * a ^ 2 * C ^ 2) - c))
      ∈ hiddenSummandZ w a b c C := by
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hrad : 0 ≤ c ^ 2 + 2 * a ^ 2 * C ^ 2 := by positivity
  have hs := Real.sq_sqrt hrad
  have hge : c ≤ Real.sqrt (c ^ 2 + 2 * a ^ 2 * C ^ 2) := by
    apply Real.le_sqrt_of_sq_le; nlinarith [sq_nonneg (a * C)]
  have habs : |σ * (Real.sqrt (c ^ 2 + 2 * a ^ 2 * C ^ 2) - c)|
      = Real.sqrt (c ^ 2 + 2 * a ^ 2 * C ^ 2) - c := by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.2 hge)]
    rcases hσ with rfl | rfl <;> simp
  simp only [hiddenSummandZ, Set.mem_ofPred_eq, norm_sq_lifted, hor_mkL, tco_mkL, zco_mkL,
    abs_zero, mul_zero, Finset.sum_const_zero, add_zero]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero,
    zero_add]
  rw [habs, mul_pow, hσ2]
  nlinarith

/-- Every point of the lifted body has norm at most `R(ηζ + (1-η)b)`. -/
lemma liftedZ_norm_le {d : ℕ} {w : Fin d → ℝ} {a b c C η R : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hcw : ∀ i, c ≤ a * w i) (hcb : c ≤ b) (hab : a ^ 2 + b ^ 2 = 1)
    (hη : η ∈ Set.Icc (0:ℝ) 1) (hR : 0 ≤ R)
    {y : Lifted d} (hy : y ∈ liftedBodyZ w a b c C η R) :
    ‖y‖ ≤ R * (η * (Real.sqrt (c ^ 2 + 2 * a ^ 2 * C ^ 2) - c) + (1 - η) * b) := by
  obtain ⟨_, ⟨h, hh, p, hp, rfl⟩, rfl⟩ := hy
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hR]
  apply mul_le_mul_of_nonneg_left _ hR
  calc ‖η • h + (1 - η) • p‖ ≤ ‖η • h‖ + ‖(1 - η) • p‖ := norm_add_le _ _
    _ = η * ‖h‖ + (1 - η) * ‖p‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hη.1,
          abs_of_nonneg (sub_nonneg.2 hη.2)]
    _ ≤ η * (Real.sqrt (c ^ 2 + 2 * a ^ 2 * C ^ 2) - c) + (1 - η) * b :=
        add_le_add (mul_le_mul_of_nonneg_left (hiddenZ_norm_le hc hcw hcb hh) hη.1)
          (mul_le_mul_of_nonneg_left (public_norm_le ha hb hab hp) (sub_nonneg.2 hη.2))

/-- The diameter of the lifted body is `2R(ηζ + (1-η)b)`, attained on the `z`-axis. -/
theorem liftedZ_diam {d : ℕ} {w : Fin d → ℝ} {a b c C η R : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hcw : ∀ i, c ≤ a * w i) (hcb : c ≤ b) (hab : a ^ 2 + b ^ 2 = 1)
    (hη : η ∈ Set.Icc (0:ℝ) 1) (hR : 0 ≤ R) :
    Metric.diam (liftedBodyZ w a b c C η R) =
      2 * (R * (η * (Real.sqrt (c ^ 2 + 2 * a ^ 2 * C ^ 2) - c) + (1 - η) * b)) := by
  set ζ := Real.sqrt (c ^ 2 + 2 * a ^ 2 * C ^ 2) - c with hζ
  have hζ0 : 0 ≤ ζ := by
    have : c ≤ Real.sqrt (c ^ 2 + 2 * a ^ 2 * C ^ 2) := by
      apply Real.le_sqrt_of_sq_le; nlinarith [sq_nonneg (a * C)]
    simp only [hζ]; linarith
  set ρ₀ := R * (η * ζ + (1 - η) * b) with hρ₀
  have hρ0 : 0 ≤ ρ₀ := by
    have := hη.1; have := sub_nonneg.2 hη.2; positivity
  have hbound : ∀ y ∈ liftedBodyZ w a b c C η R, ‖y‖ ≤ ρ₀ :=
    fun y hy => liftedZ_norm_le ha hb hc hcw hcb hab hη hR hy
  apply le_antisymm
  · apply Metric.diam_le_of_forall_dist_le (by linarith)
    intro y hy y' hy'
    rw [dist_eq_norm]
    linarith [norm_sub_le y y', hbound y hy, hbound y' hy']
  · have hmem : ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
        mkL (fun _ => (0:ℝ)) 0 (σ * ρ₀) ∈ liftedBodyZ w a b c C η R := by
      intro σ hσ
      have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
      refine ⟨η • mkL (fun _ => (0:ℝ)) 0 (σ * ζ) + (1 - η) • mkL (fun _ => (0:ℝ)) 0 (σ * b),
        ⟨_, hiddenZ_pole_mem hσ, _, ?_, rfl⟩, ?_⟩
      · simp only [publicSummand, Set.mem_ofPred_eq, hor_mkL, tco_mkL, zco_mkL]
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero,
          Real.sqrt_zero, zero_add]
        rw [mul_pow, hσ2]; linarith
      · apply lifted_ext
        · intro i; simp
        · simp
        · simp [hρ₀]; ring
    have hbdd : Bornology.IsBounded (liftedBodyZ w a b c C η R) :=
      (Metric.isBounded_closedBall (x := (0 : Lifted d)) (r := ρ₀)).subset
        fun y hy => by simpa [dist_eq_norm] using hbound y hy
    have hd := Metric.dist_le_diam_of_mem hbdd (hmem 1 (Or.inl rfl)) (hmem (-1) (Or.inr rfl))
    have hdist : dist (mkL (fun _ => (0:ℝ)) 0 (1 * ρ₀) : Lifted d) (mkL (fun _ => 0) 0 (-1 * ρ₀))
        = 2 * ρ₀ := by
      rw [dist_eq_norm]
      have hsq : ‖(mkL (fun _ => (0:ℝ)) 0 (1 * ρ₀) : Lifted d) - mkL (fun _ => 0) 0 (-1 * ρ₀)‖ ^ 2
          = (2 * ρ₀) ^ 2 := by
        rw [norm_sq_lifted]; simp; ring
      exact (pow_left_inj₀ (norm_nonneg _) (by linarith) two_ne_zero).1 hsq
    linarith

/-- The lifted body with the weighted hidden summand is `1/(2R)`-strongly convex (`c ≤ 1`). -/
theorem liftedZ_curved {d : ℕ} (hd : 0 < d) {w : Fin d → ℝ} {a b c C η R : ℝ}
    (hw : ∀ i, 0 ≤ w i) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hc1 : c ≤ 1)
    (hab : a ^ 2 + b ^ 2 = 1) (hnorm : ∑ i, w i ^ 2 + 2 * C ^ 2 = 1)
    (hη : η ∈ Set.Icc (0:ℝ) 1) (hR : 0 < R) :
    Curved (liftedBodyZ w a b c C η R) (1 / 2 / R) := by
  have hH := hiddenZ_curved_half hw ha hb hc hc1 hab hnorm (C := C)
  have hP : Curved (publicSummand d a) (1 / 2) := by
    apply curved_mono_gen (α := 1) _ (by norm_num)
    rw [publicSummand_eq_iInter hd ha]
    exact curved_iInter fun v => closedBall_one_curved _
  exact curved_smul hR (mix_curved hη (by norm_num) hH hP)

end Lemmata.LinearOracleStronglyConvex.Proof
