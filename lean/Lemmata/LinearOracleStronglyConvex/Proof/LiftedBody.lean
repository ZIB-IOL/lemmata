module

public import Lemmata.LinearOracleStronglyConvex.Proof.LiftedDefs
public import Lemmata.LinearOracleStronglyConvex.Proof.CurvedBasics
public import Lemmata.LinearOracleStronglyConvex.Proof.LiftGeometry
public import Lemmata.LinearOracleStronglyConvex.Proof.Geometry
public import Mathlib.Tactic

/-! **`lem:hard-geometry` and `lem:sharp`** for the lifted family, in parametric form: the
inherited facts about the base family enter through `BaseFacts` and the stationarity identity
`M - uᵢ = λ(uᵢ + wᵢ)`; `HardGeometry` instantiates them for the actual family.

* `hiddenSummand_eq_iInter`, `publicSummand_eq_iInter`: both summands are intersections of unit
  balls (completion of squares);
* `lifted_optimizer_loss`: optimizer `(s u_π, t₀, 0)` and the loss inequality `eq:loss`;
* `lifted_diam`: `diam K_π = 2R(η a √2 C + (1-η) b)`;
* `lifted_curved`: `K_π` is `1/R`-strongly convex;
* `lifted_not_curved`: no constant larger than `1/R` (via explicit boundary curves and the
  necessary support inequality of `lem:support`). -/

@[expose] public section
open scoped InnerProductSpace Pointwise
namespace Lemmata.LinearOracleStronglyConvex.Proof
@[simp] lemma hor_mkL {d : ℕ} (x : Fin d → ℝ) (t z : ℝ) (i : Fin d) : hor (mkL x t z) i = x i := rfl
@[simp] lemma tco_mkL {d : ℕ} (x : Fin d → ℝ) (t z : ℝ) : tco (mkL x t z) = t := rfl
@[simp] lemma zco_mkL {d : ℕ} (x : Fin d → ℝ) (t z : ℝ) : zco (mkL x t z) = z := rfl
lemma inner_lifted {d : ℕ} (y y' : Lifted d) :
    ⟪y, y'⟫_ℝ = ∑ i, hor y i * hor y' i + tco y * tco y' + zco y * zco y' := by
  rw [PiLp.inner_apply, Fintype.sum_sum_type, Fin.sum_univ_two]
  simp only [hor, tco, zco, RCLike.inner_apply, conj_trivial]
  simp only [mul_comm (y'.ofLp _)]
  ring
lemma norm_sq_lifted {d : ℕ} (y : Lifted d) :
    ‖y‖ ^ 2 = ∑ i, hor y i ^ 2 + tco y ^ 2 + zco y ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_lifted]; simp [sq]
@[simp] lemma hor_add {d : ℕ} (y y' : Lifted d) (i : Fin d) : hor (y + y') i = hor y i + hor y' i := rfl
@[simp] lemma tco_add {d : ℕ} (y y' : Lifted d) : tco (y + y') = tco y + tco y' := rfl
@[simp] lemma zco_add {d : ℕ} (y y' : Lifted d) : zco (y + y') = zco y + zco y' := rfl
@[simp] lemma hor_sub {d : ℕ} (y y' : Lifted d) (i : Fin d) : hor (y - y') i = hor y i - hor y' i := rfl
@[simp] lemma tco_sub {d : ℕ} (y y' : Lifted d) : tco (y - y') = tco y - tco y' := rfl
@[simp] lemma zco_sub {d : ℕ} (y y' : Lifted d) : zco (y - y') = zco y - zco y' := rfl
@[simp] lemma hor_smul {d : ℕ} (c : ℝ) (y : Lifted d) (i : Fin d) : hor (c • y) i = c * hor y i := rfl
@[simp] lemma tco_smul {d : ℕ} (c : ℝ) (y : Lifted d) : tco (c • y) = c * tco y := rfl
@[simp] lemma zco_smul {d : ℕ} (c : ℝ) (y : Lifted d) : zco (c • y) = c * zco y := rfl
@[simp] lemma hor_neg {d : ℕ} (y : Lifted d) (i : Fin d) : hor (-y) i = - hor y i := rfl
@[simp] lemma tco_neg {d : ℕ} (y : Lifted d) : tco (-y) = - tco y := rfl
@[simp] lemma zco_neg {d : ℕ} (y : Lifted d) : zco (-y) = - zco y := rfl
lemma lifted_ext {d : ℕ} {y y' : Lifted d} (hx : ∀ i, hor y i = hor y' i)
    (ht : tco y = tco y') (hz : zco y = zco y') : y = y' := by
  ext j
  rcases j with i | k
  · exact hx i
  · fin_cases k
    · exact ht
    · exact hz

def sgnB (b : Bool) : ℝ := if b then 1 else -1
@[simp] lemma sgnB_sq (b : Bool) : sgnB b ^ 2 = 1 := by cases b <;> simp [sgnB]

/-- Centers of the unit balls whose intersection is `H_π`. -/
noncomputable def hiddenCenter {d : ℕ} (w : Fin d → ℝ) (a b : ℝ) (σ : (Fin d → Bool) × Bool) :
    Lifted d :=
  mkL (fun i => -(a * sgnB (σ.1 i) * w i)) (-(sgnB σ.2 * b)) 0

lemma dist_hiddenCenter_sq {d : ℕ} (w : Fin d → ℝ) (a b : ℝ) (σ : (Fin d → Bool) × Bool)
    (y : Lifted d) :
    ‖y - hiddenCenter w a b σ‖ ^ 2 = ‖y‖ ^ 2 + 2 * a * ∑ i, sgnB (σ.1 i) * w i * hor y i
      + 2 * sgnB σ.2 * b * tco y + a ^ 2 * ∑ i, w i ^ 2 + b ^ 2 := by
  rw [norm_sq_lifted, norm_sq_lifted]
  simp only [hiddenCenter, hor_sub, tco_sub, zco_sub, hor_mkL, tco_mkL, zco_mkL, sub_zero]
  have h1 : ∀ i, (hor y i - -(a * sgnB (σ.1 i) * w i)) ^ 2 =
      hor y i ^ 2 + 2 * a * (sgnB (σ.1 i) * w i * hor y i) + a ^ 2 * w i ^ 2 := by
    intro i
    have := sgnB_sq (σ.1 i)
    linear_combination (a ^ 2 * w i ^ 2) * this
  have h2 : (tco y - -(sgnB σ.2 * b)) ^ 2 = tco y ^ 2 + 2 * sgnB σ.2 * b * tco y + b ^ 2 := by
    have := sgnB_sq σ.2
    linear_combination b ^ 2 * this
  simp only [h1, h2, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring


lemma sgnB_mul_le_abs (b : Bool) (x : ℝ) : sgnB b * x ≤ |x| := by
  cases b <;> simp [sgnB] <;> [exact neg_le_abs x; exact le_abs_self x]

lemma sgnB_decide_mul (x : ℝ) : sgnB (decide (0 ≤ x)) * x = |x| := by
  by_cases h : 0 ≤ x
  · simp [sgnB, h, abs_of_nonneg h]
  · have h' : x < 0 := lt_of_not_ge h
    simp [sgnB, h, abs_of_neg h']

/-- `H_π` is an intersection of closed unit balls (completion of squares). -/
theorem hiddenSummand_eq_iInter {d : ℕ} {w : Fin d → ℝ} {a b C : ℝ}
    (hw : ∀ i, 0 ≤ w i) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ^ 2 + b ^ 2 = 1)
    (hnorm : ∑ i, w i ^ 2 + 2 * C ^ 2 = 1) :
    hiddenSummand w a b C = ⋂ σ, Metric.closedBall (hiddenCenter w a b σ) 1 := by
  ext y
  simp only [hiddenSummand, Set.mem_ofPred_eq, Set.mem_iInter, Metric.mem_closedBall,
    dist_eq_norm]
  have key : ∀ σ, ‖y - hiddenCenter w a b σ‖ ≤ 1 ↔ ‖y - hiddenCenter w a b σ‖ ^ 2 ≤ 1 := by
    intro σ; constructor
    · intro h; nlinarith [norm_nonneg (y - hiddenCenter w a b σ)]
    · intro h; nlinarith [norm_nonneg (y - hiddenCenter w a b σ)]
  simp only [key, dist_hiddenCenter_sq]
  constructor
  · intro hy σ
    have h1 : ∑ i, sgnB (σ.1 i) * w i * hor y i ≤ ∑ i, w i * |hor y i| := by
      apply Finset.sum_le_sum; intro i _
      have := mul_le_mul_of_nonneg_left (sgnB_mul_le_abs (σ.1 i) (hor y i)) (hw i)
      linarith [show sgnB (σ.1 i) * w i * hor y i = w i * (sgnB (σ.1 i) * hor y i) by ring]
    have h2 : sgnB σ.2 * b * tco y ≤ b * |tco y| := by
      have := mul_le_mul_of_nonneg_left (sgnB_mul_le_abs σ.2 (tco y)) hb
      linarith [show sgnB σ.2 * b * tco y = b * (sgnB σ.2 * tco y) by ring]
    nlinarith [mul_le_mul_of_nonneg_left h1 ha]
  · intro hy
    have h := hy (fun i => decide (0 ≤ hor y i), decide (0 ≤ tco y))
    dsimp only at h
    have h1 : ∑ i, sgnB (decide (0 ≤ hor y i)) * w i * hor y i = ∑ i, w i * |hor y i| := by
      apply Finset.sum_congr rfl; intro i _
      rw [mul_comm (sgnB _) (w i), mul_assoc, sgnB_decide_mul]
    have h2 : sgnB (decide (0 ≤ tco y)) * b * tco y = b * |tco y| := by
      rw [mul_comm (sgnB _) b, mul_assoc, sgnB_decide_mul]
    have h4 : 2 * sgnB (decide (0 ≤ tco y)) * b * tco y = 2 * (b * |tco y|) := by
      rw [← h2]; ring
    have h5 : a ^ 2 * ∑ i, w i ^ 2 + b ^ 2 = 1 - 2 * a ^ 2 * C ^ 2 := by
      linear_combination a ^ 2 * hnorm + hab
    rw [h1] at h
    linarith


lemma eucl_norm_sq {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) : ‖v‖ ^ 2 = ∑ i, v i ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  simp [Real.norm_eq_abs, sq_abs]

lemma eucl_inner {d : ℕ} (v v' : EuclideanSpace ℝ (Fin d)) : ⟪v, v'⟫_ℝ = ∑ i, v i * v' i := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _


@[simp] lemma horV_apply {d : ℕ} (y : Lifted d) (i : Fin d) : horV y i = hor y i := rfl

lemma norm_horV {d : ℕ} (y : Lifted d) : ‖horV y‖ = Real.sqrt (∑ i, hor y i ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), eucl_norm_sq]; rfl

/-- Centers of the unit balls whose intersection is `P_a`. -/
noncomputable def publicCenter {d : ℕ} (a : ℝ) (v : EuclideanSpace ℝ (Fin d)) : Lifted d :=
  mkL (fun i => -(a * v i)) 0 0

lemma dist_publicCenter_sq {d : ℕ} (a : ℝ) (v : EuclideanSpace ℝ (Fin d)) (hv : ‖v‖ = 1)
    (y : Lifted d) :
    ‖y - publicCenter a v‖ ^ 2 = ∑ i, hor y i ^ 2 + 2 * a * ⟪horV y, v⟫_ℝ + a ^ 2
      + tco y ^ 2 + zco y ^ 2 := by
  have hv2 : ∑ i, v i ^ 2 = 1 := by rw [← eucl_norm_sq, hv]; norm_num
  rw [norm_sq_lifted, eucl_inner]
  simp only [publicCenter, hor_sub, tco_sub, zco_sub, hor_mkL, tco_mkL, zco_mkL, sub_zero,
    horV_apply]
  have h1 : ∀ i, (hor y i - -(a * v i)) ^ 2 = hor y i ^ 2 + 2 * a * (hor y i * v i) + a ^ 2 * v i ^ 2 := by
    intro i; ring
  simp only [h1, Finset.sum_add_distrib, ← Finset.mul_sum, hv2]
  ring

/-- `P_a` is an intersection of closed unit balls (centers `(-av,0,0)`, `‖v‖ = 1`). -/
theorem publicSummand_eq_iInter {d : ℕ} (hd : 0 < d) {a : ℝ} (ha : 0 ≤ a) :
    publicSummand d a =
      ⋂ v : {v : EuclideanSpace ℝ (Fin d) // ‖v‖ = 1}, Metric.closedBall (publicCenter a v.1) 1 := by
  ext y
  simp only [publicSummand, Set.mem_ofPred_eq, Set.mem_iInter, Metric.mem_closedBall, dist_eq_norm]
  set S := ∑ i, hor y i ^ 2 with hS
  set r := Real.sqrt S with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hrS : r ^ 2 = S := Real.sq_sqrt (by positivity)
  have hnr : ‖horV y‖ = r := norm_horV y
  have key : ∀ v : {v : EuclideanSpace ℝ (Fin d) // ‖v‖ = 1},
      ‖y - publicCenter a v.1‖ ≤ 1 ↔ ‖y - publicCenter a v.1‖ ^ 2 ≤ 1 := by
    intro v; constructor
    · intro h; nlinarith [norm_nonneg (y - publicCenter a v.1)]
    · intro h; nlinarith [norm_nonneg (y - publicCenter a v.1)]
  simp only [key]
  constructor
  · intro hy v
    rw [dist_publicCenter_sq a v.1 v.2]
    have hcs : ⟪horV y, v.1⟫_ℝ ≤ r := by
      have := real_inner_le_norm (horV y) v.1
      rwa [v.2, mul_one, hnr] at this
    nlinarith [mul_le_mul_of_nonneg_left hcs ha]
  · intro hy
    by_cases hr0' : r = 0
    · let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
      have he : ‖e‖ = 1 := by simp [e]
      have h := hy ⟨e, he⟩
      rw [dist_publicCenter_sq a e he] at h
      have hS0 : S = 0 := by rw [← hrS, hr0']; norm_num
      have hinner : ⟪horV y, e⟫_ℝ = 0 := by
        have hx0 : horV y = 0 := by rw [← norm_eq_zero, hnr, hr0']
        rw [hx0, inner_zero_left]
      rw [hinner] at h
      rw [hr0']; nlinarith
    · have hrpos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr0')
      let v : EuclideanSpace ℝ (Fin d) := r⁻¹ • horV y
      have hv : ‖v‖ = 1 := by
        simp only [v, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hrpos, hnr]
        field_simp
      have h := hy ⟨v, hv⟩
      rw [dist_publicCenter_sq a v hv] at h
      have hinner : ⟪horV y, v⟫_ℝ = r := by
        simp only [v, real_inner_smul_right, real_inner_self_eq_norm_sq, hnr]
        field_simp
      rw [hinner] at h
      nlinarith


lemma BaseFacts.q_sq_sum {d : ℕ} {w u : Fin d → ℝ} {C : ℝ} (h : BaseFacts w u C) :
    ∑ i, (u i + w i) ^ 2 = 1 := by
  have e : ∑ i, (u i + w i) ^ 2 = ∑ i, u i ^ 2 + 2 * ∑ i, w i * u i + ∑ i, w i ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e]; linear_combination 2 * h.boundary + h.normalization

lemma liftNormal_norm {d : ℕ} {w u : Fin d → ℝ} {C a b : ℝ} (h : BaseFacts w u C)
    (hab : a ^ 2 + b ^ 2 = 1) : ‖liftNormal u w a b‖ = 1 := by
  have hsq : ‖liftNormal u w a b‖ ^ 2 = 1 := by
    rw [norm_sq_lifted]
    simp only [liftNormal, hor_mkL, tco_mkL, zco_mkL, mul_pow, ← Finset.mul_sum, h.q_sq_sum]
    linear_combination hab
  nlinarith [norm_nonneg (liftNormal u w a b)]

/-- `(a u_π, 0, 0)` supports `H_π` in direction `n_π`. -/
theorem hidden_supports {d : ℕ} {w u : Fin d → ℝ} {C a b : ℝ} (h : BaseFacts w u C)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ^ 2 + b ^ 2 = 1) :
    Supports (hiddenSummand w a b C) (liftNormal u w a b) (mkL (fun i => a * u i) 0 0) := by
  apply supports_of_ball (c := hiddenCenter w a b (fun _ => true, true))
  · rw [hiddenSummand_eq_iInter h.w_nonneg ha hb hab h.normalization]
    exact Set.iInter_subset _ _
  · simp only [hiddenSummand, Set.mem_ofPred_eq, norm_sq_lifted, hor_mkL, tco_mkL, zco_mkL,
      abs_zero, mul_zero, add_zero]
    have e1 : ∑ i, (a * u i) ^ 2 = a ^ 2 * ∑ i, u i ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    have e2 : ∑ i, w i * |a * u i| = a * ∑ i, w i * u i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [abs_of_nonneg (mul_nonneg ha (h.u_nonneg i))]; ring
    rw [e1, e2]; norm_num
    nlinarith [h.boundary]
  · apply lifted_ext
    · intro i; simp [liftNormal, hiddenCenter, sgnB]; ring
    · simp [liftNormal, hiddenCenter, sgnB]
    · simp [liftNormal, hiddenCenter]
  · exact liftNormal_norm h hab

/-- `(0, b, 0)` supports `P_a` in direction `n_π`. -/
theorem public_supports {d : ℕ} (hd : 0 < d) {w u : Fin d → ℝ} {C a b : ℝ} (h : BaseFacts w u C)
    (ha : 0 ≤ a) (hab : a ^ 2 + b ^ 2 = 1) :
    Supports (publicSummand d a) (liftNormal u w a b) (mkL (fun _ => 0) b 0) := by
  let q : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i => u i + w i)
  have hq : ‖q‖ = 1 := by
    have : ‖q‖ ^ 2 = 1 := by rw [eucl_norm_sq]; exact h.q_sq_sum
    nlinarith [norm_nonneg q]
  apply supports_of_ball (c := publicCenter a q)
  · rw [publicSummand_eq_iInter hd ha]
    exact Set.iInter_subset (fun v : {v : EuclideanSpace ℝ (Fin d) // ‖v‖ = 1} =>
      Metric.closedBall (publicCenter a v.1) 1) ⟨q, hq⟩
  · simp only [publicSummand, Set.mem_ofPred_eq, hor_mkL, tco_mkL, zco_mkL]
    simp; nlinarith
  · apply lifted_ext <;> simp [liftNormal, publicCenter, q]
  · exact liftNormal_norm h hab


theorem lifted_supports {d : ℕ} (hd : 0 < d) {w u : Fin d → ℝ} {C a b η R : ℝ}
    (h : BaseFacts w u C) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ^ 2 + b ^ 2 = 1)
    (hη : η ∈ Set.Icc (0:ℝ) 1) (hR : 0 ≤ R) :
    Supports (liftedBody w a b C η R) (liftNormal u w a b)
      (mkL (fun i => R * η * a * u i) (R * (1 - η) * b) 0) := by
  have hs := supports_smul hR (mix_support hη (hidden_supports h ha hb hab) (public_supports hd h ha hab))
  have e : R • (η • mkL (fun i => a * u i) 0 0 + (1 - η) • mkL (fun _ => (0:ℝ)) b 0 : Lifted d) =
      mkL (fun i => R * η * a * u i) (R * (1 - η) * b) 0 := by
    apply lifted_ext
    · intro i; simp; ring
    · simp; ring
    · simp
  rw [e] at hs
  exact hs

/-- **`lem:hard-geometry`, optimizer and loss.** On the lifted body, `y⋆_π = (s u_π, t₀, 0)` is
feasible and every feasible `y = (x,t,z)` satisfies `f(y) - f(y⋆_π) ≥ (L/2)‖x - s u_π‖²`, where
`s = Rηa`, `t₀ = R(1-η)b`, `t_c = t₀ + LRηλb/μ`, and `M - u_i = λ(u_i + w_i)` is the base
stationarity identity. -/
theorem lifted_optimizer_loss {d : ℕ} (hd : 0 < d) {w u : Fin d → ℝ} {C a b η R L μ M lam : ℝ}
    (h : BaseFacts w u C) (hstat : ∀ i, M - u i = lam * (u i + w i)) (hlam : 0 ≤ lam)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ^ 2 + b ^ 2 = 1) (hη : η ∈ Set.Icc (0:ℝ) 1)
    (hR : 0 ≤ R) (hL : 0 ≤ L) (hμ : 0 < μ) :
    let s := R * η * a
    let t₀ := R * (1 - η) * b
    let tc := t₀ + L * R * η * lam * b / μ
    let ystar : Lifted d := mkL (fun i => s * u i) t₀ 0
    ystar ∈ liftedBody w a b C η R ∧
      ∀ y ∈ liftedBody w a b C η R,
        L / 2 * ∑ i, (hor y i - s * u i) ^ 2 ≤
          liftObjective L μ (s * M) tc y - liftObjective L μ (s * M) tc ystar := by
  intro s t₀ tc ystar
  have hsup := lifted_supports hd h ha hb hab hη hR (w := w) (u := u)
  have hy : ystar = mkL (fun i => R * η * a * u i) (R * (1 - η) * b) 0 := rfl
  refine ⟨hy ▸ hsup.1, fun y hyK => ?_⟩
  have hin := hsup.2 y hyK
  rw [← hy] at hin
  -- the quadratic expansion of the objective around `ystar`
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


lemma hidden_norm_le {d : ℕ} {w : Fin d → ℝ} {a b C : ℝ} (hw : ∀ i, 0 ≤ w i) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hC : 0 ≤ C) {y : Lifted d} (hy : y ∈ hiddenSummand w a b C) :
    ‖y‖ ≤ a * (Real.sqrt 2 * C) := by
  have h0 : 0 ≤ 2 * a * ∑ i, w i * |hor y i| + 2 * b * |tco y| := by
    have : 0 ≤ ∑ i, w i * |hor y i| := Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (abs_nonneg _)
    positivity
  have hsq : ‖y‖ ^ 2 ≤ (a * (Real.sqrt 2 * C)) ^ 2 := by
    have h2 : (a * (Real.sqrt 2 * C)) ^ 2 = 2 * a ^ 2 * C ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]; ring
    simp only [hiddenSummand, Set.mem_ofPred_eq] at hy
    rw [h2]; linarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq

lemma public_norm_le {d : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ^ 2 + b ^ 2 = 1)
    {y : Lifted d} (hy : y ∈ publicSummand d a) : ‖y‖ ≤ b := by
  simp only [publicSummand, Set.mem_ofPred_eq] at hy
  set r := Real.sqrt (∑ i, hor y i ^ 2)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hrS : r ^ 2 = ∑ i, hor y i ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)
  have hsq : ‖y‖ ^ 2 ≤ b ^ 2 := by
    rw [norm_sq_lifted, ← hrS]; nlinarith [mul_nonneg ha hr]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hb two_ne_zero).1 hsq

/-- Every point of `K_π` has norm at most `R(η a c_d + (1-η) b)`, `c_d = √2 C`. -/
lemma lifted_norm_le {d : ℕ} {w : Fin d → ℝ} {a b C η R : ℝ} (hw : ∀ i, 0 ≤ w i) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hC : 0 ≤ C) (hab : a ^ 2 + b ^ 2 = 1) (hη : η ∈ Set.Icc (0:ℝ) 1) (hR : 0 ≤ R)
    {y : Lifted d} (hy : y ∈ liftedBody w a b C η R) :
    ‖y‖ ≤ R * (η * (a * (Real.sqrt 2 * C)) + (1 - η) * b) := by
  obtain ⟨_, ⟨h, hh, p, hp, rfl⟩, rfl⟩ := hy
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hR]
  apply mul_le_mul_of_nonneg_left _ hR
  calc ‖η • h + (1 - η) • p‖ ≤ ‖η • h‖ + ‖(1 - η) • p‖ := norm_add_le _ _
    _ = η * ‖h‖ + (1 - η) * ‖p‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hη.1,
          abs_of_nonneg (sub_nonneg.2 hη.2)]
    _ ≤ η * (a * (Real.sqrt 2 * C)) + (1 - η) * b :=
        add_le_add (mul_le_mul_of_nonneg_left (hidden_norm_le hw ha hb hC hh) hη.1)
          (mul_le_mul_of_nonneg_left (public_norm_le ha hb hab hp) (sub_nonneg.2 hη.2))

/-- **`lem:hard-geometry`, diameter.** `diam K_π = 2R(η a c_d + (1-η) b)`, attained on the
`z`-axis. -/
theorem lifted_diam {d : ℕ} {w : Fin d → ℝ} {a b C η R : ℝ} (hw : ∀ i, 0 ≤ w i) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hC : 0 ≤ C) (hab : a ^ 2 + b ^ 2 = 1) (hη : η ∈ Set.Icc (0:ℝ) 1) (hR : 0 ≤ R) :
    Metric.diam (liftedBody w a b C η R) = 2 * (R * (η * (a * (Real.sqrt 2 * C)) + (1 - η) * b)) := by
  set ρ₀ := R * (η * (a * (Real.sqrt 2 * C)) + (1 - η) * b) with hρ₀
  have hc : 0 ≤ a * (Real.sqrt 2 * C) := by positivity
  have hρ0 : 0 ≤ ρ₀ := by
    have := hη.1; have := sub_nonneg.2 hη.2; positivity
  have hbound : ∀ y ∈ liftedBody w a b C η R, ‖y‖ ≤ ρ₀ :=
    fun y hy => lifted_norm_le hw ha hb hC hab hη hR hy
  apply le_antisymm
  · apply Metric.diam_le_of_forall_dist_le (by linarith)
    intro y hy y' hy'
    rw [dist_eq_norm]
    linarith [norm_sub_le y y', hbound y hy, hbound y' hy']
  · -- the two points `(0,0,±ρ₀)`
    have hmem : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → mkL (fun _ => (0:ℝ)) 0 (σ * ρ₀) ∈ liftedBody w a b C η R := by
      intro σ hσ
      have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
      refine ⟨η • mkL (fun _ => (0:ℝ)) 0 (σ * (a * (Real.sqrt 2 * C)))
        + (1 - η) • mkL (fun _ => (0:ℝ)) 0 (σ * b), ⟨_, ?_, _, ?_, rfl⟩, ?_⟩
      · simp only [hiddenSummand, Set.mem_ofPred_eq, norm_sq_lifted, hor_mkL, tco_mkL, zco_mkL,
          abs_zero, mul_zero, Finset.sum_const_zero, add_zero]
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero,
          zero_add]
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), hσ2]; linarith
      · simp only [publicSummand, Set.mem_ofPred_eq, hor_mkL, tco_mkL, zco_mkL]
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero,
          Real.sqrt_zero, zero_add]
        rw [mul_pow, hσ2]; linarith
      · apply lifted_ext
        · intro i; simp
        · simp
        · simp [hρ₀]; ring
    have hbdd : Bornology.IsBounded (liftedBody w a b C η R) :=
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

/-- **`lem:hard-geometry`, curvature.** `K_π` is `1/R`-strongly convex. -/
theorem lifted_curved {d : ℕ} (hd : 0 < d) {w : Fin d → ℝ} {a b C η R : ℝ} (hw : ∀ i, 0 ≤ w i)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ^ 2 + b ^ 2 = 1) (hnorm : ∑ i, w i ^ 2 + 2 * C ^ 2 = 1)
    (hη : η ∈ Set.Icc (0:ℝ) 1) (hR : 0 < R) :
    Curved (liftedBody w a b C η R) (1 / R) := by
  have hH : Curved (hiddenSummand w a b C) 1 := by
    rw [hiddenSummand_eq_iInter hw ha hb hab hnorm]
    exact curved_iInter fun σ => closedBall_one_curved _
  have hP : Curved (publicSummand d a) 1 := by
    rw [publicSummand_eq_iInter hd ha]
    exact curved_iInter fun v => closedBall_one_curved _
  exact curved_smul hR (mix_curved hη zero_le_one hH hP)


set_option maxHeartbeats 1000000 in
/-- **`lem:sharp`, parametric form.** `K_π` is not `β`-strongly convex for any `β > 1/R`.
Proof: along `h_κ = (κ a u, 0, δ_κ) ∈ ∂H_π` and `p_κ = (0, √(b²-δ_κ²), δ_κ) ∈ ∂P_a` the necessary
support inequality (`lem:support`) at `y⋆_π` forces `βR/2 ≤ g(κ)`, where `g(κ) → 1/2` as `κ → 1`. -/
theorem lifted_not_curved {d : ℕ} (hd : 0 < d) {w u : Fin d → ℝ} {C a b η R β : ℝ}
    (h : BaseFacts w u C) (hC : 0 < C) (ha : 0 < a) (hb : 0 < b) (hab : a ^ 2 + b ^ 2 = 1)
    (hη : η ∈ Set.Icc (0:ℝ) 1) (hR : 0 < R) (hβ : 1 / R < β) :
    ¬ Curved (liftedBody w a b C η R) β := by
  intro hK
  set U := ∑ i, u i ^ 2 with hUdef
  set W := ∑ i, w i * u i with hWdef
  have hUW : U + 2 * W = 2 * C ^ 2 := by linarith [h.boundary]
  have hU : 0 ≤ U := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hW : 0 ≤ W := Finset.sum_nonneg fun i _ => mul_nonneg (h.w_nonneg i) (h.u_nonneg i)
  have hG : 0 < U + W := by nlinarith [sq_pos_of_pos hC]
  have hβpos : 0 < β := lt_trans (by positivity) hβ
  have hβR : 1 / 2 < β * R / 2 := by
    have := (div_lt_iff₀ hR).1 hβ; linarith
  let δ : ℝ → ℝ := fun κ => a * Real.sqrt ((1 - κ) * (U * (1 + κ) + 2 * W))
  let g : ℝ → ℝ := fun κ =>
    η * (U + W) / (U * (1 + κ) + 2 * W) + (1 - η) * b / (b + Real.sqrt (b ^ 2 - δ κ ^ 2))
  have hδ1 : δ 1 = 0 := by simp [δ]
  have hg1 : g 1 = 1 / 2 := by
    simp only [g, hδ1]
    rw [show b ^ 2 - (0:ℝ) ^ 2 = b ^ 2 by ring, Real.sqrt_sq hb.le]
    have h2 : U * (1 + 1) + 2 * W = 2 * (U + W) := by ring
    rw [h2]; field_simp; ring
  have hδc : ContinuousAt δ 1 := by simp only [δ]; fun_prop
  have hgc : ContinuousAt g 1 := by
    have hden1 : U * (1 + 1) + 2 * W ≠ 0 := by nlinarith
    have hden2 : b + Real.sqrt (b ^ 2 - δ 1 ^ 2) ≠ 0 := by
      rw [hδ1]; positivity
    simp only [g]
    apply ContinuousAt.add
    · exact ContinuousAt.div (by fun_prop) (by fun_prop) hden1
    · exact ContinuousAt.div (by fun_prop) (by fun_prop) hden2
  -- pick `κ < 1` close to `1`
  have hev : ∀ᶠ κ in nhdsWithin (1:ℝ) (Set.Iio 1),
      g κ < β * R / 2 ∧ δ κ < b ∧ 0 < κ ∧ κ < 1 := by
    have h1 : ∀ᶠ κ in nhds (1:ℝ), g κ < β * R / 2 :=
      hgc.eventually (gt_mem_nhds (by rw [hg1]; exact hβR))
    have h2 : ∀ᶠ κ in nhds (1:ℝ), δ κ < b :=
      hδc.eventually (gt_mem_nhds (by rw [hδ1]; exact hb))
    have h3 : ∀ᶠ κ in nhds (1:ℝ), 0 < κ := lt_mem_nhds one_pos
    filter_upwards [nhdsWithin_le_nhds h1, nhdsWithin_le_nhds h2, nhdsWithin_le_nhds h3,
      self_mem_nhdsWithin] with κ hk1 hk2 hk3 hk4
    exact ⟨hk1, hk2, hk3, hk4⟩
  obtain ⟨κ, hgκ, hδb, hκ0, hκ1⟩ := hev.exists
  have hpos : 0 < (1 - κ) * (U * (1 + κ) + 2 * W) := by
    apply mul_pos (by linarith); nlinarith
  have hδpos : 0 < δ κ := mul_pos ha (Real.sqrt_pos.2 hpos)
  have hδsq : δ κ ^ 2 = a ^ 2 * ((1 - κ) * (U * (1 + κ) + 2 * W)) := by
    simp only [δ]; rw [mul_pow, Real.sq_sqrt hpos.le]
  set s := Real.sqrt (b ^ 2 - δ κ ^ 2) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hss : s ^ 2 = b ^ 2 - δ κ ^ 2 := Real.sq_sqrt (by nlinarith)
  -- the two boundary points and their combination
  let hk : Lifted d := mkL (fun i => κ * a * u i) 0 (δ κ)
  let pk : Lifted d := mkL (fun _ => 0) s (δ κ)
  have hkH : hk ∈ hiddenSummand w a b C := by
    simp only [hiddenSummand, Set.mem_ofPred_eq, norm_sq_lifted, hk, hor_mkL, tco_mkL, zco_mkL,
      abs_zero, mul_zero, add_zero]
    have e1 : ∑ i, (κ * a * u i) ^ 2 = κ ^ 2 * a ^ 2 * U := by
      rw [hUdef, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    have e2 : ∑ i, w i * |κ * a * u i| = κ * a * W := by
      rw [hWdef, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [abs_of_nonneg (mul_nonneg (mul_nonneg hκ0.le ha.le) (h.u_nonneg i))]; ring
    rw [e1, e2, hδsq]
    nlinarith [hUW]
  have pkP : pk ∈ publicSummand d a := by
    simp only [publicSummand, Set.mem_ofPred_eq, pk, hor_mkL, tco_mkL, zco_mkL]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero,
      Real.sqrt_zero, zero_add]
    rw [hss]; linarith
  have hzk : R • (η • hk + (1 - η) • pk) ∈ liftedBody w a b C η R :=
    Set.smul_mem_smul_set ⟨hk, hkH, pk, pkP, rfl⟩
  have hsup := lifted_supports hd h ha.le hb.le hab hη hR.le (w := w) (u := u)
  have hn := liftNormal_norm h hab
  have hineq := support_inequality hβpos hK hn hsup hzk
  set ys : Lifted d := mkL (fun i => R * η * a * u i) (R * (1 - η) * b) 0
  have hdiff : ys - R • (η • hk + (1 - η) • pk) =
      mkL (fun i => R * η * a * (1 - κ) * u i) (R * (1 - η) * (b - s)) (-(R * δ κ)) := by
    apply lifted_ext
    · intro i; simp [ys, hk, pk]; ring
    · simp [ys, hk, pk]; ring
    · simp [ys, hk, pk]; ring
  rw [hdiff] at hineq
  have hinner : ⟪liftNormal u w a b,
      mkL (fun i => R * η * a * (1 - κ) * u i) (R * (1 - η) * (b - s)) (-(R * δ κ))⟫_ℝ
      = R * η * a ^ 2 * (1 - κ) * (U + W) + R * (1 - η) * b * (b - s) := by
    rw [inner_lifted]
    simp only [liftNormal, hor_mkL, tco_mkL, zco_mkL, zero_mul, add_zero]
    have : ∑ i, a * (u i + w i) * (R * η * a * (1 - κ) * u i)
        = R * η * a ^ 2 * (1 - κ) * (U + W) := by
      rw [hUdef, hWdef, ← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [this]; ring
  have hnormsq : R ^ 2 * δ κ ^ 2 ≤
      ‖(mkL (fun i => R * η * a * (1 - κ) * u i) (R * (1 - η) * (b - s)) (-(R * δ κ)) : Lifted d)‖ ^ 2 := by
    rw [norm_sq_lifted]
    simp only [hor_mkL, tco_mkL, zco_mkL]
    have h0 : 0 ≤ ∑ i, (R * η * a * (1 - κ) * u i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have h1 : 0 ≤ (R * (1 - η) * (b - s)) ^ 2 := sq_nonneg _
    have e : (-(R * δ κ)) ^ 2 = R ^ 2 * δ κ ^ 2 := by ring
    linarith
  rw [hinner] at hineq
  -- rewrite the right side as `R δ² g(κ)`
  have hden1 : 0 < U * (1 + κ) + 2 * W := by
    have e : U * (1 + κ) + 2 * W = (U + 2 * W) + U * κ := by ring
    have := mul_nonneg hU hκ0.le
    rw [e]; linarith [pow_pos hC 2]
  have hden2 : 0 < b + s := by linarith
  have hbs : (b - s) * (b + s) = δ κ ^ 2 := by linear_combination (-1 : ℝ) * hss
  have t1 : δ κ ^ 2 / (U * (1 + κ) + 2 * W) = a ^ 2 * (1 - κ) := by
    rw [hδsq]; field_simp
  have t2 : δ κ ^ 2 / (b + s) = b - s := by
    rw [← hbs]; field_simp
  have hgk : R * η * a ^ 2 * (1 - κ) * (U + W) + R * (1 - η) * b * (b - s) = R * δ κ ^ 2 * g κ := by
    calc R * η * a ^ 2 * (1 - κ) * (U + W) + R * (1 - η) * b * (b - s)
        = R * η * (U + W) * (a ^ 2 * (1 - κ)) + R * (1 - η) * b * (b - s) := by ring
      _ = R * η * (U + W) * (δ κ ^ 2 / (U * (1 + κ) + 2 * W))
            + R * (1 - η) * b * (δ κ ^ 2 / (b + s)) := by rw [t1, t2]
      _ = R * δ κ ^ 2 * g κ := by simp only [g]; rw [← hs]; ring
  rw [hgk] at hineq
  have hRδ : 0 < R * δ κ ^ 2 := by positivity
  have h1 : β / 2 * (R ^ 2 * δ κ ^ 2) ≤ R * δ κ ^ 2 * g κ :=
    le_trans (mul_le_mul_of_nonneg_left hnormsq (by positivity)) hineq
  have e1 : β * R / 2 * (R * δ κ ^ 2) = β / 2 * (R ^ 2 * δ κ ^ 2) := by ring
  have e2 : g κ * (R * δ κ ^ 2) = R * δ κ ^ 2 * g κ := by ring
  have key : β * R / 2 ≤ g κ :=
    le_of_mul_le_mul_right (by rw [e1, e2]; exact h1) hRδ
  linarith


end Lemmata.LinearOracleStronglyConvex.Proof
