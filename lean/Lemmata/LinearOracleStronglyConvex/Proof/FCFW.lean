module

public import Lemmata.LinearOracleStronglyConvex.Proof.FCFWDefs
public import Lemmata.LinearOracleStronglyConvex.Proof.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Lemmata.LinearOracleStronglyConvex.Proof.CurvedBasics
public import Lemmata.LinearOracleStronglyConvex.Proof.Geometry
public import Mathlib.Tactic

/-! `thm:fcfw`: an explicit compact convex body in `ℝ^{T+1}` (diameter `32`, largest strong
convexity constant `1/128`) on which every exact FCFW run for `f(x) = ‖x‖²/2` from an exposed
atom has error `(2T-k)/(2T³)` after `k ≤ T` steps (Appendix `app:fcfw-proof`).

Coordinates: `e_0, …, e_{T-1}` and `v = e_T`; `t = √T`, `b = 1/t²`, `d = 1/t³`, `A = 4/t`,
`B = 2/t`; `x_i = b v + d ∑_{k ≥ i} e_k`, `s_i = x_{i+1} - A e_i + B e_{i-1}`. The body is
`B(16v,16) ∩ ⋂_j B(P_j + 128 N_j, 128)` with contacts `P_0 = x_0`, `P_{i+1} = s_i` and unit
normals `N_0 = (v - (2/t) ∑ e_k)/√5`, `N_{i+1} = x_i/‖x_i‖`. -/

@[expose] public section
namespace Lemmata.LinearOracleStronglyConvex.Proof
open scoped InnerProductSpace

/-! The body of `thm:fcfw` in `ℝ^{T+1}`: coordinates `e_0, …, e_{T-1}` and `v = e_T`. -/

/-- The ambient space `ℝ^{T+1}`. -/
abbrev FE (T : ℕ) := EuclideanSpace ℝ (Fin (T+1))

/-- The index `min k T` in `Fin (T+1)`. -/
def fcIdx (T k : ℕ) : Fin (T+1) := ⟨min k T, by omega⟩

/-- Coordinate vector `e_k` (`k ≤ T`; `e_T = v`). -/
noncomputable def fcE (T k : ℕ) : FE T := EuclideanSpace.single (fcIdx T k) 1

/-- Tail vector `U_i = ∑_{i ≤ k < T} e_k`. -/
noncomputable def fcU (T i : ℕ) : FE T := ∑ k ∈ Finset.Ico i T, fcE T k

section
variable {T : ℕ}

lemma fin_cast_eq {k l : ℕ} (hk : k ≤ T) (hl : l ≤ T) :
    fcIdx T k = fcIdx T l ↔ k = l := by
  constructor
  · intro h
    have := congrArg Fin.val h
    simp only [fcIdx] at this; omega
  · rintro rfl; rfl

lemma inner_fcE {k l : ℕ} (hk : k ≤ T) (hl : l ≤ T) :
    ⟪fcE T k, fcE T l⟫_ℝ = if k = l then 1 else 0 := by
  unfold fcE
  rw [EuclideanSpace.inner_single_left, PiLp.single_apply]
  by_cases h : k = l
  · subst h; simp
  · have : ¬ (fcIdx T k = fcIdx T l) := by
      rw [fin_cast_eq hk hl]; exact h
    simp [h, this]

lemma inner_fcE_fcU {k i : ℕ} (hk : k ≤ T) :
    ⟪fcE T k, fcU T i⟫_ℝ = if i ≤ k ∧ k < T then 1 else 0 := by
  unfold fcU
  rw [inner_sum]
  rw [Finset.sum_congr rfl (fun l hl => inner_fcE (T := T) hk
    (by have := Finset.mem_Ico.1 hl; omega))]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_Ico]

lemma inner_fcU_fcE {k i : ℕ} (hk : k ≤ T) :
    ⟪fcU T i, fcE T k⟫_ℝ = if i ≤ k ∧ k < T then 1 else 0 := by
  rw [real_inner_comm]; exact inner_fcE_fcU hk

lemma inner_fcU_fcU (i j : ℕ) : ⟪fcU T i, fcU T j⟫_ℝ = (T - max i j : ℕ) := by
  rw [show fcU T i = ∑ k ∈ Finset.Ico i T, fcE T k from rfl, sum_inner]
  rw [Finset.sum_congr rfl (fun k hk => inner_fcE_fcU (T := T) (i := j)
    (by have := Finset.mem_Ico.1 hk; omega))]
  rw [Finset.sum_boole]
  congr 1
  rw [show (Finset.Ico i T).filter (fun k => j ≤ k ∧ k < T) = Finset.Ico (max i j) T by
    ext k; simp only [Finset.mem_filter, Finset.mem_Ico]; omega]
  simp

lemma inner_fcE_last_fcU (i : ℕ) : ⟪fcE T T, fcU T i⟫_ℝ = 0 := by
  rw [inner_fcE_fcU le_rfl]; simp

/-- `x_i = b v + d U_i`. -/
noncomputable def fcX (T : ℕ) (b d : ℝ) (i : ℕ) : FE T := b • fcE T T + d • fcU T i

/-- `e_{i-1}`, with `e_{-1} = 0`. -/
noncomputable def fcEp (T i : ℕ) : FE T := if 1 ≤ i then fcE T (i-1) else 0

/-- `s_i = x_{i+1} - A e_i + B e_{i-1}`. -/
noncomputable def fcS (T : ℕ) (b d A B : ℝ) (i : ℕ) : FE T :=
  fcX T b d (i+1) - A • fcE T i + B • fcEp T i

variable {b d A B : ℝ}

lemma inner_fcX_fcX {i j : ℕ} :
    ⟪fcX T b d i, fcX T b d j⟫_ℝ = b^2 + d^2 * ((T - max i j : ℕ) : ℝ) := by
  simp only [fcX, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    inner_fcE le_rfl le_rfl, inner_fcE_last_fcU, inner_fcU_fcU]
  rw [real_inner_comm (fcE T T), inner_fcE_last_fcU]; simp; ring

lemma inner_fcX_fcE {i k : ℕ} (hk : k < T) :
    ⟪fcX T b d i, fcE T k⟫_ℝ = if i ≤ k then d else 0 := by
  simp only [fcX, inner_add_left, real_inner_smul_left, inner_fcE le_rfl hk.le,
    inner_fcU_fcE hk.le]
  have : ¬ T = k := by omega
  by_cases h : i ≤ k <;> simp [this, h, hk]

lemma inner_fcX_fcEp {i k : ℕ} (hk : k < T) :
    ⟪fcX T b d i, fcEp T k⟫_ℝ = if 1 ≤ k ∧ i + 1 ≤ k then d else 0 := by
  cases k with
  | zero => simp [fcEp]
  | succ m =>
    simp only [fcEp, show 1 ≤ m + 1 by omega, ↓reduceIte, Nat.add_sub_cancel,
      inner_fcX_fcE (b := b) (d := d) (i := i) (show m < T by omega), true_and]
    by_cases h : i ≤ m
    · simp [h, show i + 1 ≤ m + 1 by omega]
    · simp [h, show ¬ i + 1 ≤ m + 1 by omega]

lemma inner_fcE_fcEp {j k : ℕ} (hj : j < T) (hk : k < T) :
    ⟪fcE T j, fcEp T k⟫_ℝ = if 1 ≤ k ∧ j + 1 = k then 1 else 0 := by
  cases k with
  | zero => simp [fcEp]
  | succ m =>
    simp only [fcEp, show 1 ≤ m + 1 by omega, ↓reduceIte, Nat.add_sub_cancel,
      inner_fcE hj.le (show m ≤ T by omega), true_and]
    by_cases h : j = m
    · simp [h]
    · simp [h]

lemma inner_fcEp_self {k : ℕ} (hk : k < T) :
    ⟪fcEp T k, fcEp T k⟫_ℝ = if 1 ≤ k then 1 else 0 := by
  unfold fcEp
  by_cases h1 : 1 ≤ k
  · simp only [h1, ite_true, inner_fcE (show k - 1 ≤ T by omega) (show k - 1 ≤ T by omega)]
  · simp [h1]

/-- `⟪x_j, s_k⟫`. -/
lemma inner_fcX_fcS {j k : ℕ} (hk : k < T) :
    ⟪fcX T b d j, fcS T b d A B k⟫_ℝ = b^2 + d^2 * ((T - max j (k+1) : ℕ) : ℝ)
      - (if j ≤ k then A * d else 0) + (if 1 ≤ k ∧ j + 1 ≤ k then B * d else 0) := by
  simp only [fcS, inner_add_right, inner_sub_right, real_inner_smul_right, inner_fcX_fcX,
    inner_fcX_fcE hk, inner_fcX_fcEp hk]
  split_ifs <;> ring

/-- `‖s_k‖²`. -/
lemma norm_fcS_sq {k : ℕ} (hk : k < T) :
    ‖fcS T b d A B k‖^2 = b^2 + d^2 * ((T - (k+1) : ℕ) : ℝ) + A^2
      + (if 1 ≤ k then B^2 else 0) := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [fcS, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, inner_fcX_fcX, inner_fcX_fcE hk,
    inner_fcX_fcEp hk, inner_fcE hk.le hk.le, inner_fcE_fcEp hk hk, inner_fcEp_self hk]
  rw [real_inner_comm (fcX T b d (k+1)) (fcE T k), real_inner_comm (fcX T b d (k+1)) (fcEp T k),
    real_inner_comm (fcE T k) (fcEp T k), inner_fcX_fcE hk, inner_fcX_fcEp hk,
    inner_fcE_fcEp hk hk]
  simp only [max_self]
  have h1 : ¬ (k + 1 ≤ k) := by omega
  have h2 : ¬ (1 ≤ k ∧ k + 1 + 1 ≤ k) := by omega
  have h3 : ¬ (1 ≤ k ∧ k + 1 = k) := by omega
  simp only [h1, h2, h3, ite_false, ite_true]
  split_ifs <;> ring

/-! ### Inner products with `v` and `U_0`. -/

lemma inner_v_fcX {i : ℕ} : ⟪fcE T T, fcX T b d i⟫_ℝ = b := by
  simp only [fcX, inner_add_right, real_inner_smul_right, inner_fcE le_rfl le_rfl,
    inner_fcE_last_fcU]; simp

lemma inner_v_fcS {k : ℕ} (hk : k < T) : ⟪fcE T T, fcS T b d A B k⟫_ℝ = b := by
  simp only [fcS, inner_add_right, inner_sub_right, real_inner_smul_right, inner_v_fcX,
    inner_fcE le_rfl hk.le]
  unfold fcEp
  have : ¬ T = k := by omega
  split_ifs with h
  · rw [inner_fcE le_rfl (by omega)]; simp [show ¬ T = k - 1 by omega]
  · simp

lemma inner_U0_fcX {i : ℕ} (_hi : i ≤ T) : ⟪fcU T 0, fcX T b d i⟫_ℝ = d * ((T - i : ℕ) : ℝ) := by
  simp only [fcX, inner_add_right, real_inner_smul_right, inner_fcU_fcU]
  rw [real_inner_comm, inner_fcE_last_fcU]; simp

lemma inner_U0_fcS {k : ℕ} (hk : k < T) :
    ⟪fcU T 0, fcS T b d A B k⟫_ℝ = d * ((T - (k+1) : ℕ) : ℝ) - A + (if 1 ≤ k then B else 0) := by
  simp only [fcS, inner_add_right, inner_sub_right, real_inner_smul_right, inner_U0_fcX hk,
    inner_fcU_fcE hk.le]
  simp only [zero_le, hk, and_self, ↓reduceIte, mul_one]
  unfold fcEp
  split_ifs with h
  · rw [inner_fcU_fcE (by omega)]; simp [show k - 1 < T by omega]
  · simp

lemma inner_U0_U0 : ⟪fcU T 0, fcU T 0⟫_ℝ = T := by rw [inner_fcU_fcU]; simp

/-! ### The scales `b = 1/T`, `d = T^{-3/2}`, `A = 4/√T`, `B = 2/√T` (with `t = √T`). -/

/-- `t = √T`. -/
noncomputable def fcT (T : ℕ) : ℝ := Real.sqrt T

lemma fcT_pos (hT : 1 ≤ T) : 0 < fcT T := Real.sqrt_pos.2 (by exact_mod_cast hT)
lemma fcT_one (hT : 1 ≤ T) : 1 ≤ fcT T := by
  unfold fcT; rw [show (1:ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by exact_mod_cast hT)
lemma fcT_sq : fcT T ^ 2 = T := Real.sq_sqrt (Nat.cast_nonneg _)

/-- The point `x_i` of the slow trajectory. -/
noncomputable def fcx (T i : ℕ) : FE T := fcX T (1 / fcT T ^ 2) (1 / fcT T ^ 3) i
/-- The atom `s_i`. -/
noncomputable def fcs (T i : ℕ) : FE T :=
  fcS T (1 / fcT T ^ 2) (1 / fcT T ^ 3) (4 / fcT T) (2 / fcT T) i
/-- `m = v - (2/t) U_0`, `√5` times the normal exposing `x_0`. -/
noncomputable def fcm (T : ℕ) : FE T := fcE T T - (2 / fcT T) • fcU T 0

end

section bounds
variable {T : ℕ}

lemma cast_sub_le (T k : ℕ) : ((T - k : ℕ) : ℝ) ≤ T := by exact_mod_cast Nat.sub_le T k

lemma norm_fcx_sq {i : ℕ} (_hi : i ≤ T) :
    ‖fcx T i‖^2 = 1 / fcT T ^ 4 + ((T - i : ℕ) : ℝ) / fcT T ^ 6 := by
  rw [← real_inner_self_eq_norm_sq, fcx, inner_fcX_fcX]; simp only [max_self]; ring

lemma norm_fcx_sq_le (hT : 1 ≤ T) {i : ℕ} (hi : i ≤ T) : ‖fcx T i‖^2 ≤ 2 / fcT T ^ 4 := by
  have ht := fcT_pos hT
  rw [norm_fcx_sq hi]
  have h1 : ((T - i : ℕ) : ℝ) / fcT T ^ 6 ≤ 1 / fcT T ^ 4 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have := cast_sub_le T i; rw [← fcT_sq (T := T)] at this
    nlinarith [pow_pos ht 4]
  have e : (2:ℝ) / fcT T ^ 4 = 1 / fcT T ^ 4 + 1 / fcT T ^ 4 := by ring
  linarith

lemma norm_fcx_sq_ge (hT : 1 ≤ T) {i : ℕ} (hi : i ≤ T) : 1 / fcT T ^ 4 ≤ ‖fcx T i‖^2 := by
  have ht := fcT_pos hT
  rw [norm_fcx_sq hi]
  have : 0 ≤ ((T - i : ℕ) : ℝ) / fcT T ^ 6 := by positivity
  linarith

lemma norm_fcx_le (hT : 1 ≤ T) {i : ℕ} (hi : i ≤ T) : ‖fcx T i‖ ≤ 2 / fcT T ^ 2 := by
  have ht := fcT_pos hT
  have h := norm_fcx_sq_le hT hi
  have h2 : ‖fcx T i‖^2 ≤ (2 / fcT T ^ 2)^2 := by
    refine h.trans ?_
    rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [pow_pos ht 4]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h2

lemma norm_fcx_pos (hT : 1 ≤ T) {i : ℕ} (hi : i ≤ T) : 0 < ‖fcx T i‖ := by
  have ht := fcT_pos hT
  have h := norm_fcx_sq_ge hT hi
  have : 0 < ‖fcx T i‖^2 := lt_of_lt_of_le (by positivity) h
  rcases (norm_nonneg (fcx T i)).lt_or_eq with h' | h'
  · exact h'
  · rw [← h'] at this; simp at this

lemma norm_fcs_sq_le (hT : 1 ≤ T) {k : ℕ} (hk : k < T) : ‖fcs T k‖^2 ≤ 22 / fcT T ^ 2 := by
  have ht := fcT_pos hT
  have ht1 := fcT_one hT
  rw [fcs, norm_fcS_sq hk]
  have hc := cast_sub_le T (k+1); rw [← fcT_sq (T := T)] at hc
  have h1 : (1 / fcT T ^ 3)^2 * ((T - (k+1) : ℕ) : ℝ) ≤ 1 / fcT T ^ 2 := by
    rw [div_pow, one_pow, ← pow_mul, div_mul_eq_mul_div, one_mul,
      div_le_div_iff₀ (by positivity) (by positivity)]
    calc ((T - (k+1) : ℕ) : ℝ) * fcT T ^ 2 ≤ fcT T ^ 2 * fcT T ^ 2 :=
          mul_le_mul_of_nonneg_right hc (by positivity)
      _ = fcT T ^ 4 := by ring
      _ ≤ fcT T ^ (3 * 2) := pow_le_pow_right₀ ht1 (by norm_num)
      _ = 1 * fcT T ^ (3 * 2) := by ring
  have h2 : (1 / fcT T ^ 2)^2 ≤ 1 / fcT T ^ 2 := by
    rw [div_pow, one_pow, ← pow_mul, div_le_div_iff₀ (by positivity) (by positivity),
      one_mul, one_mul]
    exact pow_le_pow_right₀ ht1 (by norm_num)
  have h3 : (if 1 ≤ k then (2 / fcT T)^2 else 0) ≤ 4 / fcT T ^ 2 := by
    split_ifs
    · rw [div_pow]; norm_num
    · positivity
  have h4 : (4 / fcT T)^2 = 16 / fcT T ^ 2 := by rw [div_pow]; norm_num
  rw [h4]
  have : 22 / fcT T ^ 2 = 1 / fcT T ^ 2 + 1 / fcT T ^ 2 + 16 / fcT T ^ 2 + 4 / fcT T ^ 2 := by
    ring
  rw [this]; linarith

lemma norm_fcx0_sq (hT : 1 ≤ T) : ‖fcx T 0‖^2 = 2 / fcT T ^ 4 := by
  have ht := fcT_pos hT
  rw [norm_fcx_sq (Nat.zero_le _), Nat.sub_zero, ← fcT_sq]; field_simp; ring

lemma norm_fcx0_sq_le (hT : 1 ≤ T) : ‖fcx T 0‖^2 ≤ 22 / fcT T ^ 2 := by
  have ht := fcT_pos hT
  have ht1 := fcT_one hT
  rw [norm_fcx0_sq hT, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [pow_le_pow_left₀ (by linarith) ht1 2, pow_pos ht 2, pow_pos ht 4]

/-! ### Margins `⟪x_i, z - s_i⟫` at the contact `s_i`. -/

lemma inner_fcx_fcs {i k : ℕ} (hk : k < T) :
    ⟪fcx T i, fcs T k⟫_ℝ = 1 / fcT T ^ 4 + ((T - max i (k+1) : ℕ) : ℝ) / fcT T ^ 6
      - (if i ≤ k then 4 / fcT T ^ 4 else 0)
      + (if 1 ≤ k ∧ i + 1 ≤ k then 2 / fcT T ^ 4 else 0) := by
  have ht : fcT T ≠ 0 := by
    intro h; rw [fcT, Real.sqrt_eq_zero (Nat.cast_nonneg _)] at h
    have : T = 0 := by exact_mod_cast h
    omega
  rw [fcx, fcs, inner_fcX_fcS hk]
  split_ifs <;> field_simp

lemma inner_fcx_fcx {i j : ℕ} :
    ⟪fcx T i, fcx T j⟫_ℝ = 1 / fcT T ^ 4 + ((T - max i j : ℕ) : ℝ) / fcT T ^ 6 := by
  unfold fcx; rw [inner_fcX_fcX]; ring

lemma fcT_ne (hT : 1 ≤ T) : fcT T ≠ 0 := (fcT_pos hT).ne'

lemma margin_fcx0_eq (_hT : 1 ≤ T) {i : ℕ} (hi : i < T) :
    ⟪fcx T i, fcx T 0 - fcs T i⟫_ℝ = 1 / fcT T ^ 6 + 4 / fcT T ^ 4 := by
  rw [inner_sub_right, inner_fcx_fcx, inner_fcx_fcs hi]
  simp only [le_refl, ↓reduceIte, show ¬ (1 ≤ i ∧ i + 1 ≤ i) by omega, Nat.zero_le,
    max_eq_left, max_eq_right (Nat.le_succ i)]
  have : ((T - i : ℕ) : ℝ) = ((T - (i+1) : ℕ) : ℝ) + 1 := by
    rw [show T - i = (T - (i+1)) + 1 by omega]; push_cast; ring
  rw [this]; ring

lemma margin_lt_eq (_hT : 1 ≤ T) {i k : ℕ} (hk : k < i) (hi : i < T) :
    ⟪fcx T i, fcs T k - fcs T i⟫_ℝ = 1 / fcT T ^ 6 + 4 / fcT T ^ 4 := by
  rw [inner_sub_right, inner_fcx_fcs (by omega), inner_fcx_fcs hi]
  simp only [le_refl, ↓reduceIte, show ¬ (1 ≤ i ∧ i + 1 ≤ i) by omega,
    show ¬ i ≤ k by omega, show ¬ (1 ≤ k ∧ i + 1 ≤ k) by omega,
    max_eq_left (show k + 1 ≤ i by omega), max_eq_right (Nat.le_succ i)]
  have : ((T - i : ℕ) : ℝ) = ((T - (i+1) : ℕ) : ℝ) + 1 := by
    rw [show T - i = (T - (i+1)) + 1 by omega]; push_cast; ring
  rw [this]; ring

lemma margin_gt_eq (_hT : 1 ≤ T) {i k : ℕ} (hk : i < k) (hkT : k < T) :
    ⟪fcx T i, fcs T k - fcs T i⟫_ℝ = 2 / fcT T ^ 4 - ((k - i : ℕ) : ℝ) / fcT T ^ 6 := by
  rw [inner_sub_right, inner_fcx_fcs hkT, inner_fcx_fcs (by omega)]
  have c1 : i ≤ k := by omega
  have c2 : (1 ≤ k ∧ i + 1 ≤ k) := by omega
  have c3 : ¬ (1 ≤ i ∧ i + 1 ≤ i) := by omega
  rw [ite_eq_left c1, ite_eq_left c2, ite_eq_right c3, ite_eq_left le_rfl, max_eq_right (show i ≤ k + 1 by omega),
    max_eq_right (Nat.le_succ i)]
  have hc : ((T - (i+1) : ℕ) : ℝ) = ((T - (k+1) : ℕ) : ℝ) + ((k - i : ℕ) : ℝ) := by
    rw [← Nat.cast_add]; congr 1; omega
  rw [hc]; ring

lemma margin_zero_eq (_hT : 1 ≤ T) {i : ℕ} (hi : i < T) :
    ⟪fcx T i, 0 - fcs T i⟫_ℝ = 3 / fcT T ^ 4 - ((T - (i+1) : ℕ) : ℝ) / fcT T ^ 6 := by
  rw [inner_sub_right, inner_zero_right, inner_fcx_fcs hi]
  simp only [le_refl, ↓reduceIte, show ¬ (1 ≤ i ∧ i + 1 ≤ i) by omega,
    max_eq_right (Nat.le_succ i)]
  ring

lemma small_over_six (hT : 1 ≤ T) {m : ℕ} (hm : m ≤ T) :
    (m : ℝ) / fcT T ^ 6 ≤ 1 / fcT T ^ 4 := by
  have ht := fcT_pos hT
  have hc : (m : ℝ) ≤ fcT T ^ 2 := by rw [fcT_sq]; exact_mod_cast hm
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc (m : ℝ) * fcT T ^ 4 ≤ fcT T ^ 2 * fcT T ^ 4 :=
        mul_le_mul_of_nonneg_right hc (by positivity)
    _ = 1 * fcT T ^ 6 := by ring

/-- All margins at a contact `s_i` are at least `1/t⁴`. -/
lemma margin_fcx0 (hT : 1 ≤ T) {i : ℕ} (hi : i < T) :
    1 / fcT T ^ 4 ≤ ⟪fcx T i, fcx T 0 - fcs T i⟫_ℝ := by
  have ht := fcT_pos hT
  rw [margin_fcx0_eq hT hi]
  have : 0 ≤ 1 / fcT T ^ 6 := by positivity
  have h4 : 0 < 1 / fcT T ^ 4 := by positivity
  have e : (4:ℝ) / fcT T ^ 4 = 4 * (1 / fcT T ^ 4) := by ring
  linarith

lemma margin_lt (hT : 1 ≤ T) {i k : ℕ} (hk : k < i) (hi : i < T) :
    1 / fcT T ^ 4 ≤ ⟪fcx T i, fcs T k - fcs T i⟫_ℝ := by
  rw [margin_lt_eq hT hk hi, ← margin_fcx0_eq hT hi]; exact margin_fcx0 hT hi

lemma margin_gt (hT : 1 ≤ T) {i k : ℕ} (hk : i < k) (hkT : k < T) :
    1 / fcT T ^ 4 ≤ ⟪fcx T i, fcs T k - fcs T i⟫_ℝ := by
  rw [margin_gt_eq hT hk hkT]
  have h6 := small_over_six hT (show k - i ≤ T by omega)
  have e : (2:ℝ) / fcT T ^ 4 = 1 / fcT T ^ 4 + 1 / fcT T ^ 4 := by ring
  linarith

lemma margin_zero (hT : 1 ≤ T) {i : ℕ} (hi : i < T) :
    2 / fcT T ^ 4 ≤ ⟪fcx T i, 0 - fcs T i⟫_ℝ := by
  rw [margin_zero_eq hT hi]
  have h6 := small_over_six hT (show T - (i+1) ≤ T by omega)
  have e : (3:ℝ) / fcT T ^ 4 = 2 / fcT T ^ 4 + 1 / fcT T ^ 4 := by ring
  linarith

end bounds

section body
variable {T : ℕ}

/-! ### The normal `m = v - (2/t) U_0` at `x_0`. -/

lemma inner_fcm_v (_hT : 1 ≤ T) : ⟪fcm T, fcE T T⟫_ℝ = 1 := by
  unfold fcm
  rw [inner_sub_left, real_inner_smul_left, inner_fcE le_rfl le_rfl, inner_fcU_fcE le_rfl]; simp

lemma inner_fcm_self (hT : 1 ≤ T) : ⟪fcm T, fcm T⟫_ℝ = 5 := by
  have ht := fcT_pos hT
  unfold fcm
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    inner_fcE le_rfl le_rfl, inner_fcE_last_fcU, inner_U0_U0]
  rw [real_inner_comm, inner_fcE_last_fcU, ← fcT_sq (T := T)]
  simp only [ite_true]
  field_simp; ring

lemma norm_fcm (hT : 1 ≤ T) : ‖fcm T‖ = Real.sqrt 5 := by
  rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, inner_fcm_self hT]

lemma inner_fcm_fcx (hT : 1 ≤ T) {i : ℕ} (hi : i ≤ T) :
    ⟪fcm T, fcx T i⟫_ℝ = 1 / fcT T ^ 2 - 2 * ((T - i : ℕ) : ℝ) / fcT T ^ 4 := by
  have ht := fcT_pos hT
  unfold fcm fcx
  rw [inner_sub_left, real_inner_smul_left, inner_v_fcX, inner_U0_fcX hi]
  field_simp

lemma inner_fcm_fcs (hT : 1 ≤ T) {k : ℕ} (hk : k < T) :
    ⟪fcm T, fcs T k⟫_ℝ = 1 / fcT T ^ 2 - 2 * ((T - (k+1) : ℕ) : ℝ) / fcT T ^ 4
      + 8 / fcT T ^ 2 - (if 1 ≤ k then 4 / fcT T ^ 2 else 0) := by
  have ht := fcT_pos hT
  unfold fcm fcs
  rw [inner_sub_left, real_inner_smul_left, inner_v_fcS hk, inner_U0_fcS hk]
  split_ifs <;> field_simp <;> ring

lemma margin_m_fcs (hT : 1 ≤ T) {k : ℕ} (hk : k < T) :
    4 / fcT T ^ 2 ≤ ⟪fcm T, fcs T k - fcx T 0⟫_ℝ := by
  have ht := fcT_pos hT
  rw [inner_sub_right, inner_fcm_fcs hT hk, inner_fcm_fcx hT (Nat.zero_le _), Nat.sub_zero]
  have hc := cast_sub_le T (k+1)
  have hT' : (T : ℝ) = fcT T ^ 2 := fcT_sq.symm
  have h1 : 2 * ((T - (k+1) : ℕ) : ℝ) / fcT T ^ 4 ≤ 2 / fcT T ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : ((T - (k+1) : ℕ) : ℝ) ≤ fcT T ^ 2 := hT' ▸ hc
    nlinarith [pow_pos ht 2, pow_pos ht 4]
  have h2 : 2 * (T : ℝ) / fcT T ^ 4 = 2 / fcT T ^ 2 := by rw [hT']; field_simp
  have h3 : (if 1 ≤ k then 4 / fcT T ^ 2 else 0) ≤ 4 / fcT T ^ 2 := by
    split_ifs <;> [exact le_rfl; positivity]
  have e : (8:ℝ) / fcT T ^ 2 = 4 / fcT T ^ 2 + 2 / fcT T ^ 2 + 2 / fcT T ^ 2 := by ring
  have e2 : (4:ℝ) / fcT T ^ 2 = 2 * (2 / fcT T ^ 2) := by ring
  linarith

lemma margin_m_zero (hT : 1 ≤ T) : ⟪fcm T, 0 - fcx T 0⟫_ℝ = 1 / fcT T ^ 2 := by
  have ht := fcT_pos hT
  rw [inner_sub_right, inner_zero_right, inner_fcm_fcx hT (Nat.zero_le _), Nat.sub_zero,
    ← fcT_sq (T := T)]
  field_simp; ring

/-! ### Contacts, normals and the body. -/

/-- Contact points: `P_0 = x_0`, `P_{i+1} = s_i`. -/
noncomputable def fcP (T : ℕ) : ℕ → FE T
  | 0 => fcx T 0
  | i+1 => fcs T i

/-- Unit normals: `N_0 = m/√5`, `N_{i+1} = x_i/‖x_i‖`. -/
noncomputable def fcN (T : ℕ) : ℕ → FE T
  | 0 => (1 / Real.sqrt 5) • fcm T
  | i+1 => ‖fcx T i‖⁻¹ • fcx T i

/-- The body `S = B(16v,16) ∩ ⋂_j B(P_j + 128 N_j, 128)` of `thm:fcfw`. -/
noncomputable def fcBody (T : ℕ) : Set (FE T) :=
  Metric.closedBall ((16:ℝ) • fcE T T) 16 ∩
    ⋂ j : Fin (T+1), Metric.closedBall (fcP T j + (128:ℝ) • fcN T j) 128

lemma norm_fcN (hT : 1 ≤ T) {j : ℕ} (hj : j ≤ T) : ‖fcN T j‖ = 1 := by
  cases j with
  | zero =>
    simp only [fcN]; rw [norm_smul, norm_fcm hT, Real.norm_eq_abs,
      abs_of_pos (by positivity)]; field_simp
  | succ i =>
    simp only [fcN]; rw [norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_fcx_pos hT (by omega)).ne']

/-- Ball criterion: for a unit `n`, `z ∈ B(p + 128 n, 128) ↔ ‖z-p‖² ≤ 256 ⟪n, z-p⟫`. -/
lemma mem_ball128 {p n z : FE T} (hn : ‖n‖ = 1) :
    z ∈ Metric.closedBall (p + (128:ℝ) • n) 128 ↔ ‖z - p‖^2 ≤ 256 * ⟪n, z - p⟫_ℝ := by
  rw [Metric.mem_closedBall, dist_eq_norm]
  have e : ‖z - (p + (128:ℝ) • n)‖^2 = ‖z - p‖^2 - 256 * ⟪n, z - p⟫_ℝ + 128^2 := by
    rw [show z - (p + (128:ℝ) • n) = (z - p) - (128:ℝ) • n by abel, norm_sub_sq_real,
      norm_smul, real_inner_smul_right, hn, real_inner_comm]; norm_num; ring
  constructor
  · intro h
    have : ‖z - (p + (128:ℝ) • n)‖^2 ≤ 128^2 :=
      pow_le_pow_left₀ (norm_nonneg _) h 2
    linarith
  · intro h
    have : ‖z - (p + (128:ℝ) • n)‖^2 ≤ 128^2 := by linarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) two_ne_zero).1 this

lemma mem_ball128_open {p n z : FE T} (hn : ‖n‖ = 1) :
    z ∈ Metric.ball (p + (128:ℝ) • n) 128 ↔ ‖z - p‖^2 < 256 * ⟪n, z - p⟫_ℝ := by
  rw [Metric.mem_ball, dist_eq_norm]
  have e : ‖z - (p + (128:ℝ) • n)‖^2 = ‖z - p‖^2 - 256 * ⟪n, z - p⟫_ℝ + 128^2 := by
    rw [show z - (p + (128:ℝ) • n) = (z - p) - (128:ℝ) • n by abel, norm_sub_sq_real,
      norm_smul, real_inner_smul_right, hn, real_inner_comm]; norm_num; ring
  constructor
  · intro h
    have : ‖z - (p + (128:ℝ) • n)‖^2 < 128^2 :=
      pow_lt_pow_left₀ h (norm_nonneg _) two_ne_zero
    linarith
  · intro h
    have : ‖z - (p + (128:ℝ) • n)‖^2 < 128^2 := by linarith
    exact (pow_lt_pow_iff_left₀ (norm_nonneg _) (by norm_num) two_ne_zero).1 this

lemma norm_sub_sq_le_two (a c : FE T) : ‖a - c‖^2 ≤ 2 * ‖a‖^2 + 2 * ‖c‖^2 := by
  have h := norm_sub_le a c
  nlinarith [norm_nonneg a, norm_nonneg c, norm_nonneg (a - c), sq_nonneg (‖a‖ - ‖c‖)]

/-- Strict test at a contact `s_i` for points with `‖z‖² ≤ 22/t²` and margin `≥ 1/t⁴`. -/
lemma test_s (hT : 1 ≤ T) {i : ℕ} (hi : i < T) {z : FE T} (hz : ‖z‖^2 ≤ 22 / fcT T ^ 2)
    (hm : 1 / fcT T ^ 4 ≤ ⟪fcx T i, z - fcs T i⟫_ℝ) :
    ‖z - fcs T i‖^2 < 256 * ⟪fcN T (i+1), z - fcs T i⟫_ℝ := by
  have ht := fcT_pos hT
  simp only [fcN]
  rw [real_inner_smul_left]
  have hx := norm_fcx_pos hT hi.le
  have hxle := norm_fcx_le hT hi.le
  have h1 : ‖z - fcs T i‖^2 ≤ 88 / fcT T ^ 2 := by
    have := norm_sub_sq_le_two z (fcs T i)
    have := norm_fcs_sq_le hT hi
    have e : (88:ℝ) / fcT T ^ 2 = 2 * (22 / fcT T ^ 2) + 2 * (22 / fcT T ^ 2) := by ring
    linarith
  have key : 128 / fcT T ^ 2 * ‖fcx T i‖ ≤ 256 * ⟪fcx T i, z - fcs T i⟫_ℝ := by
    calc 128 / fcT T ^ 2 * ‖fcx T i‖ ≤ 128 / fcT T ^ 2 * (2 / fcT T ^ 2) :=
          mul_le_mul_of_nonneg_left hxle (by positivity)
      _ = 256 * (1 / fcT T ^ 4) := by ring
      _ ≤ 256 * ⟪fcx T i, z - fcs T i⟫_ℝ := by linarith
  have h2 : 128 / fcT T ^ 2 ≤ 256 * (‖fcx T i‖⁻¹ * ⟪fcx T i, z - fcs T i⟫_ℝ) := by
    rw [show 256 * (‖fcx T i‖⁻¹ * ⟪fcx T i, z - fcs T i⟫_ℝ)
        = (256 * ⟪fcx T i, z - fcs T i⟫_ℝ) / ‖fcx T i‖ by field_simp,
      le_div_iff₀ hx]
    exact key
  have h3 : 88 / fcT T ^ 2 < 128 / fcT T ^ 2 := by
    apply div_lt_div_of_pos_right (by norm_num) (by positivity)
  linarith

end body


section tests
variable {T : ℕ}

lemma sqrt5_le : Real.sqrt 5 ≤ 9 / 4 := by
  rw [show (9/4:ℝ) = Real.sqrt ((9/4)^2) by rw [Real.sqrt_sq]; norm_num]
  exact Real.sqrt_le_sqrt (by norm_num)

lemma sqrt5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.2 (by norm_num)

/-- Strict test at the contact `x_0` (normal `m/√5`). -/
lemma test_m (hT : 1 ≤ T) {z : FE T} (hz : ‖z‖^2 ≤ 22 / fcT T ^ 2)
    (hm : 1 / fcT T ^ 2 ≤ ⟪fcm T, z - fcx T 0⟫_ℝ) :
    ‖z - fcx T 0‖^2 < 256 * ⟪fcN T 0, z - fcx T 0⟫_ℝ := by
  have ht := fcT_pos hT
  simp only [fcN]
  rw [real_inner_smul_left]
  have h1 : ‖z - fcx T 0‖^2 ≤ 88 / fcT T ^ 2 := by
    have := norm_sub_sq_le_two z (fcx T 0)
    have := norm_fcx0_sq_le hT
    have e : (88:ℝ) / fcT T ^ 2 = 2 * (22 / fcT T ^ 2) + 2 * (22 / fcT T ^ 2) := by ring
    linarith
  have h5 := sqrt5_le
  have h5p := sqrt5_pos
  have key : 100 / fcT T ^ 2 * Real.sqrt 5 ≤ 256 * ⟪fcm T, z - fcx T 0⟫_ℝ := by
    calc 100 / fcT T ^ 2 * Real.sqrt 5 ≤ 100 / fcT T ^ 2 * (9/4) :=
          mul_le_mul_of_nonneg_left h5 (by positivity)
      _ ≤ 256 * (1 / fcT T ^ 2) := by
          rw [div_mul_eq_mul_div, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [pow_pos ht 2]
      _ ≤ 256 * ⟪fcm T, z - fcx T 0⟫_ℝ := by linarith
  have h2 : 100 / fcT T ^ 2 ≤ 256 * (1 / Real.sqrt 5 * ⟪fcm T, z - fcx T 0⟫_ℝ) := by
    rw [show 256 * (1 / Real.sqrt 5 * ⟪fcm T, z - fcx T 0⟫_ℝ)
        = (256 * ⟪fcm T, z - fcx T 0⟫_ℝ) / Real.sqrt 5 by field_simp,
      le_div_iff₀ h5p]
    exact key
  have h3 : 88 / fcT T ^ 2 < 100 / fcT T ^ 2 :=
    div_lt_div_of_pos_right (by norm_num) (by positivity)
  linarith

lemma inner_fcx_fcs_self (hT : 1 ≤ T) {i : ℕ} (hi : i < T) :
    ⟪fcx T i, fcs T i⟫_ℝ ≤ 0 := by
  have h := margin_zero hT hi
  rw [inner_sub_right, inner_zero_right] at h
  have ht := fcT_pos hT
  have : 0 < 2 / fcT T ^ 4 := by positivity
  linarith

lemma norm_cv_sub_sq (z : FE T) (c : ℝ) :
    ‖c • fcE T T - z‖^2 = c^2 - 2 * c * ⟪fcE T T, z⟫_ℝ + ‖z‖^2 := by
  rw [norm_sub_sq_real, norm_smul, real_inner_smul_left, Real.norm_eq_abs, mul_pow, sq_abs]
  have : ‖fcE T T‖ = 1 := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, inner_fcE le_rfl le_rfl]
    simp
  rw [this]; ring

/-- Test for `z = c v`, `1 ≤ c ≤ 32`, at a contact `s_i`. -/
lemma test_s_far (hT : 1 ≤ T) {i : ℕ} (hi : i < T) {c : ℝ} (hc1 : 1 ≤ c) (hc2 : c ≤ 32) :
    ‖c • fcE T T - fcs T i‖^2 < 256 * ⟪fcN T (i+1), c • fcE T T - fcs T i⟫_ℝ := by
  have ht := fcT_pos hT
  have ht1 := fcT_one hT
  simp only [fcN]
  rw [real_inner_smul_left]
  have hx := norm_fcx_pos hT hi.le
  have hxle := norm_fcx_le hT hi.le
  have hvs : ⟪fcE T T, fcs T i⟫_ℝ = 1 / fcT T ^ 2 := by unfold fcs; rw [inner_v_fcS hi]
  have h1 : ‖c • fcE T T - fcs T i‖^2 ≤ c^2 + 22 := by
    rw [norm_cv_sub_sq, hvs]
    have := norm_fcs_sq_le hT hi
    have h22 : 22 / fcT T ^ 2 ≤ 22 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith [pow_le_pow_left₀ (by linarith) ht1 2]
    have : 0 ≤ 2 * c * (1 / fcT T ^ 2) := by positivity
    linarith
  have hm : c / fcT T ^ 2 ≤ ⟪fcx T i, c • fcE T T - fcs T i⟫_ℝ := by
    rw [inner_sub_right, real_inner_smul_right, real_inner_comm, ]
    have hxv : ⟪fcE T T, fcx T i⟫_ℝ = 1 / fcT T ^ 2 := by unfold fcx; rw [inner_v_fcX]
    rw [hxv]
    have := inner_fcx_fcs_self hT hi
    have e : c / fcT T ^ 2 = c * (1 / fcT T ^ 2) := by ring
    linarith
  have key : 128 * c * ‖fcx T i‖ ≤ 256 * ⟪fcx T i, c • fcE T T - fcs T i⟫_ℝ := by
    calc 128 * c * ‖fcx T i‖ ≤ 128 * c * (2 / fcT T ^ 2) :=
          mul_le_mul_of_nonneg_left hxle (by positivity)
      _ = 256 * (c / fcT T ^ 2) := by ring
      _ ≤ _ := by linarith
  have h2 : 128 * c ≤ 256 * (‖fcx T i‖⁻¹ * ⟪fcx T i, c • fcE T T - fcs T i⟫_ℝ) := by
    rw [show 256 * (‖fcx T i‖⁻¹ * ⟪fcx T i, c • fcE T T - fcs T i⟫_ℝ)
        = (256 * ⟪fcx T i, c • fcE T T - fcs T i⟫_ℝ) / ‖fcx T i‖ by field_simp,
      le_div_iff₀ hx]
    exact key
  nlinarith

/-- Test for `z = c v`, `1 ≤ c ≤ 32`, at the contact `x_0`. -/
lemma test_m_far (hT : 1 ≤ T) {c : ℝ} (hc1 : 1 ≤ c) (hc2 : c ≤ 32) :
    ‖c • fcE T T - fcx T 0‖^2 < 256 * ⟪fcN T 0, c • fcE T T - fcx T 0⟫_ℝ := by
  have ht := fcT_pos hT
  have ht1 := fcT_one hT
  simp only [fcN]
  rw [real_inner_smul_left]
  have hvx : ⟪fcE T T, fcx T 0⟫_ℝ = 1 / fcT T ^ 2 := by unfold fcx; rw [inner_v_fcX]
  have h1 : ‖c • fcE T T - fcx T 0‖^2 ≤ c^2 + 2 := by
    rw [norm_cv_sub_sq, hvx, norm_fcx0_sq hT]
    have h2 : 2 / fcT T ^ 4 ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith [pow_le_pow_left₀ (by linarith) ht1 4]
    have : 0 ≤ 2 * c * (1 / fcT T ^ 2) := by positivity
    linarith
  have hm : c ≤ ⟪fcm T, c • fcE T T - fcx T 0⟫_ℝ := by
    rw [inner_sub_right, real_inner_smul_right, inner_fcm_v hT]
    have := margin_m_zero hT
    rw [inner_sub_right, inner_zero_right] at this
    have : 0 < 1 / fcT T ^ 2 := by positivity
    linarith
  have h5 := sqrt5_le
  have h5p := sqrt5_pos
  have key : 100 * c * Real.sqrt 5 ≤ 256 * ⟪fcm T, c • fcE T T - fcx T 0⟫_ℝ := by
    calc 100 * c * Real.sqrt 5 ≤ 100 * c * (9/4) := mul_le_mul_of_nonneg_left h5 (by positivity)
      _ ≤ 256 * c := by nlinarith
      _ ≤ _ := by linarith
  have h2 : 100 * c ≤ 256 * (1 / Real.sqrt 5 * ⟪fcm T, c • fcE T T - fcx T 0⟫_ℝ) := by
    rw [show 256 * (1 / Real.sqrt 5 * ⟪fcm T, c • fcE T T - fcx T 0⟫_ℝ)
        = (256 * ⟪fcm T, c • fcE T T - fcx T 0⟫_ℝ) / Real.sqrt 5 by field_simp,
      le_div_iff₀ h5p]
    exact key
  nlinarith

/-- Outer ball: `z ∈ B(16v, 16) ↔ ‖z‖² ≤ 32 ⟪v, z⟫`. -/
lemma mem_outer {z : FE T} :
    z ∈ Metric.closedBall ((16:ℝ) • fcE T T) 16 ↔ ‖z‖^2 ≤ 32 * ⟪fcE T T, z⟫_ℝ := by
  rw [Metric.mem_closedBall, dist_eq_norm, ← norm_neg, neg_sub]
  have e := norm_cv_sub_sq z 16
  constructor
  · intro h
    have := pow_le_pow_left₀ (norm_nonneg _) h 2
    linarith
  · intro h
    have : ‖(16:ℝ) • fcE T T - z‖^2 ≤ 16^2 := by linarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) two_ne_zero).1 this

lemma mem_outer_open {z : FE T} :
    z ∈ Metric.ball ((16:ℝ) • fcE T T) 16 ↔ ‖z‖^2 < 32 * ⟪fcE T T, z⟫_ℝ := by
  rw [Metric.mem_ball, dist_eq_norm, ← norm_neg, neg_sub]
  have e := norm_cv_sub_sq z 16
  constructor
  · intro h
    have := pow_lt_pow_left₀ h (norm_nonneg _) two_ne_zero
    linarith
  · intro h
    have : ‖(16:ℝ) • fcE T T - z‖^2 < 16^2 := by linarith
    exact (pow_lt_pow_iff_left₀ (norm_nonneg _) (by norm_num) two_ne_zero).1 this

lemma outer_fcP (hT : 1 ≤ T) {k : ℕ} (hk : k ≤ T) :
    ‖fcP T k‖^2 < 32 * ⟪fcE T T, fcP T k⟫_ℝ := by
  have ht := fcT_pos hT
  have ht1 := fcT_one hT
  cases k with
  | zero =>
    simp only [fcP]
    have hvx : ⟪fcE T T, fcx T 0⟫_ℝ = 1 / fcT T ^ 2 := by unfold fcx; rw [inner_v_fcX]
    rw [hvx]; have := norm_fcx0_sq_le hT
    have : 22 / fcT T ^ 2 < 32 * (1 / fcT T ^ 2) := by
      rw [mul_one_div]; exact div_lt_div_of_pos_right (by norm_num) (by positivity)
    linarith
  | succ i =>
    simp only [fcP]
    have hvs : ⟪fcE T T, fcs T i⟫_ℝ = 1 / fcT T ^ 2 := by
      unfold fcs; rw [inner_v_fcS (by omega)]
    rw [hvs]; have := norm_fcs_sq_le hT (show i < T by omega)
    have : 22 / fcT T ^ 2 < 32 * (1 / fcT T ^ 2) := by
      rw [mul_one_div]; exact div_lt_div_of_pos_right (by norm_num) (by positivity)
    linarith

/-- Every contact `P_k` passes the strict test of every other contact `P_j`. -/
lemma test_contacts (hT : 1 ≤ T) {j k : ℕ} (hj : j ≤ T) (hk : k ≤ T) (hjk : k ≠ j) :
    ‖fcP T k - fcP T j‖^2 < 256 * ⟪fcN T j, fcP T k - fcP T j⟫_ℝ := by
  have ht := fcT_pos hT
  cases j with
  | zero =>
    cases k with
    | zero => exact absurd rfl hjk
    | succ k =>
      simp only [fcP]
      apply test_m hT (norm_fcs_sq_le hT (by omega))
      have := margin_m_fcs hT (show k < T by omega)
      have : 1 / fcT T ^ 2 ≤ 4 / fcT T ^ 2 :=
        div_le_div_of_nonneg_right (by norm_num) (by positivity)
      linarith
  | succ i =>
    cases k with
    | zero =>
      simp only [fcP]
      exact test_s hT (by omega) (norm_fcx0_sq_le hT) (margin_fcx0 hT (by omega))
    | succ k =>
      simp only [fcP]
      apply test_s hT (by omega) (norm_fcs_sq_le hT (by omega))
      rcases lt_or_gt_of_ne (show k ≠ i by omega) with h | h
      · exact margin_lt hT h (by omega)
      · exact margin_gt hT h (by omega)

lemma test_zero (hT : 1 ≤ T) {j : ℕ} (hj : j ≤ T) :
    ‖(0 : FE T) - fcP T j‖^2 < 256 * ⟪fcN T j, (0 : FE T) - fcP T j⟫_ℝ := by
  have ht := fcT_pos hT
  cases j with
  | zero =>
    simp only [fcP]
    apply test_m hT (by simp; positivity)
    rw [margin_m_zero hT]
  | succ i =>
    simp only [fcP]
    apply test_s hT (by omega) (by simp; positivity)
    have := margin_zero hT (show i < T by omega)
    have : 1 / fcT T ^ 4 ≤ 2 / fcT T ^ 4 :=
      div_le_div_of_nonneg_right (by norm_num) (by positivity)
    linarith

lemma test_far (hT : 1 ≤ T) {j : ℕ} (hj : j ≤ T) {c : ℝ} (hc1 : 1 ≤ c) (hc2 : c ≤ 32) :
    ‖c • fcE T T - fcP T j‖^2 < 256 * ⟪fcN T j, c • fcE T T - fcP T j⟫_ℝ := by
  cases j with
  | zero => simp only [fcP]; exact test_m_far hT hc1 hc2
  | succ i => simp only [fcP]; exact test_s_far hT (by omega) hc1 hc2

/-! ### Membership. -/

lemma fcP_mem (hT : 1 ≤ T) {k : ℕ} (hk : k ≤ T) : fcP T k ∈ fcBody T := by
  refine ⟨mem_outer.2 (outer_fcP hT hk).le, Set.mem_iInter.2 fun j => ?_⟩
  rw [mem_ball128 (norm_fcN hT (by omega))]
  by_cases h : k = (j : ℕ)
  · rw [h, sub_self]; simp
  · exact (test_contacts hT (by omega) hk h).le

lemma zero_mem_fcBody (hT : 1 ≤ T) : (0 : FE T) ∈ fcBody T := by
  refine ⟨mem_outer.2 (by simp), Set.mem_iInter.2 fun j => ?_⟩
  rw [mem_ball128 (norm_fcN hT (by omega))]
  exact (test_zero hT (by omega)).le

lemma far_mem_fcBody (hT : 1 ≤ T) : ((32:ℝ) • fcE T T) ∈ fcBody T := by
  refine ⟨mem_outer.2 ?_, Set.mem_iInter.2 fun j => ?_⟩
  · rw [norm_smul, real_inner_smul_right, inner_fcE le_rfl le_rfl]
    have : ‖fcE T T‖ = 1 := by
      rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, inner_fcE le_rfl le_rfl]
      simp
    rw [this]; norm_num
  · rw [mem_ball128 (norm_fcN hT (by omega))]
    exact (test_far hT (by omega) (by norm_num) le_rfl).le

/-- The body lies in every contact ball. -/
lemma fcBody_sub (hT : 1 ≤ T) {j : ℕ} (hj : j ≤ T) {z : FE T} (hz : z ∈ fcBody T) :
    ‖z - fcP T j‖^2 ≤ 256 * ⟪fcN T j, z - fcP T j⟫_ℝ := by
  have := Set.mem_iInter.1 hz.2 ⟨j, by omega⟩
  rw [mem_ball128 (norm_fcN hT hj)] at this
  simpa using this

/-- `16 v` is an interior point. -/
lemma fcBody_interior (hT : 1 ≤ T) : ((16:ℝ) • fcE T T) ∈ interior (fcBody T) := by
  let U : Set (FE T) := Metric.ball ((16:ℝ) • fcE T T) 16 ∩
    ⋂ j : Fin (T+1), Metric.ball (fcP T j + (128:ℝ) • fcN T j) 128
  have hU : IsOpen U :=
    Metric.isOpen_ball.inter (isOpen_iInter_of_finite fun _ => Metric.isOpen_ball)
  have hsub : U ⊆ fcBody T := fun z hz =>
    ⟨Metric.ball_subset_closedBall hz.1, Set.mem_iInter.2 fun j =>
      Metric.ball_subset_closedBall (Set.mem_iInter.1 hz.2 j)⟩
  refine interior_maximal hsub hU ⟨?_, Set.mem_iInter.2 fun j => ?_⟩
  · simp
  · rw [mem_ball128_open (norm_fcN hT (by omega))]
    exact test_far hT (by omega) (by norm_num) (by norm_num)

end tests


section weights

/-- Backward weights `(w_n, W_n)`, `W_n = w_0 + ⋯ + w_n`, of the correction step. -/
noncomputable def fcw (A B d : ℝ) : ℕ → ℝ × ℝ
  | 0 => (d / (A + d), d / (A + d))
  | n+1 => ((d * (1 - (fcw A B d n).2) + B * (fcw A B d n).1) / (A + d),
            (fcw A B d n).2 + (d * (1 - (fcw A B d n).2) + B * (fcw A B d n).1) / (A + d))

variable {A B d : ℝ}

lemma fcw_sum (n : ℕ) : (fcw A B d n).2 = ∑ l ∈ Finset.range (n+1), (fcw A B d l).1 := by
  induction n with
  | zero => simp [fcw]
  | succ n ih => rw [Finset.sum_range_succ, ← ih]; simp [fcw]

/-- The recursion in the form used by the coordinate identity. -/
lemma fcw_rec0 (hAd : 0 < A + d) : d * (1 - (fcw A B d 0).2) - A * (fcw A B d 0).1 = 0 := by
  simp only [fcw]; field_simp; ring

lemma fcw_rec (hAd : 0 < A + d) (n : ℕ) :
    d * (1 - (fcw A B d (n+1)).2) - A * (fcw A B d (n+1)).1 + B * (fcw A B d n).1 = 0 := by
  simp only [fcw]; field_simp; ring

/-- `0 ≤ w_n ≤ λ*` and `0 ≤ W_n ≤ (n+1) λ*` with `λ* = d/(A+d-B)`, as long as `(n+1) λ* ≤ 1`. -/
lemma fcw_bounds (hA : 0 < A) (hB : 0 ≤ B) (hd : 0 < d) (hAB : B < A) (n : ℕ)
    (hn : ((n:ℝ) + 1) * (d / (A + d - B)) ≤ 1) :
    0 ≤ (fcw A B d n).1 ∧ (fcw A B d n).1 ≤ d / (A + d - B) ∧
      0 ≤ (fcw A B d n).2 ∧ (fcw A B d n).2 ≤ ((n:ℝ) + 1) * (d / (A + d - B)) := by
  have hden : 0 < A + d - B := by linarith
  have hAd : 0 < A + d := by linarith
  have hstar : d + B * (d / (A + d - B)) = (A + d) * (d / (A + d - B)) := by
    field_simp; ring
  induction n with
  | zero =>
    simp only [fcw, Nat.cast_zero, zero_add, one_mul]
    have h1 : d / (A + d) ≤ d / (A + d - B) :=
      div_le_div_of_nonneg_left hd.le hden (by linarith)
    exact ⟨by positivity, h1, by positivity, h1⟩
  | succ n ih =>
    have hn' : ((n:ℝ) + 1) * (d / (A + d - B)) ≤ 1 := by
      have : 0 ≤ d / (A + d - B) := by positivity
      push_cast at hn; nlinarith
    obtain ⟨h1, h2, h3, h4⟩ := ih hn'
    have hW : 0 ≤ 1 - (fcw A B d n).2 := by linarith
    have hnum : 0 ≤ d * (1 - (fcw A B d n).2) + B * (fcw A B d n).1 := by positivity
    have hup : (d * (1 - (fcw A B d n).2) + B * (fcw A B d n).1) / (A + d)
        ≤ d / (A + d - B) := by
      rw [div_le_iff₀ hAd]
      have : d * (1 - (fcw A B d n).2) ≤ d := by nlinarith
      have : B * (fcw A B d n).1 ≤ B * (d / (A + d - B)) := mul_le_mul_of_nonneg_left h2 hB
      nlinarith
    simp only [fcw]
    refine ⟨div_nonneg hnum hAd.le, hup, by positivity, ?_⟩
    push_cast
    nlinarith

end weights

section hull
variable {T : ℕ}

/-- Coordinates: two vectors with the same inner products against all `e_l` agree. -/
lemma ext_fcE {y y' : FE T} (h : ∀ l, l ≤ T → ⟪fcE T l, y⟫_ℝ = ⟪fcE T l, y'⟫_ℝ) : y = y' := by
  ext idx
  have := h idx.val (by omega)
  have hidx : fcIdx T idx.val = idx := by ext; simp [fcIdx]; omega
  simp only [fcE, EuclideanSpace.inner_single_left, map_one, one_mul, hidx] at this
  exact this

lemma inner_fcE_fcX {k j : ℕ} {b d : ℝ} (hk : k < T) :
    ⟪fcE T k, fcX T b d j⟫_ℝ = if j ≤ k then d else 0 := by
  rw [real_inner_comm, inner_fcX_fcE hk]

lemma inner_fcE_fcS {k m : ℕ} {b d A B : ℝ} (hk : k < T) (hm : m < T) :
    ⟪fcE T k, fcS T b d A B m⟫_ℝ = (if m + 1 ≤ k then d else 0) - (if k = m then A else 0)
      + (if 1 ≤ m ∧ k + 1 = m then B else 0) := by
  simp only [fcS, inner_add_right, inner_sub_right, real_inner_smul_right,
    inner_fcE_fcX hk, inner_fcE hk.le hm.le, inner_fcE_fcEp hk hm]
  split_ifs <;> ring

lemma inner_v_fcE {k : ℕ} (hk : k < T) : ⟪fcE T T, fcE T k⟫_ℝ = 0 := by
  rw [inner_fcE le_rfl hk.le]; simp [show T ≠ k by omega]

/-- The points of the active set: `q_0 = x_0`, `q_{m+1} = s_m`. -/
noncomputable def fcq (T : ℕ) : ℕ → FE T
  | 0 => fcx T 0
  | m+1 => fcs T m

end hull


section identity
variable {T : ℕ}

/-- The weights for the scales of `thm:fcfw`. -/
noncomputable def fcwt (T : ℕ) : ℕ → ℝ × ℝ := fcw (4 / fcT T) (2 / fcT T) (1 / fcT T ^ 3)

lemma sum_reflect (g : ℕ → ℝ) (n : ℕ) :
    ∑ m ∈ Finset.range (n+1), g (n - m) = ∑ l ∈ Finset.range (n+1), g l := by
  have := Finset.sum_range_reflect g (n+1)
  simpa using this

lemma sum_head (g : ℕ → ℝ) {n k : ℕ} (hk : k ≤ n) :
    ∑ m ∈ Finset.range k, g (n - m)
      = ∑ l ∈ Finset.range (n+1), g l - ∑ l ∈ Finset.range (n - k + 1), g l := by
  rw [← sum_reflect g n, ← Finset.sum_range_add_sum_Ico _ (show k ≤ n+1 by omega),
    Finset.sum_Ico_eq_sum_range, show n + 1 - k = n - k + 1 by omega]
  have : ∑ j ∈ Finset.range (n - k + 1), g (n - (k + j))
      = ∑ j ∈ Finset.range (n - k + 1), g (n - k - j) := by
    refine Finset.sum_congr rfl fun j _ => ?_; congr 1; omega
  rw [this, sum_reflect g (n - k)]; ring

lemma sum_lt (g : ℕ → ℝ) {n k : ℕ} (hk : k ≤ n + 1) (c : ℝ) :
    ∑ m ∈ Finset.range (n+1), g m * (if m + 1 ≤ k then c else 0)
      = c * ∑ m ∈ Finset.range k, g m := by
  rw [Finset.mul_sum]
  rw [← Finset.sum_range_add_sum_Ico _ hk]
  have h1 : ∑ m ∈ Finset.range k, g m * (if m + 1 ≤ k then c else 0)
      = ∑ m ∈ Finset.range k, c * g m := by
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [ite_eq_left (by have := Finset.mem_range.1 hm; omega)]; ring
  have h2 : ∑ m ∈ Finset.Ico k (n+1), g m * (if m + 1 ≤ k then c else 0) = 0 := by
    refine Finset.sum_eq_zero fun m hm => ?_
    rw [ite_eq_right (by have := Finset.mem_Ico.1 hm; omega)]; ring
  rw [h1, h2, add_zero]

lemma sum_eqk (g : ℕ → ℝ) (n k : ℕ) (c : ℝ) :
    ∑ m ∈ Finset.range (n+1), g m * (if k = m then c else 0)
      = if k < n + 1 then c * g k else 0 := by
  have : ∀ m, g m * (if k = m then c else 0) = if k = m then c * g m else 0 := by
    intro m; split_ifs <;> ring
  simp_rw [this]
  rw [Finset.sum_ite_eq]; simp

lemma sum_eqk1 (g : ℕ → ℝ) (n k : ℕ) (c : ℝ) :
    ∑ m ∈ Finset.range (n+1), g m * (if 1 ≤ m ∧ k + 1 = m then c else 0)
      = if k + 1 < n + 1 then c * g (k+1) else 0 := by
  have : ∀ m, g m * (if 1 ≤ m ∧ k + 1 = m then c else 0) = if k + 1 = m then c * g m else 0 := by
    intro m
    by_cases h : k + 1 = m
    · rw [ite_eq_left ⟨by omega, h⟩, ite_eq_left h]; ring
    · rw [ite_eq_right (fun h' => h h'.2), ite_eq_right h]; ring
  simp_rw [this]
  rw [Finset.sum_ite_eq]; simp

lemma fcwt_rec0 (hT : 1 ≤ T) :
    1 / fcT T ^ 3 * (1 - (fcwt T 0).2) - 4 / fcT T * (fcwt T 0).1 = 0 :=
  fcw_rec0 (by have := fcT_pos hT; positivity)

lemma fcwt_rec (hT : 1 ≤ T) (n : ℕ) :
    1 / fcT T ^ 3 * (1 - (fcwt T (n+1)).2) - 4 / fcT T * (fcwt T (n+1)).1
      + 2 / fcT T * (fcwt T n).1 = 0 :=
  fcw_rec (by have := fcT_pos hT; positivity) n

lemma fcwt_sum (n : ℕ) : (fcwt T n).2 = ∑ l ∈ Finset.range (n+1), (fcwt T l).1 := fcw_sum n

/-- The fully corrective step: `x_{i+1} = (1 - W_i) x_0 + ∑_{m ≤ i} w_{i-m} s_m`. -/
lemma fc_combination (hT : 1 ≤ T) {i : ℕ} (hi : i < T) :
    fcx T (i+1) = (1 - (fcwt T i).2) • fcx T 0
      + ∑ m ∈ Finset.range (i+1), (fcwt T (i - m)).1 • fcs T m := by
  have ht := fcT_pos hT
  apply ext_fcE
  intro l hl
  rw [inner_add_right, real_inner_smul_right, inner_sum]
  simp_rw [real_inner_smul_right]
  rcases eq_or_lt_of_le hl with hlT | hlT
  · -- the `v` coordinate
    rw [hlT]
    have h1 : ∀ m ∈ Finset.range (i+1), (fcwt T (i - m)).1 * ⟪fcE T T, fcs T m⟫_ℝ
        = (1 / fcT T ^ 2) * (fcwt T (i - m)).1 := by
      intro m hm
      unfold fcs; rw [inner_v_fcS (by have := Finset.mem_range.1 hm; omega)]; ring
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum,
      sum_reflect (fun n => (fcwt T n).1) i, ← fcwt_sum]
    unfold fcx; rw [inner_v_fcX, inner_v_fcX]; ring
  · -- an `e_l` coordinate
    have h1 : ∀ m ∈ Finset.range (i+1), (fcwt T (i - m)).1 * ⟪fcE T l, fcs T m⟫_ℝ
        = (fcwt T (i - m)).1 * (if m + 1 ≤ l then 1 / fcT T ^ 3 else 0)
          - (fcwt T (i - m)).1 * (if l = m then 4 / fcT T else 0)
          + (fcwt T (i - m)).1 * (if 1 ≤ m ∧ l + 1 = m then 2 / fcT T else 0) := by
      intro m hm
      unfold fcs; rw [inner_fcE_fcS hlT (by have := Finset.mem_range.1 hm; omega)]; ring
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [sum_eqk (fun m => (fcwt T (i - m)).1) i l, sum_eqk1 (fun m => (fcwt T (i - m)).1) i l]
    have hx0 : ⟪fcE T l, fcx T 0⟫_ℝ = 1 / fcT T ^ 3 := by
      unfold fcx; rw [inner_fcE_fcX hlT, ite_eq_left (Nat.zero_le _)]
    have hxi : ⟪fcE T l, fcx T (i+1)⟫_ℝ = if i + 1 ≤ l then 1 / fcT T ^ 3 else 0 := by
      unfold fcx; rw [inner_fcE_fcX hlT]
    rw [hx0, hxi]
    by_cases hk : i + 1 ≤ l
    · have hsum : ∑ m ∈ Finset.range (i+1),
          (fcwt T (i - m)).1 * (if m + 1 ≤ l then 1 / fcT T ^ 3 else 0)
          = 1 / fcT T ^ 3 * (fcwt T i).2 := by
        rw [fcwt_sum, ← sum_reflect (fun n => (fcwt T n).1) i, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m hm => ?_
        rw [ite_eq_left (by have := Finset.mem_range.1 hm; omega)]; ring
      rw [hsum, ite_eq_left hk, ite_eq_right (by omega), ite_eq_right (by omega)]; ring
    · push Not at hk
      have hsum := sum_lt (fun m => (fcwt T (i - m)).1) (show l ≤ i + 1 by omega) (1 / fcT T ^ 3)
      rw [hsum, sum_head (fun n => (fcwt T n).1) (show l ≤ i by omega), ← fcwt_sum, ← fcwt_sum,
        ite_eq_right (by omega), ite_eq_left (by omega)]
      by_cases hl' : l + 1 < i + 1
      · rw [ite_eq_left hl']
        have hrec := fcwt_rec hT (i - l - 1)
        rw [show i - l - 1 + 1 = i - l by omega] at hrec
        rw [show i - (l + 1) = i - l - 1 by omega]
        linear_combination (-1 : ℝ) * hrec
      · rw [ite_eq_right hl']
        have hli : l = i := by omega
        rw [hli, Nat.sub_self]
        linear_combination (-1 : ℝ) * fcwt_rec0 hT

end identity


section run
variable {T : ℕ}

lemma fc_star (hT : 1 ≤ T) :
    (1 / fcT T ^ 3) / (4 / fcT T + 1 / fcT T ^ 3 - 2 / fcT T) = 1 / (2 * T + 1) := by
  have ht := fcT_pos hT
  have e : 4 / fcT T + 1 / fcT T ^ 3 - 2 / fcT T = (2 * fcT T ^ 2 + 1) / fcT T ^ 3 := by
    field_simp; ring
  rw [e, div_div_div_cancel_right₀ (by positivity), fcT_sq]

lemma fcwt_bounds (hT : 1 ≤ T) {n : ℕ} (hn : n < T) :
    0 ≤ (fcwt T n).1 ∧ (fcwt T n).2 ≤ 1 := by
  have ht := fcT_pos hT
  have hcond : ((n:ℝ) + 1) * ((1 / fcT T ^ 3) / (4 / fcT T + 1 / fcT T ^ 3 - 2 / fcT T)) ≤ 1 := by
    rw [fc_star hT, mul_one_div, div_le_one (by positivity)]
    have : (n:ℝ) + 1 ≤ T := by exact_mod_cast hn
    have : (1:ℝ) ≤ T := by exact_mod_cast hT
    linarith
  have hAB : 2 / fcT T < 4 / fcT T := div_lt_div_of_pos_right (by norm_num) ht
  obtain ⟨h1, -, -, h4⟩ := fcw_bounds (A := 4 / fcT T) (B := 2 / fcT T) (d := 1 / fcT T ^ 3)
    (by positivity) (by positivity) (by positivity) hAB n hcond
  exact ⟨h1, h4.trans hcond⟩

/-- The active set after `t` steps, `{x_0, s_0, …, s_{t-1}}`. -/
def fcActive (T t : ℕ) : Set (FE T) := fcq T '' Set.Iic t

lemma fcx_mem_hull (hT : 1 ≤ T) {i : ℕ} (hi : i < T) :
    fcx T (i+1) ∈ convexHull ℝ (fcActive T (i+1)) := by
  rw [fc_combination hT hi]
  have hw := fun m (hm : m ∈ Finset.range (i+1)) =>
    (fcwt_bounds hT (show i - m < T by omega)).1
  have hW := (fcwt_bounds hT hi).2
  let μ : ℕ → ℝ := fun l => if l = 0 then 1 - (fcwt T i).2 else (fcwt T (i - (l - 1))).1
  have hsum : (1 - (fcwt T i).2) • fcx T 0
      + ∑ m ∈ Finset.range (i+1), (fcwt T (i - m)).1 • fcs T m
      = ∑ l ∈ Finset.range (i+2), μ l • fcq T l := by
    rw [Finset.sum_range_succ' _ (i+1)]
    simp only [μ, fcq, ite_true, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
    rw [add_comm]
  rw [hsum]
  refine (convex_convexHull ℝ _).sum_mem (fun l hl => ?_) ?_ (fun l hl => ?_)
  · simp only [μ]
    split_ifs with h
    · linarith
    · exact hw (l - 1) (by have := Finset.mem_range.1 hl; rw [Finset.mem_range]; omega)
  · rw [Finset.sum_range_succ']
    simp only [μ, ite_true, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
    rw [fcwt_sum, ← sum_reflect (fun n => (fcwt T n).1) i]; ring
  · exact subset_convexHull ℝ _ ⟨l, by have := Finset.mem_range.1 hl; simp; omega, rfl⟩

lemma fc_orth_points (_hT : 1 ≤ T) {i : ℕ} (hi : i < T) {m : ℕ} (hm : m ≤ i + 1) :
    ⟪fcx T (i+1), fcq T m⟫_ℝ = ‖fcx T (i+1)‖^2 := by
  rw [norm_fcx_sq (by omega)]
  cases m with
  | zero => simp only [fcq]; rw [inner_fcx_fcx]; simp
  | succ m =>
    simp only [fcq]
    rw [inner_fcx_fcs (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      max_eq_left (by omega)]; ring

lemma fc_orth (hT : 1 ≤ T) {i : ℕ} (hi : i < T) {y : FE T}
    (hy : y ∈ convexHull ℝ (fcActive T (i+1))) :
    ⟪fcx T (i+1), y⟫_ℝ = ‖fcx T (i+1)‖^2 := by
  have hconv : Convex ℝ {y : FE T | ⟪fcx T (i+1), y⟫_ℝ = ‖fcx T (i+1)‖^2} := by
    intro a ha c hc s r hs hr hsr
    simp only [Set.mem_ofPred_eq, inner_add_right, real_inner_smul_right] at *
    rw [ha, hc, ← add_mul, hsr, one_mul]
  have hsub : fcActive T (i+1) ⊆ {y : FE T | ⟪fcx T (i+1), y⟫_ℝ = ‖fcx T (i+1)‖^2} := by
    rintro _ ⟨m, hm, rfl⟩
    exact fc_orth_points hT hi hm
  exact convexHull_min hsub hconv hy

/-- `x_{i+1}` is the unique minimizer of `‖·‖²` over the hull of the active set. -/
lemma fc_min_unique (hT : 1 ≤ T) {i : ℕ} (hi : i < T) {y : FE T}
    (hy : y ∈ convexHull ℝ (fcActive T (i+1))) (hle : ‖y‖^2 ≤ ‖fcx T (i+1)‖^2) :
    y = fcx T (i+1) := by
  have h := fc_orth hT hi hy
  have e : ‖y‖^2 = ‖fcx T (i+1)‖^2 + ‖y - fcx T (i+1)‖^2 := by
    have : y = fcx T (i+1) + (y - fcx T (i+1)) := by abel
    conv_lhs => rw [this]
    rw [norm_add_sq_real, inner_sub_right, h, real_inner_self_eq_norm_sq]; ring
  have : ‖y - fcx T (i+1)‖^2 ≤ 0 := by linarith
  have : ‖y - fcx T (i+1)‖ = 0 := by nlinarith [norm_nonneg (y - fcx T (i+1))]
  exact sub_eq_zero.1 (norm_eq_zero.1 this)

lemma fc_lmo_unique (hT : 1 ≤ T) {i : ℕ} (hi : i < T) {s : FE T} (hs : s ∈ fcBody T)
    (hmin : ∀ z ∈ fcBody T, ⟪fcx T i, s⟫_ℝ ≤ ⟪fcx T i, z⟫_ℝ) : s = fcs T i := by
  have h1 := fcBody_sub hT (show i + 1 ≤ T by omega) hs
  simp only [fcP, fcN] at h1
  rw [real_inner_smul_left] at h1
  have h2 := hmin (fcs T i) (by simpa [fcP] using fcP_mem hT (show i + 1 ≤ T by omega))
  have h3 : ⟪fcx T i, s - fcs T i⟫_ℝ ≤ 0 := by rw [inner_sub_right]; linarith
  have hx := norm_fcx_pos hT hi.le
  have h4 : ‖fcx T i‖⁻¹ * ⟪fcx T i, s - fcs T i⟫_ℝ ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) h3
  have : ‖s - fcs T i‖^2 ≤ 0 := by linarith
  have : ‖s - fcs T i‖ = 0 := by nlinarith [norm_nonneg (s - fcs T i)]
  exact sub_eq_zero.1 (norm_eq_zero.1 this)

/-- Every exact FCFW run from `x_0` follows the explicit trajectory for `T` steps. -/
lemma fc_run_trajectory (hT : 1 ≤ T) {x : ℕ → FE T} {A : ℕ → Set (FE T)}
    (hrun : IsExactFCFWRun (fcBody T) (fun y => ‖y‖^2/2) id x A) (h0 : x 0 = fcx T 0) :
    ∀ t ≤ T, x t = fcx T t ∧ A t = fcActive T t := by
  intro t ht
  induction t with
  | zero =>
    refine ⟨h0, ?_⟩
    rw [hrun.1, h0]
    ext y; simp [fcActive, fcq, eq_comm]
  | succ t ih =>
    obtain ⟨hx, hA⟩ := ih (by omega)
    obtain ⟨s, hs, hmin, hA', hxmem, hxmin⟩ := hrun.2 t
    simp only [id, hx] at hmin
    have hst := fc_lmo_unique hT (show t < T by omega) hs hmin
    have hAt : A (t+1) = fcActive T (t+1) := by
      rw [hA', hA, hst]
      ext y
      simp only [fcActive, Set.mem_insert_iff, Set.mem_image, Set.mem_Iic]
      constructor
      · rintro (rfl | ⟨m, hm, rfl⟩)
        · exact ⟨t+1, le_rfl, rfl⟩
        · exact ⟨m, by omega, rfl⟩
      · rintro ⟨m, hm, rfl⟩
        rcases Nat.lt_or_ge m (t+1) with h | h
        · exact Or.inr ⟨m, by omega, rfl⟩
        · left; rw [show m = t + 1 by omega]; rfl
    refine ⟨?_, hAt⟩
    rw [hAt] at hxmem hxmin
    have hle := hxmin (fcx T (t+1)) (fcx_mem_hull hT (by omega))
    exact fc_min_unique hT (by omega) hxmem (by linarith)

lemma fc_value (hT : 1 ≤ T) {k : ℕ} (hk : k ≤ T) :
    ‖fcx T k‖^2 / 2 = (2 * T - k : ℝ) / (2 * T^3) := by
  have ht := fcT_pos hT
  rw [norm_fcx_sq hk, Nat.cast_sub hk]
  have h2 : fcT T ^ 2 = T := fcT_sq
  have h4 : fcT T ^ 4 = (T:ℝ)^2 := by rw [← h2]; ring
  have h6 : fcT T ^ 6 = (T:ℝ)^3 := by rw [← h2]; ring
  rw [h4, h6]
  have : (T:ℝ) ≠ 0 := by have : (1:ℝ) ≤ T := by exact_mod_cast hT
                         linarith
  field_simp; ring

end run


section shape
variable {T : ℕ}

lemma closedBall_curved (c : FE T) {r : ℝ} (hr : 0 < r) :
    Curved (Metric.closedBall c r) (1 / r) := by
  have h := curved_smul hr (closedBall_one_curved (r⁻¹ • c))
  rw [smul_closedBall _ _ zero_le_one, smul_smul, mul_inv_cancel₀ hr.ne', one_smul,
    Real.norm_eq_abs, abs_of_pos hr, mul_one] at h
  simpa using h

lemma curved_mono {S : Set (FE T)} {α β : ℝ} (h : Curved S α) (hβ : β ≤ α) : Curved S β := by
  intro x hx z hz θ hθ
  refine (Metric.closedBall_subset_closedBall ?_).trans (h x hx z hz θ hθ)
  have : 0 ≤ θ * (1 - θ) * ‖x - z‖^2 := by
    have := hθ.1; have := hθ.2; have : 0 ≤ 1 - θ := by linarith
    positivity
  nlinarith

lemma curved_inter {S S' : Set (FE T)} {α : ℝ} (h : Curved S α) (h' : Curved S' α) :
    Curved (S ∩ S') α := fun x hx z hz θ hθ =>
  Set.subset_inter (h x hx.1 z hz.1 θ hθ) (h' x hx.2 z hz.2 θ hθ)

lemma fcBody_curved : Curved (fcBody T) (1/128) :=
  curved_inter (curved_mono (closedBall_curved _ (by norm_num)) (by norm_num))
    (curved_iInter fun _ => closedBall_curved _ (by norm_num))

lemma fcBody_convex : Convex ℝ (fcBody T) :=
  (convex_closedBall _ _).inter (convex_iInter fun _ => convex_closedBall _ _)

lemma fcBody_compact : IsCompact (fcBody T) :=
  (ProperSpace.isCompact_closedBall _ _).inter_right
    (isClosed_iInter fun _ => Metric.isClosed_closedBall)

lemma fcBody_diam (hT : 1 ≤ T) : Metric.diam (fcBody T) = 32 := by
  apply le_antisymm
  · calc Metric.diam (fcBody T) ≤ Metric.diam (Metric.closedBall ((16:ℝ) • fcE T T) 16) :=
          Metric.diam_mono Set.inter_subset_left Metric.isBounded_closedBall
      _ ≤ 2 * 16 := Metric.diam_closedBall (by norm_num)
      _ = 32 := by norm_num
  · have h := Metric.dist_le_diam_of_mem fcBody_compact.isBounded (zero_mem_fcBody hT)
      (far_mem_fcBody hT)
    have hv : ‖fcE T T‖ = 1 := by
      rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, inner_fcE le_rfl le_rfl]
      simp
    rw [dist_eq_norm, zero_sub, norm_neg, norm_smul, hv] at h
    norm_num at h; exact h

lemma fcBody_exposed (hT : 1 ≤ T) {z : FE T} (hz : z ∈ fcBody T) (hne : z ≠ fcx T 0) :
    ⟪fcN T 0, fcx T 0⟫_ℝ < ⟪fcN T 0, z⟫_ℝ := by
  have h := fcBody_sub hT (Nat.zero_le T) hz
  simp only [fcP] at h
  have hpos : 0 < ‖z - fcx T 0‖^2 := by
    have : z - fcx T 0 ≠ 0 := sub_ne_zero.2 hne
    positivity
  rw [inner_sub_right] at h
  linarith

/-- A unit vector orthogonal to `m`. -/
noncomputable def fcPerp (T : ℕ) : FE T := (2 * fcT T) • fcE T T + fcU T 0

lemma inner_fcm_perp (hT : 1 ≤ T) : ⟪fcm T, fcPerp T⟫_ℝ = 0 := by
  have ht := fcT_pos hT
  unfold fcm fcPerp
  simp only [inner_sub_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    inner_fcE le_rfl le_rfl, inner_fcE_last_fcU, inner_U0_U0]
  rw [real_inner_comm, inner_fcE_last_fcU, ← fcT_sq (T := T)]
  simp only [ite_true]; field_simp; ring

lemma norm_perp_sq (_hT : 1 ≤ T) : ‖fcPerp T‖^2 = 5 * fcT T ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  unfold fcPerp
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    inner_fcE le_rfl le_rfl, inner_fcE_last_fcU, inner_U0_U0]
  rw [real_inner_comm, inner_fcE_last_fcU, ← fcT_sq (T := T)]
  simp only [ite_true]; ring

/-- The body is not `β`-curved for any `β > 1/128`. -/
lemma fcBody_not_curved (hT : 1 ≤ T) {β : ℝ} (hβ : 1/128 < β) : ¬ Curved (fcBody T) β := by
  intro hcur
  have ht := fcT_pos hT
  set N := fcN T 0 with hNdef
  have hN : ‖N‖ = 1 := norm_fcN hT (Nat.zero_le T)
  set x0 := fcx T 0
  set c0 := x0 + (128:ℝ) • N
  -- a unit vector `e ⊥ N`
  have hperp0 : 0 < ‖fcPerp T‖ := by
    have : 0 < ‖fcPerp T‖^2 := by rw [norm_perp_sq hT]; positivity
    rcases (norm_nonneg (fcPerp T)).lt_or_eq with h | h
    · exact h
    · rw [← h] at this; simp at this
  set e := ‖fcPerp T‖⁻¹ • fcPerp T
  have he : ‖e‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hperp0.ne']
  have hNe : ⟪N, e⟫_ℝ = 0 := by
    simp only [hNdef, fcN, e, real_inner_smul_left, real_inner_smul_right, inner_fcm_perp hT]
    ring
  -- the path on the sphere of the contact ball of `x_0`
  let u : ℝ → FE T := fun τ => (Real.sqrt (1 + τ^2))⁻¹ • (N + τ • e)
  let z : ℝ → FE T := fun τ => c0 - (128:ℝ) • u τ
  have hsq : ∀ τ : ℝ, 0 < Real.sqrt (1 + τ^2) := fun τ => Real.sqrt_pos.2 (by positivity)
  have hNe2 : ∀ τ : ℝ, ‖N + τ • e‖^2 = 1 + τ^2 := by
    intro τ
    rw [norm_add_sq_real, real_inner_smul_right, hNe, norm_smul, hN, he, Real.norm_eq_abs,
      mul_one, sq_abs]; ring
  have hu : ∀ τ, ‖u τ‖ = 1 := by
    intro τ
    simp only [u]
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos (hsq τ),
      show ‖N + τ • e‖ = Real.sqrt (1 + τ^2) by
        rw [← hNe2 τ, Real.sqrt_sq (norm_nonneg _)],
      inv_mul_cancel₀ (hsq τ).ne']
  have hz0 : z 0 = x0 := by
    simp only [z, u, c0]; norm_num
  have hzc : Continuous z := by
    have h1 : Continuous fun τ : ℝ => (Real.sqrt (1 + τ^2))⁻¹ :=
      ((continuous_const.add (continuous_pow 2)).sqrt).inv₀ fun τ => (hsq τ).ne'
    have hu_c : Continuous u :=
      h1.smul (continuous_const.add (continuous_id.smul continuous_const))
    exact continuous_const.sub (hu_c.const_smul (128:ℝ))
  -- facts that use the definition of `u`, before it is made opaque
  have hz_def : ∀ τ, z τ = c0 - (128:ℝ) • u τ := fun τ => rfl
  have hu_inj : ∀ τ, u τ = N → τ = 0 := by
    intro τ h2
    have h3 := congrArg (fun y => ⟪e, y⟫_ℝ) h2
    simp only [u, real_inner_smul_right, inner_add_right, real_inner_comm N e, hNe,
      real_inner_self_eq_norm_sq, he] at h3
    have : (Real.sqrt (1 + τ^2))⁻¹ * τ = 0 := by
      rw [zero_add, one_pow, mul_one] at h3; exact h3
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h (inv_ne_zero (hsq τ).ne')
    · exact h
  clear_value z u
  -- an open neighbourhood of `x_0` inside the other balls
  let O : Set (FE T) := Metric.ball ((16:ℝ) • fcE T T) 16 ∩
    ⋂ j ∈ (Finset.univ.filter fun j : Fin (T+1) => (j : ℕ) ≠ 0),
      Metric.ball (fcP T j + (128:ℝ) • fcN T j) 128
  have hO : IsOpen O := Metric.isOpen_ball.inter
    (isOpen_biInter_finset fun _ _ => Metric.isOpen_ball)
  have hx0O : x0 ∈ O := by
    refine ⟨mem_outer_open.2 (by simpa [fcP] using outer_fcP hT (Nat.zero_le T)), ?_⟩
    simp only [Set.mem_iInter, Finset.mem_filter, Finset.mem_univ, true_and]
    intro j hj
    rw [mem_ball128_open (norm_fcN hT (by omega))]
    simpa [fcP] using test_contacts hT (by omega) (Nat.zero_le T) (Ne.symm hj)
  have hpre : IsOpen (z ⁻¹' O) := hO.preimage hzc
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hpre 0 (by simp [hz0, hx0O])
  set τ := ε / 2
  have hτ : 0 < τ := by positivity
  have hzO : z τ ∈ O := hball (by rw [Metric.mem_ball, Real.dist_eq]; rw [abs_of_pos (by
    simp only [sub_zero]; exact hτ)]; simp only [sub_zero, τ]; linarith)
  -- `z τ` lies in the body
  have hzS : z τ ∈ fcBody T := by
    refine ⟨Metric.ball_subset_closedBall hzO.1, Set.mem_iInter.2 fun j => ?_⟩
    by_cases hj : (j : ℕ) = 0
    · have hj' : j = 0 := Fin.ext hj
      rw [hj']
      rw [Metric.mem_closedBall, dist_eq_norm]
      rw [hz_def]
      show ‖c0 - (128:ℝ) • u τ - (fcP T 0 + (128:ℝ) • fcN T 0)‖ ≤ 128
      simp only [fcP, c0, x0, hNdef]
      rw [show fcx T 0 + (128:ℝ) • fcN T 0 - (128:ℝ) • u τ - (fcx T 0 + (128:ℝ) • fcN T 0)
          = -((128:ℝ) • u τ) by abel, norm_neg, norm_smul, hu]; norm_num
    · have := hzO.2
      simp only [Set.mem_iInter, Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact Metric.ball_subset_closedBall (this j hj)
  -- `z τ ≠ x_0`
  have hzne : z τ ≠ x0 := by
    intro h
    have h1 : (128:ℝ) • u τ = (128:ℝ) • N := by
      have h0 : c0 - (128:ℝ) • u τ = x0 := by rw [← hz_def]; exact h
      simp only [c0] at h0
      have hh : x0 + (128:ℝ) • N - (128:ℝ) • u τ - x0 = 0 := by rw [h0, sub_self]
      have : (128:ℝ) • N - (128:ℝ) • u τ = 0 := by rw [← hh]; abel
      exact (sub_eq_zero.1 this).symm
    have h2 : u τ = N := smul_right_injective _ (by norm_num) h1
    exact hτ.ne' (hu_inj τ h2)
  -- `z τ` is on the sphere of the contact ball
  have hsph : ‖z τ - x0‖^2 = 256 * ⟪N, z τ - x0⟫_ℝ := by
    have hzx : z τ - x0 = (128:ℝ) • N - (128:ℝ) • u τ := by
      rw [hz_def]; simp only [c0]; abel
    rw [hzx, norm_sub_sq_real, norm_smul, norm_smul, hN, hu]
    simp only [inner_sub_right, real_inner_smul_right, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hN]
    norm_num; ring
  -- `x_0` is a support point with outward normal `-N`
  have hsupp : Supports (fcBody T) (-N) x0 := by
    refine ⟨by simpa [fcP] using fcP_mem hT (Nat.zero_le T), fun y hy => ?_⟩
    have := fcBody_sub hT (Nat.zero_le T) hy
    simp only [fcP] at this
    have h0 : 0 ≤ ⟪N, y - x0⟫_ℝ := by nlinarith [sq_nonneg ‖y - fcx T 0‖]
    rw [inner_neg_left, inner_neg_left, inner_sub_right] at *
    linarith
  have hineq := support_inequality (by linarith) hcur (by rw [norm_neg, hN]) hsupp hzS
  rw [inner_neg_left, show x0 - z τ = -(z τ - x0) by abel, inner_neg_right, neg_neg,
    norm_neg] at hineq
  have hpos : 0 < ‖z τ - x0‖^2 := by
    have : z τ - x0 ≠ 0 := sub_ne_zero.2 hzne
    positivity
  have : β / 2 * ‖z τ - x0‖^2 ≤ ‖z τ - x0‖^2 / 256 := by rw [hsph] at hineq ⊢; linarith
  nlinarith

end shape

section existence
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Exact FCFW runs exist on every nonempty compact set for continuous `f`. -/
theorem exists_exactFCFWRun {S : Set E} (hS : IsCompact S) (hne : S.Nonempty) {f : E → ℝ}
    (hf : Continuous f) (g : E → E) (x₀ : E) :
    ∃ x A, IsExactFCFWRun S f g x A ∧ x 0 = x₀ := by
  have lmo : ∀ y : E, ∃ s ∈ S, ∀ z ∈ S, ⟪g y, s⟫_ℝ ≤ ⟪g y, z⟫_ℝ := by
    intro y
    have hc : Continuous fun z : E => ⟪g y, z⟫_ℝ := continuous_const.inner continuous_id
    obtain ⟨s, hs, hmin⟩ := hS.exists_isMinOn hne hc.continuousOn
    exact ⟨s, hs, fun z hz => isMinOn_iff.1 hmin z hz⟩
  have corr : ∀ A : Set E, A.Finite → A.Nonempty →
      ∃ x ∈ convexHull ℝ A, ∀ y ∈ convexHull ℝ A, f x ≤ f y := by
    intro A hA hAne
    have hK : IsCompact (convexHull ℝ A) := hA.isCompact_convexHull ℝ
    obtain ⟨x, hx, hmin⟩ := hK.exists_isMinOn (hAne.mono (subset_convexHull ℝ A)) hf.continuousOn
    exact ⟨x, hx, fun y hy => isMinOn_iff.1 hmin y hy⟩
  choose s hsS hsmin using lmo
  choose c hcmem hcmin using corr
  let st : ℕ → E × {A : Set E // A.Finite} := fun t => Nat.rec (x₀, ⟨{x₀}, Set.finite_singleton _⟩)
    (fun _ p => (c (insert (s p.1) p.2.1) (p.2.2.insert _) (Set.insert_nonempty _ _),
      ⟨insert (s p.1) p.2.1, p.2.2.insert _⟩)) t
  refine ⟨fun t => (st t).1, fun t => (st t).2.1, ⟨rfl, fun t => ?_⟩, rfl⟩
  refine ⟨s (st t).1, hsS _, hsmin _, rfl, hcmem _ _ _, hcmin _ _ _⟩

end existence


section main

/-- **`thm:fcfw`.** For every `T ≥ 1` there are a compact convex body `S ⊆ ℝ^{T+1}` with nonempty
interior, diameter `32` and largest strong convexity constant `1/128` (in the ball convention
`Curved`), containing `0`, and an exposed point `x₀ ∈ S` such that exact FCFW runs for
`f(x) = ‖x‖²/2` (gradient `id`) from `x₀` exist, and every such run satisfies
`f(x_k) - f⋆ = f(x_k) = (2T-k)/(2T³)` for `k ≤ T`. -/
theorem fcfw_lower_bound (T : ℕ) (hT : 1 ≤ T) :
    ∃ (S : Set (EuclideanSpace ℝ (Fin (T+1)))) (x₀ n₀ : EuclideanSpace ℝ (Fin (T+1))),
      IsCompact S ∧ Convex ℝ S ∧ (interior S).Nonempty ∧ Metric.diam S = 32 ∧
      Curved S (1/128) ∧ (∀ β, 1/128 < β → ¬ Curved S β) ∧
      (0 : EuclideanSpace ℝ (Fin (T+1))) ∈ S ∧
      x₀ ∈ S ∧ (∀ z ∈ S, z ≠ x₀ → ⟪n₀, x₀⟫_ℝ < ⟪n₀, z⟫_ℝ) ∧
      (∃ x A, IsExactFCFWRun S (fun y => ‖y‖^2/2) id x A ∧ x 0 = x₀) ∧
      ∀ x A, IsExactFCFWRun S (fun y => ‖y‖^2/2) id x A → x 0 = x₀ →
        ∀ k ≤ T, ‖x k‖^2/2 = (2*T - k : ℝ) / (2*T^3) := by
  refine ⟨fcBody T, fcx T 0, fcN T 0, fcBody_compact, fcBody_convex,
    ⟨_, fcBody_interior hT⟩, fcBody_diam hT, fcBody_curved,
    fun β hβ => fcBody_not_curved hT hβ, zero_mem_fcBody hT,
    by simpa [fcP] using fcP_mem hT (Nat.zero_le T),
    fun z hz hne => fcBody_exposed hT hz hne, ?_, ?_⟩
  · exact exists_exactFCFWRun fcBody_compact ⟨_, zero_mem_fcBody hT⟩
      ((continuous_norm.pow 2).div_const 2) id _
  · intro x A hrun h0 k hk
    rw [(fc_run_trajectory hT hrun h0 k hk).1]
    exact fc_value hT hk


/-- **`thm:fcfw`, "in particular".** Exact FCFW has no `O(T⁻⁴)` guarantee in atom additions on the
class of compact convex `1/128`-strongly convex sets of diameter `32`: no constant `C` bounds the
error after `T` steps by `C/T⁴` for all `T`, all such sets in `ℝ^{T+1}`, all starting atoms and all
exact runs (the error is measured against every point `z ∈ S`, i.e. against `f⋆`). -/
theorem fcfw_no_fourth_power_rate :
    ¬ ∃ C : ℝ, ∀ T : ℕ, 1 ≤ T → ∀ S : Set (EuclideanSpace ℝ (Fin (T+1))),
      IsCompact S → Convex ℝ S → Metric.diam S = 32 → Curved S (1/128) →
      ∀ x A, IsExactFCFWRun S (fun y => ‖y‖^2/2) id x A → x 0 ∈ S →
        ∀ z ∈ S, ‖x T‖^2/2 - ‖z‖^2/2 ≤ C / T^4 := by
  rintro ⟨C, hC⟩
  set T : ℕ := ⌈2 * |C|⌉₊ + 1 with hTdef
  have hT : 1 ≤ T := by omega
  obtain ⟨S, x₀, -, hK, hcv, -, hdiam, hcur, -, h0, hx₀, -, ⟨x, A, hrun, hstart⟩, hval⟩ :=
    fcfw_lower_bound T hT
  have hbound := hC T hT S hK hcv hdiam hcur x A hrun (hstart ▸ hx₀) 0 h0
  rw [hval x A hrun hstart T le_rfl] at hbound
  have hTpos : (0:ℝ) < T := by exact_mod_cast hT
  have hT1 : (1:ℝ) ≤ T := by exact_mod_cast hT
  have hTC : 2 * C < T := by
    have h1 : 2 * |C| ≤ (⌈2 * |C|⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (T:ℝ) = ⌈2 * |C|⌉₊ + 1 := by rw [hTdef]; push_cast; ring
    have := le_abs_self C
    linarith
  have key : (2 * T - T : ℝ) / (2 * T^3) = 1 / (2 * T^2) := by
    field_simp; ring
  simp only [norm_zero] at hbound
  rw [key] at hbound
  have : 1 / (2 * (T:ℝ)^2) ≤ C / T^4 := by linarith [show (0:ℝ)^2/2 = 0 by norm_num]
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at this
  -- `T⁴ ≤ 2 C T²` contradicts `2C < T ≤ T²`
  have hT2 : (T:ℝ) ≤ T^2 := by nlinarith
  nlinarith [pow_pos hTpos 2, pow_pos hTpos 4]

end main

end Lemmata.LinearOracleStronglyConvex.Proof
