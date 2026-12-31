module

public import Lemmata.RollingBallRegret.Geometry
public import Mathlib.Tactic

/-! Payment for tracking the virtual core. An aligned play block uses the
average three blocks earlier. Partial play blocks pay for at most a full
data block and each data block is used only once per level. -/

@[expose] public section
namespace Lemmata.RollingBallRegret.Unknown.Core
open Finset
open scoped RealInnerProductSpace
variable {n L p T : ℕ} {u : Space n}

noncomputable def mean (z : ℕ → Space n) (p L : ℕ) :=
  (L : ℝ)⁻¹ • ∑ i ∈ Ico p (p + L), z i

/-- Zero-based, with data, work, waiting and play blocks in that order. -/
noncomputable def average (z : ℕ → Space n) (L t : ℕ) :=
  mean z (t / L * L - 3 * L) L

theorem mean_cost (z : ℕ → Space n) (u : Space n) (p : ℕ) (hL : 0 < L) :
    L * ‖mean z p L - u‖ ^ 2 ≤ ∑ i ∈ Ico p (p + L), ‖z i - u‖ ^ 2 := by
  let I := Ico p (p + L)
  have hc : I.card = L := by simp [I]
  have hl : 0 < (L : ℝ) := by positivity
  have he : (L : ℝ) • (mean z p L - u) = ∑ i ∈ I, (z i - u) := by
    rw [smul_sub, mean, smul_smul, mul_inv_cancel₀ hl.ne', one_smul,
      sum_sub_distrib, sum_const, hc, Nat.cast_smul_eq_nsmul]
  have ht := norm_sum_le I (fun i => z i - u)
  rw [← he, norm_smul, Real.norm_eq_abs, abs_of_nonneg hl.le] at ht
  have hcs := sum_mul_sq_le_sq_mul_sq I (fun _ => (1 : ℝ)) (fun i => ‖z i - u‖)
  simp only [one_mul, one_pow, sum_const, hc, nsmul_eq_mul, mul_one] at hcs
  apply le_of_mul_le_mul_left _ hl
  rw [← mul_assoc, ← sq, ← mul_pow]
  exact (pow_le_pow_left₀ (by positivity) ht 2).trans hcs

theorem average_eq (z : ℕ → Space n) (h : L ∣ p) {t : ℕ} (ht : t ∈ Ico p (p + L)) :
    average z L t = mean z (p - 3 * L) L := by
  obtain ⟨k, rfl⟩ := h
  obtain ⟨hlo, hhi⟩ := mem_Ico.mp ht
  rw [Nat.mul_comm L k] at hlo hhi ⊢
  rw [average, Nat.div_eq_of_lt_le hlo (by simpa [Nat.add_mul] using hhi)]

theorem data_cost {p : ℕ} (z : ℕ → Space n) (u : Space n) (hL : 0 < L)
    (hp : 3 * L ≤ p) (hdiv : L ∣ p) (hT : p ≤ T) :
    ∑ t ∈ Ico p T, ‖average z L t - u‖ ^ 2 ≤
      ∑ i ∈ Ico (p - 3 * L) T, ‖z i - u‖ ^ 2 := by
  let d := p - 3 * L
  let q := min (p + L) T
  have hpq : p ≤ q := le_min (by omega) hT
  have hqT : q ≤ T := min_le_right ..
  have hq : q ≤ p + L := min_le_left ..
  have hfirst : ∑ t ∈ Ico p q, ‖average z L t - u‖ ^ 2 ≤
      ∑ i ∈ Ico d (d + L), ‖z i - u‖ ^ 2 := by
    calc
      _ = ∑ _t ∈ Ico p q, ‖mean z d L - u‖ ^ 2 := by
        refine sum_congr rfl fun t ht => ?_
        rw [average_eq z hdiv (Ico_subset_Ico le_rfl hq ht)]
      _ ≤ L * ‖mean z d L - u‖ ^ 2 := by
        rw [sum_const, Nat.card_Ico, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show q - p ≤ L by omega)) (sq_nonneg _)
      _ ≤ _ := mean_cost z u d hL
  have hd : d + L ≤ T := by unfold d; omega
  rw [← sum_Ico_consecutive _ hpq hqT, ← sum_Ico_consecutive _ (Nat.le_add_right d L) hd]
  apply add_le_add hfirst
  rcases le_or_gt T (p + L) with h | h
  · rw [show q = T from min_eq_right h, Ico_self, sum_empty]
    exact sum_nonneg fun _ _ => sq_nonneg _
  · rw [show q = p + L from min_eq_left h.le, show d + L = p + L - 3 * L by unfold d; omega]
    exact data_cost (p := p + L) z u hL (by omega) (dvd_add hdiv (dvd_refl _)) h.le
termination_by T - p
decreasing_by omega

/-- The extra prefix has exactly `3L` terms, all before service starts. -/
theorem level_payment (z : ℕ → Space n) (hu : ‖u‖ ≤ 1) (hL : 0 < L)
    (hp : 3 * L ≤ p) (hdiv : L ∣ p) (hz : ∀ i < p, z i = 0) :
    ∑ t ∈ Ico p T, (‖average z L t - u‖ ^ 2 - ‖z t - u‖ ^ 2) ≤ 3 * (L : ℝ) := by
  by_cases hT : p ≤ T
  · have h := data_cost z u hL hp hdiv hT
    rw [← sum_Ico_consecutive _ (Nat.sub_le p (3 * L)) hT] at h
    have hpre : ∑ i ∈ Ico (p - 3 * L) p, ‖z i - u‖ ^ 2 ≤ 3 * (L : ℝ) := by
      calc
        _ ≤ ∑ _i ∈ Ico (p - 3 * L) p, (1 : ℝ) := by
          refine sum_le_sum fun i hi => ?_
          rw [hz i (mem_Ico.mp hi).2, zero_sub, norm_neg]
          nlinarith [norm_nonneg u]
        _ = _ := by simp [Nat.sub_sub_self hp]
    rw [sum_sub_distrib]
    linarith
  · rw [Ico_eq_empty_of_le (le_of_not_ge hT), sum_empty]
    positivity

variable {ι : Type*} [Fintype ι] {v c g : Space n} {w : ι → ℝ} {x : ι → Space n}

/-- Unconstrained minimizer of the linear objective plus the tracking costs. -/
noncomputable def center (w : ι → ℝ) (x : ι → Space n) (g : Space n) :=
  (∑ j, w j)⁻¹ • ((∑ j, w j • x j) - (1 / 2 : ℝ) • g)

/-- Project only onto the top job's halfspace, using its chosen unit normal. -/
noncomputable def update (w : ι → ℝ) (x : ι → Space n) (g v c : Space n) :=
  let y := center w x g
  y - max 0 ⟪v,y - c⟫ • v

theorem update_feasible (hv : ‖v‖ = 1) :
    ⟪v,update w x g v c - c⟫ ≤ 0 := by
  simp only [update, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hv]
  linarith [le_max_right 0 (⟪v,center w x g⟫ - ⟪v,c⟫)]

theorem optimality (hw : 0 < ∑ j, w j) (hv : ‖v‖ = 1) (hu : ⟪v,u - c⟫ ≤ 0)
    {z : Space n} (hz : z = update w x g v c) :
    ⟪g + (2 : ℝ) • (∑ j, w j • (z - x j)), z - u⟫ ≤ 0 := by
  let S := ∑ j, w j
  let y := center w x g
  let d := max 0 ⟪v,y - c⟫
  have he : S • y = (∑ j, w j • x j) - (1 / 2 : ℝ) • g := by
    unfold y center S
    rw [smul_smul, mul_inv_cancel₀ hw.ne', one_smul]
  have hgrad : g + (2 : ℝ) • (∑ j, w j • (z - x j)) = -(2 * S * d) • v := by
    simp only [smul_sub, sum_sub_distrib, ← sum_smul]
    rw [← smul_sub]
    change g + (2 : ℝ) • (S • z - _) = _
    rw [show z = y - d • v from hz, smul_sub S, he]
    module
  rw [hgrad, real_inner_smul_left]
  rcases le_total ⟪v,y - c⟫ 0 with h | h
  · rw [show d = 0 from max_eq_left h]
    simp
  have heq : ⟪v,z - c⟫ = 0 := by
    rw [show z = y - d • v from hz, show d = ⟪v,y - c⟫ from max_eq_right h]
    simp only [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hv]
    ring
  have hd : 0 ≤ d := le_max_left ..
  apply mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg (mul_nonneg (by norm_num) hw.le) hd))
  simp only [inner_sub_right] at hu heq ⊢
  linarith

theorem one_step (hw : 0 < ∑ j, w j) (hv : ‖v‖ = 1) (hu : ⟪v,u - c⟫ ≤ 0)
    {z : Space n} (hz : z = update w x g v c) :
    ⟪g,z - u⟫ + ∑ j, w j * ‖z - x j‖ ^ 2 ≤
      ∑ j, w j * (‖x j - u‖ ^ 2 - ‖z - u‖ ^ 2) := by
  have h := optimality hw hv hu hz
  simp only [inner_add_left, real_inner_smul_left, sum_inner, mul_sum] at h
  have he (j : ι) : w j * (‖x j - u‖ ^ 2 - ‖z - u‖ ^ 2) =
      w j * ‖z - x j‖ ^ 2 - 2 * (w j * ⟪z - x j,z - u⟫) := by
    rw [show x j - u = z - u - (z - x j) by abel, norm_sub_sq_real,
      real_inner_comm (z - x j)]
    ring
  simp_rw [he]
  rw [sum_sub_distrib]
  linarith

/-- Tracking the core, including an incomplete final play block. The
halfspaces can depend on the whole past and need only contain the comparator. -/
theorem payment (z g v c : ℕ → Space n) (L : ι → ℕ) (w : ι → ℝ)
    (hu : ‖u‖ ≤ 1) (hw : ∀ j, 0 ≤ w j) (hs : 0 < ∑ j, w j)
    (hL : ∀ j, 0 < L j) (hp : ∀ j, 3 * L j ≤ p) (hdiv : ∀ j, L j ∣ p)
    (hz : ∀ i < p, z i = 0)
    (hv : ∀ t ∈ Ico p T, ‖v t‖ = 1)
    (hhalf : ∀ t ∈ Ico p T, ⟪v t,u - c t⟫ ≤ 0)
    (hupd : ∀ t ∈ Ico p T, z t = update w (fun j => average z (L j) t) (g t) (v t) (c t)) :
    ∑ t ∈ Ico p T, (⟪g t,z t - u⟫ + ∑ j, w j * ‖z t - average z (L j) t‖ ^ 2) ≤
      3 * ∑ j, w j * (L j : ℝ) := by
  apply (sum_le_sum (s := Ico p T) (fun t ht =>
    one_step hs (hv t ht) (hhalf t ht) (hupd t ht))).trans
  rw [sum_comm, mul_sum]
  apply sum_le_sum
  intro j _
  rw [← mul_sum, mul_left_comm (3 : ℝ)]
  exact mul_le_mul_of_nonneg_left (level_payment z hu (hL j) (hp j) (hdiv j) hz) (hw j)

end Lemmata.RollingBallRegret.Unknown.Core
