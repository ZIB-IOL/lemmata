module

public import Lemmata.RollingBallRegret.Unknown.Replies
public import Mathlib.Tactic

/-! Return to the public anchor, gradient bound, and physical units.
The number of rounds spent on the anchor is truncated at the horizon. -/

@[expose] public section
namespace Lemmata.RollingBallRegret.Unknown.Plan
open Real Finset Grid Core
open scoped RealInnerProductSpace
variable {n T m : ℕ} {D b L : ℝ} {a o u : Space n} {U : Units T m} {G : Grid U}
  (P : Plan G)

noncomputable def masked (L : ℝ) (g : ℕ → Space n) (t : ℕ) :=
  if t < 3 * P.calendar.N then 0 else L⁻¹ • g t

theorem masked_norm {g : ℕ → Space n} (hL : 0 < L)
    (hg : ∀ t < T, ‖g t‖ ≤ L) (t : ℕ) (ht : t < T) : ‖P.masked L g t‖ ≤ 1 := by
  unfold masked
  split
  · simp
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), inv_mul_le_iff₀ hL, mul_one]
  exact hg t ht

theorem physical_step {x y g : Space n} {S : Set (Space n)}
    (f : Fits U D b) (hL : 0 < L) (hg : ‖g‖ ≤ L)
    (hc : (x,y) ∈ coupled S D b U.a o) :
    ⟪g,x - u⟫ ≤ L * (D - 2 * b) *
      (⟪L⁻¹ • g,y - localPoint D b o u⟫ + (U.a - b / (D - 2 * b))) := by
  have hd := f.width
  have hn : ‖L⁻¹ • g‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), inv_mul_le_iff₀ hL, mul_one]
    exact hg
  have h := (real_inner_le_norm (L⁻¹ • g) (localPoint D b o x - y)).trans
    ((mul_le_of_le_one_left (norm_nonneg _) hn).trans (coupled_gap f hc))
  have he : x - u = (D - 2 * b) • (localPoint D b o x - localPoint D b o u) := by
    rw [localPoint, localPoint, ← smul_sub, smul_smul, mul_inv_cancel₀ hd.ne', one_smul,
      sub_sub_sub_cancel_right]
  conv_lhs =>
    rw [he, ← show L • (L⁻¹ • g) = g by rw [smul_smul, mul_inv_cancel₀ hL.ne', one_smul],
      real_inner_smul_left, real_inner_smul_right, ← mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (mul_pos hL hd).le
  simp only [inner_sub_right] at h ⊢
  linarith

theorem anchor_cost {x g : ℕ → Space n} {C : Body a D b} (hu : u ∈ C.carrier)
    (f : Fits U D b) (hL : 0 < L) (hg : ∀ t < T, ‖g t‖ ≤ L)
    (hx : ∀ t < 3 * P.calendar.N, t < T → x t = a) :
    ∑ t ∈ range (min (3 * P.calendar.N) T), ⟪g t,x t - u⟫ ≤
      1376256 * baseline D L T := by
  have hD : 0 ≤ D := by linarith [f.width, f.nonneg]
  have hs : √((T : ℝ) / m) ≤ √T := Real.sqrt_le_sqrt
    (div_le_self (by positivity) (by exact_mod_cast U.hm))
  have hsize : (↑(min (3 * P.calendar.N) T) : ℝ) ≤ 1376256 * √T :=
    (Nat.cast_le.mpr (min_le_left ..)).trans
      (P.warmup.trans (mul_le_mul_of_nonneg_left hs (by norm_num)))
  calc
    _ ≤ ∑ _t ∈ range (min (3 * P.calendar.N) T), L * D := by
      refine sum_le_sum fun t ht => ?_
      obtain ⟨hl,hr⟩ := lt_min_iff.mp (mem_range.mp ht)
      rw [hx t hl hr]
      exact (real_inner_le_norm ..).trans
        (mul_le_mul (hg t hr) (C.diameter _ C.anchor_mem _ hu) (norm_nonneg _) hL.le)
    _ ≤ _ := by
      rw [sum_const, card_range, nsmul_eq_mul, baseline]
      linarith only [mul_le_mul_of_nonneg_right hsize (mul_nonneg hL.le hD)]

theorem suffix_cost {x g Y : ℕ → Space n} {S : ℕ → Set (Space n)}
    (f : Fits U D b) (hL : 0 < L) (hg : ∀ t < T, ‖g t‖ ≤ L)
    (hc : ∀ t ∈ Ico (3 * P.calendar.N) T, (x t,Y t) ∈ coupled (S t) D b U.a o)
    (hs : ∑ t ∈ Ico (3 * P.calendar.N) T,
        ⟪P.masked L g t,Y t - localPoint D b o u⟫ ≤ 1300000000 * U.goal) :
    ∑ t ∈ Ico (3 * P.calendar.N) T, ⟪g t,x t - u⟫ ≤
      3900000003 * (L * (penalty D (fourthRoot T m) b * √((T : ℝ) / m))) := by
  let I := Ico (3 * P.calendar.N) T
  have hd := f.width
  have hsize : (I.card : ℝ) ≤ T := by
    rw [show I.card = T - 3 * P.calendar.N from Nat.card_Ico _ _]
    exact_mod_cast Nat.sub_le T _
  have hr := (mul_le_mul_of_nonneg_right hsize (sub_nonneg.mpr f.le)).trans f.raise
  have hscale : L * (D - 2 * b) * U.goal ≤
      3 * (L * (penalty D (fourthRoot T m) b * √((T : ℝ) / m))) := by
    unfold Units.goal
    linarith only [mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right f.convert (Real.sqrt_nonneg ((T : ℝ) / m))) hL.le]
  calc
    _ ≤ ∑ t ∈ I, L * (D - 2 * b) * (⟪P.masked L g t,Y t - localPoint D b o u⟫ +
        (U.a - b / (D - 2 * b))) := by
      refine sum_le_sum fun t ht => ?_
      rw [masked, ite_eq_right (not_lt.mpr (mem_Ico.mp ht).1)]
      exact physical_step f hL (hg _ (mem_Ico.mp ht).2) (hc t ht)
    _ ≤ L * (D - 2 * b) * (1300000000 * U.goal + U.goal) := by
      rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_left (add_le_add hs hr) (mul_pos hL hd).le
    _ ≤ _ := by linarith only [hscale]

/-- Obligations on a valid run. They concern only the update and the
per-play job path. Each mixture uses actual replies from the transcript through
that play. -/
structure Run (C : Body a D b) (L : ℝ) (x g : ℕ → Space n) (S : ℕ → Set (Space n)) where
  origin : Space n
  core : origin ∈ C.core
  z : ℕ → Space n
  v : ℕ → Space n
  c : ℕ → Space n
  Y : ℕ → Space n
  early : ∀ t < 3 * P.calendar.N, t < T → x t = a
  zero : ∀ i < 3 * P.calendar.N, z i = 0
  unit : ∀ t ∈ Ico (3 * P.calendar.N) T, ‖v t‖ = 1
  support : ∀ t ∈ Ico (3 * P.calendar.N) T,
    ∀ k ∈ C.core, ⟪v t,localPoint D b origin k - c t⟫ ≤ 0
  step : ∀ t ∈ Ico (3 * P.calendar.N) T, z t =
    update (fun i : Fin (G.d + 1) => 29 / (U.a * mass i))
      (fun i => average z (P.calendar.L i) t) (P.masked L g t) (v t) (c t)
  path : ∀ t ∈ Ico (3 * P.calendar.N) T, P.Path z (P.masked L g) t (Y t)
  mix : ∀ t ∈ Ico (3 * P.calendar.N) T, (x t,Y t) ∈ coupled (S t) D b U.a origin

theorem physical {x g : ℕ → Space n} {C : Body a D b} {S : ℕ → Set (Space n)}
    (hn : 0 < n) (O : Oracle C) (f : Fits U D b) (hL : 0 < L)
    (hg : ∀ t < T, ‖g t‖ ≤ L) (R : P.Run C L x g S) (hu : u ∈ C.carrier) :
    ∑ t ∈ range T, ⟪g t,x t - u⟫ ≤ 4000000000 * rate D L T m b := by
  obtain ⟨k,hk,w,hu',hw,he⟩ := local_comparator O f hn R.core hu
  have hs := P.served hu' hw R.zero (fun t ht => by simp [masked, ht])
    (P.masked_norm hL hg) R.unit (fun t ht => R.support t ht k hk) R.step R.path
  rw [← he] at hs
  have h₁ := P.anchor_cost hu f hL hg R.early
  have h₂ := P.suffix_cost f hL hg R.mix hs
  have hD : 0 ≤ D := by linarith [f.width, f.nonneg]
  have hp := (penalty_bounds (fourthRoot_pos U.ht U.hm)
    (show b ∈ Set.Icc 0 (D / 2) from ⟨f.nonneg, by linarith [f.width]⟩)).1
  rw [← sum_range_add_sum_Ico _ (min_le_right (3 * P.calendar.N) T),
    show Ico (min (3 * P.calendar.N) T) T = Ico (3 * P.calendar.N) T by
      ext t; simp only [mem_Ico]; omega]
  unfold baseline at h₁
  unfold rate
  linarith only [h₁,h₂,show 0 ≤ L * (D * √T) by positivity,
    show 0 ≤ L * (penalty D (fourthRoot T m) b * √((T : ℝ) / m)) by positivity]

end Lemmata.RollingBallRegret.Unknown.Plan
