module

public import Lemmata.RollingBallRegret.Unknown.Pair
public import Mathlib.Tactic

/-! Advancing the target and summing pair estimates. The floor in the
one-pair recurrence is paid only once, even when the increment is negative. -/

@[expose] public section
namespace Lemmata.RollingBallRegret.Unknown.Refresh
open scoped RealInnerProductSpace
variable {n : ℕ} {a b k l ρ s : ℝ} {g v x y x' y' w d : Space n}

/-- Absorb the directional error using the room left in the unit ball. -/
theorem advance_cost (ha : 0 < a) (hv : ‖v‖ = 1) (hw : ‖w‖ ≤ 1) (d : Space n) :
    ⟪v,d⟫ - a / 8 * (1 - ⟪v,w⟫) ≤ ⟪w,d⟫ + 4 * ‖d‖ ^ 2 / a := by
  have he : ‖v - w‖ ^ 2 ≤ 2 * (1 - ⟪v,w⟫) := by
    rw [norm_sub_sq_real, hv]
    nlinarith [norm_nonneg w]
  have hi := real_inner_le_norm (v - w) d
  rw [inner_sub_left] at hi
  rw [← sub_le_iff_le_add', le_div_iff₀ ha]
  nlinarith only [mul_le_mul_of_nonneg_left hi ha.le,
    mul_le_mul_of_nonneg_left he (sq_nonneg a), sq_nonneg (a * ‖v - w‖ - 8 * ‖d‖)]

/-- The two size conditions follow at every level from the minimum job
size and the bottom scale. Numerical constants are chosen for the floor. -/
theorem floor_cost (ha : 0 < a) (hρ : 0 ≤ ρ) (hk : 4096 ≤ k) (hak : 4096 ≤ a ^ 2 * k)
    (hb : b = ρ / k) (hl : l = 64 / (a * k)) :
    a * l ≤ 1 ∧ l < 1 ∧
    a * b + 6 * b / l + ρ * l + 4 * b * a * l ^ 2 ≤ a * ρ / 8 := by
  have hk0 : 0 < k := by linarith
  have hl0 : 0 < l := by rw [hl]; positivity
  have hb0 : 0 ≤ b := by rw [hb]; positivity
  have hal : a * l ≤ 1 / 64 := by
    rw [hl, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left hk ha.le]
  have hla : l ≤ a / 64 := by
    rw [hl, div_le_iff₀ (by positivity)]
    linarith
  have hl2 : l ^ 2 ≤ 1 / 4096 := by
    nlinarith only [hal, mul_le_mul_of_nonneg_right hla hl0.le]
  have hab : a * b ≤ a * ρ / 4096 := by
    rw [hb, ← mul_div_assoc]
    exact div_le_div_of_nonneg_left (by positivity) (by norm_num) hk
  have he : 6 * b / l = 3 * a * ρ / 32 := by rw [hb, hl]; field_simp; ring
  refine ⟨by linarith, by nlinarith, ?_⟩
  have h₁ := mul_le_mul_of_nonneg_left hla hρ
  have h₂ := mul_le_mul_of_nonneg_left hl2 (show 0 ≤ 4 * b * a by positivity)
  linarith only [h₁, h₂, he, hab, mul_nonneg ha.le hρ]

/-- Pair recurrence (sweep). The last hypothesis is the supporting-direction
estimate before applying `advance_cost`. At the top this uses the best scoring
call, and below the top the direction is `g` itself. -/
theorem sweep {l₁ l₂ R : ℝ} {e δ u : Space n}
    (ha : 0 < a) (hρ : 0 ≤ ρ) (hk : 4096 ≤ k) (hak : 4096 ≤ a ^ 2 * k)
    (hb : b = ρ / k) (hl : l = 64 / (a * k))
    (hg : ‖g‖ = 1) (hs : 0 ≤ s) (he : e + δ = s • g)
    (hv : v = unitDirection (g + l • y))
    (h₁ : l / 2 ≤ l₁) (h₂ : l / 2 ≤ l₂) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (hkeep : ‖y'‖ ≤ ‖x'‖) (hcharge : R + charge b l₁ x + charge b l₂ y ≤ ρ * l)
    (hgain : 0 ≤ gain g l x x' + gain g l y y')
    (hu : ‖u‖ = 1) (hw : ‖w‖ ≤ 1)
    (hscore : ⟪g,δ⟫ - b * (gain g l x x' + gain g l y y') ≤
      2 * b * (a / 4 + ⟪u,d⟫ - a / 8 * (1 - ⟪u,w⟫))) :
    ‖e + δ - b • ((x' - x) + (y' - y) + a • v)‖ + (R + charge b l x') ≤
      max (a * ρ / 8)
        (‖e‖ + (R + charge b l₁ x + charge b l₂ y) +
          2 * b * (⟪w,d⟫ - a / 4 + (4 * ‖d‖ ^ 2 / a + 2 * a * l ^ 2))) := by
  have hk0 : 0 < k := by linarith
  have hl0 : 0 < l := by rw [hl]; positivity
  have hb0 : 0 ≤ b := by rw [hb]; positivity
  obtain ⟨hal, hl1, hfloor⟩ := floor_cost ha hρ hk hak hb hl
  have hv1 : ‖v‖ = 1 := by
    rw [hv]
    exact norm_unitDirection (tilt_ne_zero hg hl0.le ((mul_le_of_le_one_right hl0.le hy).trans_lt hl1))
  have hclose : ‖g - v‖ ≤ 2 * l := hv ▸ tilt_close hg hl0.le hl1 hy
  rw [he]
  apply (one_pair (R := R) hg hv1 ha.le hb0 hl0 hal hclose hs h₁ h₂ hx hy hkeep).trans
  rcases le_total (s - a * b) (a * b + 6 * b / l) with h | h
  · rw [max_eq_right h]
    apply le_max_of_le_left
    linarith only [hfloor, hcharge, mul_nonneg hb0 hgain]
  · rw [max_eq_left h]
    apply le_max_of_le_right
    have hi := congrArg (fun z => ⟪g,z⟫) he
    simp only [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hg,
      one_pow, mul_one] at hi
    have hge := real_inner_le_norm g e
    rw [hg, one_mul] at hge
    have hc := mul_le_mul_of_nonneg_left (advance_cost ha hu hw d)
      (show 0 ≤ 2 * b by positivity)
    linarith only [hi, hge, hc, hscore]

/-- The envelope after `N` steps includes all possible last visits to the
floor. Its two endpoint bounds allow a signed drift in the target. -/
theorem iterate_floor {N : ℕ} {E : ℕ → ℝ} {F Δ : ℝ}
    (step : ∀ i < N, E (i + 1) ≤ max F (E i + Δ)) :
    E N ≤ max (F + max 0 (N * Δ)) (E 0 + N * Δ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hprev := ih fun i hi => step i (by omega)
    apply (step N (by omega)).trans
    push_cast
    apply max_le
    · exact le_max_of_le_left (le_add_of_nonneg_right (le_max_left ..))
    apply (add_le_add_left hprev Δ).trans
    rw [← max_add_add_right]
    apply max_le
    · apply le_max_of_le_left
      rcases le_total 0 ((N : ℝ) * Δ) with h | h
      · rw [max_eq_right h]
        linarith only [le_max_right 0 (((N : ℝ) + 1) * Δ)]
      · rw [max_eq_left h]
        have hΔ : Δ ≤ ((N : ℝ) + 1) * Δ ∨ Δ ≤ 0 := by
          rcases le_total Δ 0 with h' | h'
          · exact Or.inr h'
          · exact Or.inl (by nlinarith [Nat.cast_nonneg (α := ℝ) N])
        rcases hΔ with h' | h' <;>
          linarith only [h', le_max_left 0 (((N : ℝ) + 1) * Δ),
            le_max_right 0 (((N : ℝ) + 1) * Δ)]
    · exact le_max_of_le_right (by linarith)

/-- Telescope a level even if the sweep floor was hit in the middle.
`D₀,D₁` are the two endpoint offsets and `B` is the total nonnegative error. -/
theorem level {N : ℕ} {E : ℕ → ℝ} {F Δ D₀ D₁ Q B : ℝ}
    (step : ∀ i < N, E (i + 1) ≤ max F (E i + Δ))
    (hΔ : N * Δ = D₁ - D₀ + B) (hB : 0 ≤ B)
    (h₀ : F - Q ≤ D₀) (h₁ : F - Q ≤ D₁) :
    E N - D₁ ≤ max (E 0 - D₀) Q + B := by
  rw [sub_le_iff_le_add]
  apply (iterate_floor step).trans
  rw [hΔ]
  apply max_le
  · have := le_max_right (E 0 - D₀) Q
    rcases le_total 0 (D₁ - D₀ + B) with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  · linarith [le_max_left (E 0 - D₀) Q]

end Lemmata.RollingBallRegret.Unknown.Refresh
