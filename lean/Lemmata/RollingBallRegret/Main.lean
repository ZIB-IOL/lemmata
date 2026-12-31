module

public import Lemmata.RollingBallRegret.SimultaneousBudget
public import Lemmata.RollingBallRegret.Geometric.Analysis
public import Lemmata.RollingBallRegret.Segment

/-! Sharp regret for a linear minimization oracle on a parallel body.
`Strategies` quantifies a single unknown-radius policy before the radius.
`Laws` supplies finite distributions of fixed instances for the lower bounds. -/

public section
namespace Lemmata.RollingBallRegret

open Rates Real

-- DOCS_BEGIN_MAIN
theorem sharp_regret :
    Strategies ∧ Laws ∧
    ∀ (info : Information) (unique : Bool), ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ T m : ℕ, 0 < T → 0 < m → ∀ D L r : ℝ, 0 < L → 0 < r → 2*r ≤ D →
        (let s := (D - 2*r) * ((m : ℝ)*T)^(-(1/4 : ℝ))
         let F := L * (D * √T + T*s^2/r * phi info (r/s))
         let V := certifiedValue info unique T m D L r
         c * F ≤ V ∧ V ≤ C * F) := by
  refine ⟨strategies, laws, ?_⟩
  intro info unique
  obtain ⟨c, hc, h⟩ := certified_rates info
  exact ⟨c, constant info, hc, by cases info <;> norm_num [constant], h unique⟩
-- DOCS_END_MAIN

/-- At a fixed interior ratio the unknown-radius penalty is logarithmic
for one call and bounded exactly at a log-squared budget or above. -/
theorem fixed_ratio_budget (unique : Bool) {ρ : ℝ} (hp : 0 < ρ) (hd : 2*ρ < 1) :
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ T m : ℕ, 0 < T → 0 < m →
      ∀ D L : ℝ, 0 < D → 0 < L →
        let F := L * (D * √T) * (1 + log (2*T) / √m)
        let V := certifiedValue .unknown unique T m D L (ρ*D)
        c * F ≤ V ∧ V ≤ C * F) ∧
    (∀ calls : ℕ → ℕ, (∀ T, 0 < T → 0 < calls T) →
      (UniformSqrt calls unique ↔ Enough calls)) :=
  ⟨(certified_bounds unique).fixed_ratio hp hd,
    fun _ hm => simultaneous_budget_iff unique hm⟩

/-- All feasible sets compatible with a finite record, intersected. -/
theorem certified_hull {n : ℕ} {a : Space n} {D r : ℝ} {ι : Type*} [Finite ι]
    (q y : ι → Space n) (hr : 0 < r) (C : Body a D r) (O : Oracle C)
    (h : ∀ i, O.answer (q i) = y i) :
    Unknown.certifiedSet a D q y = convexHull ℝ (insert a (Set.range y)) :=
  Unknown.hull_certification q y hr C O h

open Geometric
open scoped RealInnerProductSpace

/-- All active calls pay for the distance left to the final ball. -/
theorem round_drop {n m : ℕ} {a : Space n} {D r : ℝ} (C : Body a D r) (O : Oracle C)
    (hr : 0 ≤ r) {p : State n} (hk : p.2 ∈ C.core) {rep : ℕ → Space n}
    (hrep : ∀ j < m, rep j = O.answer (slotQuery r (runSlots D r p rep j))) :
    (let q := runSlots D r p rep m
     let E := clipError r q
     q.2 ∈ C.core ∧ ∀ u ∈ C.carrier,
       m * (E^2 / 2 * ((r + E) / (r + E + 2*D))^2) ≤ potential u p - potential u q) := by
  simpa only [Geometric.drop, add_sub_cancel_left] using (Geometric.batch C O hr hk hrep)

/-- The distance to the ball is at most quadratic in a tangent displacement. -/
theorem tangential_motion {n : ℕ} (u v : Space n) {a : ℝ}
    (ha : 0 < a) (hv : ‖v‖ = 1) (hu : ⟪v, u⟫ = 0) :
    Metric.infDist (a • v + u) (Metric.closedBall (0 : Space n) a) =
      √(a^2 + ‖u‖^2) - a ∧ √(a^2 + ‖u‖^2) - a ≤ ‖u‖^2 / (2*a) := by
  have hs : ‖a • v + u‖ ^ 2 = a^2 + ‖u‖^2 := by
    rw [norm_add_sq_real, real_inner_smul_left, hu, norm_smul, hv, Real.norm_eq_abs, abs_of_pos ha]
    ring
  have hn : ‖a • v + u‖ = √(a^2 + ‖u‖^2) := by rw [← hs, Real.sqrt_sq (norm_nonneg _)]
  have hle : a ≤ ‖a • v + u‖ := by nlinarith [norm_nonneg (a • v + u), sq_nonneg ‖u‖]
  rw [← hn]
  constructor
  · apply le_antisymm
    · have hm : clip a (a • v + u) ∈ Metric.closedBall (0 : Space n) a := by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact norm_clip_le ha.le _
      refine (Metric.infDist_le_dist_of_mem hm).trans ?_
      rw [dist_eq_norm, clip_error ha.le, max_eq_right (sub_nonneg.mpr hle)]
    · refine (Metric.le_infDist ⟨0, Metric.mem_closedBall_self ha.le⟩).2 ?_
      intro p hp
      rw [Metric.mem_closedBall, dist_zero_right] at hp
      rw [dist_eq_norm]
      linarith [norm_sub_norm_le (a • v + u) p]
  · apply (le_div_iff₀ (by positivity : 0 < 2*a)).2
    nlinarith [sq_nonneg (‖a • v + u‖ - a)]

end Lemmata.RollingBallRegret
