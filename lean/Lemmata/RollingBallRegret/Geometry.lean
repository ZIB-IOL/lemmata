module

public import Lemmata.RollingBallRegret.Statement
public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
public import Mathlib.Tactic

/-! Geometry of the unknown body. All facts about its core are derived from
the public rolling condition and the fixed body oracle. -/

@[expose] public section
namespace Lemmata.RollingBallRegret

open scoped RealInnerProductSpace

variable {n : ℕ} {a : Space n} {D r : ℝ} (C : Body a D r)

/-- Centers of certified translates of the radius-`r` ball in the true body. -/
def Body.core : Set (Space n) :=
  {k | ∀ b : Space n, ‖b‖ ≤ r → k + b ∈ C.carrier}

theorem Body.core_subset (hr : 0 ≤ r) : C.core ⊆ C.carrier := by
  intro k hk
  simpa using hk 0 (by simpa using hr)

theorem Body.core_closed : IsClosed C.core := by
  have h : C.core = ⋂ b : {b : Space n // ‖b‖ ≤ r},
      (fun k : Space n => k + b.val) ⁻¹' C.carrier := by
    ext k
    simp [Body.core]
  rw [h]
  exact isClosed_iInter fun b => C.compact.isClosed.preimage (continuous_id.add continuous_const)

theorem Body.core_convex : Convex ℝ C.core := by
  intro k hk l hl u v hu hv huv b hb
  have heq : u • (k + b) + v • (l + b) = u • k + v • l + b := by
    rw [smul_add, smul_add, add_add_add_comm, ← add_smul, huv, one_smul]
  rw [← heq]
  exact C.convex (hk b hb) (hl b hb) hu hv huv

/-- Recover the exact core oracle from a single unit body query. -/
theorem Oracle.core_reply (O : Oracle C) (hr : 0 ≤ r) {q : Space n} (hq : ‖q‖ = 1) :
    O.answer q + r • q ∈ C.core ∧
      ∀ k ∈ C.core, ⟪q, O.answer q + r • q⟫ ≤ ⟪q, k⟫ := by
  have hqq : ⟪q, q⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hq]; norm_num
  constructor
  · intro b hb
    have h := C.rolling (O.answer q) (O.feasible q) (-q) (by simpa using hq)
      (fun x hx => by simpa using O.minimizes q x hx) b hb
    simpa using h
  · intro k hk
    have h := O.minimizes q (k + -(r • q)) (hk _ (by simp [norm_smul, abs_of_nonneg hr, hq]))
    simp only [inner_add_right, inner_neg_right, real_inner_smul_right, hqq, mul_one] at h ⊢
    linarith

noncomputable def unitDirection (x : Space n) : Space n := ‖x‖⁻¹ • x

theorem norm_unitDirection {x : Space n} (hx : x ≠ 0) : ‖unitDirection x‖ = 1 := by
  simp [unitDirection, norm_smul, hx]

theorem inner_unitDirection {x : Space n} (hx : x ≠ 0) : ⟪unitDirection x, x⟫ = ‖x‖ := by
  rw [unitDirection, real_inner_smul_left, real_inner_self_eq_norm_sq]
  field_simp [norm_ne_zero_iff.mpr hx]

/-- Fixed initialization query in positive dimension. -/
noncomputable def firstDirection (hn : 0 < n) : Space n :=
  EuclideanSpace.single (⟨0, hn⟩ : Fin n) 1

@[simp] theorem norm_firstDirection (hn : 0 < n) : ‖firstDirection hn‖ = 1 := by
  simp [firstDirection, EuclideanSpace.single, PiLp.norm_single]

/-- Each comparator (including the anchor) lies within radius `r` of the core.
This derives the parallel-body representation from the original support-pair
condition, without giving the learner a projection oracle. -/
theorem Body.exists_core_near (O : Oracle C) (hn : 0 < n) (hr : 0 ≤ r)
    {u : Space n} (hu : u ∈ C.carrier) : ∃ k ∈ C.core, ‖u - k‖ ≤ r := by
  have hne : C.core.Nonempty := ⟨_, (O.core_reply C hr (norm_firstDirection hn)).1⟩
  obtain ⟨k, hk, hmin⟩ := exists_norm_eq_iInf_of_complete_convex hne C.core_closed.isComplete
    C.core_convex u
  refine ⟨k, hk, ?_⟩
  by_cases h : u - k = 0
  · simpa [h] using hr
  let q := unitDirection (u - k)
  have hq : ‖q‖ = 1 := norm_unitDirection h
  have hqq : ⟪q, q⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hq]; norm_num
  have hrep : ‖u - k‖ • q = u - k := by
    simp [q, unitDirection, smul_smul, h]
  obtain ⟨hz, _⟩ := O.core_reply C hr (q := -q) (by simpa using hq)
  have hi := (norm_eq_iInf_iff_real_inner_le_zero C.core_convex hk).mp hmin _ hz
  rw [← hrep, real_inner_smul_left] at hi
  have hnz := nonpos_of_mul_nonpos_right hi (norm_pos_iff.mpr h)
  have hmax := O.minimizes (-q) u hu
  have hx : ⟪q, u - k⟫ = ‖u - k‖ := inner_unitDirection h
  simp only [inner_sub_right, inner_add_right, inner_neg_left, inner_neg_right,
    real_inner_smul_right, hqq, mul_neg, mul_one] at hx hnz hmax
  linarith

/-- The two outward offsets realize the additional diameter of the ball. -/
theorem Body.core_width (hr : 0 ≤ r) (hD : 2 * r ≤ D)
    {k l : Space n} (hk : k ∈ C.core) (hl : l ∈ C.core) : ‖k - l‖ ≤ D - 2 * r := by
  by_cases h : k - l = 0
  · rw [h, norm_zero]; linarith
  let q := unitDirection (k - l)
  have hq : ‖q‖ = 1 := norm_unitDirection h
  have hqq : ⟪q, q⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hq]; norm_num
  have hb : ‖r • q‖ ≤ r := by simp [norm_smul, abs_of_nonneg hr, hq]
  have hd := C.diameter _ (hk _ hb) _ (hl (-(r • q)) (by simpa using hb))
  have hi := real_inner_le_norm q (k + r • q - (l + -(r • q)))
  rw [hq, one_mul] at hi
  have hx : ⟪q, k - l⟫ = ‖k - l‖ := inner_unitDirection h
  simp only [inner_sub_right, inner_add_right, inner_neg_right, real_inner_smul_right, hqq,
    mul_one] at hi hx
  linarith

theorem Body.core_distance (hr : 0 ≤ r) (hD : 2 * r ≤ D)
    {k u : Space n} (hk : k ∈ C.core) (hu : u ∈ C.carrier) : ‖k - u‖ ≤ D - r := by
  by_cases h : k - u = 0
  · rw [h, norm_zero]; linarith
  let q := unitDirection (k - u)
  have hq : ‖q‖ = 1 := norm_unitDirection h
  have hqq : ⟪q, q⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hq]; norm_num
  have hd := C.diameter _ (hk (r • q) (by simp [norm_smul, abs_of_nonneg hr, hq])) u hu
  have hi := real_inner_le_norm q (k + r • q - u)
  rw [hq, one_mul] at hi
  have hx : ⟪q, k - u⟫ = ‖k - u‖ := inner_unitDirection h
  simp only [inner_sub_right, inner_add_right, real_inner_smul_right, hqq, mul_one] at hi hx
  linarith

end Lemmata.RollingBallRegret
