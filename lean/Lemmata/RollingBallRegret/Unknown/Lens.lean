module

public import Lemmata.RollingBallRegret.Unknown.UniqueGeometry
public import Lemmata.RollingBallRegret.Unknown.Maximum
public import Lemmata.RollingBallRegret.Stadium
public import Mathlib.Tactic

/-! The two-disk core for the fixed planar lower bound. The same proof
covers zero core width, when the parallel body is a ball. -/

@[expose] public section
namespace Lemmata.RollingBallRegret.Unknown.Lens
open Minimax
open scoped RealInnerProductSpace Pointwise
variable {d D r : ℝ}

noncomputable def core (d : ℝ) : Set (Space 2) :=
  Metric.closedBall (d • axisY) (Real.sqrt (2 * d ^ 2)) ∩
  Metric.closedBall (-(d • axisY)) (Real.sqrt (2 * d ^ 2))

theorem compact (d : ℝ) : IsCompact (core d) :=
  (isCompact_closedBall _ _).inter_right Metric.isClosed_closedBall

theorem strict (d : ℝ) : StrictConvex ℝ (core d) :=
  (strictConvex_closedBall ..).inter (strictConvex_closedBall ..)

theorem mem {x : Space 2} : x ∈ core d ↔
    ‖x‖ ^ 2 - 2 * (d * ⟪axisY,x⟫) ≤ d ^ 2 ∧
    ‖x‖ ^ 2 + 2 * (d * ⟪axisY,x⟫) ≤ d ^ 2 := by
  simp only [core, Set.mem_inter_iff, Metric.mem_closedBall, dist_eq_norm, sub_neg_eq_add,
    Real.le_sqrt (norm_nonneg _) (by positivity : 0 ≤ 2 * d ^ 2),
    norm_sub_sq_real, norm_add_sq_real, real_inner_smul_right, real_inner_comm x axisY,
    norm_smul, norm_axisY, mul_one, Real.norm_eq_abs, sq_abs]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

theorem zero_mem (d : ℝ) : (0 : Space 2) ∈ core d := by
  simp [mem, sq_nonneg]

theorem endpoints (d : ℝ) : d • axisX ∈ core d ∧ -(d • axisX) ∈ core d := by
  simp [mem, norm_smul, sq_abs, real_inner_smul_right]

theorem bounded (hd : 0 ≤ d) {x : Space 2} (hx : x ∈ core d) : ‖x‖ ≤ d := by
  obtain ⟨h₁,h₂⟩ := mem.mp hx
  nlinarith only [h₁,h₂,hd,norm_nonneg x]

/-- At the right endpoint, the enclosing disk centered below the axis
provides a second normal distinct from the horizontal one. -/
theorem corner (hd : 0 ≤ d) :
    ∃ w : Space 2, ‖w‖ = 1 ∧ axisX ≠ w ∧
      ∀ y ∈ core d, ⟪w,y⟫ ≤ ⟪w,d • axisX⟫ := by
  let v := axisX + axisY
  have hp : ⟪axisY,v⟫ = 1 := by simp [v, inner_add_right]
  have hv : v ≠ 0 := by intro he; simp [he] at hp
  have hn := norm_pos_iff.mpr hv
  refine ⟨unitDirection v, norm_unitDirection hv, ?_, ?_⟩
  · intro he
    have hh := congrArg (fun z => ⟪axisY,z⟫) he
    simp [unitDirection, real_inner_smul_right, hp] at hh
    exact hn.ne hh
  intro y hy
  have h₁ := Metric.mem_closedBall.mp hy.2
  have h₂ : ‖y + d • axisY‖ ≤ d * ‖v‖ := by
    rw [dist_eq_norm, sub_neg_eq_add] at h₁
    apply h₁.trans
    have hs : ‖v‖ ^ 2 = 2 := by
      have hxy : ⟪axisX,axisY⟫ = 0 := (real_inner_comm _ _).trans perp_axes
      norm_num [v, norm_add_sq_real, hxy]
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity, by rw [mul_pow, hs]; linarith⟩
  have hh := (real_inner_le_norm v _).trans (mul_le_mul_of_nonneg_left h₂ hn.le)
  rw [inner_add_right, real_inner_smul_right] at hh
  have he : ‖v‖ ^ 2 = ⟪v,axisX⟫ + ⟪v,axisY⟫ := by
    rw [← inner_add_right, ← real_inner_self_eq_norm_sq]
  rw [unitDirection, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith only [hh, congrArg (d * ·) he]

theorem width (hd : 2 * r ≤ D) :
    ∀ x ∈ core ((D - 2 * r) / 2), ∀ y ∈ core ((D - 2 * r) / 2), ‖x - y‖ ≤ D - 2 * r := by
  intro x hx y hy
  have h : 0 ≤ (D - 2 * r) / 2 := by linarith
  linarith [bounded h hx, bounded h hy, norm_sub_le x y]

noncomputable def body (hd : 2 * r ≤ D) (hr : 0 ≤ r) : Body (0 : Space 2) D r :=
  Body.parallel _ (compact _) (strict _).convex hr (width hd)
    ⟨0, zero_mem _, 0, by simpa using hr, zero_add _⟩

theorem unique (hd : 2 * r ≤ D) (hr : 0 ≤ r) : UniqueMin (body hd hr) :=
  UniqueMin.of_strict ((strict _).add (strictConvex_closedBall ..))

theorem extremes (hd : 2 * r ≤ D) (hr : 0 ≤ r) :
    (D/2) • axisX ∈ (body hd hr).carrier ∧ -((D/2) • axisX) ∈ (body hd hr).carrier := by
  have he : ((D-2*r)/2) • axisX + r • axisX = (D/2) • axisX := by rw [← add_smul]; congr 1; ring
  have hb : ‖r • axisX‖ ≤ r := by simp [norm_smul, abs_of_nonneg hr]
  exact ⟨⟨_, (endpoints _).1, _, by simpa [Metric.mem_closedBall] using hb, he⟩,
    ⟨_, (endpoints _).2, -(r • axisX), by simpa [Metric.mem_closedBall] using hb, by
      change -_ + -_ = -_; rw [← neg_add, he]⟩⟩

theorem diameter (hd : 2 * r ≤ D) (hr : 0 ≤ r) : Metric.diam (body hd hr).carrier = D := by
  have hD : 0 ≤ D := by linarith
  refine le_antisymm (Metric.diam_le_of_forall_dist_le hD fun x hx y hy => ?_) ?_
  · rw [dist_eq_norm]
    exact (body hd hr).diameter x hx y hy
  have h := extremes hd hr
  have hi := Metric.dist_le_diam_of_mem (body hd hr).compact.isBounded h.1 h.2
  rwa [dist_eq_norm, sub_neg_eq_add, ← add_smul, show D/2+D/2=D by ring,
    norm_smul, norm_axisX, Real.norm_eq_abs, abs_of_nonneg hD, mul_one] at hi

theorem maximum (hd : 2 * r ≤ D) (hr : 0 ≤ r) : MaximumRadius (body hd hr) := by
  have h : 0 ≤ (D - 2 * r) / 2 := by linarith
  obtain ⟨w, hw, hne, hmax⟩ := corner h
  intro R B he
  refine radius_le_of_two_normals (endpoints _).1 norm_axisX hw hne ?_ hmax hr B he
  intro y hy
  apply (real_inner_le_norm ..).trans
  simpa [real_inner_smul_right, real_inner_self_eq_norm_sq] using bounded h hy

end Lemmata.RollingBallRegret.Unknown.Lens
