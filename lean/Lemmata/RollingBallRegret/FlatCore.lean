module

public import Lemmata.RollingBallRegret.FiniteOracle
public import Mathlib.Tactic

/-! Exact diameter and maximum inscribed-ball radius for parallel bodies with
antipodal anchors and a flat core. -/

@[expose] public section
namespace Lemmata.RollingBallRegret.Minimax
open scoped Pointwise RealInnerProductSpace
variable {n : ℕ} {D r : ℝ}

structure FlatCore (n : ℕ) (D r : ℝ) where
  core : Set (Space n)
  compact : IsCompact core
  convex : Convex ℝ core
  axis : Space n
  normal : Space n
  axis_unit : ‖axis‖ = 1
  normal_unit : ‖normal‖ = 1
  zero_mem : (0 : Space n) ∈ core
  plus_mem : ((D-2*r)/2) • axis ∈ core
  minus_mem : -(((D-2*r)/2) • axis) ∈ core
  bounded : ∀ x ∈ core, ‖x‖ ≤ (D-2*r)/2
  flat : ∀ x ∈ core, ⟪normal,x⟫ = 0

variable (K : FlatCore n D r)

theorem FlatCore.width : ∀ x ∈ K.core, ∀ y ∈ K.core, ‖x-y‖ ≤ D-2*r := by
  intro x hx y hy
  linarith [norm_sub_le x y,K.bounded x hx,K.bounded y hy]

theorem FlatCore.anchor (hr : 0 ≤ r) : (0 : Space n) ∈ K.core + Metric.closedBall 0 r :=
  ⟨0,K.zero_mem,0,by simpa using hr,zero_add _⟩

noncomputable def FlatCore.body (hr : 0 ≤ r) : Body (0 : Space n) D r :=
  Body.parallel K.core K.compact K.convex hr K.width (K.anchor hr)

theorem FlatCore.extremes (hr : 0 ≤ r) :
    (D/2) • K.axis ∈ (K.body hr).carrier ∧ -((D/2) • K.axis) ∈ (K.body hr).carrier := by
  have he : ((D-2*r)/2) • K.axis + r • K.axis = (D/2) • K.axis := by rw [← add_smul]; congr 1; ring
  have hb : ‖r • K.axis‖ ≤ r := by simp [norm_smul,K.axis_unit,abs_of_nonneg hr]
  exact ⟨⟨_,K.plus_mem,_,by simpa [Metric.mem_closedBall] using hb,he⟩,
    ⟨_,K.minus_mem,-(r • K.axis),by simpa [Metric.mem_closedBall] using hb,by
      change -_ + -_ = -_; rw [← neg_add,he]⟩⟩

theorem FlatCore.diameter_exact (hr : 0 ≤ r) (hd : 0 ≤ D) : Metric.diam (K.body hr).carrier = D := by
  apply le_antisymm (Metric.diam_le_of_forall_dist_le hd fun x hx y hy => by
    rw [dist_eq_norm]; exact (K.body hr).diameter x hx y hy)
  have ext := K.extremes hr
  have h := Metric.dist_le_diam_of_mem (K.body hr).compact.isBounded ext.1 ext.2
  rw [dist_eq_norm,sub_neg_eq_add,← add_smul,show D/2+D/2=D by ring,norm_smul,K.axis_unit,
    Real.norm_eq_abs,abs_of_nonneg hd,mul_one] at h
  exact h

theorem FlatCore.radius_max (hr : 0 ≤ r) (v : Space n) {R : ℝ} (hR : 0 ≤ R)
    (ball : ∀ b : Space n, ‖b‖ ≤ R → v+b ∈ (K.body hr).carrier) : R ≤ r := by
  have width (x : Space n) (hx : x ∈ (K.body hr).carrier) : |⟪K.normal,x⟫| ≤ r := by
    obtain ⟨k,hk,b,hb,rfl⟩ := hx
    rw [inner_add_right,K.flat k hk,zero_add]
    exact (abs_real_inner_le_norm ..).trans (by simpa [K.normal_unit,Metric.mem_closedBall] using hb)
  have hn : ‖R • K.normal‖ ≤ R := by simp [norm_smul,K.normal_unit,abs_of_nonneg hR]
  have hi := (abs_le.mp (width _ (ball _ hn))).2
  have lo := (abs_le.mp (width _ (ball (-(R • K.normal)) (by simpa using hn)))).1
  simp only [inner_add_right,inner_neg_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
    K.normal_unit,one_pow,mul_one] at hi lo
  linarith

end Lemmata.RollingBallRegret.Minimax
