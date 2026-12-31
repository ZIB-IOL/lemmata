module

public import Lemmata.RollingBallRegret.Unknown.Maximum
public import Lemmata.RollingBallRegret.FlatHull
public import Mathlib.Tactic

/-! The disk used to fix both geometric parameters, translated so that
the public anchor is zero. Nodes need not lie in the disk's hyperplane. -/

@[expose] public section
namespace Lemmata.RollingBallRegret.Unknown
open Minimax
open scoped RealInnerProductSpace Pointwise
variable {n : ℕ} {a : ℝ}

structure DiskCore (n : ℕ) where
  e : Space n
  g : Space n
  vertical : ‖e‖ = 1
  transverse : ‖g‖ = 1
  perp : ⟪e, g⟫ = 0
  nodes : List (Space n)
  near : ∀ x ∈ nodes, ‖x - (12 : ℝ) • e‖ ≤ 5

namespace DiskCore
variable (K : DiskCore n)

def core := hullSet K.e 24 K.nodes

theorem node_bound {x : Space n} (hx : x ∈ K.nodes) : ‖x‖ ≤ 17 := by
  have hh := norm_add_le (x - (12 : ℝ) • K.e) ((12 : ℝ) • K.e)
  rw [sub_add_cancel, norm_smul, K.vertical, Real.norm_eq_abs] at hh
  norm_num at hh
  linarith [K.near x hx]

theorem bound : K.core ⊆ Metric.closedBall 0 24 := by
  apply closedConvexHull_min _ (convex_closedBall 0 24) Metric.isClosed_closedBall
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  rcases hx with h | h
  · exact h.1
  exact (K.node_bound h).trans (by norm_num)

theorem compact : IsCompact K.core :=
  (isCompact_closedBall _ _).of_isClosed_subset isClosed_closedConvexHull K.bound

theorem convex : Convex ℝ K.core := convex_closedConvexHull

theorem width : ∀ x ∈ K.core, ∀ y ∈ K.core, ‖x - y‖ ≤ (48 + 2 * a) - 2 * a := by
  intro x hx y hy
  have h := K.bound hx
  have h' := K.bound hy
  simp only [Metric.mem_closedBall, dist_zero_right] at h h'
  linarith [norm_sub_le x y]

theorem disk_mem {x : Space n} (hx : x ∈ disk K.e 24) : x ∈ K.core :=
  subset_closedConvexHull (Or.inl hx)

theorem rim {v : Space n} (hv : ‖v‖ = 1) (hp : ⟪K.e, v⟫ = 0) :
    (24 : ℝ) • v ∈ K.core :=
  K.disk_mem ⟨by simp [norm_smul, hv], by simp [real_inner_smul_right, hp]⟩

theorem anchor (ha : 0 ≤ a) : (0 : Space n) ∈ K.core + Metric.closedBall 0 a :=
  ⟨0, K.disk_mem ⟨by simp, by simp⟩, 0, by simpa using ha, zero_add _⟩

noncomputable def body (ha : 0 ≤ a) : Body (0 : Space n) (48 + 2 * a) a :=
  Body.parallel K.core K.compact K.convex ha K.width (K.anchor ha)

theorem diameter (ha : 0 ≤ a) : Metric.diam (K.body ha).carrier = 48 + 2 * a := by
  have endpt (v : Space n) (hv : ‖v‖ = 1) (hp : ⟪K.e, v⟫ = 0) :
      (24 + a) • v ∈ (K.body ha).carrier :=
    ⟨_, K.rim hv hp, a • v, by simp [Metric.mem_closedBall, norm_smul, hv, abs_of_nonneg ha],
      (add_smul (24 : ℝ) a v).symm⟩
  apply le_antisymm (Metric.diam_le_of_forall_dist_le (by positivity) fun x hx y hy => by
    rw [dist_eq_norm]; exact (K.body ha).diameter _ hx _ hy)
  have he := Metric.dist_le_diam_of_mem (K.body ha).compact.isBounded
    (endpt _ K.transverse K.perp) (endpt (-K.g) (by simp [K.transverse]) (by simp [K.perp]))
  rw [dist_eq_norm, smul_neg, sub_neg_eq_add, ← add_smul, norm_smul, K.transverse,
    Real.norm_eq_abs, abs_of_nonneg (by positivity)] at he
  linarith

/-- Two explicit normals expose the same rim point. -/
noncomputable def tilt := (4 / 5 : ℝ) • K.g + (3 / 5 : ℝ) • K.e

theorem tilt_unit : ‖K.tilt‖ = 1 := by
  have h : ‖K.tilt‖ ^ 2 = 1 := by
    rw [tilt, norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left,
      real_inner_smul_right, real_inner_comm K.e K.g, K.perp, K.transverse, K.vertical]
    norm_num
  nlinarith [norm_nonneg K.tilt]

private theorem support {v : Space n} (hv : ‖v‖ = 1)
    (score : 17 ≤ ⟪v, (24 : ℝ) • K.g⟫)
    (hd : ∀ x ∈ disk K.e 24, ⟪v, x⟫ ≤ ⟪v, (24 : ℝ) • K.g⟫) :
    ∀ x ∈ K.core, ⟪v, x⟫ ≤ ⟪v, (24 : ℝ) • K.g⟫ := by
  intro x hx
  apply closedConvexHull_min (t := {x | ⟪v, x⟫ ≤ ⟪v, (24 : ℝ) • K.g⟫}) ?_
    (convex_halfSpace_le (f := fun z => ⟪v, z⟫)
      (.mk (inner_add_right v) (fun u x => real_inner_smul_right v x u)) _)
    (isClosed_le (by fun_prop : Continuous (fun z => ⟪v, z⟫)) continuous_const) hx
  rintro y (h | h)
  · exact hd y h
  exact (real_inner_le_norm ..).trans (by rw [hv, one_mul]; exact (K.node_bound h).trans score)

theorem maximum (ha : 0 ≤ a) : MaximumRadius (K.body ha) := by
  have hs : ⟪K.g, (24 : ℝ) • K.g⟫ = 24 := by
    simp [real_inner_smul_right, K.transverse]
  have he : ⟪K.tilt, (24 : ℝ) • K.g⟫ = 96 / 5 := by
    rw [tilt, inner_add_left, real_inner_smul_left, real_inner_smul_left, hs,
      real_inner_smul_right, K.perp]
    norm_num
  have hne : K.g ≠ K.tilt := fun h => by rw [← h] at he; linarith
  have hd (x) (hx : x ∈ disk K.e 24) : ⟪K.g, x⟫ ≤ 24 :=
    (real_inner_le_norm ..).trans (by rw [K.transverse, one_mul]; exact hx.1)
  intro r B hb
  refine radius_le_of_two_normals (K.rim K.transverse K.perp) K.transverse K.tilt_unit hne
    (K.support K.transverse (by linarith) (fun x hx => (hd x hx).trans_eq hs.symm))
    (K.support K.tilt_unit (by linarith) ?_) ha B hb
  intro x hx
  rw [he, tilt, inner_add_left, real_inner_smul_left, real_inner_smul_left, hx.2]
  linarith [hd x hx]

noncomputable def oracle (ha : 0 ≤ a) : Oracle (K.body ha) :=
  Body.parallelOracle K.compact K.convex ha K.width (K.anchor ha)
    (fun q => Hull.select q (diskPoint K.e 24 q) K.nodes)
    (hull_select_mem K.vertical (by norm_num) K.nodes)
    (hull_min K.vertical (by norm_num) K.nodes)

theorem measurable (ha : 0 ≤ a) : Measurable (K.oracle ha).answer :=
  measurable_parallelSelector _ _ (Hull.measurable_select _ (measurable_diskPoint _ _) _)

end DiskCore
end Lemmata.RollingBallRegret.Unknown
