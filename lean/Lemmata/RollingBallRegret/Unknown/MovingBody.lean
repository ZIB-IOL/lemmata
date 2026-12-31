module

public import Lemmata.RollingBallRegret.Unknown.MovingNodes
public import Mathlib.Tactic

/-! Exact geometry for the averaged support body. -/

@[expose] public section
noncomputable section
namespace Lemmata.RollingBallRegret.Unknown.MovingNodes
open MeasureTheory Filter
open scoped RealInnerProductSpace Pointwise
variable {n : ℕ} {ι : Type} (M : MovingNodes ι n) {is : List ι} (hl : is.Nodup)
  {i : ι} {a : ℝ} (ha : 0 ≤ a)

theorem node_mem (hi : i ∈ is) : M.x i ∈ (M.support hl).core := by
  rw [← M.node_mean i]
  exact (M.support hl).integral_mem (M.node_integrable i)
    (fun q => Eventually.of_forall (M.pick_node hi q))

theorem solid {x : Space n} (hx : ‖x‖ ≤ 1) :
    Ellipsoid.stretch M.e x ∈ (M.support hl).core := by
  have h := (M.support hl).integral_mem
    (integrable_const (μ := uniform) (Ellipsoid.stretch M.e x)) (by
      intro q
      exact Eventually.of_forall fun u => (M.pick_base is q u).trans (Ellipsoid.best _ _ hx))
  simpa only [integral_const, probReal_univ, one_smul] using h

include ha in
theorem anchor : (0 : Space n) ∈ (M.support hl).core + Metric.closedBall 0 a := by
  refine ⟨0, ?_, 0, by simpa using ha, zero_add _⟩
  simpa [Ellipsoid.stretch] using M.solid hl (x := 0) (by simp)

def body : Body (0 : Space n) (48 + 2 * a) a :=
  Body.parallel _ (M.support hl).compact (M.support hl).convex ha
    (by simpa [show (2 : ℝ) * 24 = 48 by norm_num] using (M.support hl).width (r := a)) (M.anchor hl ha)

def oracle : Oracle (M.body hl ha) :=
  Body.parallelOracle (M.support hl).compact (M.support hl).convex ha
    (by simpa [show (2 : ℝ) * 24 = 48 by norm_num] using (M.support hl).width (r := a))
    (M.anchor hl ha) (M.support hl).mean (M.support hl).mean_mem
    (fun p _ hy => (M.support hl).mem.mp hy p)

theorem answer {q : Space n} (hq : q ≠ 0) :
    (M.oracle hl ha).answer q = (∫ u, M.pick is q u ∂uniform) - a • unitDirection q :=
  ite_eq_right hq

theorem unique : UniqueMin (M.body hl ha) := by
  have hh := (M.support hl).unique_body (M.anchor hl ha) ha
  exact fun q hq x hx y hy => hh q hq x hx y hy

theorem measurable_oracle : Measurable (M.oracle hl ha).answer :=
  (M.unique hl ha).measurable _

theorem diameter {g : Space n} (hg : ‖g‖ = 1) (hp : ⟪M.e,g⟫ = 0) :
    Metric.diam (M.body hl ha).carrier = 48 + 2 * a := by
  have rim (v : Space n) (hv : ‖v‖ = 1) (hv' : ⟪M.e,v⟫ = 0) :
      (24 + a) • v ∈ (M.body hl ha).carrier := by
    refine ⟨(24 : ℝ) • v, ?_, a • v, ?_, (add_smul (24 : ℝ) a v).symm⟩
    · simpa [Ellipsoid.stretch, hv'] using M.solid hl hv.le
    simp [Metric.mem_closedBall, norm_smul, hv, abs_of_nonneg ha]
  apply le_antisymm (Metric.diam_le_of_forall_dist_le (by positivity) fun x hx y hy => by
    rw [dist_eq_norm]; exact (M.body hl ha).diameter x hx y hy)
  have he := Metric.dist_le_diam_of_mem (M.body hl ha).compact.isBounded
    (rim g hg hp) (rim (-g) (by simp [hg]) (by simp [hp]))
  rw [dist_eq_norm, smul_neg, sub_neg_eq_add, ← add_smul, norm_smul, hg,
    Real.norm_eq_abs, abs_of_nonneg (by positivity)] at he
  linarith

/-- A strict lead over the ellipsoid and all other names, uniformly
in the averaging parameter. -/
def Lead (is : List ι) (i : ι) (δ : ℝ) : Prop :=
  ∀ u : ℝ, |u| ≤ 1 → 1 + δ ≤ ⟪M.e,M.node u i⟫ ∧
    ∀ j ∈ is, j ≠ i → ⟪M.e,M.node u j⟫ + δ ≤ ⟪M.e,M.node u i⟫

/-- The averaged intercept maximizes throughout a neighborhood of the
vertical. A uniform margin only needs to absorb 42 times the tilt. -/
theorem patch {δ : ℝ} (lead : M.Lead is i δ) {v : Space n}
    (hv : 42 * ‖v - M.e‖ ≤ δ) :
    ∀ y ∈ (M.support hl).core, ⟪v,y⟫ ≤ ⟪v,M.x i⟫ := by
  intro y hy
  have hm := (M.support hl).mem.mp hy (-v)
  rw [← M.node_mean i, ← neg_le_neg_iff, ← inner_neg_left, ← inner_neg_left]
  apply le_trans _ hm
  rw [MeanSupport.mean, ← integral_inner (M.node_integrable i),
    ← integral_inner ((M.support hl).integrable (-v))]
  apply integral_mono_ae ((M.node_integrable i).const_inner _)
    (((M.support hl).integrable (-v)).const_inner _)
  filter_upwards [within] with u hu
  change ⟪-v,M.node u i⟫ ≤ ⟪-v,M.pick is (-v) u⟫
  rw [inner_neg_left, inner_neg_left, neg_le_neg_iff]
  obtain ⟨hb,hn⟩ := lead u hu
  by_cases he : M.pick is (-v) u = M.node u i
  · rw [he]
  have gap : ⟪M.e,M.pick is (-v) u⟫ + δ ≤ ⟪M.e,M.node u i⟫ := by
    rcases M.pick_mem is (-v) u with h | ⟨j,hj,h⟩
    · rw [h, Ellipsoid.point, Ellipsoid.axis M.unit]
      have hp := (real_inner_le_norm M.e _).trans (mul_le_mul_of_nonneg_left
        (Ellipsoid.unit_le (Ellipsoid.stretch M.e (-v))) (norm_nonneg M.e))
      rw [M.unit] at hp
      linarith
    rw [← h]
    exact hn j hj (by rintro rfl; exact he h.symm)
  have hn' := norm_sub_le (M.pick is (-v) u) (M.node u i)
  have hnorm : ‖M.pick is (-v) u - M.node u i‖ ≤ 42 :=
    hn'.trans ((add_le_add (M.bound is (-v) hu) (M.bounded i u hu)).trans (by norm_num))
  have ht := (real_inner_le_norm (v - M.e) _).trans
    (mul_le_mul_of_nonneg_left hnorm (norm_nonneg _))
  rw [inner_sub_left, inner_sub_right, inner_sub_right] at ht
  linarith only [ht, hv, gap]

theorem maximum {g : Space n} (hg : ‖g‖ = 1) (hp : ⟪M.e,g⟫ = 0)
    (hi : i ∈ is) {δ : ℝ} (hδ : 0 < δ) (lead : M.Lead is i δ) :
    MaximumRadius (M.body hl ha) := by
  let t := δ / 42
  let v := M.e + t • g
  have ht : 0 < t := by unfold t; positivity
  have hv : ⟪v,g⟫ = t := by
    simp [v, inner_add_left, hp, real_inner_smul_left, hg]
  have hne : v ≠ 0 := by intro h; rw [h, inner_zero_left] at hv; exact ht.ne hv
  have he : M.e ≠ unitDirection v := by
    intro h
    have hz : ⟪unitDirection v,g⟫ = 0 := h ▸ hp
    rw [unitDirection, real_inner_smul_left, hv] at hz
    exact (mul_pos (inv_pos.mpr (norm_pos_iff.mpr hne)) ht).ne' hz
  have htilt : 42 * ‖v - M.e‖ ≤ δ := by
    rw [show v - M.e = t • g by unfold v; abel, norm_smul, hg,
      Real.norm_eq_abs, abs_of_pos ht]
    unfold t
    linarith
  intro b B hb
  refine radius_le_of_two_normals (M.node_mem hl hi) M.unit (norm_unitDirection hne) he
    (M.patch hl lead (by simpa using hδ.le)) ?_ ha B hb
  intro y hy
  simp only [unitDirection, real_inner_smul_left]
  exact mul_le_mul_of_nonneg_left (M.patch hl lead htilt y hy) (by positivity)

end Lemmata.RollingBallRegret.Unknown.MovingNodes
end
