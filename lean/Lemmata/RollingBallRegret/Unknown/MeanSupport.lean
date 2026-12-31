module

public import Lemmata.RollingBallRegret.Unknown.UniqueGeometry
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Tactic

/-! Averaging support points. At each nonzero objective it suffices to
have continuity for almost all parameters, with a different exceptional
set allowed at each objective. We use minimization throughout. -/

@[expose] public section
noncomputable section
namespace Lemmata.RollingBallRegret.Unknown
open MeasureTheory Filter
open scoped RealInnerProductSpace Topology Pointwise
variable {n : ℕ} {a : Space n} {D r : ℝ} {C : Body a D r}

/-- A continuous choice near a single objective forces its face to be
a singleton. Tilt towards a putative second minimizer. -/
theorem eq_of_continuous_min {K : Set (Space n)} {s : Space n → Space n}
    (mem : ∀ p, s p ∈ K) (best : ∀ p, ∀ y ∈ K, ⟪p,s p⟫ ≤ ⟪p,y⟫)
    {q : Space n} (hc : ContinuousAt s q) {x : Space n} (hx : x ∈ K)
    (hmin : ∀ y ∈ K, ⟪q,x⟫ ≤ ⟪q,y⟫) : x = s q := by
  let v := s q - x
  have ht : Tendsto (fun t : ℝ => q + t • v) (𝓝[>] 0) (𝓝 q) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa using (show Continuous (fun t : ℝ => q + t • v) by fun_prop).tendsto 0
  have hl : Tendsto (fun t : ℝ => ⟪v,s (q + t • v)⟫) (𝓝[>] 0) (𝓝 ⟪v,s q⟫) :=
    tendsto_const_nhds.inner (hc.tendsto.comp ht)
  have he : ⟪v,s q⟫ ≤ ⟪v,x⟫ := by
    apply le_of_tendsto hl
    filter_upwards [self_mem_nhdsWithin] with t ht'
    have h := best (q + t • v) x hx
    simp only [inner_add_left, real_inner_smul_left] at h
    apply le_of_mul_le_mul_left _ (show 0 < t from ht')
    linarith only [h, hmin _ (mem (q + t • v))]
  have hz : ⟪v,v⟫ ≤ 0 := by
    change ⟪v,s q - x⟫ ≤ 0
    rw [inner_sub_right]
    exact sub_nonpos.mpr he
  rw [real_inner_self_eq_norm_sq] at hz
  have he : ‖v‖ = 0 := by nlinarith
  exact (sub_eq_zero.mp (norm_eq_zero.mp he)).symm

theorem UniqueMin.of_continuous (O : Oracle C)
    (hc : ∀ q, q ≠ 0 → ContinuousAt O.answer q) : UniqueMin C := by
  intro q hq x hx y hy hmin hmin'
  exact (eq_of_continuous_min O.feasible O.minimizes (hc q hq) hx hmin).trans
    (eq_of_continuous_min O.feasible O.minimizes (hc q hq) hy hmin').symm

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- A bounded family of support selectors. The candidate sets may vary
with the integration parameter, but each is fixed across all queries. -/
structure MeanSupport (μ : Measure Ω) (n : ℕ) (R : ℝ) where
  point : Space n → Ω → Space n
  measurable : ∀ q, AEStronglyMeasurable (point q) μ
  bound : ∀ q, ∀ᵐ u ∂μ, ‖point q u‖ ≤ R
  best : ∀ q p, ∀ᵐ u ∂μ, ⟪q,point q u⟫ ≤ ⟪q,point p u⟫
  regular : ∀ q, q ≠ 0 → ∀ᵐ u ∂μ, ContinuousAt (fun p => point p u) q

namespace MeanSupport
variable {R : ℝ} (M : MeanSupport μ n R)

def mean (q : Space n) := ∫ u, M.point q u ∂μ

def core : Set (Space n) := ⋂ q : Space n, {x | ⟪q,M.mean q⟫ ≤ ⟪q,x⟫}

theorem mem {x : Space n} : x ∈ M.core ↔ ∀ q, ⟪q,M.mean q⟫ ≤ ⟪q,x⟫ :=
  Set.mem_iInter

theorem convex : Convex ℝ M.core :=
  convex_iInter fun q => convex_halfSpace_ge (f := fun z => ⟪q,z⟫)
    (.mk (inner_add_right q) (fun u x => real_inner_smul_right q x u)) _

theorem closed : IsClosed M.core :=
  isClosed_iInter fun _ => isClosed_le continuous_const (by fun_prop)

variable [IsProbabilityMeasure μ]

theorem integrable (q : Space n) : Integrable (M.point q) μ :=
  Integrable.of_bound (M.measurable q) R (M.bound q)

/-- In particular the mean of any one moving node belongs to the core. -/
theorem integral_mem {f : Ω → Space n} (hf : Integrable f μ)
    (h : ∀ q, ∀ᵐ u ∂μ, ⟪q,M.point q u⟫ ≤ ⟪q,f u⟫) :
    (∫ u, f u ∂μ) ∈ M.core := by
  rw [mem]
  intro q
  rw [mean, ← integral_inner (M.integrable q), ← integral_inner hf]
  exact integral_mono_ae ((M.integrable q).const_inner q) (hf.const_inner q) (h q)

theorem mean_mem (q : Space n) : M.mean q ∈ M.core :=
  M.integral_mem (M.integrable q) (fun p => M.best p q)

theorem bounded {x : Space n} (hx : x ∈ M.core) : ‖x‖ ≤ R := by
  have h (q) : ‖M.mean q‖ ≤ R := by
    simpa [mean] using norm_integral_le_of_norm_le_const (M.bound q)
  by_cases hz : x = 0
  · rw [hz, norm_zero]
    exact (norm_nonneg _).trans (h 0)
  have hi := M.mem.mp hx (-x)
  rw [inner_neg_left, inner_neg_left, neg_le_neg_iff, real_inner_self_eq_norm_sq, sq] at hi
  exact le_of_mul_le_mul_left (hi.trans ((real_inner_le_norm ..).trans
    (mul_le_mul_of_nonneg_left (h _) (norm_nonneg _)))) (norm_pos_iff.mpr hz)

theorem compact : IsCompact M.core :=
  (isCompact_closedBall (0 : Space n) R).of_isClosed_subset M.closed
    (fun _ hx => by simpa [Metric.mem_closedBall] using M.bounded hx)

theorem continuous {q : Space n} (hq : q ≠ 0) : ContinuousAt M.mean q :=
  continuousAt_of_dominated (F := M.point) (bound := fun _ => R)
    (Eventually.of_forall M.measurable) (Eventually.of_forall M.bound)
    (integrable_const _) (M.regular q hq)

theorem unique {q x : Space n} (hq : q ≠ 0) (hx : x ∈ M.core)
    (hmin : ∀ z ∈ M.core, ⟪q,x⟫ ≤ ⟪q,z⟫) : x = M.mean q :=
  eq_of_continuous_min M.mean_mem (fun p _ hy => M.mem.mp hy p) (M.continuous hq) hx hmin

theorem width : ∀ x ∈ M.core, ∀ y ∈ M.core, ‖x - y‖ ≤ (2 * R + 2 * r) - 2 * r := by
  intro x hx y hy
  linarith [M.bounded hx, M.bounded hy, norm_sub_le x y]

variable (ha : a ∈ M.core + Metric.closedBall 0 r) (hr : 0 ≤ r)

def body := Body.parallel _ M.compact M.convex hr M.width ha

def oracle : Oracle (M.body ha hr) :=
  Body.parallelOracle M.compact M.convex hr M.width ha M.mean M.mean_mem
    (fun p _ hy => M.mem.mp hy p)

/-- The rounded oracle is fixed and its reply away from zero is the
mean core reply with the usual ball offset. -/
theorem unique_body : UniqueMin (M.body ha hr) := by
  apply UniqueMin.of_continuous (M.oracle ha hr)
  intro q hq
  have h : ContinuousAt (fun p => M.mean p - r • unitDirection p) q := by
    have hc := M.continuous hq
    unfold unitDirection
    fun_prop (disch := exact norm_ne_zero_iff.mpr hq)
  apply h.congr
  filter_upwards [eventually_ne_nhds hq] with p hp
  exact (ite_eq_right hp).symm

theorem measurable_oracle : Measurable (M.oracle ha hr).answer :=
  (M.unique_body ha hr).measurable _

end MeanSupport
end Lemmata.RollingBallRegret.Unknown
end
