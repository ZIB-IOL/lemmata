module

public import Lemmata.RollingBallRegret.Unknown.Ellipsoid
public import Lemmata.RollingBallRegret.Unknown.Winner
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
public import Mathlib.Tactic

/-! A uniform scalar removes the ties of finitely many moving points
competing with a solid ellipsoid. Heights are included in the intercepts. -/

@[expose] public section
noncomputable section
namespace Lemmata.RollingBallRegret.Unknown
open MeasureTheory Filter
open scoped RealInnerProductSpace Topology ENNReal
variable {n : ℕ} {ι : Type}

/-- Slopes include the small common scale ε. An ordered sublist may
be used in place of the whole family, in particular during deletion. -/
structure MovingNodes (ι : Type) (n : ℕ) where
  e : Space n
  unit : ‖e‖ = 1
  x : ι → Space n
  slope : ι → ℝ
  distinct : Function.Injective slope
  nonzero : ∀ i, slope i ≠ 0
  bounded : ∀ i, ∀ u : ℝ, |u| ≤ 1 → ‖x i + (slope i * u) • e‖ ≤ 18

namespace MovingNodes

def uniform : Measure ℝ := (2 : ℝ≥0∞)⁻¹ • volume.restrict (Set.Icc (-1 : ℝ) 1)

instance : IsProbabilityMeasure uniform := by
  constructor
  rw [uniform, Measure.smul_apply, Measure.restrict_apply_univ, Real.volume_Icc, smul_eq_mul]
  norm_num
  exact ENNReal.inv_mul_cancel (by norm_num) (by finiteness)

instance : NullSingletonClass uniform := by
  constructor
  intro u
  simp [uniform, Measure.smul_apply]

theorem within : ∀ᵐ u ∂uniform, |u| ≤ 1 := by
  apply ae_iff.mpr
  rw [uniform, Measure.smul_apply, smul_eq_mul]
  have h : ∀ᵐ u : ℝ ∂volume.restrict (Set.Icc (-1 : ℝ) 1), |u| ≤ 1 :=
    (ae_restrict_mem measurableSet_Icc).mono fun _ hu => abs_le.mpr hu
  rw [ae_iff.mp h, mul_zero]

theorem centered : (∫ u, u ∂uniform) = 0 := by
  rw [uniform, integral_smul_measure, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), integral_id]
  norm_num

/-- Distinct affine scores agree on at most one scalar. -/
theorem affine_ne {a b c d : ℝ} (h : b ≠ d) :
    ∀ᵐ u ∂uniform, a + b * u ≠ c + d * u := by
  apply ae_iff.mpr
  apply Set.Subsingleton.measure_zero
  intro u hu v hv
  change ¬a + b * u ≠ c + d * u at hu
  change ¬a + b * v ≠ c + d * v at hv
  apply mul_left_cancel₀ (sub_ne_zero.mpr h)
  linarith only [not_not.mp hu, not_not.mp hv]

variable (M : MovingNodes ι n)

def node (u : ℝ) (i : ι) := M.x i + (M.slope i * u) • M.e

theorem node_integrable (i : ι) : Integrable (fun u => M.node u i) uniform :=
  Integrable.of_bound (by unfold node; fun_prop) 18
    (within.mono fun u hu => M.bounded i u hu)

theorem node_mean (i : ι) : (∫ u, M.node u i ∂uniform) = M.x i := by
  have hi : Integrable (fun u : ℝ => u) uniform :=
    Integrable.of_bound (by fun_prop) 1 (by simpa using within)
  unfold node
  rw [integral_add (integrable_const _) ((hi.const_mul _).smul_const _),
    integral_smul_const, integral_const_mul, centered, integral_const, probReal_univ]
  simp

def pick (is : List ι) (q : Space n) (u : ℝ) :=
  Hull.select q (Ellipsoid.point M.e q) (is.map (M.node u))

theorem measurable (is : List ι) (q : Space n) : Measurable (M.pick is q) := by
  induction is with
  | nil => exact measurable_const
  | cons i is ih =>
    have hm : Measurable (fun u => M.node u i) := by unfold node; fun_prop
    have h₁ : Measurable (fun u => ⟪q,M.node u i⟫) := Measurable.const_inner hm
    have h₂ : Measurable (fun u => ⟪q,M.pick is q u⟫) := Measurable.const_inner ih
    exact Measurable.ite (measurableSet_le h₁ h₂) hm ih

theorem pick_mem (is : List ι) (q : Space n) (u : ℝ) :
    M.pick is q u = Ellipsoid.point M.e q ∨ ∃ i ∈ is, M.node u i = M.pick is q u := by
  simpa only [List.mem_cons, List.mem_map, pick] using
    Hull.select_mem q (Ellipsoid.point M.e q) (is.map (M.node u))

theorem pick_base (is : List ι) (q : Space n) (u : ℝ) :
    ⟪q,M.pick is q u⟫ ≤ ⟪q,Ellipsoid.point M.e q⟫ :=
  Hull.select_min _ _ _ _ (List.mem_cons_self ..)

theorem pick_node {is : List ι} {i : ι} (hi : i ∈ is) (q : Space n) (u : ℝ) :
    ⟪q,M.pick is q u⟫ ≤ ⟪q,M.node u i⟫ :=
  Hull.select_min _ _ _ _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i,hi,rfl⟩))

theorem best (is : List ι) (q p : Space n) (u : ℝ) :
    ⟪q,M.pick is q u⟫ ≤ ⟪q,M.pick is p u⟫ := by
  rcases M.pick_mem is p u with h | ⟨i,hi,h⟩
  · rw [h]
    exact (M.pick_base is q u).trans (Ellipsoid.best _ _ (Ellipsoid.unit_le _))
  rw [← h]
  exact M.pick_node hi q u

theorem bound (is : List ι) (q : Space n) {u : ℝ} (hu : |u| ≤ 1) :
    ‖M.pick is q u‖ ≤ 24 := by
  rcases M.pick_mem is q u with h | ⟨i,_,h⟩
  · rw [h]
    exact Ellipsoid.bound M.unit (Ellipsoid.unit_le _)
  rw [← h]
  exact (M.bounded i u hu).trans (by norm_num)

theorem affine (i : ι) (q : Space n) (u : ℝ) :
    ⟪q,M.node u i⟫ = ⟪q,M.x i⟫ + (M.slope i * ⟪q,M.e⟫) * u := by
  rw [node, inner_add_right, real_inner_smul_right]
  ring

/-- A new head has a different score from the entire tail's winner
almost everywhere. Horizontal objectives are dealt with separately. -/
theorem head_ne {q : Space n} (hq : q ≠ 0) {i : ι} {is : List ι} (hi : i ∉ is) :
    ∀ᵐ u ∂uniform, ⟪q,M.node u i⟫ ≠ ⟪q,M.pick is q u⟫ := by
  by_cases hp : ⟪q,M.e⟫ = 0
  · filter_upwards [within] with u hu
    exact ((M.pick_base is q u).trans_lt
      (Ellipsoid.transverse M.unit hq hp (M.bounded i u hu))).ne'
  have hb : ∀ᵐ u ∂uniform, ⟪q,M.node u i⟫ ≠ ⟪q,Ellipsoid.point M.e q⟫ := by
    simpa only [affine, zero_mul, add_zero] using
      (affine_ne (a := ⟪q,M.x i⟫) (c := ⟪q,Ellipsoid.point M.e q⟫)
        (mul_ne_zero (M.nonzero i) hp))
  have hs : ∀ᵐ u ∂uniform, ∀ j ∈ is, ⟪q,M.node u i⟫ ≠ ⟪q,M.node u j⟫ := by
    apply (ae_ball_iff is.finite_toSet.countable).mpr
    intro j hj
    have ne : M.slope i * ⟪q,M.e⟫ ≠ M.slope j * ⟪q,M.e⟫ :=
      fun h => hi ((M.distinct (mul_right_cancel₀ hp h)).symm ▸ hj)
    simpa only [affine] using affine_ne (a := ⟪q,M.x i⟫) (c := ⟪q,M.x j⟫) ne
  filter_upwards [hb, hs] with u hu hv
  rcases M.pick_mem is q u with h | ⟨j,hj,h⟩
  · rw [h]; exact hu
  rw [← h]
  exact hv j hj

theorem regular {is : List ι} (hl : is.Nodup) {q : Space n} (hq : q ≠ 0) :
    ∀ᵐ u ∂uniform, ContinuousAt (fun p => M.pick is p u) q := by
  induction is with
  | nil => exact Eventually.of_forall fun _ => Ellipsoid.continuous M.unit hq
  | cons i is ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hl
    filter_upwards [ih hl, M.head_ne hq hi] with u hc hn
    have h₁ : ContinuousAt (fun p => ⟪p,M.node u i⟫) q := by fun_prop
    have h₂ : ContinuousAt (fun p => ⟪p,M.pick is p u⟫) q := continuousAt_id.inner hc
    rcases hn.lt_or_gt with h | h
    · apply (continuousAt_const (y := M.node u i)).congr
      filter_upwards [h₁.eventually_lt h₂ h] with p hp
      exact (ite_eq_left hp.le).symm
    apply hc.congr
    filter_upwards [h₂.eventually_lt h₁ h] with p hp
    exact (ite_eq_right hp.not_ge).symm

def support {is : List ι} (hl : is.Nodup) : MeanSupport uniform n 24 where
  point := M.pick is
  measurable q := (M.measurable is q).aestronglyMeasurable
  bound q := within.mono fun _ hu => M.bound is q hu
  best q p := Eventually.of_forall (M.best is q p)
  regular _ h := M.regular hl h

end MovingNodes
end Lemmata.RollingBallRegret.Unknown
end
