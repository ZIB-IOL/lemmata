module

public import Lemmata.RollingBallRegret.Known.Exact
public import Mathlib.Tactic

/-! The public points of Appendix C. A Euclidean one-net of the unit
sphere, scaled by β, gives the support floor β/2. The origin is a
separate generator. This also covers a zero-dimensional sphere. -/

@[expose] public section
noncomputable section
namespace Lemmata.RollingBallRegret.Known
open scoped RealInnerProductSpace
variable {n : ℕ} {β : ℝ}

inductive PublicSet
  | ball
  | net

namespace PublicSet

theorem exists_net (n : ℕ) :
    ∃ V : Set (Space n), V.Finite ∧ (∀ x ∈ V, ‖x‖ = 1) ∧
      ∀ v, ‖v‖ = 1 → ∃ x ∈ V, ‖v - x‖ < 1 := by
  obtain ⟨V,hsub,hfin,hcover⟩ := finite_cover_balls_of_compact
    (isCompact_sphere (0 : Space n) 1) (by norm_num : (0 : ℝ) < 1)
  refine ⟨V,hfin,fun x hx => by simpa [Metric.mem_sphere] using hsub hx,?_⟩
  intro v hv
  obtain ⟨x,hx⟩ := Set.mem_iUnion.mp (hcover
    (show v ∈ Metric.sphere (0 : Space n) 1 by simpa [Metric.mem_sphere] using hv))
  obtain ⟨hx',hd⟩ := Set.mem_iUnion.mp hx
  exact ⟨x,hx',by simpa [Metric.mem_ball,dist_eq_norm] using hd⟩

def sphereNet (n : ℕ) := (exists_net n).choose

def generators (s : PublicSet) (n : ℕ) (β : ℝ) : Set (Space n) :=
  match s with
  | .ball => Metric.closedBall 0 β
  | .net => insert 0 ((fun x => β • x) '' sphereNet n)

theorem finite (n : ℕ) (β : ℝ) : (generators .net n β).Finite :=
  (((exists_net n).choose_spec.1.image _).insert _)

theorem compact (s : PublicSet) (n : ℕ) (β : ℝ) : IsCompact (s.generators n β) := by
  cases s
  · exact isCompact_closedBall _ _
  exact (finite n β).isCompact

theorem zero (s : PublicSet) (n : ℕ) (hβ : 0 ≤ β) : 0 ∈ s.generators n β := by
  cases s
  · exact Metric.mem_closedBall_self hβ
  exact Set.mem_insert _ _

theorem bound (s : PublicSet) (hβ : 0 ≤ β) {x : Space n} (hx : x ∈ s.generators n β) :
    ‖x‖ ≤ β := by
  cases s
  · simpa [generators, Metric.mem_closedBall] using hx
  rcases hx with rfl | ⟨v,hv,rfl⟩
  · simpa
  rw [norm_smul, (exists_net n).choose_spec.2.1 v hv, Real.norm_eq_abs,abs_of_nonneg hβ,mul_one]

theorem support (s : PublicSet) (hβ : 0 ≤ β) {v : Space n} (hv : ‖v‖ = 1) :
    ∃ x ∈ s.generators n β, β/2 ≤ ⟪v,x⟫ ∧ ⟪v,x⟫ ≤ β := by
  suffices h : ∃ x ∈ s.generators n β, β/2 ≤ ⟪v,x⟫ by
    obtain ⟨x,hx,he⟩ := h
    exact ⟨x,hx,he,(real_inner_le_norm ..).trans (by rw [hv,one_mul]; exact s.bound hβ hx)⟩
  cases s
  · refine ⟨β • v, by simp [generators, Metric.mem_closedBall,norm_smul,hv,abs_of_nonneg hβ],?_⟩
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq,hv]
    linarith
  obtain ⟨x,hx,hd⟩ := (exists_net n).choose_spec.2.2 v hv
  have he : 1/2 ≤ ⟪v,x⟫ := by
    have hh := norm_sub_sq_real v x
    rw [hv,(exists_net n).choose_spec.2.1 x hx] at hh
    nlinarith [norm_nonneg (v-x)]
  refine ⟨β • x,.inr ⟨x,hx,rfl⟩,?_⟩
  rw [real_inner_smul_right]
  linarith only [mul_le_mul_of_nonneg_left he hβ]

end PublicSet
end Lemmata.RollingBallRegret.Known
