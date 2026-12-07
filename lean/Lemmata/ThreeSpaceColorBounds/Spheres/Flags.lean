module

public import Lemmata.ThreeSpaceColorBounds.Spheres.Sections

/-! A flag selects one new simplex vertex in each successive common-neighbor sphere. -/
@[expose] public section
namespace Lemmata.ThreeSpaceColorBounds.Spheres
open Metric Set
open Lemmata.ThreeSpaceColoring (AngularCircle)
noncomputable section

/-- The first coordinate is the pole direction. All other coordinates form the smaller sphere. -/
def chart {n : ℕ} (l : ℕ) (U : Frames (n+1)) (v : S n) : S (n+1) :=
  rotate U (sectionAtPole (Nat.zero_lt_succ l) v)

theorem chart_dist {n : ℕ} (l : ℕ) (U : Frames (n+1)) (u v : S n) :
    radius (l+1) * dist (chart l U u) (chart l U v) = radius (l+2) * dist u v := by
  rw [chart,chart,dist_rotate,dist_section,← mul_assoc]
  rw [sectionScale,radius_mul_step (Nat.zero_lt_succ l)]

theorem chart_pole_unit {n : ℕ} (l : ℕ) (U : Frames (n+1)) (u : S n) :
    radius (l+1) * dist (chart l U u) (rotate U (pole n)) = 1 := by
  rw [chart, dist_rotate]
  exact section_unit (Nat.zero_lt_succ l) u

theorem chart_continuous {n : ℕ} (l : ℕ) (U : Frames (n+1)) : Continuous (chart l U) := by
  apply LipschitzWith.continuous (K := ⟨sectionScale (l+1), (scale_pos (Nat.zero_lt_succ l)).le⟩)
  apply LipschitzWith.of_dist_le_mul
  intro u v
  exact le_of_eq (by rw [chart, chart, dist_rotate, dist_section]; rfl)

theorem chart_injective {n : ℕ} (l : ℕ) (U : Frames (n+1)) : Function.Injective (chart l U) := by
  intro u v he
  have h := chart_dist l U u v
  rw [he,dist_self,mul_zero] at h
  exact dist_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left (radius_pos (by omega)).ne')

theorem rotate_injective {n : ℕ} (U : Frames n) : Function.Injective (rotate U) := by
  intro u v h
  apply dist_eq_zero.mp
  rw [← dist_rotate U u v, h, dist_self]

inductive Flag : ℕ → Type
  | tip (U : Frames 2) : Flag 0
  | step {n : ℕ} (U : Frames (n+3)) (tail : Flag n) : Flag (n+1)

namespace Flag

def canonical : (n : ℕ) → Flag n
  | 0 => .tip 1
  | n+1 => .step 1 (canonical n)

def curve (l : ℕ) : {n : ℕ} → Flag n → AngularCircle → S (n+2)
  | _, .tip U, t => rotate U (angularPoint t)
  | _, .step U F, t => chart l U (F.curve (l+1) t)

def vertex (l : ℕ) : {n : ℕ} → Flag n → Fin n → S (n+2)
  | _, .tip _, i => Fin.elim0 i
  | _, .step U F, i => Fin.cases (rotate U (pole _)) (fun k => chart l U (F.vertex (l+1) k)) i

def act {n : ℕ} (V : Frames (n+2)) : Flag n → Flag n
  | .tip U => .tip (V*U)
  | .step U F => .step (V*U) F

theorem curve_act {n : ℕ} (l : ℕ) (F : Flag n) (U : Frames (n+2)) (t : AngularCircle) :
    (F.act U).curve l t = rotate U (F.curve l t) := by cases F <;> rfl

theorem continuous_curve {n : ℕ} (l : ℕ) (F : Flag n) : Continuous (F.curve l) := by
  induction F generalizing l with
  | tip U => exact (continuous_rotate.comp (continuous_const.prodMk continuous_id)).comp continuous_angularPoint
  | step U F ih => exact (chart_continuous l U).comp (ih (l+1))

theorem injective_curve {n : ℕ} (l : ℕ) (F : Flag n) : Function.Injective (F.curve l) := by
  induction F generalizing l with
  | tip U => exact (rotate_injective U).comp angularPoint_injective
  | step U F ih => exact (chart_injective l U).comp (ih (l+1))

/-- All terminal-circle points are unit neighbors of each selected vertex, in the physical metric. -/
theorem curve_vertex_unit {n : ℕ} (l : ℕ) (F : Flag n) (t : AngularCircle) (i : Fin n) :
    radius (l+1) * dist (F.curve l t) (F.vertex l i) = 1 := by
  induction F generalizing l with
  | tip => exact Fin.elim0 i
  | step U F ih =>
    refine Fin.cases ?_ (fun k => ?_) i
    · exact chart_pole_unit l U _
    · exact (chart_dist l U _ _).trans (ih (l+1) k)

/-- The selected vertices form a regular unit simplex in the physical metric. -/
theorem vertex_pair_unit {n : ℕ} (l : ℕ) (F : Flag n) {i j : Fin n} (h : i ≠ j) :
    radius (l+1) * dist (F.vertex l i) (F.vertex l j) = 1 := by
  induction F generalizing l with
  | tip => exact Fin.elim0 i
  | step U F ih =>
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact False.elim (h rfl)
      | succ b => rw [dist_comm]; exact chart_pole_unit l U _
    | succ a =>
      cases j using Fin.cases with
      | zero => exact chart_pole_unit l U _
      | succ b => exact (chart_dist l U _ _).trans (ih (l+1) (fun he => h (congrArg Fin.succ he)))

/-- Two consecutive angular points at the terminal unit-chord step are a physical unit apart. -/
theorem curve_step_unit {n : ℕ} (l : ℕ) (F : Flag n) (t : AngularCircle) :
    radius (l+1) * dist (F.curve l t) (F.curve l (t + (angle (l+n+1) : AngularCircle))) = 1 := by
  induction F generalizing l with
  | tip U =>
    change radius (l+1) * dist (rotate U _) (rotate U _) = 1
    rw [dist_rotate]
    exact angular_unit_step (Nat.zero_lt_succ l) t
  | @step n U F ih =>
    change radius (l+1) * dist (chart l U _) (chart l U _) = 1
    rw [chart_dist]
    simpa only [show l+(n+1)+1 = (l+1)+n+1 by omega] using ih (l+1)

end Flag
end
end Lemmata.ThreeSpaceColorBounds.Spheres
