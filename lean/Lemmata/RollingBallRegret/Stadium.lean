module

public import Lemmata.RollingBallRegret.FlatCore
public import Mathlib.Tactic

/-! A fixed planar stadium with both endpoints of a diameter exposed in
one coordinate, a measurable fixed selector, and exact maximum inner radius. -/

@[expose] public section
namespace Lemmata.RollingBallRegret.Minimax
open scoped RealInnerProductSpace
variable {D r : ℝ}

noncomputable def axisX : Space 2 := EuclideanSpace.single (0 : Fin 2) 1
noncomputable def axisY : Space 2 := EuclideanSpace.single (1 : Fin 2) 1

@[simp] theorem norm_axisX : ‖axisX‖ = 1 := by simp [axisX,EuclideanSpace.single,PiLp.norm_single]
@[simp] theorem norm_axisY : ‖axisY‖ = 1 := by simp [axisY,EuclideanSpace.single,PiLp.norm_single]
@[simp] theorem perp_axes : ⟪axisY,axisX⟫ = 0 := by
  simp [axisX,axisY,EuclideanSpace.inner_single_left,EuclideanSpace.single]

noncomputable def stadiumVertices (D r : ℝ) : List (Space 2) :=
  [((D-2*r)/2) • axisX,-(((D-2*r)/2) • axisX)]

noncomputable def stadiumCore (hd : 2*r ≤ D) : FlatCore 2 D r where
  core := convexHull ℝ {x | x ∈ 0 :: stadiumVertices D r}
  compact := ((0 :: stadiumVertices D r).finite_toSet).isCompact_convexHull ℝ
  convex := convex_convexHull ℝ _
  axis := axisX
  normal := axisY
  axis_unit := norm_axisX
  normal_unit := norm_axisY
  zero_mem := subset_convexHull ℝ _ (by simp)
  plus_mem := subset_convexHull ℝ _ (by simp [stadiumVertices])
  minus_mem := subset_convexHull ℝ _ (by simp [stadiumVertices])
  bounded := by
    intro x hx
    let d := (D-2*r)/2
    have d0 : 0 ≤ d := by dsimp [d]; linarith
    have h : {x : Space 2 | x ∈ 0 :: stadiumVertices D r} ⊆ Metric.closedBall 0 d := by
      intro v hv
      rcases (by simpa [stadiumVertices,d] using hv : v=0 ∨ v=d • axisX ∨ v= -(d • axisX))
        with rfl | rfl | rfl <;> simp [Metric.mem_closedBall,norm_smul,abs_of_nonneg d0,d0]
    simpa [Metric.mem_closedBall,d] using convexHull_min h (convex_closedBall 0 d) hx
  flat := by
    intro x hx
    apply convexHull_min (t := {x : Space 2 | ⟪axisY,x⟫ = 0}) ?_ (convex_hyperplane
      (f := fun x : Space 2 => ⟪axisY,x⟫)
      (.mk (inner_add_right axisY) (fun u x => real_inner_smul_right axisY x u)) 0) hx
    intro v hv
    rcases (by simpa [stadiumVertices] using hv :
      v=0 ∨ v=((D-2*r)/2) • axisX ∨ v= -(((D-2*r)/2) • axisX)) with rfl | rfl | rfl <;>
      simp [real_inner_smul_right]

noncomputable def stadiumOracle (hd : 2*r ≤ D) (hr : 0 ≤ r) : Oracle ((stadiumCore hd).body hr) :=
  let K := stadiumCore hd
  Body.parallelOracle K.compact K.convex hr K.width (K.anchor hr)
    (fun q => Hull.select q 0 (stadiumVertices D r))
    (fun q => subset_convexHull ℝ _ (Hull.select_mem q 0 (stadiumVertices D r)))
    (fun q => Hull.support_hull (Hull.select_min q 0 (stadiumVertices D r)))

theorem stadium_measurable (hd : 2*r ≤ D) (hr : 0 ≤ r) : Measurable (stadiumOracle hd hr).answer :=
  measurable_parallelSelector 0 r (Hull.measurable_select (fun _ => 0) measurable_const _)

end Lemmata.RollingBallRegret.Minimax
