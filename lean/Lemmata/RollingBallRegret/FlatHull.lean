module

public import Lemmata.RollingBallRegret.FlatCore
public import Mathlib.Tactic

/-! A measurable selector shared by the full hidden body and each of its
finite truncations. The decoy ball belongs to the public hyperplane. -/

@[expose] public section
namespace Lemmata.RollingBallRegret.Minimax
open MeasureTheory
open scoped RealInnerProductSpace
variable {n : ℕ} {D r b : ℝ}

noncomputable def horizontal (v q : Space n) := q - ⟪v,q⟫ • v

theorem horizontal_flat {v : Space n} (hv : ‖v‖=1) (q : Space n) : ⟪v,horizontal v q⟫=0 := by
  simp [horizontal,inner_sub_right,real_inner_smul_right,hv]

theorem horizontal_inner (v q : Space n) {x : Space n} (hx : ⟪v,x⟫=0) :
    ⟪horizontal v q,x⟫=⟪q,x⟫ := by simp [horizontal,inner_sub_left,real_inner_smul_left,hx]

def disk (v : Space n) (b : ℝ) : Set (Space n) := {x | ‖x‖ ≤ b ∧ ⟪v,x⟫=0}

noncomputable def diskPoint (v : Space n) (b : ℝ) (q : Space n) := -(b • unitDirection (horizontal v q))

theorem diskPoint_mem {v : Space n} (hv : ‖v‖=1) (hb : 0 ≤ b) (q : Space n) :
    diskPoint v b q ∈ disk v b :=
  ⟨norm_ball_offset hb _,by simp [diskPoint,unitDirection,inner_neg_right,real_inner_smul_right,horizontal_flat hv]⟩

theorem diskPoint_val {v : Space n} (hv : ‖v‖=1) (hb : 0 ≤ b) (q : Space n) :
    ⟪q,diskPoint v b q⟫ = -b*‖horizontal v q‖ := by
  rw [← horizontal_inner v q (diskPoint_mem hv hb q).2]
  by_cases hz : horizontal v q = 0
  · simp [hz]
  · rw [diskPoint,inner_neg_right,real_inner_smul_right,real_inner_comm (unitDirection _) _,
      inner_unitDirection hz]; ring

theorem diskPoint_min {v : Space n} (hv : ‖v‖=1) (hb : 0 ≤ b) (q : Space n)
    {x : Space n} (hx : x ∈ disk v b) : ⟪q,diskPoint v b q⟫ ≤ ⟪q,x⟫ := by
  rw [← horizontal_inner v q (diskPoint_mem hv hb q).2,← horizontal_inner v q hx.2]
  exact inner_ball_min hx.1

theorem measurable_diskPoint (v : Space n) (b : ℝ) : Measurable (diskPoint v b) := by
  unfold diskPoint unitDirection horizontal; fun_prop

noncomputable def hullVertices (D r : ℝ) (axis : Space n) (atoms : List (Space n)) :=
  (0 : Space n) :: ((D-2*r)/2) • axis :: -(((D-2*r)/2) • axis) :: atoms

def hullSet (v : Space n) (b : ℝ) (vertices : List (Space n)) :=
  closedConvexHull ℝ (disk v b ∪ {x | x ∈ vertices})

theorem hull_mem (v : Space n) (b : ℝ) (vertices : List (Space n)) {x : Space n}
    (hx : x ∈ vertices) : x ∈ hullSet v b vertices := subset_closedConvexHull (Or.inr hx)

theorem hull_min {v : Space n} (hv : ‖v‖=1) (hb : 0 ≤ b) (vs : List (Space n)) (q : Space n) :
    ∀ x ∈ hullSet v b vs, ⟪q,Hull.select q (diskPoint v b q) vs⟫ ≤ ⟪q,x⟫ := by
  let s := Hull.select q (diskPoint v b q) vs
  have hh (x : Space n) (hx : x ∈ disk v b ∪ {y | y ∈ vs}) : ⟪q,s⟫ ≤ ⟪q,x⟫ := by
    rcases hx with hx | hx
    · exact (Hull.select_min q _ vs _ List.mem_cons_self).trans (diskPoint_min hv hb q hx)
    · exact Hull.select_min q _ vs x (List.mem_cons_of_mem _ hx)
  exact fun _ hx => closedConvexHull_min hh (convex_halfSpace_ge (f := fun x : Space n => ⟪q,x⟫)
    (.mk (inner_add_right q) (fun u x => real_inner_smul_right q x u)) _)
      (isClosed_le continuous_const (by fun_prop : Continuous (fun x : Space n => ⟪q,x⟫))) hx

theorem hull_select_mem {v : Space n} (hv : ‖v‖=1) (hb : 0 ≤ b) (vs : List (Space n)) (q : Space n) :
    Hull.select q (diskPoint v b q) vs ∈ hullSet v b vs := by
  have h := List.mem_cons.mp (Hull.select_mem q (diskPoint v b q) vs)
  rcases h with he | hm
  · rw [he]; exact subset_closedConvexHull (Or.inl (diskPoint_mem hv hb q))
  · exact hull_mem v b vs hm

noncomputable def flatHull (axis v : Space n) (ha : ‖axis‖=1) (hv : ‖v‖=1)
    (perp : ⟪v,axis⟫=0) (hb : 0 ≤ b) (hbD : b ≤ (D-2*r)/2) (atoms : List (Space n))
    (bounds : ∀ x ∈ atoms, ‖x‖ ≤ (D-2*r)/2) (flat : ∀ x ∈ atoms, ⟪v,x⟫=0) : FlatCore n D r := by
  let d := (D-2*r)/2
  have hd : 0 ≤ d := hb.trans hbD
  let vs := hullVertices D r axis atoms
  let K := hullSet v b vs
  have hbound : K ⊆ Metric.closedBall 0 d := by
    apply closedConvexHull_min _ (convex_closedBall 0 d) Metric.isClosed_closedBall
    intro x hx
    rw [Metric.mem_closedBall,dist_zero_right]
    rcases hx with hx | hx
    · exact hx.1.trans hbD
    · rcases (by simpa [vs,hullVertices,d] using hx : x=0 ∨ x=d • axis ∨ x= -(d • axis) ∨ x∈atoms)
        with rfl | rfl | rfl | hx
      · simpa using hd
      · simp [norm_smul,abs_of_nonneg hd,ha]
      · simp [norm_smul,abs_of_nonneg hd,ha]
      · exact bounds _ hx
  refine ⟨K,(isCompact_closedBall _ _).of_isClosed_subset isClosed_closedConvexHull hbound,
    convex_closedConvexHull,axis,v,ha,hv,hull_mem v b vs (by simp [vs,hullVertices]),
    hull_mem v b vs (by simp [vs,hullVertices]),hull_mem v b vs (by simp [vs,hullVertices]),
    fun x hx => by simpa [Metric.mem_closedBall] using hbound hx,?_⟩
  intro x hx
  apply closedConvexHull_min (t := {x : Space n | ⟪v,x⟫=0}) ?_ (convex_hyperplane
    (f := fun x : Space n => ⟪v,x⟫) (.mk (inner_add_right v) (fun u x => real_inner_smul_right v x u)) 0)
    (isClosed_eq (by fun_prop : Continuous (fun y : Space n => ⟪v,y⟫)) continuous_const) hx
  intro y hy
  change ⟪v,y⟫ = 0
  rcases hy with h | h
  · exact h.2
  · rcases (by simpa [vs,hullVertices,d] using h : y=0 ∨ y=d • axis ∨ y= -(d • axis) ∨ y∈atoms)
      with rfl | rfl | rfl | hy
    · exact inner_zero_right _
    · rw [real_inner_smul_right,perp,mul_zero]
    · rw [inner_neg_right,real_inner_smul_right,perp,mul_zero,neg_zero]
    · exact flat _ hy

end Lemmata.RollingBallRegret.Minimax
