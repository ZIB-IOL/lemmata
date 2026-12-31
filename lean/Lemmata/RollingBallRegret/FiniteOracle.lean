module

public import Lemmata.RollingBallRegret.ParallelBody
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.Tactic

/-! Measurable fixed selectors for a hull of finitely many points and for
its outer parallel body. A finite list fixes all tie decisions. -/

@[expose] public section
namespace Lemmata.RollingBallRegret
open MeasureTheory
open scoped Pointwise RealInnerProductSpace
variable {n : ℕ} {a : Space n} {D r : ℝ}

namespace Hull

/-- On equal values the earlier vertex wins. The fallback is an additional
candidate and may itself depend measurably on the query. -/
noncomputable def select (q b : Space n) : List (Space n) → Space n
  | [] => b
  | v :: vs =>
    let w := select q b vs
    if ⟪q,v⟫ ≤ ⟪q,w⟫ then v else w

theorem select_mem (q b : Space n) (vs : List (Space n)) :
    select q b vs ∈ b :: vs := by
  induction vs with
  | nil => simp [select]
  | cons v vs ih =>
    rw [select]
    split_ifs
    · simp
    · simp only [List.mem_cons] at ih ⊢
      tauto

theorem select_min (q b : Space n) (vs : List (Space n)) :
    ∀ x ∈ b :: vs, ⟪q,select q b vs⟫ ≤ ⟪q,x⟫ := by
  induction vs with
  | nil => simp [select]
  | cons v vs ih =>
    intro x hx
    by_cases h : x = v
    · subst x
      rw [select]
      split_ifs with h
      · rfl
      · exact le_of_not_ge h
    · have hx' : x ∈ b :: vs := by simpa [List.mem_cons,h] using hx
      rw [select]
      split_ifs with cond
      · exact cond.trans (ih x hx')
      · exact ih x hx'

theorem measurable_select (b : Space n → Space n) (hb : Measurable b) (vs : List (Space n)) :
    Measurable (fun q => select q (b q) vs) := by
  induction vs with
  | nil => exact hb
  | cons v vs ih =>
    apply Measurable.ite _ measurable_const ih
    exact measurableSet_le (by fun_prop) (by fun_prop)

theorem support_hull {V : Set (Space n)} {q s : Space n}
    (h : ∀ x ∈ V, ⟪q,s⟫ ≤ ⟪q,x⟫) :
    ∀ x ∈ convexHull ℝ V, ⟪q,s⟫ ≤ ⟪q,x⟫ :=
  fun _ hx => convexHull_min h (convex_halfSpace_ge
    (f := fun x : Space n => ⟪q,x⟫) (.mk (inner_add_right q) (fun u x => real_inner_smul_right q x u)) _) hx

theorem width_hull {V : Set (Space n)} {w : ℝ}
    (h : ∀ x ∈ V, ∀ y ∈ V, ‖x-y‖ ≤ w) :
    ∀ x ∈ convexHull ℝ V, ∀ y ∈ convexHull ℝ V, ‖x-y‖ ≤ w := by
  have one (x : Space n) (hx : x ∈ V) :
      convexHull ℝ V ⊆ Metric.closedBall x w := by
    refine convexHull_min (fun y hy => ?_) (convex_closedBall x w)
    simpa only [Metric.mem_closedBall,dist_eq_norm] using h y hy x hx
  intro x hx y hy
  have all : V ⊆ Metric.closedBall x w := fun z hz => by
    rw [Metric.mem_closedBall,dist_comm]
    exact one z hz hx
  have hh := convexHull_min all (convex_closedBall x w) hy
  simpa only [Metric.mem_closedBall,dist_comm y x,dist_eq_norm] using hh

end Hull

/-- A measurable core minimizer yields a measurable original-body oracle.
The zero query returns the public anchor, including when it lies off the core. -/
noncomputable def parallelSelector (a : Space n) (r : ℝ) (s : Space n → Space n) (q : Space n) :=
  if q = 0 then a else s q - r • unitDirection q

theorem measurable_parallelSelector (a : Space n) (r : ℝ) {s : Space n → Space n}
    (hs : Measurable s) : Measurable (parallelSelector a r s) := by
  unfold parallelSelector unitDirection
  exact Measurable.ite (measurableSet_singleton _) measurable_const (by fun_prop)

theorem inner_ball_min {q b : Space n} (hb : ‖b‖ ≤ r) :
    ⟪q,-(r • unitDirection q)⟫ ≤ ⟪q,b⟫ := by
  by_cases h : q = 0
  · simp [h]
  · have hh := real_inner_le_norm q (-b)
    rw [inner_neg_right,norm_neg] at hh
    rw [inner_neg_right,real_inner_smul_right,real_inner_comm (unitDirection q) q,inner_unitDirection h]
    nlinarith only [hh,mul_le_mul_of_nonneg_left hb (norm_nonneg q)]

theorem norm_ball_offset (hr : 0 ≤ r) (q : Space n) : ‖-(r • unitDirection q)‖ ≤ r := by
  by_cases h : q = 0
  · simpa [h,unitDirection] using hr
  · simp [norm_smul,abs_of_nonneg hr,norm_unitDirection h]

noncomputable def Body.parallelOracle {K : Set (Space n)} (compact : IsCompact K)
    (convex : Convex ℝ K) (hr : 0 ≤ r)
    (width : ∀ x ∈ K, ∀ y ∈ K, ‖x-y‖ ≤ D-2*r)
    (anchor : a ∈ K + Metric.closedBall 0 r) (s : Space n → Space n)
    (hs : ∀ q, s q ∈ K) (hm : ∀ q, ∀ k ∈ K, ⟪q,s q⟫ ≤ ⟪q,k⟫) :
    Oracle (Body.parallel K compact convex hr width anchor) where
  answer := parallelSelector a r s
  at_zero := by simp [parallelSelector]
  feasible q := by
    unfold parallelSelector
    split_ifs
    · exact anchor
    · exact ⟨_,hs q,_,by simpa [Metric.mem_closedBall] using norm_ball_offset hr q,
        (sub_eq_add_neg ..).symm⟩
  minimizes q x hx := by
    obtain ⟨k,hk,b,hb,rfl⟩ := hx
    by_cases h : q = 0
    · simp [h]
    · simp only [parallelSelector,ite_eq_right h,sub_eq_add_neg,inner_add_right]
      exact add_le_add (hm q k hk) (inner_ball_min (by simpa [Metric.mem_closedBall] using hb))

end Lemmata.RollingBallRegret
