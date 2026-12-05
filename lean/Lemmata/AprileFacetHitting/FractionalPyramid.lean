module

public import Lemmata.AprileFacetHitting.Incidence
public import Mathlib.Algebra.BigOperators.Option

@[expose] public section

namespace Lemmata.AprileFacetHitting

open scoped Classical

/-- Extend a base incidence table by its apex column and its base-facet row. -/
def pyramidRelation {F V : Type*} (R : F → V → Prop) : Option F → Option V → Prop
  | none, none => False
  | none, some _ => True
  | some _, none => True
  | some f, some v => R f v

/-- An attained fractional cover of minimum mass. -/
def OptimalMass {F V : Type*} [Fintype V] (R : F → V → Prop) (H : ℝ) : Prop :=
  (∃ w, FractionalCover R w ∧ ∑ v, w v = H) ∧
  ∀ w, FractionalCover R w → H ≤ ∑ v, w v

private theorem pyramid_side_sum {F V : Type*} [Fintype V] (R : F → V → Prop)
    (f : F) (a : Option V → ℝ) :
    (∑ v, if pyramidRelation R (some f) v then a v else 0) =
      a none + ∑ v : V, if R f v then a (some v) else 0 := by
  classical
  rw [Fintype.sum_option,ite_eq_left (show pyramidRelation R (some f) none from trivial)]
  congr 1

/-- The exact fractional optimum of the pyramid incidence table. -/
theorem pyramid_fractional {F V : Type*} [Fintype V] (R : F → V → Prop)
    {H : ℝ} (hH : 1 ≤ H) (opt : OptimalMass R H) :
    OptimalMass (pyramidRelation R) (2 - 1/H) := by
  classical
  obtain ⟨⟨w,hw,hwH⟩,hmin⟩ := opt
  have hpos : 0 < H := by linarith
  have hinv : 1/H ≤ 1 := (div_le_one hpos).2 hH
  let a : Option V → ℝ := fun v => v.elim (1-1/H) (fun x => w x/H)
  have asum : (∑ x, w x/H) = 1 := by rw [← Finset.sum_div,hwH,div_self hpos.ne']
  constructor
  · refine ⟨a,⟨?_,?_⟩,?_⟩
    · intro v
      cases v with
      | none => exact sub_nonneg.mpr hinv
      | some x => exact div_nonneg (hw.1 x) hpos.le
    · rintro (_|f)
      · simp [Fintype.sum_option,pyramidRelation,a,asum]
      · rw [pyramid_side_sum]
        change 1 ≤ (1-1/H) + ∑ x, if R f x then w x/H else 0
        have hscale : (∑ x, if R f x then w x/H else 0) =
            (∑ x, if R f x then w x else 0)/H := by
          rw [Finset.sum_div]
          apply Finset.sum_congr rfl
          intro x _
          split_ifs <;> simp
        rw [hscale]
        linarith [div_le_div_of_nonneg_right (hw.2 f) hpos.le]
    · simp [Fintype.sum_option,a,asum]
      ring
  · intro a ha
    let B := ∑ x : V, a (some x)
    have hB : 1 ≤ B := by simpa [B,Fintype.sum_option,pyramidRelation] using ha.2 none
    have side (f : F) : 1 ≤ a none + ∑ x : V, if R f x then a (some x) else 0 := by
      have h := ha.2 (some f)
      rwa [pyramid_side_sum] at h
    rw [Fintype.sum_option]
    change 2-1/H ≤ a none+B
    by_cases ht : 1 ≤ a none
    · linarith [one_div_pos.mpr hpos]
    have ht' : 0 < 1-a none := by linarith
    let u : V → ℝ := fun x => a (some x)/(1-a none)
    have hu : FractionalCover R u := by
      refine ⟨fun x => div_nonneg (ha.1 _) ht'.le,?_⟩
      intro f
      have hs : (∑ x, if R f x then u x else 0) =
          (∑ x, if R f x then a (some x) else 0)/(1-a none) := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro x _
        split_ifs <;> simp [u]
      rw [hs,le_div_iff₀ ht']
      linarith [side f]
    have hmass : H ≤ B/(1-a none) := by simpa [u,B,Finset.sum_div] using hmin u hu
    have hcross := (le_div_iff₀ ht').mp hmass
    have last : (2-(a none+B))*H ≤ 1 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hH) (sub_nonneg.mpr hB)]
    have := (le_div_iff₀ hpos).mpr last
    linarith

end Lemmata.AprileFacetHitting
