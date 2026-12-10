module

public import Lemmata.RiemannianMinMax.Statement

public section

namespace Lemmata.RiemannianMinMax

variable {M N : Type*} {X : Set M} {Y : Set N} {f : M → N → ℝ}

theorem IsMinResponse.isLeast {y : N} {a : M} (h : IsMinResponse X f y a) :
    IsLeast ((fun x => f x y) '' X) (f a y) :=
  ⟨⟨a, h.1, rfl⟩, fun _ ⟨x, hx, he⟩ => he ▸ h.2 x hx⟩

theorem IsMaxResponse.isGreatest {x : M} {b : N} (h : IsMaxResponse Y f x b) :
    IsGreatest (f x '' Y) (f x b) :=
  ⟨⟨b, h.1, rfl⟩, fun _ ⟨y, hy, he⟩ => he ▸ h.2 y hy⟩

theorem IsMinResponse.lowerValue_eq {y : N} {a : M} (h : IsMinResponse X f y a) :
    lowerValue X f y = f a y := h.isLeast.csInf_eq

theorem IsMaxResponse.upperValue_eq {x : M} {b : N} (h : IsMaxResponse Y f x b) :
    upperValue Y f x = f x b := h.isGreatest.csSup_eq

theorem le_upperValue {x : M} {y : N} (h : BddAbove (f x '' Y)) (hy : y ∈ Y) :
    f x y ≤ upperValue Y f x := le_csSup h ⟨y, hy, rfl⟩

theorem lowerValue_le {x : M} {y : N} (h : BddBelow ((fun x => f x y) '' X)) (hx : x ∈ X) :
    lowerValue X f y ≤ f x y := csInf_le h ⟨x, hx, rfl⟩

namespace Proof

open Lemmata.Riemannian

theorem upper_value_strongly_convex : UpperValueStronglyConvex := by
  intro M _ T _ _ _ N X Y f μ hY hbd hsc x hx z hz t ht
  apply csSup_le (hY.image _)
  rintro _ ⟨y, hy, rfl⟩
  exact (hsc y hy x hx z hz t ht).trans (sub_le_sub_right (add_le_add
    (mul_le_mul_of_nonneg_left (le_upperValue (hbd x hx) hy) (sub_nonneg.mpr ht.2))
    (mul_le_mul_of_nonneg_left (le_upperValue (hbd z hz) hy) ht.1)) _)

theorem lower_value_strongly_concave : LowerValueStronglyConcave := by
  intro M N _ S _ _ _ X Y f μ hX hbd hsc y hy z hz t ht
  rw [← neg_le_neg_iff, neg_neg]
  apply le_csInf (hX.image _)
  rintro _ ⟨x, hx, rfl⟩
  have h := hsc x hx y hy z hz t ht
  have h₁ := mul_le_mul_of_nonneg_left (lowerValue_le (hbd y hy) hx) (sub_nonneg.mpr ht.2)
  have h₂ := mul_le_mul_of_nonneg_left (lowerValue_le (hbd z hz) hx) ht.1
  dsimp only at h
  linarith only [h, h₁, h₂]

theorem upper_value_attained : UpperValueAttained := by
  intro M N _ Y f x c A hne hc hsc
  obtain ⟨b, hb, hmax⟩ := hsc.exists_isMaxOn hne hc
  have hr : IsMaxResponse Y f x b := by
    refine ⟨hb.1, fun y hy => ?_⟩
    by_cases hcy : c ≤ f x y
    · exact hmax (show y ∈ A from ⟨hy, hcy⟩)
    · exact (le_of_not_ge hcy).trans hb.2
  exact ⟨b, hr, hr.upperValue_eq⟩

end Proof
end Lemmata.RiemannianMinMax
