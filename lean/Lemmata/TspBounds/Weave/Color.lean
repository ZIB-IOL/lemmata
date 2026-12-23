module

public import Lemmata.TspBounds.Weave.Line

@[expose] public section

namespace Lemmata.TspBounds
open Lemmata.BoundedIndependence

/-! Independent lists before imposing the triangle parities.
Reindexing follows Weighted.Color. -/
noncomputable section
namespace Weave
open Finset TspCount FixedHost.Rank
open TspWeighted (Vec split_sum)
variable {l n : ℕ}

abbrev Word (l n : ℕ) := Cube (Row l n)
def column (x : Word l n) (i : Fin n) : Cube (Level l) := fun t => x (t,i)
def colorMass (c : Color) (x : Word l n) := ∏ i, lineMass c (column x i)
def test (X : Level l → Vec) (x : Word l n) := ∏ r, X r.1 (x r)
lemma color_nn (c : Color) (x : Word l n) : 0 ≤ colorMass c x :=
  prod_nonneg fun _ _ => line_nn _ _

lemma color_bound (c : Color) (X : Level l → Vec) (hx : ∀ t, UnitPair (X t)) :
    (∑ x : Word l n, colorMass c x * test X x) ≤ (4*C^(l+1))^n := by
  let e := Equiv.prodComm (Fin n) (Level l)
  let f (_ : Fin n) (y : Cube (Level l)) := lineMass c y * ∏ t, X t (y t)
  calc
    _ = ∑ x : Cube (Fin n × Level l), ∏ i, f i (fun t => x (i,t)) := by
      refine Fintype.sum_equiv (Equiv.arrowCongr e.symm (Equiv.refl Bool)) _ _ ?_
      intro x
      rw [colorMass,test,← Equiv.prod_comp e (fun r => X r.1 (x r)),Fintype.prod_prod_type]
      simp only [f,prod_mul_distrib]
      rfl
    _ = ∏ i, ∑ y, f i y := split_sum f
    _ ≤ ∏ _i : Fin n, 4*C^(l+1) := by
      apply prod_le_prod₀
      · intro i _
        exact sum_nonneg fun y _ => mul_nonneg (line_nn _ _)
          (prod_nonneg fun _ _ => (UnitPair.pos (hx _) _).le)
      · exact fun _ _ => line_bound c X hx
    _ = _ := by simp

end Weave
