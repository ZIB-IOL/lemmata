module

public import Lemmata.TspBounds.Weave.Estimate
public import Lemmata.TspBounds.Weave.Board
public import Lemmata.TspBounds.Weighted.Block

@[expose] public section

namespace Lemmata.TspBounds
open Lemmata.BoundedIndependence

/-! Sum the two free contacts and all link parities on one list.
The sum-product exchange follows Weighted.Color. -/
noncomputable section
namespace Weave
open Finset TspCount FixedHost.Rank
open TspWeighted (Reading Vec Mat product split_sum)
variable {l n : ℕ}

def weight (i j : Bool) (x : Cube Bool) := mass (i,j,x false,x true)
def raw (x : Cube (Face l)) (u : Cube (Fin (l+2))) :=
  ∏ j : Fin (l+1), weight (u j.castSucc) (u j.succ) (fun q => x (j,q))
def fill (c : Color) (x : Cube (Level l)) (d : Cube Bool) : Cube (Face l) :=
  Sum.elim x d ∘ (alloc c).symm
def lineMass (c : Color) (x : Cube (Level l)) :=
  ∑ d, ∑ u, raw (fill c x d) u

lemma line_nn (c : Color) (x : Cube (Level l)) : 0 ≤ lineMass c x :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => prod_nonneg fun _ _ => mass_nn _

def double : Bool × Bool ≃ Cube Bool where
  toFun p i := if i then p.2 else p.1
  invFun x := (x false,x true)
  left_inv _ := rfl
  right_inv x := by funext i; cases i <;> rfl

lemma weight_sum (X : Bool → Vec) (i j : Bool) :
    (∑ y : Cube Bool, weight i j y * ∏ q, X q (y q)) = matrix (X false) (X true) i j := by
  rw [← Equiv.sum_comp double,Fintype.sum_prod_type,matrix]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [Fintype.prod_bool]
  change mass (i,j,a,b) * (X true b * X false a) = _
  ring

lemma line_sum (X : Face l → Vec) :
    (∑ x : Cube (Face l), (∑ u, raw x u) * ∏ t, X t (x t)) =
      ∑ u, product (fun j => matrix (X (j,false)) (X (j,true))) u := by
  simp only [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro u _
  let f (j : Fin (l+1)) (y : Cube Bool) :=
    weight (u j.castSucc) (u j.succ) y * ∏ q, X (j,q) (y q)
  calc
    _ = ∑ x : Cube (Face l), ∏ j, f j (fun q => x (j,q)) := by
      apply sum_congr rfl
      intro x _
      rw [Fintype.prod_prod_type (fun t => X t (x t))]
      exact (prod_mul_distrib (f := fun j => weight (u j.castSucc) (u j.succ) (fun q => x (j,q)))
        (g := fun j => ∏ q, X (j,q) (x (j,q)))).symm
    _ = _ := by
      rw [split_sum f,product]
      exact prod_congr rfl fun j _ => weight_sum (fun q => X (j,q)) _ _

def extend (c : Color) (X : Level l → Vec) : Face l → Vec :=
  Sum.elim X (fun _ _ => Real.sqrt (1/2)) ∘ (alloc c).symm

lemma extend_unit (c : Color) {X : Level l → Vec} (hx : ∀ t, UnitPair (X t)) (t) :
    UnitPair (extend c X t) := by
  unfold extend Function.comp
  cases (alloc c).symm t with
  | inl a => exact hx a
  | inr b =>
    refine ⟨fun _ => Real.sqrt_pos.2 (by norm_num),?_⟩
    norm_num [Real.sq_sqrt]

lemma extend_prod (c : Color) (x : Cube (Level l)) (d : Cube Bool) (X : Level l → Vec) :
    (∏ t, extend c X t (fill c x d t)) = (∏ t, X t (x t)) * (1/2) := by
  rw [← Equiv.prod_comp (alloc c),Fintype.prod_sum_type]
  simp only [extend,fill,Function.comp_apply,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr,
    Fintype.prod_bool,← pow_two,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/2)]

lemma line_bound (c : Color) (X : Level l → Vec) (hx : ∀ t, UnitPair (X t)) :
    (∑ x : Cube (Level l), lineMass c x * ∏ t, X t (x t)) ≤ 4*C^(l+1) := by
  let Y := extend c X
  let M := fun (j : Fin (l+1)) => matrix (Y (j,false)) (Y (j,true))
  have he := (line_sum Y).trans_le (chain_bound M
    (fun _ => matrix_bound (extend_unit c hx _) (extend_unit c hx _)))
  let e := (Equiv.sumArrowEquivProdArrow (Level l) Bool Bool).symm.trans
    (Equiv.arrowCongr (alloc c) (Equiv.refl Bool))
  rw [← Equiv.sum_comp e,Fintype.sum_prod_type] at he
  have hf (x d) : e (x,d) = fill c x d := rfl
  simp only [hf,Y,extend_prod,← mul_assoc,← sum_mul] at he
  unfold lineMass
  linarith

end Weave
