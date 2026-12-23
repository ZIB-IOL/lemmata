module

public import Lemmata.TspBounds.TspKit.TypicalLetter

@[expose] public section

namespace Lemmata.TspBounds
open Lemmata.BoundedIndependence

/-! A list has 2k ordinary switches, two independent short matchings
and k junctions. Indexing the junction arms by the same set of size
2k is useful both in counting and in the physical construction. -/
noncomputable section
namespace Typical
open Finset TspCount TspKit.Shuffle
open scoped BigOperators
open FixedHost.Rank (Cube)
open TspWeighted (Reading Vec)
variable {k : ℕ}

abbrev Arc (k : ℕ) := Fin (2*k)
abbrev Short (k : ℕ) := Words Bool (2*k)
abbrev Inner (k : ℕ) := Perm Bool (2*k)
abbrev Long (k : ℕ) := Arc k → Bits
abbrev Twist (k : ℕ) := Cube (Arc k)

def index (k : ℕ) : Fin k × Bool ≃ Arc k :=
  Fintype.equivOfCardEq (by simp [Arc,mul_comm])

def panel (x : Short k) (j : Fin k) : Reading :=
  align (x false (index k (j,false))) (x true (index k (j,false)))
    (x false (index k (j,true))) (x true (index k (j,true)))

def bank (x : Short k) : ℝ := ∏ j, cap (panel x j)
def line (g t : ℝ) (x : Short k) : ℝ := ∏ j, meanLetter g t (x false j) (x true j)

lemma bank_nn (x : Short k) : 0 ≤ bank x := prod_nonneg fun _ _ => cap_nn _
lemma line_nn (g t : ℝ) (x : Short k) : 0 ≤ line g t x :=
  prod_nonneg fun _ _ => meanLetter_nn _ _ _ _

def pack (k : ℕ) : Short k ≃ (Arc k → Bits) where
  toFun x j := (x false j,x true j)
  invFun x b j := value (x j) b
  left_inv x := by funext b j; cases b <;> rfl
  right_inv x := rfl

def spread (k : ℕ) : Short k ≃ (Fin k → Bits × Bits) :=
  (pack k).trans {
    toFun x j := (x (index k (j,false)),x (index k (j,true)))
    invFun x j := if ((index k).symm j).2 then (x ((index k).symm j).1).2
      else (x ((index k).symm j).1).1
    left_inv x := by
      funext j
      obtain ⟨⟨i,b⟩,rfl⟩ := (index k).surjective j
      cases b <;> simp
    right_inv x := by funext j; simp }

lemma eval_test (W : Bool → Vec) (x : Short k) :
    test W x = ∏ j, W false (x false j)*W true (x true j) := by
  rw [test,Fintype.prod_bool,prod_mul_distrib,mul_comm]
  rfl

lemma line_test (k : ℕ) (g t : ℝ) (W : Bool → Vec) :
    (∑ x : Short k, line g t x * test W x) =
    duo t (left g) (right g) (W false false) (W true false)
      (W false true) (W true true) ^ (2*k) := by
  rw [← matrix]
  let f (z : Bits) := meanLetter g t z.1 z.2 * (W false z.1 * W true z.2)
  have he := Fintype.prod_sum (fun (_ : Arc k) => f)
  rw [prod_const,card_univ,Fintype.card_fin,Fintype.sum_prod_type] at he
  refine Eq.trans ?_ he.symm
  rw [← Equiv.sum_comp (pack k)]
  refine sum_congr rfl fun x _ => ?_
  rw [line,eval_test,← prod_mul_distrib]
  rfl

lemma bank_test (k : ℕ) (W : Bool → Vec) :
    (∑ x : Short k, bank x * test W x) =
    fork (W false false) (W true false) (W false true) (W true true) ^ k := by
  rw [← junction_form]
  let f (z : Bits × Bits) := cap (align z.1.1 z.1.2 z.2.1 z.2.2) *
    (W false z.1.1 * W true z.1.2 * (W false z.2.1 * W true z.2.2))
  have he := Fintype.prod_sum (fun (_ : Fin k) => f)
  rw [prod_const,card_univ,Fintype.card_fin] at he
  simp only [Fintype.sum_prod_type] at he
  refine Eq.trans ?_ he.symm
  rw [← Equiv.sum_comp (spread k)]
  refine sum_congr rfl fun x _ => ?_
  rw [bank,eval_test,← Equiv.prod_comp (index k),Fintype.prod_prod_type,← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  rw [Fintype.prod_bool,mul_comm (W false (x false (index k (j,true))) * _)]
  rfl

end Typical
