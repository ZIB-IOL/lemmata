module

public import Lemmata.TspBounds.TspKit.PrismSweep
public import Lemmata.TspBounds.TspKit.DigitWord

@[expose] public section

namespace Lemmata.TspBounds

/-! Address map for all three-letter exterior words. -/
namespace Prism.Tensor.Pack
open TspKit Finset Radix
open scoped BigOperators
set_option maxHeartbeats 1300000
abbrev Triple := C × C × C
def codes : J → ℕ := ![3,6,18,66,258,9,21,69,261,33,81,273,129,321,513,12,24,72,264,36,84,276,132,324,516,48,96,288,144,336,528,192,384,576,768]
def triples : Triple ≃ WordC where
  toFun p := ![p.1,p.2.1,p.2.2]
  invFun x := (x 0,x 1,x 2)
  left_inv _ := rfl
  right_inv x := by funext i;fin_cases i <;> rfl
lemma tag_lt : ∀ i j k, rimTag i j k < 35 := by decide +kernel
def rimIndex (y : WordC) : J :=
  ⟨rimTag (y 0) (y 1) (y 2),tag_lt _ _ _⟩
lemma rimIndex_code (y : WordC) :
    codes (rimIndex y) = DigitWord.code 4 y := by
  have he : ∀ i j k, codes ⟨rimTag i j k,tag_lt i j k⟩ =
      4^i.val+4^j.val+4^k.val := by decide +kernel
  rw [DigitWord.code,Fin.sum_univ_three]
  exact he _ _ _


namespace Mirror
def batchR (j : J) : Finset Triple :=
  univ.filter (fun t => rimIndex (triples t) = j)

def swapR : Equiv.Perm Triple where
  toFun t := (t.2.1,t.1,t.2.2)
  invFun t := (t.2.1,t.1,t.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

lemma rim_swapR : ∀ t, rimIndex (triples (swapR t)) = rimIndex (triples t) :=
  by decide +kernel
lemma triples_swapR (t : Triple) : triples (swapR t) = permC (triples t) := by
  funext i; fin_cases i <;> rfl
lemma swap_sum (j : J) (f : WordC → ℝ) :
    ∑ t ∈ batchR j, f (permC (triples t)) = ∑ t ∈ batchR j, f (triples t) := by
  simp only [batchR,sum_filter]
  symm
  rw [← Equiv.sum_comp swapR]
  simp only [rim_swapR]
  simp only [triples_swapR]

lemma nonemptyR : ∀ j, (batchR j).Nonempty := by
  have he : ∀ j, 0 < (batchR j).card := by decide +kernel
  exact fun j => card_pos.mp (he j)

def amount (v : ℕ) (j : J) := bounded (batchR j).card
    (∏ t ∈ batchR j, lightFactor v (triples t))

noncomputable def demand (x : WordT 6) (j : J) :=
  ∑ t ∈ batchR j, unitCost x (triples t)

theorem demand_le (x : WordT 6) (j : J) :
    demand x j ≤ amount (packed x) j ∧
    demand (permT x) j ≤ amount (packed x) j := by
  simp only [demand,amount,lightFactor_eq]
  have hp (t : Triple) (_ : t ∈ batchR j) := (both_costs x (triples t)).1
  constructor
  · exact total_cap _ _ _ (nonemptyR j) hp
      (fun t _ => unitCost_le x (triples t))
      (fun t _ => (both_costs x (triples t)).2.1)
  · rw [← swap_sum j (unitCost (permT x))]
    exact total_cap _ _ _ (nonemptyR j) hp
      (fun t _ => unitCost_le _ _)
      (fun t _ => (both_costs x (triples t)).2.2)
end Mirror

end Prism.Tensor.Pack
