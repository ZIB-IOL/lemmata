module

public import Lemmata.TspBounds.TspKit.PrismWalshTests
public import Lemmata.TspBounds.TspKit.PrismSpinTest

@[expose] public section

namespace Lemmata.TspBounds

/-! No carries occur when the cheapest representatives of a Boolean
corner are combined before extracting a row. -/
namespace Prism.Strata.Walsh
open Tensor TspKit Finset
open scoped BigOperators
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

lemma masks_eq (f : Mask → ℕ) : masks f = ∑ p, f p := by
  rw [← Equiv.sum_comp Cube.masks]
  simp only [Fintype.sum_prod_type,Fintype.sum_bool]
  rfl

lemma sum5_eq (f : Signs → ℤ) : sum5 f = ∑ d, f d := by
  rw [← Equiv.sum_comp five]
  simp only [Fintype.sum_prod_type,Fintype.sum_bool]
  rfl

abbrev Triple := Word × Mask × Word
def loc (z : Triple) := address (tag z.1 z.2.2 z.2.1)
def cost (k : Word) (z : Triple) :=
  if below z.1 k then win z.1 z.2.2 z.2.1 else 0

lemma aggregate_eq (k : Word) :
    aggregate k = Radix.collect radix loc (cost k) := by
  simp only [aggregate,sum6_eq,total,masks_eq,← Store.numbered,packed,bestNat_eq,
    Radix.collect,Fintype.sum_prod_type,loc,cost]
  refine sum_congr rfl fun q _ => ?_
  cases below q k <;> simp

lemma cost_small (k : Word) : ∑ z, cost k z < radix := by
  have he (z : Triple) : cost k z ≤ units := by
    unfold cost
    split
    · exact win_le _ _ _
    exact Nat.zero_le _
  refine (sum_le_sum (s := univ) (fun z _ => he z)).trans_lt ?_
  rw [sum_const,card_univ,show Fintype.card Triple = 32768 by
    simp [Triple,Word,Signals,Core,Mask,Rim,Weave.Color],smul_eq_mul]
  decide +kernel

theorem cell_eq (k : Word) (d : Signs) :
    cell k d = ∑ q, if below q k then ∑ p, integer q d p else 0 := by
  have he : cell k d = Radix.digit radix (address d) (aggregate k) := by
    change aggregate k >>> (256 * address d) &&& (2^256-1) = _
    rw [Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow,pow_mul]
    rfl
  rw [he,aggregate_eq,Radix.unpack (by decide : 0 < radix) _ _ _ (cost_small k)]
  simp only [Fintype.sum_prod_type,integer,Tensor.value,loc,cost,address_injective.eq_iff]
  refine sum_congr rfl fun q _ => ?_
  cases below q k <;> simp

end Prism.Strata.Walsh
