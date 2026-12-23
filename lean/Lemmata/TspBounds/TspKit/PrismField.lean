module

public import Lemmata.TspBounds.TspKit.PrismPositive

@[expose] public section

namespace Lemmata.TspBounds

/-! A list label contains the total aligned count and the exterior
letter histogram. They determine both the short price and one product
bound for all exterior words of the given histogram. -/
noncomputable section
namespace Prism
open TspKit Finset TspCount
open scoped BigOperators
open Typical (Arc Seat)
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
variable {l : ℕ}

abbrev Counts (l : ℕ) := Letter → Fin (Fintype.card (Seat l)+1)
abbrev Kind (l : ℕ) := Level (5*l) × Counts l

namespace Kind
open Pair (K M)

def x (a : Kind l) := root a.1
def y (a : Kind l) := Saddle.y (x a)
lemma limit (a : Kind l) : 0 ≤ x a ∧ x a ≤ 1 := root_mem _
lemma y_nn (a : Kind l) : 0 ≤ y a := Saddle.y_nn (limit a).1
lemma y_le (a : Kind l) : y a ≤ 1 := Saddle.y_le (limit a).1 (limit a).2

lemma has_field (a : Kind l) :
    ∃ r : Letter → ℝ, Balance.Field (M (x a)) (fun i => (a.2 i).val) r := by
  obtain ⟨r,h,g,e⟩ := Balance.scale (Pair.positive (limit a).1) (fun i => (a.2 i).val)
  exact ⟨r,h,g,e⟩

def field (a : Kind l) := Classical.choose (has_field a)
lemma spec (a : Kind l) : Balance.Field (M (x a)) (fun i => (a.2 i).val) (field a) :=
  Classical.choose_spec (has_field a)
def image (a : Kind l) : Letter → ℝ := Balance.act (M (x a)) (field a)
def total (a : Kind l) := ∑ i, image a i
def capacity (a : Kind l) := total a ^ 2
def law (a : Kind l) (i : Letter) := image a i / total a
def extra (l : ℕ) := ((Fintype.card (Seat l):ℝ)+1)^Fintype.card Letter
def connectorCost (a : Kind l) := extra l * capacity a ^ (2*l)

lemma image_nn (a : Kind l) (i : Letter) : 0 ≤ image a i :=
  Balance.act_nn (Pair.positive (limit a).1) (spec a).nn i
lemma total_pos (a : Kind l) : 0 < total a := by
  by_contra! h
  have he (i) : image a i = 0 := le_antisymm
    ((single_le_sum (f := image a) (fun _ _ => image_nn _ _) (mem_univ i)).trans h)
    (image_nn _ _)
  have hh : ∑ i, field a i*image a i = 1 := (spec a).normal
  simp [he] at hh
lemma capacity_pos (a : Kind l) : 0 < capacity a := pow_pos (total_pos _) _
lemma law_nn (a : Kind l) (i : Letter) : 0 ≤ law a i :=
  div_nonneg (image_nn _ _) (total_pos _).le
lemma law_sum (a : Kind l) : ∑ i, law a i = 1 := by
  unfold law; rw [← sum_div]; exact div_self (total_pos a).ne'
lemma extra_pos (l : ℕ) : 0 < extra l := by unfold extra; positivity
lemma connectorCost_pos (a : Kind l) : 0 < connectorCost a :=
  mul_pos (extra_pos l) (pow_pos (capacity_pos a) _)

lemma uniform [NeZero l] (a : Kind l) (v : Seat l → Letter) (hv : a.2 = Histogram.idx v) :
    (𝔼 e : Equiv.Perm (Seat l), Balance.couples (K (x a)) (v ∘ e)) ≤
      connectorCost a * ∏ j, law a (v j) := by
  have h : Balance.Field (M (x a)) (Histogram.hist v) (field a) := by
    have hh := spec a
    rw [hv] at hh
    exact hh
  have he := Balance.pairs (Pair.positive (limit a).1) (Pair.K_nn (limit a).1)
    (fun r _ => Pair.dominates _ r) v h
  refine he.trans_eq ?_
  have hi (i) : image a i = total a * law a i := (mul_div_cancel₀ _ (total_pos _).ne').symm
  change extra l * (∏ j, image a (v j)) = _
  simp only [hi,prod_mul_distrib,prod_const,card_univ,connectorCost,capacity,
    ← pow_mul,Typical.seats,show 2*(2*l) = 4*l by ring,mul_assoc]

end Kind

lemma kind_card (l : ℕ) :
    Fintype.card (Kind l) = (2*(5*l)+1)*(4*l+1)^4 := by
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fun,Fintype.card_fin,
    Typical.seats,show Fintype.card Letter = 4 by decide]

end Prism
