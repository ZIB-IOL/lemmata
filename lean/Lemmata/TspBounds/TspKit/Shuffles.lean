module

public import Lemmata.TspBounds.Weave.Layers

@[expose] public section

namespace Lemmata.TspBounds
open Lemmata.BoundedIndependence

/-! A simultaneous product-vector relaxation for any number of binary
shuffle layers. The rest of the nonnegative network can correlate
all layers and the two ends of each matching arbitrarily. -/
noncomputable section
namespace TspKit.Shuffle
open Finset TspCount
open scoped BigOperators
open FixedHost.Rank (Cube)
open TspWeighted (Vec)
open Weave (hit pointwise)
variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}

abbrev Words (I : Type) (n : ℕ) := I → Cube (Fin n)
abbrev Perm (I : Type) (n : ℕ) := I → Equiv.Perm (Fin n)
abbrev Profile (I : Type) (n : ℕ) := I → Fin (n+1)

def move (σ : Perm I n) (x : Words I n) : Words I n := fun i => x i ∘ σ i
def test (X : I → Vec) (x : Words I n) := ∏ i, coeff (X i) (x i)
def units (z : Profile I n) (i : I) := vec n (z i).val
def profile (x : Words I n) : Profile I n :=
  fun i => ⟨ones (x i),Nat.lt_succ_iff.mpr (by simpa using ones_le (x i))⟩

omit [Fintype I] [DecidableEq I] in
lemma unit_vec (z : Profile I n) (i : I) : UnitPair (units z i) :=
  unit (Nat.lt_succ_iff.mp (z i).isLt)

omit [DecidableEq I] in
lemma positive (z : Profile I n) (x : Words I n) : 0 ≤ test (units z) x :=
  prod_nonneg fun i _ => (coeff_pos (unit_vec z i) _).le

omit [DecidableEq I] in
lemma hits (σ : Perm I n) (x y : Words I n) :
    (∏ i, hit (x i) (y i) (σ i)) = if move σ x = y then 1 else 0 := by
  by_cases h : move σ x = y
  · subst y; simp [Weave.hit,move]
  rw [ite_eq_right h]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

lemma single (x y : Cube (Fin n)) :
    (𝔼 π, hit x y π) ≤ (n+1:ℝ)^2 * coeff (vec n (ones x)) x * coeff (vec n (ones x)) y := by
  have he := amp_coeff x
  rw [Fintype.card_fin] at he
  refine (pointwise x y).trans ?_
  have hn := coeff_pos (unit (by simpa using ones_le x : ones x ≤ n)) y
  linear_combination ((n+1)*coeff (vec n (ones x)) y) * he

lemma together (x y : Words I n) :
    (𝔼 σ : Perm I n, if move σ x = y then (1:ℝ) else 0) ≤
    ((n+1:ℝ)^2)^Fintype.card I *
      (test (units (profile x)) x * test (units (profile x)) y) := by
  simp_rw [← hits]
  rw [mean_prod (fun i => hit (x i) (y i))]
  refine (prod_le_prod₀ (fun _ _ => expect_nonneg fun _ _ => by unfold Weave.hit; split <;> simp)
    (fun i _ => single (x i) (y i))).trans_eq ?_
  rw [prod_mul_distrib,prod_mul_distrib,prod_const,card_univ,mul_assoc]
  rfl

variable (F : Words I n → Words I n → ℝ)

def paired (X : I → Vec) := ∑ x, ∑ y, F x y * (test X x * test X y)

lemma fixed (h : ∀ x y, 0 ≤ F x y) (x : Words I n) :
    (𝔼 σ, F x (move σ x)) ≤ ((n+1:ℝ)^2)^Fintype.card I *
      ∑ y, F x y * (test (units (profile x)) x * test (units (profile x)) y) := by
  have he (σ) : F x (move σ x) =
      ∑ y, F x y * (if move σ x = y then (1:ℝ) else 0) := by simp
  simp_rw [he,expect_sum_comm,← mul_expect]
  rw [mul_sum]
  exact sum_le_sum fun y _ =>
    (mul_le_mul_of_nonneg_left (together x y) (h _ _)).trans_eq (mul_left_comm _ _ _)

theorem bound (h : ∀ x y, 0 ≤ F x y) {b : ℝ}
    (hb : ∀ X, (∀ i, UnitPair (X i)) → paired F X ≤ b) :
    (𝔼 σ, ∑ x, F x (move σ x)) ≤ (n+1:ℝ)^(3*Fintype.card I) * b := by
  rw [expect_sum_comm]
  refine (sum_le_sum fun x _ => fixed F h x).trans ?_
  rw [← mul_sum,← sum_fiberwise_of_maps_to (g := profile) (t := univ) (fun _ _ => mem_univ _)]
  refine le_trans (b := ((n+1:ℝ)^2)^Fintype.card I * ∑ _z : Profile I n, b) ?_ ?_
  · refine mul_le_mul_of_nonneg_left (sum_le_sum fun z _ => ?_) (by positivity)
    refine le_trans ?_ (hb (units z) (unit_vec z))
    unfold paired
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (filter_subset (fun x : Words I n => profile x = z) univ) ?_)
    · exact sum_le_sum fun x hx => by rw [(mem_filter.mp hx).2]
    · exact fun _ _ _ => sum_nonneg fun _ _ =>
        mul_nonneg (h _ _) (mul_nonneg (positive _ _) (positive _ _))
  rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_fun,Fintype.card_fin]
  push_cast
  rw [← mul_assoc,← pow_mul,← pow_add,show 2*Fintype.card I+Fintype.card I=3*Fintype.card I by omega]

end TspKit.Shuffle
