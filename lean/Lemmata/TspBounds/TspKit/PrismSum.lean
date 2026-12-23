module

public import Lemmata.TspBounds.TspKit.PrismExchange

@[expose] public section

namespace Lemmata.TspBounds

/-! Drop the exterior histogram after the product estimate. Then
each of the packet sums costs at most 2⁻⁵, regardless of its nine
labels. This step uses no independence assumption on the names. -/
noncomputable section
namespace Prism
open TspKit Finset TspCount LocalTest
open scoped BigOperators Classical
open Typical (Row Slot Contact Wiring Seat)
open Weave (Color Name)
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096
variable {l n : ℕ}

def outerBulk (z : Kinds l n) := ∏ i, Kind.connectorCost (z i)
def lawProduct (z : Kinds l n) (v : Words l n) := ∏ i, ∏ j, (z i).law (v i j)

lemma outerBulk_pos (z : Kinds l n) : 0 < outerBulk z := prod_pos fun _ _ => Kind.connectorCost_pos _
lemma lawProduct_nn (z : Kinds l n) (v) : 0 ≤ lawProduct z v :=
  prod_nonneg fun _ _ => prod_nonneg fun _ _ => Kind.law_nn _ _

lemma shuffled_price [NeZero l] {z : Kinds l n} {v : Words l n} (hv : v ∈ columns z) :
    (𝔼 e, productOut z (changeWord e v)) ≤ outerBulk z * lawProduct z v := by
  let g (i : Name n) (e : Equiv.Perm (Seat l)) := couples (z i) (v i ∘ e)
  change (𝔼 e : Scramble l n, ∏ i, g i (e i)) ≤ _
  rw [mean_prod g,outerBulk,lawProduct,← prod_mul_distrib]
  exact prod_le_prod₀ (fun _ _ => expect_nonneg fun _ _ => couples_nn _ _) fun i _ =>
    Kind.uniform (z i) (v i) ((mem_filter.mp hv).2 i)

lemma ordered (D : Draw l n) (z : Kinds l n) (v : Words l n) :
    lawProduct z v = ∏ i, outerLaw (rightAt D z i) (splitWord D v i) :=
  prod_contact D (fun j => (z j.1).law (v j.1 j.2))

lemma packet_sum (D : Draw l n) {f : Question (Kind l)} (hf : Sound f) (z : Kinds l n) :
    (∑ v, productIn D f z v * lawProduct z v) ≤ (1/32:ℝ)^(4*l*n) := by
  let g (i : Row l n) (u : Face) :=
    outerLaw (rightAt D z i) u * LocalTest.paid f (leftAt D z i) (rightAt D z i) u
  have he (v : Words l n) : productIn D f z v * lawProduct z v = ∏ i, g i (splitWord D v i) := by
    rw [ordered D,mul_comm,productIn,← prod_mul_distrib]
  simp_rw [he]
  rw [Equiv.sum_comp (splitWord D) (fun u => ∏ i, g i (u i)),← Fintype.prod_sum g]
  have hh : (1/32:ℝ)^(4*l*n) = ∏ _i : Row l n, (1/32:ℝ) := by rw [prod_const,card_univ,Fintype.card_fin]
  rw [hh]
  exact prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ =>
    mul_nonneg (outerLaw_nn _ _) (paid_nn _ _ _ _)) fun _ _ => hf.mean _ _

lemma margin_bound [NeZero l] {f : Question (Kind l)} (hf : Sound f) (z : Kinds l n) :
    (𝔼 D, margin D f z) ≤ outerBulk z * (1/32:ℝ)^(4*l*n) := by
  rw [exchanged]
  refine le_trans (b := 𝔼 _D : Draw l n, outerBulk z * (1/32:ℝ)^(4*l*n))
    (expect_le_expect fun D _ => ?_) (Fintype.expect_const _).le
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (packet_sum D hf z) (outerBulk_pos z).le)
  rw [mul_sum]
  refine le_trans (b := ∑ v ∈ columns z, outerBulk z * (productIn D f z v * lawProduct z v))
    (sum_le_sum fun v hv => ?_) (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun _ _ _ => mul_nonneg (outerBulk_pos z).le
        (mul_nonneg (productIn_nn _ _ _ _) (lawProduct_nn _ _))))
  rw [mul_left_comm (outerBulk z)]
  exact mul_le_mul_of_nonneg_left (shuffled_price hv) (productIn_nn _ _ _ _)

theorem subtotal_bound [NeZero l] {f : Question (Kind l)} (hf : Sound f) (z : Kinds l n) :
    (𝔼 D, 𝔼 σ, 𝔼 y, subtotal D f z σ y) ≤
      bulk z * (outerBulk z * (1/32:ℝ)^(4*l*n)) := by
  refine (expect_le_expect (fun D _ => subtotal_average D f z)).trans ?_
  rw [← mul_expect]
  exact mul_le_mul_of_nonneg_left (margin_bound hf z) (bulk_pos z).le

end Prism
