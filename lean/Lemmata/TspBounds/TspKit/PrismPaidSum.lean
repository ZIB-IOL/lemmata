module

public import Lemmata.TspBounds.TspKit.PrismSum
public import Lemmata.TspBounds.TspKit.PrismPacketLaw

@[expose] public section

namespace Lemmata.TspBounds

/-! Any nonnegative packet law satisfying the local bound may be
combined with the original connector estimate. The law may depend
on the entire fixed empirical population. -/
noncomputable section
namespace Prism.Strata
open TspKit Finset TspCount LocalTest Real
open Typical (Row Switch Twists Route Shorts Longs Bits Node Arc Seat pass decode lift halfspin)
open Weave (Color Name name_card)
open scoped BigOperators Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096
variable {l n : ℕ}

def internal (D : Draw l n) (f : Payment l) (z : Kinds l n) (v : Words l n)
    (t : Blocks l n Bool) (s : Blocks l n Bits) :=
  ∏ i, innerLaw (leftAt D z i) (s i) *
    f (leftAt D z i) (rightAt D z i) (t i) (s i) (splitWord D v i)
def productIn (D : Draw l n) (f : Payment l) (z : Kinds l n) (v : Words l n) :=
  ∏ i, pay f (leftAt D z i) (rightAt D z i) (splitWord D v i)
def margin (D : Draw l n) (f : Payment l) (z : Kinds l n) :=
  ∑ v ∈ columns z, productIn D f z v * productOut z v

lemma Admissible.internal_nn {f : Payment l} (hf : Admissible f) (D : Draw l n) (z v t s) : 0 ≤ internal D f z v t s :=
  prod_nonneg fun _ _ => mul_nonneg (innerLaw_nn _ _) (hf.nn _ _ _ _ _)
lemma Admissible.productIn_nn {f : Payment l} (hf : Admissible f) (D : Draw l n) (z v) : 0 ≤ productIn D f z v :=
  prod_nonneg fun _ _ => hf.pay_nn _ _ _

lemma inside_average (D : Draw l n) (f : Payment l) (z : Kinds l n) (v : Words l n) :
    (𝔼 t, ∑ s, internal D f z v t s) = productIn D f z v := by
  let g (i : Row l n) (t : Core Bool) (s : Core Bits) :=
    innerLaw (leftAt D z i) s * f (leftAt D z i) (rightAt D z i) t s (splitWord D v i)
  have he (t : Blocks l n Bool) : (∑ s, internal D f z v t s) = ∏ i, ∑ s, g i (t i) s :=
    (Fintype.prod_sum (fun i => g i (t i))).symm
  simp_rw [he,mean_prod (fun i t => ∑ s, g i t s)]
  rfl

lemma mixed_average (D : Draw l n) (f : Payment l) (z : Kinds l n) (v : Words l n) :
    (𝔼 y, ∑ x, internal D f z v (splitTwist D y).1 (splitShort D x).1 *
       external z v (splitTwist D y).2 (splitShort D x).2) =
    productIn D f z v * productOut z v := by
  let g (p : Blocks l n Bool × Ends l n Bool) :=
    (∑ s, internal D f z v p.1 s) * (∑ s, external z v p.2 s)
  refine (Fintype.expect_equiv (splitTwist D) _ g ?_).trans ?_
  · intro y
    unfold g
    rw [sum_mul_sum,← Fintype.sum_prod_type' _]
    exact Fintype.sum_equiv (splitShort D) _ _ fun _ => rfl
  rw [mean_pair g]
  simp only [g,← mul_expect,← expect_mul,inside_average,outside_average]

lemma same_in (e : Scramble l n) (D : Draw l n) (f : Payment l)
    (z : Kinds l n) (v : Words l n) :
    productIn (rewire e D) f z (changeWord e v) = productIn D f z v := by
  unfold productIn
  rw [same_face]
  rfl

lemma shuffled (e : Scramble l n) (f : Payment l) (z : Kinds l n) :
    (𝔼 D, margin D f z) =
    (𝔼 D, ∑ v ∈ columns z, productIn D f z v * productOut z (changeWord e v)) := by
  refine Fintype.expect_equiv (rewire e).symm _ _ fun D => ?_
  obtain ⟨D,rfl⟩ := (rewire e).surjective D
  rw [Equiv.symm_apply_apply,margin]
  refine Eq.symm (sum_bij' (fun v _ => changeWord e v) (fun v _ => (changeWord e).symm v)
    (fun v hv => (same_columns _ _ _).mpr hv) (fun v hv => ?_)
    (fun _ _ => Equiv.symm_apply_apply _ _) (fun _ _ => Equiv.apply_symm_apply _ _) ?_)
  · exact (same_columns e z _).mp (by rwa [Equiv.apply_symm_apply])
  intro v _
  rw [same_in]

lemma exchanged (f : Payment l) (z : Kinds l n) :
    (𝔼 D, margin D f z) =
    (𝔼 D, ∑ v ∈ columns z, productIn D f z v * (𝔼 e, productOut z (changeWord e v))) := by
  let g (D : Draw l n) (e : Scramble l n) :=
    ∑ v ∈ columns z, productIn D f z v * productOut z (changeWord e v)
  have he : (𝔼 D, margin D f z) = 𝔼 e, 𝔼 D, g D e := by
    simp only [g,← shuffled,Fintype.expect_const]
  rw [he,expect_comm]
  exact expect_congr rfl fun D _ => by simp only [g,expect_sum_comm,← mul_expect]

lemma packet_sum (D : Draw l n) {f : Payment l} (hf : Admissible f) (z : Kinds l n) :
    (∑ v, productIn D f z v * lawProduct z v) ≤ (1/32:ℝ)^(4*l*n) := by
  let g (i : Row l n) (u : Face) :=
    outerLaw (rightAt D z i) u * pay f (leftAt D z i) (rightAt D z i) u
  have he (v : Words l n) : productIn D f z v * lawProduct z v = ∏ i, g i (splitWord D v i) := by
    rw [ordered D,mul_comm,productIn,← prod_mul_distrib]
  simp_rw [he]
  rw [Equiv.sum_comp (splitWord D) (fun u => ∏ i, g i (u i)),← Fintype.prod_sum g]
  have hh : (1/32:ℝ)^(4*l*n) = ∏ _i : Row l n, (1/32:ℝ) := by rw [prod_const,card_univ,Fintype.card_fin]
  rw [hh]
  exact prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ =>
    mul_nonneg (outerLaw_nn _ _) (hf.pay_nn _ _ _)) fun _ _ => hf.mean _ _

lemma margin_bound [NeZero l] {f : Payment l} (hf : Admissible f) (z : Kinds l n) :
    (𝔼 D, margin D f z) ≤ outerBulk z * (1/32:ℝ)^(4*l*n) := by
  rw [exchanged]
  refine le_trans (b := 𝔼 _D : Draw l n, outerBulk z * (1/32:ℝ)^(4*l*n))
    (expect_le_expect fun D _ => ?_) (Fintype.expect_const _).le
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (packet_sum D hf z) (outerBulk_pos z).le)
  rw [mul_sum]
  refine le_trans (b := ∑ v ∈ columns z, outerBulk z * (productIn D f z v * lawProduct z v))
    (sum_le_sum fun v hv => ?_) (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun _ _ _ => mul_nonneg (outerBulk_pos z).le
        (mul_nonneg (hf.productIn_nn _ _ _) (lawProduct_nn _ _))))
  rw [mul_left_comm (outerBulk z)]
  exact mul_le_mul_of_nonneg_left (shuffled_price hv) (hf.productIn_nn _ _ _)

end Prism.Strata
