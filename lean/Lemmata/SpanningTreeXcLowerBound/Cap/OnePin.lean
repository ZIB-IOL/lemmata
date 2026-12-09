module

public import Lemmata.SpanningTreeXcLowerBound.Cap.SecondHub
-- As in `SpanningTreeSymmetricEF.GraphBridge`: supplemental import that permits kernel-checked
-- unfolding of `subtourSlack`/`edgeValue`; the public dependencies are the modules above.
import all Lemmata.SpanningTreeMinSplit.Trees

@[expose] public section
namespace Lemmata.SpanningTreeXcLowerBound.Cap
open Lemmata.SpanningTreeMinSplit Lemmata.SpanningTreeXcLowerBound Finset
open Lemmata.ExtendedFormulations (NonnegativeFactorization nonnegativeRank nonnegativeRank_le le_nonnegativeRank)
open scoped Classical
noncomputable section

variable {n : ℕ}
/-- Ground envelope for one fixed first hub, independent of both remaining tags. -/
def singlePin (p : ℝ) (a : Fin n) (o : Fin n → GX) :=
  (∏ i, if i = a then (if (o i).1 then 0 else 1) else obsMass p (o i).1 (o i).2) / (overlap p)^2

theorem singlePin_nonneg {p : ℝ} (hp : 0 < p) (h1 : p ≤ 1/16) (a : Fin n) (o : Fin n → GX) : 0 ≤ singlePin p a o := by
  apply div_nonneg _ (sq_nonneg _); apply prod_nonneg; intro i _; split_ifs <;> try norm_num
  rw [← gx_atom p (o i)]; apply sum_nonneg; intro l _; split_ifs <;> first | exact mass_nonneg hp h1 l | rfl

theorem view_singlePin {p : ℝ} (hp : 0 < p) (h1 : p ≤ 1/16) (s : Spine n) (o : Fin n → GX) (hf : fits s o) :
    viewMass p s o = singlePin p s.a o := by
  have ha := hf s.a (by simp [tags]); have hb := hf s.b (by simp [tags]); have ht := hf s.t (by simp [tags])
  rw [viewMass_eq p s o hf, singlePin,eq_div_iff (pow_ne_zero _ (overlap_pos hp h1).ne')]
  let w (i : Fin n) : ℝ := if i = s.a then (if (o i).1 then 0 else 1) else obsMass p (o i).1 (o i).2
  change _ = ∏ i, w i
  rw [← prod_mul_prod_compl (tags s) w]
  have cost : (∏ i ∈ tags s,w i) = (overlap p)^2 := by simp [tags,w,s.ab,s.bt,s.at',s.ab.symm,s.at'.symm,ha,hb,ht,pinned,obsMass,pow_two]
  rw [cost,mul_comm]; congr 1; apply prod_congr rfl; intro i hi
  have h : i ≠ s.a := by intro e; subst i; simp [tags] at hi
  simp [w,h]

theorem singlePin_total {p : ℝ} (hp : 0 < p) (h1 : p ≤ 1/16) (a : Fin n) (x : Fin n → Bool) :
    (∑ g : Fin n → Bool, singlePin p a (fun i => (g i,x i))) ≤ 16*(1/2:ℝ)^(n-1) := by
  unfold singlePin; rw [← sum_div, ← Fintype.prod_sum (fun (i : Fin n) (g : Bool) => if i = a then (if g then (0:ℝ) else 1) else obsMass p g (x i))]
  have K (i : Fin n) : (∑ g : Bool, if i = a then (if g then (0:ℝ) else 1) else obsMass p g (x i)) =
      if i ∈ (univ.erase a) then 1/2 else 1 := by
    by_cases h : i = a
    · simp [h]
    · simpa [h] using sum_g_atom hp h1 (x i)
  simp_rw [K]; rw [Fintype.prod_ite_mem, prod_const,card_erase_of_mem (mem_univ a),card_univ,Fintype.card_fin]
  have H := (q_bounds hp h1).2
  have O := overlap_pos hp h1
  have L : (1:ℝ)/4 ≤ overlap p := by
    rw [q,div_le_iff₀ O] at H; by_contra! h; nlinarith [mul_pos hp (sub_pos.mpr h)]
  apply (div_le_iff₀ (sq_pos_of_pos O)).mpr
  have L' : 1 ≤ 16 * overlap p ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.mpr L) (show 0 ≤ overlap p + 1/4 by linarith)]
  nlinarith [mul_nonneg (sub_nonneg.mpr L') (show 0 ≤ (1/2:ℝ)^(n-1) by positivity)]

end
end Lemmata.SpanningTreeXcLowerBound.Cap
