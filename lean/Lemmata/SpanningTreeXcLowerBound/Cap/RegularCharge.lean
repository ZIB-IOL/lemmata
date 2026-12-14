module

public import Lemmata.SpanningTreeXcLowerBound.Cap.LegalTags
public import Lemmata.SpanningTreeXcLowerBound.Cap.LevelSum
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

def legalTriples (A : Set (Subtour n)) (x : Fin n → Bool) (b : Fin n) :=
  univ.filter fun u : Triple n => (spine u).b = b ∧ legal A (spine u) x

theorem legal_card (A : Set (Subtour n)) (x : Fin n → Bool) (b : Fin n) :
    (legalTriples A x b).card ≤ (demands A (onSet x) b).card * (forbidden A (onSet x) b).card := by
  rw [← card_product]; apply card_le_card_of_injOn (fun (u : Triple n) => ((spine u).a,(spine u).t))
  · intro u hu; obtain ⟨_,rfl,h⟩ := mem_filter.mp hu; exact mem_product.mpr ⟨h.2.1,h.2.2.1⟩
  · intro u hu v hv e; obtain ⟨_,bu,_⟩ := mem_filter.mp hu; obtain ⟨_,bv,_⟩ := mem_filter.mp hv
    apply DFunLike.ext; intro i; fin_cases i
    · exact congrArg Prod.fst e
    · exact bu.trans bv.symm
    · exact congrArg Prod.snd e

private theorem many_scalar {y : ℝ} (hy : 0 ≤ y) (hy' : y ≤ 1/2) (d : ℕ) (hd : 2 ≤ d) :
    (d:ℝ)*y^(d-1) ≤ 2*y := by
  induction d, hd using Nat.le_induction with
  | base => norm_num
  | succ d hd ih =>
    have h : d+1-1 = (d-1)+1 := by omega
    have H : ((d:ℝ)+1)*y ≤ d := by
      have H : (2:ℝ) ≤ d := by exact_mod_cast hd
      nlinarith [mul_nonneg (by linarith : 0 ≤ (d:ℝ)+1) (show 0 ≤ 1/2-y by linarith)]
    rw [h,pow_succ]; push_cast; nlinarith only [ih,mul_nonneg (sub_nonneg.mpr H) (pow_nonneg hy (d-1))]

/-- Regular probability numerator at fixed X and second hub, summed over all
choices of the other two tags. Includes both the sparse and the many-demand cases. -/
theorem regular_charge {p : ℝ} (hp : 0 < p) (h1 : p ≤ 1/16) (A : Set (Subtour n))
    (x : Fin n → Bool) (b : Fin n) :
    (∑ u ∈ legalTriples A x b, regularMass p A (spine u) x) ≤
      (1/2:ℝ)^(n-3) * 6 * kernel (forbidden A (onSet x) b).card (2*p) := by
  let d := (demands A (onSet x) b).card; let e := (forbidden A (onSet x) b).card
  let K := (1/2:ℝ)^(n-3) * (1-2*p)^(e-1)
  let C := if 2 ≤ d then (2*p)^(d-1) else 3*q p
  have K₀ : 0 ≤ K := by
    have h : 0 ≤ 1-2*p := by linarith
    unfold K; positivity
  have q₀ := q_bounds hp h1
  have C₀ : 0 ≤ C := by unfold C; split_ifs <;> first | positivity | linarith
  have bound : (d:ℝ)*C ≤ 6*(2*p) := by
    unfold C; split_ifs with h
    · have H := many_scalar (show 0 ≤ 2*p by linarith) (show 2*p ≤ 1/2 by linarith) d h; linarith
    · have h' : (d:ℝ) ≤ 1 := by exact_mod_cast (show d ≤ 1 by omega)
      nlinarith [mul_nonneg (sub_nonneg.mpr h') (show 0 ≤ q p by linarith)]
  calc
    _ ≤ ∑ _u ∈ legalTriples A x b, K*C := by
      apply sum_le_sum; intro u hu; obtain ⟨_,bu,h⟩ := mem_filter.mp hu
      have H := regular_local hp h1 A (spine u) x; dsimp only at H; simpa only [h,ite_true,bu] using H
    _ = ((legalTriples A x b).card:ℝ)*(K*C) := by simp
    _ ≤ ((d:ℝ)*e)*(K*C) := by gcongr; exact_mod_cast legal_card A x b
    _ = (K*e)*((d:ℝ)*C) := by ring
    _ ≤ (K*e)*(6*(2*p)) := by gcongr
    _ = _ := by unfold K kernel e; ring

end
end Lemmata.SpanningTreeXcLowerBound.Cap
