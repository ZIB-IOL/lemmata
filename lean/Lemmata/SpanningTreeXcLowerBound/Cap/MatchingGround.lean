module

public import Lemmata.SpanningTreeXcLowerBound.Cap.ManyDemand
public import Lemmata.SpanningTreeXcLowerBound.Cap.MatchingSurvival
public import Lemmata.SpanningTreeXcLowerBound.Cap.FinalScalar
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
/-- Ground-conditioned matching survival for the actual capture event. Only ordinary
pairs are listed here; the removal of the three incident spine pairs is a counting step. -/
theorem matching_ground {p : ℝ} (hp : 0 < p) (h1 : p ≤ 1/16) (A : Set (Subtour n)) (s : Spine n)
    (x : Fin n → Bool) (hx : ∀ i ∈ tags s, x i = true) (es : List (Fin n × Fin n))
    (hn : (es.flatMap (fun e => [e.1,e.2])).Nodup)
    (inside : ∀ e ∈ es, e.1 ∈ onSet x \ tags s ∧ e.2 ∈ onSet x \ tags s)
    (dem : ∀ e ∈ es, e.2 ∈ demands A (onSet x) e.1) :
    largeMass p A s x ≤ (1/2:ℝ)^(n-3) * (1-(2*p)*(1-2*p))^es.length := by
  let ok (R : Finset (Fin n)) := ∀ e ∈ es, ¬(e.1 ∈ R ∧ e.2 ∉ R)
  let f (R : Finset (Fin n)) : ℝ := if ok R then 1 else 0
  calc
    _ ≤ ∑ z : Fin n → Fin 5, (if ∀ i, (view s i (z i)).2 = x i then ∏ i, weight p (z i) else 0) * f (markSet s z) := by
      apply sum_le_sum; intro z _; have pos := prod_nonneg (s := univ) (fun i _ => mass_nonneg hp h1 (z i))
      by_cases hit : (∀ i, (view s i (z i)).2 = x i) ∧ pass s A (reconstruct z)
      · have L := large_facts A s (reconstruct z).1 (reconstruct z).2.2 hit.2.1 hit.2.2.2
        simp only [x_of_obs s z x hit.1] at L
        have holds : ok (markSet s z) := by
          intro e he ⟨hl,hr⟩
          have hleft : e.1 ∈ marks s (reconstruct z).1 := subset_union_right hl
          have hright := L.2.2.2.2 _ hleft (dem e he)
          have noTag := (mem_sdiff.mp (inside e he).2).2
          apply hr; simp [marks,markSet,tags] at *; grind
        simp [hit,f,holds]
      · simp only [hit,ite_false]; unfold f; split_ifs <;> simp [pos]
    _ = _ := by
      rw [one_ground_mask hp h1 s x hx]; congr 1
      rw [← matching_survival (2*p) es hn]; apply sum_congr rfl; intro R _
      have eq : ok (R ∩ (onSet x \ tags s)) ↔ ok R := by unfold ok; simp only [mem_inter]; grind
      simp only [f,eq,mul_ite,mul_one,mul_zero,bias,ok]

theorem matching_ground_tail {p : ℝ} (hp : 0 < p) (h1 : p ≤ 1/16) (A : Set (Subtour n)) (s : Spine n)
    (x : Fin n → Bool) (hx : ∀ i ∈ tags s, x i = true) (es : List (Fin n × Fin n))
    (hn : (es.flatMap (fun e => [e.1,e.2])).Nodup)
    (inside : ∀ e ∈ es, e.1 ∈ onSet x \ tags s ∧ e.2 ∈ onSet x \ tags s)
    (dem : ∀ e ∈ es, e.2 ∈ demands A (onSet x) e.1)
    (hv : 1 ≤ n) (hk : 8*Real.log n/(2*p) ≤ es.length) :
    largeMass p A s x ≤ (1/2:ℝ)^(n-3) * (1/(n:ℝ)^7) := by
  apply (matching_ground hp h1 A s x hx es hn inside dem).trans
  exact mul_le_mul_of_nonneg_left (matching_scalar (by linarith : 0 < 2*p) (by linarith) hv hk) (by positivity)

end
end Lemmata.SpanningTreeXcLowerBound.Cap
