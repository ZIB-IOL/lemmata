module

public import Lemmata.SpanningTreeXcLowerBound.Cap.PrunePairs
public import Lemmata.SpanningTreeXcLowerBound.Cap.FirstHub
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
def threshold (p : ℝ) (n : ℕ) := 3+8*Real.log n/(2*p)

/-- At each large ground either every eligible spine pays the rare matching tail,
or a single small cover meets each eligible singleton-demand edge. -/
theorem ground_dichotomy {p : ℝ} (hp : 0 < p) (h1 : p ≤ 1/16) (hn : 1 ≤ n) (A : Set (Subtour n)) (x : Fin n → Bool) :
    (∀ u : Triple n, legal A (spine u) x → exceptionMass p A (spine u) x ≤ (1/2:ℝ)^(n-3)*(1/(n:ℝ)^7)) ∨
    ∃ C : Finset (Fin n), (C.card:ℝ) ≤ 2*threshold p n ∧ ∀ u : Triple n, legal A (spine u) x →
      (spine u).a ∈ C ∨ (spine u).b ∈ C ∨ exceptionMass p A (spine u) x = 0 := by
  let X := onSet x
  let E := (X ×ˢ X).filter fun e => demands A X e.1 = {e.2}
  obtain ⟨es,C,pack,edges,_,size,cover⟩ := matching_cover X E (by
    intro e he; obtain ⟨hi,hd⟩ := mem_filter.mp he
    refine ⟨(mem_product.mp hi).1,(mem_product.mp hi).2,?_⟩
    intro eq; have h : e.1 ∈ demands A X e.1 := by rw [hd]; simp [eq]
    exact (mem_filter.mp h).2.1 rfl)
  by_cases many : threshold p n ≤ (es.length:ℝ)
  · left; intro u hu
    obtain ⟨qs,nd,len,sub,inside⟩ := matching_pruned (spine u) X es pack
    have bound : 8*Real.log n/(2*p) ≤ qs.length := by
      have l : (es.length:ℝ) ≤ qs.length+3 := by exact_mod_cast len
      unfold threshold at many; linarith
    apply (exception_le_large hp h1 ..).trans
    apply matching_ground_tail hp h1 A _ x hu.1 qs nd inside _ hn bound
    intro e he; have h := (mem_filter.mp (edges e (sub e he))).2; change e.2 ∈ demands A X e.1; simp [h]
  · right; refine ⟨C,?_,?_⟩
    · have h : (C.card:ℝ) ≤ 2*es.length := by exact_mod_cast size
      linarith
    · intro u hu; by_cases h : 2 ≤ (demands A X (spine u).b).card
      · right; right; simp [exceptionMass,show 2 ≤ (demands A (onSet x) (spine u).b).card from h]
      · let s := spine u
        have eq : demands A X s.b = {s.a} := by
          symm; apply eq_of_subset_of_card_le (singleton_subset_iff.mpr hu.2.1)
          simpa using (show (demands A X s.b).card ≤ 1 by dsimp [s]; omega)
        have e : (s.b,s.a) ∈ E := by
          refine mem_filter.mpr ⟨mem_product.mpr ⟨?_,?_⟩,eq⟩
          · simp [X,onSet,hu.1 s.b (by simp [s,tags])]
          · simp [X,onSet,hu.1 s.a (by simp [s,tags])]
        rcases cover _ e with hh | hh
        · exact Or.inr (Or.inl hh)
        · exact Or.inl hh

end
end Lemmata.SpanningTreeXcLowerBound.Cap
