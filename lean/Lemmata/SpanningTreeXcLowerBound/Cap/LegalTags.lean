module

public import Lemmata.SpanningTreeXcLowerBound.Cap.ManyDemand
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

def legal (A : Set (Subtour n)) (s : Spine n) (x : Fin n → Bool) :=
  let D := demands A (onSet x) s.b; let E := forbidden A (onSet x) s.b
  (∀ i ∈ tags s, x i = true) ∧ s.a ∈ D ∧ s.t ∈ E ∧ D \ tags s = D.erase s.a ∧ E \ tags s = E.erase s.t

theorem hit_legal (A : Set (Subtour n)) (s : Spine n) (z : Fin n → Fin 5) (x : Fin n → Bool)
    (obs : ∀ i, (view s i (z i)).2 = x i) (hit : pass s A (reconstruct z)) : legal A s x := by
  have L := large_facts A s (reconstruct z).1 (reconstruct z).2.2 hit.1 hit.2.2
  simp only [x_of_obs s z x obs] at L
  have htD := demands_disjoint A (onSet x) s.b
  have hD : s.b ∉ demands A (onSet x) s.b := fun h => (mem_filter.mp h).2.1 rfl
  have hE : s.b ∉ forbidden A (onSet x) s.b := Finset.disjoint_left.mp L.2.2.2.1 (by simp [marks])
  have tD : s.t ∉ demands A (onSet x) s.b := fun h => disjoint_left.mp htD h L.2.2.1
  have aE : s.a ∉ forbidden A (onSet x) s.b := disjoint_left.mp htD L.1
  refine ⟨?_, L.1,L.2.2.1,?_,?_⟩
  · intro i hi; simpa [view,hi,pinned] using (obs i).symm
  · ext i; simp [tags]; grind
  · ext i; simp [tags]; grind

theorem invalid_large {p : ℝ} (A : Set (Subtour n)) (s : Spine n) (x : Fin n → Bool) (h : ¬ legal A s x) :
    largeMass p A s x = 0 := by
  have empty (z) : ¬ ((∀ i, (view s i (z i)).2 = x i) ∧ pass s A (reconstruct z)) := fun hi => h (hit_legal A s z x hi.1 hi.2)
  simp [largeMass,empty]

def regularMass (p : ℝ) (A : Set (Subtour n)) (s : Spine n) (x : Fin n → Bool) :=
  ∑ g : Fin n → Bool, if 2 ≤ (demands A (onSet x) s.b).card ∨ delta (q p) A s.a s.b (onSet g) (onSet x) ≤ 3*q p
    then capturedMass p A s (fun i => (g i,x i)) else 0

theorem invalid_regular {p : ℝ} (A : Set (Subtour n)) (s : Spine n) (x : Fin n → Bool) (h : ¬ legal A s x) :
    regularMass p A s x = 0 := by
  have empty (g : Fin n → Bool) (z) : ¬ ((∀ i, view s i (z i) = (g i,x i)) ∧ pass s A (reconstruct z)) := by
    rintro ⟨obs,hit⟩; exact h (hit_legal A s z x (fun i => congrArg Prod.snd (obs i)) hit)
  simp [regularMass,capturedMass,empty]

theorem regular_local {p : ℝ} (hp : 0 < p) (h1 : p ≤ 1/16) (A : Set (Subtour n)) (s : Spine n) (x : Fin n → Bool) :
    let D := demands A (onSet x) s.b; let E := forbidden A (onSet x) s.b
    regularMass p A s x ≤ if legal A s x then (1/2:ℝ)^(n-3) * (1-2*p)^(E.card-1) *
      (if 2 ≤ D.card then (2*p)^(D.card-1) else 3*q p) else 0 := by
  dsimp only
  split_ifs with h hD
  · have H := many_bound hp h1 A s x h.1
    dsimp only at H
    rw [h.2.2.2.1,h.2.2.2.2,card_erase_of_mem h.2.1,card_erase_of_mem h.2.2.1] at H
    simpa [regularMass,hD,sum_small,mul_left_comm,mul_comm,mul_assoc] using H
  · have H := sparse_average hp h1 s A x h.1 h.2.2.1
    rw [h.2.2.2.2,card_erase_of_mem h.2.2.1] at H
    simpa [regularMass,hD] using H
  · rw [invalid_regular A s x h]

end
end Lemmata.SpanningTreeXcLowerBound.Cap
