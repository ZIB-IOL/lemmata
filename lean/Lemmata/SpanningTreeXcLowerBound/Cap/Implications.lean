module

public import Lemmata.SpanningTreeXcLowerBound.Cap.Plant
-- As in `SpanningTreeSymmetricEF.GraphBridge`: supplemental import that permits kernel-checked
-- unfolding of `subtourSlack`/`edgeValue`; the public dependencies are the modules above.
import all Lemmata.SpanningTreeMinSplit.Trees

@[expose] public section
namespace Lemmata.SpanningTreeXcLowerBound.Cap
open Lemmata.SpanningTreeMinSplit Lemmata.SpanningTreeXcLowerBound
open Lemmata.ExtendedFormulations (NonnegativeFactorization nonnegativeRank nonnegativeRank_le le_nonnegativeRank)
open scoped Classical
noncomputable section

variable {n : ℕ} (A : Set (Subtour n)) (X : Finset (Fin n)) (v : Fin n)

def localRow (i : Subtour n) := i ∈ A ∧ v ∈ i.val ∧ i.val ⊆ X
/-- The non-vacuity clause implements the paper's empty-family convention. -/
def demands := X.filter fun w => w ≠ v ∧ (∃ i, localRow A X v i) ∧ ∀ i, localRow A X v i → w ∈ i.val
def forbidden := X.filter fun w => ∀ i, localRow A X v i → w ∉ i.val

theorem demands_subset {i : Subtour n} (hi : localRow A X v i) : demands A X v ⊆ i.val := by
  intro w hw; exact (Finset.mem_filter.mp hw).2.2.2 i hi

theorem forbidden_disjoint {i : Subtour n} (hi : localRow A X v i) : Disjoint i.val (forbidden A X v) := by
  apply Finset.disjoint_left.mpr; intro w hw hm; exact (Finset.mem_filter.mp hm).2 i hi hw

theorem demands_disjoint : Disjoint (demands A X v) (forbidden A X v) := by
  apply Finset.disjoint_left.mpr; intro w hw he
  obtain ⟨_,_,⟨i,hi⟩,h⟩ := Finset.mem_filter.mp hw
  exact (Finset.mem_filter.mp he).2 i hi (h i hi)

/-- Large-ground implications in the *decoupled* experiment; the other mask is not needed. -/
theorem large_facts (s : Spine n) (M R : Finset (Fin n)) (base : basePass s A M) (big : bigPass s A M R) :
    let X := xGround s M R
    s.a ∈ demands A X s.b ∧ demands A X s.b ⊆ marks s M ∧ s.t ∈ forbidden A X s.b ∧
    Disjoint (marks s M) (forbidden A X s.b) ∧ ∀ v ∈ marks s M, demands A X v ⊆ marks s M := by
  dsimp only
  have sub : marks s M ⊆ xGround s M R := by intro w; simp [marks, xGround, side, tags]; grind
  have localB : localRow A (xGround s M R) s.b (plantRow s M) := ⟨base.1, by simp [plantRow,marks], sub⟩
  have allA (i) (hi : localRow A (xGround s M R) s.b i) : s.a ∈ i.val := by
    by_contra ha; apply big i hi.1; refine ⟨hi.2.1, ?_⟩
    intro w hw; apply Finset.mem_erase.mpr; exact ⟨fun e => ha (e ▸ hw), hi.2.2 hw⟩
  refine ⟨Finset.mem_filter.mpr ⟨sub (by simp [marks]),s.ab,⟨_,localB⟩,allA⟩,
    demands_subset _ _ _ localB, Finset.mem_filter.mpr ⟨by simp [xGround,side,tags], ?_⟩,
    forbidden_disjoint _ _ _ localB, ?_⟩
  · intro i hi ht; exact base.2 i hi.1 ⟨allA i hi, hi.2.1, ht⟩
  · intro w hw; exact demands_subset _ _ _ (i := plantRow s M) ⟨base.1,hw,sub⟩

end
end Lemmata.SpanningTreeXcLowerBound.Cap
