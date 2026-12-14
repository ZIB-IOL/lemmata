module

public import Lemmata.SpanningTreeXcLowerBound.Cap.SparseFiber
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
theorem grounds_of_view (s : Spine n) (z : Fin n → Fin 5) (o : Fin n → GX)
    (H : ∀ i, view s i (z i) = o i) : grounds s z = (groundG o,groundX o) := by
  have h (i : Fin n) := (actual_view s z i).trans (H i)
  apply Prod.ext
  · ext i; have k := congrArg Prod.fst (h i); simpa [groundG,onSet] using congrArg (· = true) k |>.to_iff
  · ext i; have k := congrArg Prod.snd (h i); simpa [groundX,onSet] using congrArg (· = true) k |>.to_iff

def capturedMass (p : ℝ) (A : Set (Subtour n)) (s : Spine n) (o : Fin n → GX) :=
  ∑ z : Fin n → Fin 5, if (∀ i, view s i (z i) = o i) ∧ pass s A (reconstruct z) then ∏ i, weight p (z i) else 0

theorem capture_at_ground {p : ℝ} (hp : 0 < p) (h1 : p ≤ 1/16) (A : Set (Subtour n)) (s : Spine n)
    (o : Fin n → GX) (hf : fits s o) (ht : s.t ∈ forbidden A (groundX o) s.b) :
    capturedMass p A s o ≤ viewMass p s o *
      ((1-q p)^(forbidden A (groundX o) s.b ∩ enabled s o).card * delta (q p) A s.a s.b (groundG o) (groundX o)) := by
  rw [← sparse_fiber hp h1 A s o hf ht]; unfold capturedMass
  apply sum_le_sum; intro z _
  by_cases hit : (∀ i, view s i (z i) = o i) ∧ pass s A (reconstruct z)
  · have H := grounds_of_view s z o hit.1
    have g : smallGround s (reconstruct z).1 (reconstruct z).2.1 = groundG o := congrArg Prod.fst H
    have x : xGround s (reconstruct z).1 (reconstruct z).2.2 = groundX o := congrArg Prod.snd H
    have P := captured_petal A s (reconstruct z) hit.2
    have F := large_facts A s (reconstruct z).1 (reconstruct z).2.2 hit.2.1 hit.2.2.2
    rw [g,x] at P; simp only [x] at F
    have petal : (marks s (reconstruct z).1).erase s.a = insert s.b (markSet s z) := by ext; simp [marks,markSet,tags]; have := s.ab; grind
    have sub : markSet s z ⊆ marks s (reconstruct z).1 := subset_union_right
    have hd := Finset.disjoint_of_subset_left sub F.2.2.2.1
    rw [petal] at P; simp [hit,hd,P]
  · have pos := Finset.prod_nonneg (s := univ) (fun i _ => mass_nonneg hp h1 (z i))
    simp only [hit,ite_false]; split_ifs <;> simp [pos]

end
end Lemmata.SpanningTreeXcLowerBound.Cap
