module

public import Lemmata.SpanningTreeXcLowerBound.Cap.ObservedGrounds
public import Lemmata.SpanningTreeXcLowerBound.Cap.Implications
-- As in `SpanningTreeSymmetricEF.GraphBridge`: supplemental import that permits kernel-checked
-- unfolding of `subtourSlack`/`edgeValue`; the public dependencies are the modules above.
import all Lemmata.SpanningTreeMinSplit.Trees

@[expose] public section
namespace Lemmata.SpanningTreeXcLowerBound.Cap
open Lemmata.SpanningTreeMinSplit Lemmata.SpanningTreeXcLowerBound
open Lemmata.ExtendedFormulations (NonnegativeFactorization nonnegativeRank nonnegativeRank_le le_nonnegativeRank)
open scoped Classical
noncomputable section

variable {n : ℕ}

def goodPetal (A : Set (Subtour n)) (a : Fin n) (G X Y : Finset (Fin n)) :=
  Y ⊆ G ∩ X ∧ (∃ i ∈ A, i.val = insert a Y) ∧
  ∀ i ∈ A, ¬ (a ∈ i.val ∧ i.val ⊆ insert a (G \ Y))

theorem petals_intersect {A : Set (Subtour n)} {a : Fin n} {G X Y Z : Finset (Fin n)}
    (hy : goodPetal A a G X Y) (hz : goodPetal A a G X Z) : ¬ Disjoint Y Z := by
  intro h; obtain ⟨i,hi,e⟩ := hz.2.1; apply hy.2.2 i hi; rw [e]
  refine ⟨Finset.mem_insert_self .., Finset.insert_subset_insert _ ?_⟩
  intro j hj; exact Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp (hz.1 hj)).1, fun k => Finset.disjoint_left.mp h k hj⟩

def allowed (A : Set (Subtour n)) (b : Fin n) (G X : Finset (Fin n)) :=
  (G ∩ X) \ insert b (forbidden A X b)

/-- Lift the link to the *same* ambient product cube for every hub; ignore the
bits outside its own allowed set.  Trimming the other tag now suffices for cross-intersection. -/
def linkPass (A : Set (Subtour n)) (a b : Fin n) (G X R : Finset (Fin n)) :=
  goodPetal A a G X (insert b (R ∩ allowed A b G X))

theorem trimmed_cross {A : Set (Subtour n)} {a b c : Fin n} {G X R Q : Finset (Fin n)}
    (hne : b ≠ c) (hR : linkPass A a b G X R) (hQ : linkPass A a c G X Q) (hc : c ∉ R) (hb : b ∉ Q) :
    ¬ Disjoint R Q := by
  intro dis; apply petals_intersect hR hQ; apply Finset.disjoint_left.mpr
  intro i hi hj; simp only [Finset.mem_insert, Finset.mem_inter] at hi hj; rcases hi with rfl | hi <;> rcases hj with h | hj
  · exact hne h
  · exact hb hj.1
  · exact hc (h ▸ hi.1)
  · exact Finset.disjoint_left.mp dis hi.1 hj.1

/-- The nonlocal row test in the actual capture implies that the observed petal belongs to the family. -/
theorem captured_petal (A : Set (Subtour n)) (s : Spine n) (u : Masks n) (h : pass s A u) :
    goodPetal A s.a (smallGround s u.1 u.2.1) (xGround s u.1 u.2.2) ((marks s u.1).erase s.a) := by
  obtain ⟨⟨hr,_⟩,hs,_⟩ := h
  have ha := s.ab; have hb := s.bt; have ht := s.at'
  refine ⟨?_, ⟨plantRow s u.1, hr, ?_⟩, ?_⟩
  · intro j hj; simp only [marks, Finset.mem_erase,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at hj
    simp [smallGround,xGround,side,tags] at *; grind
  · change marks s u.1 = _; rw [Finset.insert_erase (by simp [marks])]
  · intro i hi H; apply hs i hi; refine ⟨H.1,H.2.trans ?_⟩
    intro j hj; simp [smallGround,marks,side,tags] at *; grind

end
end Lemmata.SpanningTreeXcLowerBound.Cap
