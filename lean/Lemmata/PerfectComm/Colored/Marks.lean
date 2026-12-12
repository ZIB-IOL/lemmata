module

public import Lemmata.PerfectComm.Colored.Test

/-! Mark an edge if both endpoints occur together in a sparse record.
A sample with no marked edge has a clique bound by incidence counting.
Very few choices for the next sampled vertex can violate this invariant. -/
@[expose] public section
noncomputable section
namespace Lemmata.PerfectComm.Colored
open Finset Classical Weighted Iterated
variable {α : Type} {G : SimpleGraph α} {w : α → ℝ} {V S X : Finset α}
  {b D k : ℕ} {p q : ℝ} {f : Bool} {l : Logbook α}

def Clear (G : SimpleGraph α) (l : Logbook α) (S : Finset α) :=
  ∀ g T, (g,T) ∈ l → ∀ x ∈ S, x ∈ T → ∀ y ∈ S, y ∈ T → ¬(color G g).Adj x y

lemma Clear.tail {v : Bool × Finset α} (ok : Clear G (v::l) S) : Clear G l S :=
  fun g T h => ok g T (List.mem_cons.mpr (.inr h))

lemma block_one (nn : NN w) (pq : 0 ≤ q) (logs : Logged G w q l) (x : α) :
    ∃ E : Finset α, Weighted.mass w E ≤ l.length*q ∧
    ∀ g T, (g,T) ∈ l → x ∈ T → ∀ y ∈ T, (color G g).Adj x y → y ∈ E := by
  induction l with
  | nil => exact ⟨∅,by simp [Weighted.mass],by simp⟩
  | cons i l ih =>
    obtain ⟨f,U⟩ := i
    obtain ⟨E,em,hit⟩ := ih logs.tail
    by_cases xu : x ∈ U
    · let H := nbr (color G f) U x
      have hm : Weighted.mass w H ≤ q := logs f U (by simp) x xu
      refine ⟨E ∪ H,?_,?_⟩
      · rw [List.length_cons]
        push_cast
        linarith only [nn.join E H,em,hm]
      · intro g T h xt y yt adj
        apply mem_union.mpr
        rcases List.mem_cons.mp h with he | later
        · cases he; exact .inr (mem_nbr.mpr ⟨yt,adj⟩)
        · exact .inl (hit g T later xt y yt adj)
    · refine ⟨E,?_,?_⟩
      · rw [List.length_cons]
        push_cast
        linarith only [em,pq]
      · intro g T h xt
        rcases List.mem_cons.mp h with he | later
        · cases he; contradiction
        · exact hit g T later xt

lemma block (nn : NN w) (pq : 0 ≤ q) (logs : Logged G w q l) (S : Finset α) :
    ∃ E : Finset α, Weighted.mass w E ≤ S.card*(l.length*q) ∧
    ∀ x ∈ S, ∀ g T, (g,T) ∈ l → x ∈ T → ∀ y ∈ T, (color G g).Adj x y → y ∈ E := by
  induction S using Finset.induction_on with
  | empty => exact ⟨∅,by simp [Weighted.mass],by simp⟩
  | @insert x S hx ih =>
    obtain ⟨E,em,hit⟩ := ih
    obtain ⟨F,fm,hit'⟩ := block_one nn pq logs x
    refine ⟨E ∪ F,?_,?_⟩
    · rw [card_insert_of_notMem hx]
      push_cast
      linarith only [nn.join E F,em,fm]
    · intro a ha g T h at' y yt adj
      apply mem_union.mpr
      rcases mem_insert.mp ha with rfl | as'
      · exact .inr (hit' g T h at' y yt adj)
      · exact .inl (hit a as' g T h at' y yt adj)

end Lemmata.PerfectComm.Colored
