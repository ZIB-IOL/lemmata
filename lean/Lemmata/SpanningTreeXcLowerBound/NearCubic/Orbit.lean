module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Blocks

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-!
Average the block bound over the permutation orbit of a nested pair and
a requested set. No distribution on overlaps is assumed.
-/
namespace LinearLayer
open Finset Real BranchingDraw BranchingLayer BranchingSpread
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] {G S U C N H : Finset V}
  {d K s m a : ℕ} {B : Finset (Finset V)}

def Miss (B : Finset (Finset V)) (U C : Finset V) :=
  ¬∃ W ∈ B, C ⊆ W ∧ W ⊆ U ∪ C

def loss (B : Finset (Finset V)) (S U C : Finset V) := test (S ∈ B ∧ Miss B U C)

lemma push_mono {U W : Finset V} (p : ↥(perms G)) (h : U ⊆ W) : push p U ⊆ push p W :=
  image_mono _ h

lemma push_union (p : ↥(perms G)) (U C : Finset V) :
    push p (U ∪ C) = push p U ∪ push p C := image_union _ _

lemma push_ground (p : ↥(perms G)) : push p G = G := by
  apply eq_of_subset_of_card_le _ (card_image_of_injective _ p.val.injective).ge
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  exact (mem_perm p _).mpr hy

lemma Board.other (b : Board G S U C d) {X Y : Bits d} {i : Fin d} (p : ↥(perms G))
    (h : ¬(i ∈ X ↔ i ∈ Y)) (hy : push (p*b.move Y i) S ∈ B) :
    ¬Miss B (push (p*b.move X i) U) (push (p*b.move X i) C) := by
  intro hm
  refine hm ⟨_,hy,?_,?_⟩
  · rw [push_mul,push_mul]
    exact push_mono p (b.other_bit h)
  · rw [push_mul,push_mul,push_mul,← push_union,b.stable_union]
    apply push_mono
    rw [← b.stable_union Y i]
    exact (push_mono _ b.su).trans subset_union_left

variable [Fintype V]

omit [DecidableEq V] in
lemma right_avg (f : ↥(perms G) → ℝ) (p : ↥(perms G)) :
    avg (fun q => f (q*p)) = avg f := avg_swap f (Equiv.mulRight p)

omit [DecidableEq V] in
lemma avg_flip {α β : Type} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
    (f : ↥(perms G) → ℝ) (p : α → β → ↥(perms G)) :
    avg (fun q => avg (fun x => avg (fun i => f (q*p x i)))) = avg f := by
  rw [avg_comm]
  refine avg_one fun x => ?_
  rw [avg_comm]
  exact avg_one (fun i => right_avg f (p x i))

omit [Fintype V] in
lemma local_cube (b : Board G S U C d) (i₀ : Fin d) (K : ℕ)
    (B : Finset (Finset V)) (q : ↥(perms G)) :
    avg (fun X => avg (fun i => loss B (push (q*b.move X i) S)
      (push (q*b.move X i) U) (push (q*b.move X i) C))) ≤
    avg (fun X => avg (fun i => test (push (q*b.move X i) S ∈ B))) *
      (K/(d:ℝ)) + (1/2:ℝ)^K := by
  let _ : Nonempty (Fin d) := ⟨i₀⟩
  let A := fun X => push (q*b.move X i₀) S ∈ B
  let fail := fun X i => Miss B (push (q*b.move X i) U) (push (q*b.move X i) C)
  have he (X) (i) : push (q*b.move X i) S = push (q*b.move X i₀) S := by
    rw [push_mul,push_mul,b.move_row X i i₀]
  have h := cube_failure (d := d) (by have := i₀.isLt; omega) K A fail (by
    intro X i _ hm Y hy
    by_contra hn
    exact b.other q hn (by rw [he]; exact hy) hm)
  simp only [loss,he,avg_const]
  exact h

theorem orbit_bound (b : Board G S U C d) (hd : 0 < d) (K : ℕ)
    (B : Finset (Finset V)) :
    avg (fun p : ↥(perms G) => loss B (push p S) (push p U) (push p C)) ≤
    avg (fun p : ↥(perms G) => test (push p S ∈ B)) * (K/(d:ℝ)) + (1/2:ℝ)^K := by
  let _ : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  have h := avg_mono (fun q => local_cube b ⟨0,hd⟩ K B q)
  rw [avg_add,avg_post,avg_const,
    avg_flip (fun p => loss B (push p S) (push p U) (push p C)) b.move,
    avg_flip (fun p => test (push p S ∈ B)) b.move] at h
  exact h

end
end LinearLayer

end Lemmata.SpanningTreeXcLowerBound
