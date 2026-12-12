module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Tree

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-!
The row stored for an active exception lies in the surviving
support, and induces a connected subtree of the chosen tree.
-/
namespace LinearLayer
open Finset Real BranchingDraw BranchingLayer BranchingSpread
open scoped Classical
noncomputable section
open SimpleGraph
open Lemmata.SpanningTreeMinSplit (subtourSlack edgeValue Tree)
variable {n : ℕ}
variable {k : ℕ} [NeZero k] {F : Finset (Fin n)} {w : Draw (Role k) F}
  {o : Fin n → Fin k} {S : Finset (Fin n)} {J : Finset (Pos k)}
variable {r : ℕ} {W : Fin r → Bank (Fin n)} {A L M : Fin r → Family (Fin n)}
  {i : Fin k} {j : Fin r}

omit [NeZero k] in
lemma parent_rest {i : Fin k} (p : Pos k) (h : p ≠ x i) : mid (parent p) ∈ rest i := by
  rcases p with t | (t | t)
  · simp [rest,mid,ep,x,y,c,parent]
  · simp [rest,mid,ep,x,y,c,parent]
  · have ht : t ≠ i := fun he => h (by rw [he])
    simp [rest,mid,ep,x,y,parent,ht]

lemma sealed (hw : Function.Injective (value w)) (hs : block (rest i) w ⊆ S)
    (hx : label w (x i) ∉ S) (ha : endpoint w i ∉ S)
    (hz : ∀ z ∈ S, z ∈ F → z ∉ core w → o z ≠ i) :
    subtourSlack (planted hw o).tree S = 0 := by
  have hroot : label w (center k) ∈ S :=
    hs (mem_image_of_mem _ (show mid (center k) ∈ rest i by simp [rest,mid,ep,x,y,center,c]))
  apply (planted hw o).tight hroot
  intro z h
  obtain ⟨v,rfl⟩ := (tag hw).surjective z
  rcases v with (p | t) | u
  · change label w p ∈ S at h
    change (planted hw o).par (label w p) ∈ S
    rw [par_label]
    exact hs (mem_image_of_mem _ (parent_rest p (fun he => hx (he ▸ h))))
  · change endpoint w t ∈ S at h
    change (planted hw o).par (endpoint w t) ∈ S
    rw [par_ep]
    have ht : t ≠ i := fun he => ha (he ▸ h)
    exact hs (mem_image_of_mem _ (show mid (x t) ∈ rest i by simp [rest,mid,ep,x,y,ht]))
  · change u.val ∈ S at h
    change (planted hw o).par u.val ∈ S
    rw [par_leaf]
    split
    next hg =>
      have ht := hz u.val h hg (off_core u)
      exact hs (mem_image_of_mem _ (show ep (o u.val) ∈ rest i by simp [rest,ep,mid,ht]))
    next => exact hroot

theorem ColumnData.zero (h : ColumnData A L M W w o)
    (he : special (L j) i w) (ha : label w (x i) ∈ (W j).active) :
    ∃ S ∈ A j, subtourSlack (planted h.inject o).tree S = 0 := by
  obtain ⟨S,hs,hu,hx,he,ho⟩ := h.row i j he ha
  exact ⟨S,hs,sealed h.inject hu hx he ho⟩

end
end LinearLayer

end Lemmata.SpanningTreeXcLowerBound
