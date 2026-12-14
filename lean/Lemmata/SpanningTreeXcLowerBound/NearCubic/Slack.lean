module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Tight
import all Lemmata.SpanningTreeMinSplit.Trees

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-!
Omit an arbitrary set of interior vertices while keeping all the
endpoints. Every present leaf in the comparison pool cancels with
its unique incident edge.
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

omit [NeZero k] in
lemma pattern_bit {v : Fin n} (hv : v ∈ core w)
    (he : S ∩ core w = pattern w J) : v ∈ S ↔ v ∉ lab w J := by
  have hh : v ∈ S ∩ core w ↔ v ∈ pattern w J := by rw [he]
  simpa [pattern,hv] using hh

omit [NeZero k] in
lemma label_bit (hw : Function.Injective (value w))
    (he : S ∩ core w = pattern w J) (p : Pos k) : label w p ∈ S ↔ p ∉ J := by
  have hh : label w p ∈ core w := mem_image_of_mem _ (mem_univ (mid p))
  rw [pattern_bit hh he,lab_mem hw]

omit [NeZero k] in
lemma ep_bit (hw : Function.Injective (value w))
    (he : S ∩ core w = pattern w J) (i : Fin k) : endpoint w i ∈ S := by
  rw [pattern_bit (v := endpoint w i) (mem_image_of_mem _ (mem_univ (ep i))) he]
  simp [lab,endpoint,label,ep,mid,hw.eq_iff]

lemma neg_test (P : Prop) : test (¬P) = 1 - test P := by
  by_cases h : P <;> simp [test,h]

omit [NeZero k] in
lemma count_vertices (hw : Function.Injective (value w)) (he : S ∩ core w = pattern w J) :
    (S.card:ℝ) = (3*k-J.card+k:ℝ) + ∑ z : Leaf w, test (z.val ∈ S) := by
  rw [Rooted.size_test,totals hw]
  simp only [label_bit hw he,yes (ep_bit hw he _),neg_test,sum_sub_distrib,sum_const,
    nsmul_eq_mul,mul_one,card_univ,card_interior,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat]
  rw [test_count,filter_mem_eq_inter,univ_inter]

lemma count_links (hw : Function.Injective (value w)) (o : Fin n → Fin k)
    (hs : S ⊆ F) (he : S ∩ core w = pattern w J) :
    (∑ e ∈ S.sym2, edgeValue (planted hw o).tree e) =
      ((3*k-1 - (∑ q ∈ edges k, test (lost q J))) +
      (k - ∑ i, test (x i ∈ J))) + ∑ z : Leaf w, test (z.val ∈ S) := by
  have hh (z : Leaf w) : (z.val ∈ S ∧ (planted hw o).par z.val ∈ S) ↔ z.val ∈ S := by
    refine ⟨And.left,fun hz => ⟨hz,?_⟩⟩
    rw [par_leaf,ite_eq_left (hs hz)]
    exact ep_bit hw he _
  have hi (q : Pos k) : (label w q ∈ S ∧ (planted hw o).par (label w q) ∈ S) ↔ ¬ lost q J := by
    rw [par_label,label_bit hw he,label_bit hw he]
    simp [lost]
  have hj (i : Fin k) : (endpoint w i ∈ S ∧ (planted hw o).par (endpoint w i) ∈ S) ↔ x i ∉ J := by
    rw [par_ep,label_bit hw he,and_iff_right (ep_bit hw he i)]
  rw [Rooted.internal,children]
  simp only [hh,hi,hj,neg_test,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,card_univ,
    Fintype.card_fin,card_edges_real]

theorem comparison_slack (hw : Function.Injective (value w)) (o : Fin n → Fin k)
    (hs : S ⊆ F) (he : S ∩ core w = pattern w J) :
    subtourSlack (planted hw o).tree S = omitted J := by
  rw [subtourSlack,count_vertices hw he,count_links hw o hs he,omitted]
  ring

lemma all_zero (hw : Function.Injective (value w)) (o : Fin n → Fin k)
    (hs : S ⊆ F) (he : S ∩ core w = pattern w ∅) :
    subtourSlack (planted hw o).tree S = 0 := by
  rw [comparison_slack hw o hs he]
  simp [omitted,lost,test]

end
end LinearLayer

end Lemmata.SpanningTreeXcLowerBound
