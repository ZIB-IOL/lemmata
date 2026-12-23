module

public import Lemmata.TspBounds.TspKit.PrismMarginal

@[expose] public section

namespace Lemmata.TspBounds

/-! Average over a second permutation within each exterior list.
Simultaneous reindexing keeps the labels and letters at the actual
packet pins fixed, while shuffling the partners in the K products. -/
noncomputable section
namespace Prism
open TspKit Finset TspCount LocalTest
open scoped BigOperators Classical
open Typical (Row Slot Contact Wiring Seat)
open Weave (Color Name)
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
variable {l n : ℕ}

abbrev Scramble (l n : ℕ) := Name n → Equiv.Perm (Seat l)

def relabel (e : Scramble l n) : Equiv.Perm (Contact l n) where
  toFun j := (j.1,(e j.1).symm j.2)
  invFun j := (j.1,e j.1 j.2)
  left_inv j := by simp
  right_inv j := by simp

def rewire (e : Scramble l n) : Equiv.Perm (Draw l n) :=
  Equiv.prodCongr (Equiv.refl _) (Equiv.equivCongr (Equiv.refl _) (relabel e))
def changeWord (e : Scramble l n) : Equiv.Perm (Words l n) :=
  Equiv.piCongrRight fun i => Equiv.arrowCongr (e i).symm (Equiv.refl _)

lemma shuffle_idx {I A : Type} [Fintype I] [DecidableEq A] (e : Equiv.Perm I) (x : I → A) :
    Histogram.idx (x ∘ e) = Histogram.idx x := by
  funext a
  apply Fin.ext
  change Histogram.hist (x ∘ e) a = Histogram.hist x a
  rw [Histogram.hist,Histogram.hist,card_filter,card_filter]
  exact Equiv.sum_comp e (fun i => if x i = a then 1 else 0)

lemma same_face (e : Scramble l n) (D : Draw l n) (v : Words l n) :
    splitWord (rewire e D) (changeWord e v) = splitWord D v := by
  funext i c
  let j := D.2 (i,c)
  change v j.1 (e j.1 ((e j.1).symm j.2)) = v j.1 j.2
  rw [Equiv.apply_symm_apply]

lemma same_columns (e : Scramble l n) (z : Kinds l n) (v : Words l n) :
    changeWord e v ∈ columns z ↔ v ∈ columns z := by
  have he (i) : Histogram.idx (changeWord e v i) = Histogram.idx (v i) :=
    shuffle_idx (e i) (v i)
  simp only [columns,mem_filter,he,mem_univ]

lemma same_in (e : Scramble l n) (D : Draw l n) (f : Question (Kind l))
    (z : Kinds l n) (v : Words l n) :
    productIn (rewire e D) f z (changeWord e v) = productIn D f z v := by
  unfold productIn
  rw [same_face]
  rfl

lemma shuffled (e : Scramble l n) (f : Question (Kind l)) (z : Kinds l n) :
    (𝔼 D, margin D f z) =
    (𝔼 D, ∑ v ∈ columns z, productIn D f z v * productOut z (changeWord e v)) := by
  refine Fintype.expect_equiv (rewire e).symm _ _ fun D => ?_
  obtain ⟨D,rfl⟩ := (rewire e).surjective D
  rw [Equiv.symm_apply_apply,margin]
  refine Eq.symm (sum_bij' (fun v _ => changeWord e v) (fun v _ => (changeWord e).symm v)
    (fun v hv => (same_columns _ _ _).mpr hv) (fun v hv => ?_)
    (fun _ _ => Equiv.symm_apply_apply _ _) (fun _ _ => Equiv.apply_symm_apply _ _) ?_)
  · exact (same_columns e z _).mp (by rwa [Equiv.apply_symm_apply])
  intro v _
  rw [same_in]

lemma exchanged (f : Question (Kind l)) (z : Kinds l n) :
    (𝔼 D, margin D f z) =
    (𝔼 D, ∑ v ∈ columns z, productIn D f z v * (𝔼 e, productOut z (changeWord e v))) := by
  let g (D : Draw l n) (e : Scramble l n) :=
    ∑ v ∈ columns z, productIn D f z v * productOut z (changeWord e v)
  have he : (𝔼 D, margin D f z) = 𝔼 e, 𝔼 D, g D e := by
    simp only [g,← shuffled,Fintype.expect_const]
  rw [he,expect_comm]
  exact expect_congr rfl fun D _ => by simp only [g,expect_sum_comm,← mul_expect]

end Prism
