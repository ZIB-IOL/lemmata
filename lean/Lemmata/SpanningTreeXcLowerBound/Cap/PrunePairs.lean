module

public import Lemmata.SpanningTreeXcLowerBound.Cap.MatchingGround
public import Lemmata.SpanningTreeXcLowerBound.Proof.Matching
-- As in `SpanningTreeSymmetricEF.GraphBridge`: supplemental import that permits kernel-checked
-- unfolding of `subtourSlack`/`edgeValue`; the public dependencies are the modules above.
import all Lemmata.SpanningTreeMinSplit.Trees

@[expose] public section
namespace Lemmata.SpanningTreeXcLowerBound.Cap
open Lemmata.SpanningTreeMinSplit Lemmata.SpanningTreeXcLowerBound Finset
open Lemmata.ExtendedFormulations (NonnegativeFactorization nonnegativeRank nonnegativeRank_le le_nonnegativeRank)
open scoped Classical
noncomputable section

variable {V : Type*} [DecidableEq V]
private def ends (es : List (V × V)) := es.flatMap (fun e => [e.1,e.2])

private theorem packed_ends {es : List (V × V)} {W : Finset V} (h : Packed W es) :
    (ends es).Nodup ∧ ∀ i ∈ ends es, i ∈ W := by
  induction h with
  | nil => simp [ends]
  | add a b hab ha hb _ ih =>
    simp only [ends,List.flatMap_cons,List.cons_append,List.nil_append,List.nodup_cons,List.mem_cons] at *
    exact ⟨⟨fun h => h.elim hab (fun h => ha (ih.2 _ h)),fun h => hb (ih.2 _ h),ih.1⟩,
      fun i hi => by
        rcases hi with rfl | rfl | hi
        · simp
        · simp
        · exact mem_insert_of_mem (mem_insert_of_mem (ih.2 i hi))⟩

private def away (v : V) (es : List (V × V)) := es.filter fun e => decide (e.1 ≠ v ∧ e.2 ≠ v)
private theorem away_nodup (v : V) {es : List (V × V)} (h : (ends es).Nodup) : (ends (away v es)).Nodup :=
  h.sublist ((List.filter_sublist ..).flatMap _)
private theorem away_len (v : V) {es : List (V × V)} (h : (ends es).Nodup) : es.length ≤ (away v es).length+1 := by
  induction es with
  | nil => simp
  | cons e es ih =>
    have hp : e.1 ∉ ends es ∧ e.2 ∉ ends es ∧ (ends es).Nodup := by simp [ends] at h ⊢; tauto
    by_cases he : e.1 ≠ v ∧ e.2 ≠ v
    · simpa [away,he] using Nat.succ_le_succ (ih hp.2.2)
    · have nv : v ∉ ends es := by grind
      have all : away v es = es := by
        apply List.filter_eq_self.mpr; intro f hf; simp only [decide_eq_true_eq]
        have h₁ : f.1 ∈ ends es := List.mem_flatMap.mpr ⟨f,hf,by simp⟩
        have h₂ : f.2 ∈ ends es := List.mem_flatMap.mpr ⟨f,hf,by simp⟩
        grind
      simpa [away,List.filter_cons,he] using (show es.length ≤ (away v es).length by rw [all])

/-- Deleting all implications incident to the pinned tags costs at most three pairs. -/
theorem matching_pruned {n : ℕ} (s : Spine n) (X : Finset (Fin n)) (es : List (Fin n × Fin n)) (h : Packed X es) :
    ∃ qs : List (Fin n × Fin n), (qs.flatMap (fun e => [e.1,e.2])).Nodup ∧ es.length ≤ qs.length+3 ∧
      (∀ e ∈ qs, e ∈ es) ∧ ∀ e ∈ qs, e.1 ∈ X \ tags s ∧ e.2 ∈ X \ tags s := by
  let r := away s.a es; let q := away s.b r; let t := away s.t q
  have ⟨H,I⟩ := packed_ends h
  have H' := away_nodup s.a H; have H'' := away_nodup s.b H'
  refine ⟨t,away_nodup s.t H'',?_,?_,?_⟩
  · have l := away_len s.a H; have l' := away_len s.b H'; have l'' := away_len s.t H''; dsimp [t,q,r]; omega
  · intro e he; simp [t,q,r,away] at he; tauto
  · intro e he; simp [t,q,r,away] at he
    have H₁ : e.1 ∈ X := I _ (List.mem_flatMap.mpr ⟨e,by tauto,by simp⟩)
    have H₂ : e.2 ∈ X := I _ (List.mem_flatMap.mpr ⟨e,by tauto,by simp⟩)
    simp [tags]; tauto

end
end Lemmata.SpanningTreeXcLowerBound.Cap
