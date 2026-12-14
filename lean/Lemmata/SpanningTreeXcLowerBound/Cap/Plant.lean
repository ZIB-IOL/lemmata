module

public import Lemmata.SpanningTreeXcLowerBound.Cap.Bias
public import Lemmata.SpanningTreeXcLowerBound.Cap.GroundLaw
public import Lemmata.SpanningTreeXcLowerBound.Proof.PlantedTree
-- As in `SpanningTreeSymmetricEF.GraphBridge`: supplemental import that permits kernel-checked
-- unfolding of `subtourSlack`/`edgeValue`; the public dependencies are the modules above.
import all Lemmata.SpanningTreeMinSplit.Trees

@[expose] public section
/-! Concrete row/column maps and biased Harris decoupling at the planted entry. -/
namespace Lemmata.SpanningTreeXcLowerBound.Cap
open Lemmata.SpanningTreeMinSplit Lemmata.SpanningTreeXcLowerBound
open Lemmata.ExtendedFormulations (NonnegativeFactorization nonnegativeRank nonnegativeRank_le le_nonnegativeRank)
open scoped Classical
noncomputable section

variable {n : ℕ} (s : Spine n)

def tags : Finset (Fin n) := {s.a,s.b,s.t}
def marks (M : Finset (Fin n)) := {s.a,s.b} ∪ (M \ tags s)
def side (M R : Finset (Fin n)) := R \ (M ∪ tags s)
def xGround (M R : Finset (Fin n)) := (side s M R)ᶜ

theorem ordinaryFacts (M R : Finset (Fin n)) :
    s.a ∈ marks s M ∧ s.b ∈ marks s M ∧ s.t ∉ marks s M ∧
    Disjoint (marks s M) (side s M R) := by
  have ha := s.at'; have hb := s.bt
  simp [marks, side, tags, Finset.disjoint_left]; grind

def plantRow (M : Finset (Fin n)) : Subtour n := by
  refine ⟨marks s M, ?_, ?_⟩
  · have H : ({s.a,s.b} : Finset (Fin n)) ⊆ marks s M := Finset.subset_union_left
    simpa [s.ab] using Finset.card_le_card H
  · have h := (ordinaryFacts s M ∅).2.2.1
    have H : marks s M ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr (fun e => h (e ▸ Finset.mem_univ _))
    simpa using Finset.card_lt_card H

def plantCol (M R : Finset (Fin n)) := s.tree (side s M R)

theorem plant_unit (M R : Finset (Fin n)) :
    subtourSlack (plantCol s M R) (plantRow s M).val = 1 := by
  obtain ⟨ha,hb,ht,hd⟩ := ordinaryFacts s M R
  exact s.planted_slack _ _ ha hb ht (fun _ hv _ => Finset.disjoint_left.mp hd hv)

/-- The family contains actual rows, not subsets of a special fixed size. -/
def basePass (A : Set (Subtour n)) (M : Finset (Fin n)) : Prop :=
  plantRow s M ∈ A ∧ ∀ v ∈ A, ¬ (s.a ∈ v.val ∧ s.b ∈ v.val ∧ s.t ∈ v.val)

def smallPass (A : Set (Subtour n)) (M R : Finset (Fin n)) : Prop :=
  ∀ v ∈ A, ¬ (s.a ∈ v.val ∧ v.val ⊆ insert s.a (insert s.t (side s M R)))

def bigPass (A : Set (Subtour n)) (M R : Finset (Fin n)) : Prop :=
  ∀ v ∈ A, ¬ (s.b ∈ v.val ∧ v.val ⊆ (xGround s M R).erase s.a)

theorem positive_capture (A : Set (Subtour n)) (B : Set (Tree n))
    (pos : ∀ i ∈ A, ∀ j ∈ B, 0 < subtourSlack j i.val) (M R : Finset (Fin n))
    (hr : plantRow s M ∈ A) (hc : plantCol s M R ∈ B) :
    basePass s A M ∧ smallPass s A M R ∧ bigPass s A M R := by
  have nz (i : Subtour n) (hi : i ∈ A) := (pos i hi _ hc).ne'
  refine ⟨⟨hr, ?_⟩, ?_, ?_⟩
  · rintro i hi ⟨ha,hb,ht⟩; exact nz i hi (s.zero_spine _ _ ha hb ht)
  · rintro i hi ⟨ha,hs⟩; apply nz i hi; apply s.zero_small _ _ ha
    · intro hb; have := hs hb; simp [side,tags,s.ab.symm,s.bt] at this
    · intro v hv hva hvt; simpa [hva,hvt] using hs hv
  · rintro i hi ⟨hb,hs⟩; apply nz i hi; apply s.zero_big _ _ hb
    · intro ha; simpa using hs ha
    · intro v hv _ _; exact Finset.mem_compl.mp (Finset.mem_erase.mp (hs hv)).2

theorem decouple_mask {p : ℝ} (hp : 0 < p) (h1 : p ≤ 1/16) (A : Set (Subtour n)) (M : Finset (Fin n)) :
    (∑ R, if smallPass s A M R ∧ bigPass s A M R then bias (theta p) R else 0) ≤
    (∑ R, if smallPass s A M R then bias (theta p) R else 0) *
    ∑ R, if bigPass s A M R then bias (theta p) R else 0 := by
  obtain ⟨hpos,hlt,_⟩ := theta_spec hp h1
  apply biased_harris hpos.le hlt.le
  · intro R Q h hQ v hv H; apply hQ v hv; refine ⟨H.1, H.2.trans ?_⟩
    apply Finset.insert_subset_insert; apply Finset.insert_subset_insert
    exact Finset.sdiff_subset_sdiff_left _ h
  · intro R Q h hR v hv H; apply hR v hv; refine ⟨H.1, H.2.trans ?_⟩
    apply Finset.erase_subset_erase; intro x hx
    exact Finset.mem_compl.mpr (fun hm => Finset.mem_compl.mp hx (Finset.sdiff_subset_sdiff_left _ h hm))

end
end Lemmata.SpanningTreeXcLowerBound.Cap
