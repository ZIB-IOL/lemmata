module

public import Lemmata.MinimumSOSBasis.Hardness.Slots

@[expose] public section

noncomputable section
namespace Lemmata.MinimumSOSBasis.Hardness

open _root_.Lemmata.MinimumSOSBasis.Dependency.Complexity
open Finset
attribute [local instance] Classical.propDecidable

def HasClique {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ S : Finset V, k ≤ S.card ∧ ∀ v ∈ S, ∀ w ∈ S, v ≠ w → G.Adj v w

def Compatible (l m : SAT.Literal) : Prop := l.var ≠ m.var ∨ l.positive = m.positive

lemma compatible_symm {l m : SAT.Literal} (h : Compatible l m) : Compatible m l :=
  h.imp Ne.symm Eq.symm

def familyGraph {ι : Type*} (F : ι → SAT.Clause) (W : ℕ) : SimpleGraph (ι × Fin W) where
  Adj v w := v.1 ≠ w.1 ∧ ∃ l m,
    (F v.1)[v.2.val]? = some l ∧ (F w.1)[w.2.val]? = some m ∧ Compatible l m
  symm := ⟨by
    rintro v w ⟨hne,l,m,hl,hm,h⟩
    exact ⟨hne.symm,m,l,hm,hl,compatible_symm h⟩⟩
  loopless := ⟨by rintro v ⟨h,_⟩; exact h rfl⟩

lemma compatible_of_true (a : SAT.Assignment) {l m : SAT.Literal}
    (hl : SAT.evalLiteral a l = true) (hm : SAT.evalLiteral a m = true) : Compatible l m := by
  by_cases h : l.var = m.var
  · right
    cases h₁ : l.positive <;> cases h₂ : m.positive <;>
      simp_all [SAT.evalLiteral]
  · exact Or.inl h

theorem familySAT_iff_clique {ι : Type*} [Fintype ι] (F : ι → SAT.Clause) (W : ℕ)
    (hW : ∀ i, (F i).length ≤ W) (hcard : 2 ≤ Fintype.card ι) :
    FamilySAT F ↔ HasClique (familyGraph F W) (Fintype.card ι) := by
  classical
  constructor
  · rintro ⟨a,ha⟩
    have hex : ∀ i, ∃ r : Fin W, ∃ l,
        (F i)[r.val]? = some l ∧ SAT.evalLiteral a l = true := by
      intro i
      obtain ⟨l,hl,hv⟩ := List.any_eq_true.mp (ha i)
      obtain ⟨r,hr,he⟩ := List.mem_iff_getElem.mp hl
      exact ⟨⟨r,hr.trans_le (hW i)⟩,l, by simpa [he] using
        (List.getElem?_eq_getElem hr), hv⟩
    choose r l hl hv using hex
    let f : ι → ι × Fin W := fun i => (i,r i)
    have hf : Function.Injective f := fun i j h => congrArg Prod.fst h
    refine ⟨univ.image f, by simp [card_image_of_injective _ hf], ?_⟩
    rintro v hvS w hwS hvw
    obtain ⟨i,_,rfl⟩ := mem_image.mp hvS
    obtain ⟨j,_,rfl⟩ := mem_image.mp hwS
    refine ⟨fun h => hvw (congrArg f h), l i, l j, hl i, hl j,
      compatible_of_true a (hv i) (hv j)⟩
  · rintro ⟨S,hsize,hclique⟩
    have hen : ∀ v ∈ S, ∃ l, (F v.1)[v.2.val]? = some l := by
      intro v hv
      have hw : ∃ w ∈ S, w ≠ v := by
        by_contra hn
        push Not at hn
        have hsub : S ⊆ {v} := by intro w hw; simp [hn w hw]
        have hh := card_le_card hsub
        simp only [card_singleton] at hh
        omega
      obtain ⟨w,hw,hne⟩ := hw
      obtain ⟨_,l,m,hl,_,_⟩ := hclique v hv w hw hne.symm
      exact ⟨l,hl⟩
    have hinj : Set.InjOn Prod.fst (S : Set (ι × Fin W)) := by
      intro v hv w hw he
      by_contra hne
      exact (hclique v hv w hw hne).1 he
    have hall : S.image Prod.fst = univ := by
      have hle : (S.image Prod.fst).card ≤ Fintype.card ι := card_le_univ _
      rw [card_image_of_injOn hinj] at hle
      apply eq_univ_of_card
      rw [card_image_of_injOn hinj]
      exact le_antisymm hle hsize
    have hconsistent : ∀ v ∈ S, ∀ w ∈ S, ∀ l m,
        (F v.1)[v.2.val]? = some l → (F w.1)[w.2.val]? = some m → Compatible l m := by
      intro v hv w hw l m hl hm
      by_cases he : v = w
      · subst w
        have h := Option.some.inj (hl.symm.trans hm)
        subst m; exact Or.inr rfl
      · obtain ⟨_,l',m',hl',hm',hc⟩ := hclique v hv w hw he
        have h₁ := Option.some.inj (hl.symm.trans hl')
        have h₂ := Option.some.inj (hm.symm.trans hm')
        simpa [h₁,h₂] using hc
    let a : SAT.Assignment := fun t => decide (∃ v ∈ S, ∃ l,
      (F v.1)[v.2.val]? = some l ∧ l.var = t ∧ l.positive = true)
    have htrue : ∀ v ∈ S, ∀ l, (F v.1)[v.2.val]? = some l → SAT.evalLiteral a l = true := by
      intro v hv l hl
      cases hs : l.positive with
      | true =>
        have hx : a l.var = true := by simp only [a, decide_eq_true_eq]; exact ⟨v,hv,l,hl,rfl,hs⟩
        simpa [SAT.evalLiteral, hs] using hx
      | false =>
        have hx : a l.var = false := by
          simp only [a, decide_eq_false_iff_not]
          rintro ⟨w,hw,m,hm,hvar,hpos⟩
          have hc := hconsistent v hv w hw l m hl hm
          rcases hc with hne | he
          · exact hne hvar.symm
          · simp [hs,hpos] at he
        simp [SAT.evalLiteral, hs, hx]
    refine ⟨a, ?_⟩
    intro i
    have hi : i ∈ S.image Prod.fst := by rw [hall]; exact mem_univ _
    obtain ⟨v,hv,hvi⟩ := mem_image.mp hi
    obtain ⟨l,hl⟩ := hen v hv
    apply List.any_eq_true.mpr
    exact ⟨l, hvi ▸ List.mem_of_getElem? hl, htrue v hv l hl⟩

end Lemmata.MinimumSOSBasis.Hardness
