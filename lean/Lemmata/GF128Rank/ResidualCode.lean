module

public import Lemmata.GF128Rank.Weights
public import Mathlib.FieldTheory.Finiteness

@[expose] public section

namespace Lemmata.GF128Rank

open Finset LinearMap Module Submodule

/-- Weight is the number of nonzero coordinates of a binary word. -/
def wordWeight {ι : Type*} [Fintype ι] (x : ι → F₂) : ℕ :=
  (univ.filter fun i => x i ≠ 0).card

theorem wordWeight_zero {ι : Type*} [Fintype ι] : wordWeight (0 : ι → F₂) = 0 := by
  simp [wordWeight]

theorem wordWeight_add_le {ι : Type*} [Fintype ι] (x y : ι → F₂) :
    wordWeight (x + y) ≤ wordWeight x + wordWeight y := by
  classical
  let s (z : ι → F₂) := univ.filter (fun i => z i ≠ 0)
  have h : s (x + y) ⊆ s x ∪ s y := by
    intro i hi
    simp only [s, mem_filter, mem_univ, true_and, mem_union, Pi.add_apply] at hi ⊢
    by_contra! h
    exact hi (by simp [h.1, h.2])
  exact (card_le_card h).trans (card_union_le _ _)

/-- The coordinates left after deleting the support of a fixed word. -/
abbrev Outside {ι : Type*} (w : ι → F₂) := {i : ι // w i = 0}

theorem outside_card {ι : Type*} [Fintype ι] (w : ι → F₂) :
    Fintype.card (Outside w) = Fintype.card ι - wordWeight w := by
  classical
  have hc := card_filter_add_card_filter_not (s := (univ : Finset ι)) (fun i => w i = 0)
  rw [card_univ] at hc
  change _ + wordWeight w = Fintype.card ι at hc
  have h : Fintype.card (Outside w) = (univ.filter fun i => w i = 0).card :=
    Fintype.card_of_subtype (univ.filter fun i => w i = 0) (fun _ => by simp)
  omega

/-- Puncture at all positions where the chosen word is nonzero. -/
def punctureOutside {ι : Type*} (w : ι → F₂) : (ι → F₂) →ₗ[F₂] (Outside w → F₂) where
  toFun x := fun i => x i.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Adding the chosen word complements the entries on its support and
preserves the residual word at the other positions. -/
theorem wordWeight_residual_identity {ι : Type*} [Fintype ι] (w x : ι → F₂) :
    wordWeight x + wordWeight (x + w) = 2 * wordWeight (punctureOutside w x) + wordWeight w := by
  classical
  have hcard : wordWeight (punctureOutside w x) =
      (univ.filter fun i => w i = 0 ∧ x i ≠ 0).card := by
    apply Finset.card_bij (fun i _ => i.val)
    · intro i hi
      exact mem_filter.mpr ⟨mem_univ _, i.property, (mem_filter.mp hi).2⟩
    · intro a _ b _ he
      exact Subtype.ext he
    · intro i hi
      have hh := (mem_filter.mp hi).2
      exact ⟨⟨i, hh.1⟩, mem_filter.mpr ⟨mem_univ _, hh.2⟩, rfl⟩
  rw [hcard]
  simp only [wordWeight, card_filter, ← sum_add_distrib, Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  change (if x i ≠ 0 then (1 : ℕ) else 0) + (if x i + w i ≠ 0 then 1 else 0) =
    2 * (if w i = 0 ∧ x i ≠ 0 then 1 else 0) + (if w i ≠ 0 then 1 else 0)
  rcases eq_zero_or_one (w i) with hw | hw <;> rcases eq_zero_or_one (x i) with hx | hx <;>
    simp [hw, hx, CharTwo.add_self_eq_zero]

/-- Shortening to the complement of a chosen codeword's support. -/
def residualMap {ι : Type*} (C : Submodule F₂ (ι → F₂)) (w : ι → F₂) :
    C →ₗ[F₂] (Outside w → F₂) := (punctureOutside w).domRestrict C

def residualCode {ι : Type*} (C : Submodule F₂ (ι → F₂)) (w : ι → F₂) :
    Submodule F₂ (Outside w → F₂) := range (residualMap C w)

def MinWeight {ι : Type*} [Fintype ι] (C : Submodule F₂ (ι → F₂)) (d : ℕ) : Prop :=
  ∀ x ∈ C, x ≠ 0 → d ≤ wordWeight x

/-- Any nonzero residual word has at least the required weight, using both
lifts that differ by the deleted word. -/
theorem residual_minWeight {ι : Type*} [Fintype ι] {C : Submodule F₂ (ι → F₂)}
    {w : ι → F₂} (hw : w ∈ C) {d : ℕ} (hC : MinWeight C d) :
    MinWeight (residualCode C w) (d - wordWeight w / 2) := by
  rintro _ ⟨x, rfl⟩ hy
  have hx : (x : ι → F₂) ≠ 0 := by
    intro h
    apply hy
    change punctureOutside w x.val = 0
    rw [h, map_zero]
  have hxw : x.val + w ≠ 0 := by
    intro h
    apply hy
    funext j
    change x.val j.val = 0
    have hh := congrFun h j.val
    simpa [j.property] using hh
  have ha := hC x.val x.property hx
  have hb := hC (x.val + w) (C.add_mem x.property hw) hxw
  have hs := wordWeight_residual_identity w x.val
  change d - wordWeight w / 2 ≤ wordWeight (punctureOutside w x.val)
  omega

/-- If the removed word has weight below twice the code's minimum, the
residual map loses exactly the chosen one-dimensional line. -/
theorem residualMap_ker_eq_span {ι : Type*} [Fintype ι] {C : Submodule F₂ (ι → F₂)}
    {w : ι → F₂} (hw : w ∈ C) {d : ℕ} (hC : MinWeight C d) (hd : wordWeight w < 2 * d) :
    ker (residualMap C w) = span F₂ {⟨w, hw⟩} := by
  let w' : C := ⟨w, hw⟩
  apply le_antisymm
  · intro x hx
    by_cases hz : x = 0
    · simp [hz]
    by_cases he : x = w'
    · rw [he]
      exact subset_span (by simp [w'])
    have hne : x.val ≠ 0 := fun h => hz (Subtype.ext h)
    have hsum : x.val + w ≠ 0 := by
      intro h
      apply he
      apply Subtype.ext
      funext i
      have hh := congrFun h i
      change x.val i + w i = 0 at hh
      rw [← CharTwo.sub_eq_add] at hh
      exact sub_eq_zero.mp hh
    have ha := hC x.val x.property hne
    have hb := hC (x.val + w) (C.add_mem x.property hw) hsum
    have hs := wordWeight_residual_identity w x.val
    have hz' : punctureOutside w x.val = 0 := hx
    rw [hz', wordWeight_zero] at hs
    omega
  · apply span_le.mpr
    rintro x (rfl : x = w')
    apply LinearMap.mem_ker.mpr
    funext i
    exact i.property

/-- Under the same hypothesis the residual has dimension one less. -/
theorem residual_finrank {ι : Type*} [Fintype ι] {C : Submodule F₂ (ι → F₂)}
    {w : ι → F₂} (hw : w ∈ C) (hw₀ : w ≠ 0) {d : ℕ} (hC : MinWeight C d)
    (hd : wordWeight w < 2 * d) :
    finrank F₂ (residualCode C w) + 1 = finrank F₂ C := by
  have h := LinearMap.finrank_range_add_finrank_ker (K := F₂) (residualMap C w)
  rw [residualMap_ker_eq_span hw hC hd, finrank_span_singleton (fun hz => hw₀ (congrArg Subtype.val hz))] at h
  exact h

end Lemmata.GF128Rank
