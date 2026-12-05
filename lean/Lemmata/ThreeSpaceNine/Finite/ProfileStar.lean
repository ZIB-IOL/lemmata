module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Powerset

public section

namespace Lemmata.ThreeSpaceNine.Finite

/-- One observed profile for each of four distinct labels. A repeated label
encodes a singleton, allowing all profiles to have the same representation. -/
@[expose] def sampleProfile (f : Fin 4 → Fin 5) (i : Fin 4) : Finset (Fin 5) := {i.castSucc,f i}

@[expose] def starLeaves (f : Fin 4 → Fin 5) (c : Fin 5) : Finset (Fin 5) :=
  Finset.univ.filter fun j => j ≠ c ∧ ∃ i, sampleProfile f i = {c,j}

private theorem exists_label_outside (s : Finset (Fin 5)) (hs : s.card < 4) :
    ∃ i : Fin 4, i.castSucc ∉ s := by
  by_contra! h
  have sub : Finset.univ.image (@Fin.castSucc 4) ⊆ s := Finset.image_subset_iff.mpr (fun i _ => h i)
  have := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ (Fin.castSucc_injective _), Finset.card_univ, Fintype.card_fin] at this
  omega

private theorem partner_mem {f : Fin 4 → Fin 5} {i : Fin 4} {s : Finset (Fin 5)}
    (h : ¬ Disjoint (sampleProfile f i) s) (hi : i.castSucc ∉ s) : f i ∈ s := by
  obtain ⟨x, hx, hxs⟩ := Finset.not_disjoint_iff.mp h
  rcases Finset.mem_insert.mp hx with rfl | hx
  · exact (hi hxs).elim
  · rwa [Finset.mem_singleton.mp hx] at hxs

/-- Four occurring labels force a three-leaf star if each observed pair hits
every observed profile, and one two-label set hits them all. -/
theorem exists_three_leaf_star : ∀ f : Fin 4 → Fin 5,
    (∀ i j, (sampleProfile f i).card = 2 → ¬ Disjoint (sampleProfile f i) (sampleProfile f j)) →
    (∃ b : Finset (Fin 5), b.card ≤ 2 ∧ ∀ i, ¬ Disjoint (sampleProfile f i) b) →
    ∃ c, 3 ≤ (starLeaves f c).card := by
  intro f hits ⟨b, hb, meets⟩
  -- A label outside the hitting set gives a genuine two-label profile.
  obtain ⟨i, hi⟩ := exists_label_outside b (by omega)
  have first : (sampleProfile f i).card = 2 := by
    have hne : i.castSucc ≠ f i := fun e => hi (e ▸ partner_mem (meets i) hi)
    simp [sampleProfile, hne]
  -- A second edge meets the first at its partner c.
  obtain ⟨j, hj⟩ := exists_label_outside (sampleProfile f i) (by omega)
  let c := f j
  have hc : c ∈ sampleProfile f i := partner_mem (fun hd => hits i j first hd.symm) hj
  obtain ⟨a, hac, edge⟩ : ∃ a ≠ c, sampleProfile f i = {c, a} := by
    obtain ⟨x, y, hxy, he⟩ := Finset.card_eq_two.mp first
    rw [he, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl
    · exact ⟨y, hxy.symm, he⟩
    · exact ⟨x, hxy, he.trans (Finset.pair_comm _ _)⟩
  have hjc : j.castSucc ≠ c := fun e => hj (e ▸ hc)
  have hjcard : (sampleProfile f j).card = 2 := by simpa [sampleProfile, c] using Finset.card_pair hjc
  -- A label outside both edges must have their common endpoint as its partner.
  obtain ⟨k, hk⟩ := exists_label_outside (insert j.castSucc (sampleProfile f i))
    (by have := Finset.card_insert_le j.castSucc (sampleProfile f i); omega)
  obtain ⟨hkj, hki⟩ := (not_or.mp (fun h => hk (Finset.mem_insert.mpr h)))
  have hfk : f k = c := by
    have hu := partner_mem (fun hd => hits i k first hd.symm) hki
    have hv := partner_mem (fun hd => hits j k hjcard hd.symm)
      (show k.castSucc ∉ sampleProfile f j from fun h => (Finset.mem_insert.mp h).elim hkj
        (fun e => hki (Finset.mem_singleton.mp e ▸ hc)))
    exact (Finset.mem_insert.mp hv).elim (fun e => (hj (e ▸ hu)).elim) Finset.mem_singleton.mp
  rw [edge] at hj hki
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj hki
  have leaf (v : Fin 5) (hv : v ≠ c) (h : ∃ l, sampleProfile f l = {c, v}) :
      v ∈ starLeaves f c := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv, h⟩
  refine ⟨c, ?_⟩
  have sub : {k.castSucc, j.castSucc, a} ⊆ starLeaves f c := by
    refine Finset.insert_subset_iff.mpr ⟨leaf _ hki.1 ⟨k, ?_⟩, ?_⟩
    · simp [sampleProfile, hfk, Finset.pair_comm]
    · refine Finset.insert_subset_iff.mpr ⟨leaf _ hjc ⟨j, Finset.pair_comm _ _⟩, ?_⟩
      exact Finset.singleton_subset_iff.mpr (leaf _ hac ⟨i, edge⟩)
  simpa [hkj, hki.2, hj.2] using Finset.card_le_card sub

/-- Any set of size at most two meeting three distinct star edges contains
the center. -/
theorem mem_of_meets_star {c : Fin 5} {a L : Finset (Fin 5)} (ha : a.card ≤ 2)
    (hL : 3 ≤ L.card) (h : ∀ j ∈ L, ¬ Disjoint ({c,j} : Finset (Fin 5)) a) : c ∈ a := by
  by_contra hc
  have H : L ⊆ a := by
    intro j hj
    obtain ⟨i,hi,hia⟩ := Finset.not_disjoint_iff.mp (h j hj)
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact (hc hia).elim
    · exact Finset.mem_singleton.mp hi ▸ hia
  have := Finset.card_le_card H
  omega

end Lemmata.ThreeSpaceNine.Finite
