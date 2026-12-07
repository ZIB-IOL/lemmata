module

public import Lemmata.GF128Rank.Weights
public import Mathlib.Data.Finset.Powerset
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

namespace Lemmata.GF128Rank

open Finset Module Submodule

variable {V : Type*} [AddCommGroup V] [Module F₂ V] [Module.Finite F₂ V]

theorem card_binary_space : Nat.card V = 2 ^ finrank F₂ V := by
  rw [Nat.card_congr (Module.finBasis F₂ V).equivFun.toEquiv, Nat.card_eq_fintype_card,
    Fintype.card_fun, Fintype.card_fin, ZMod.card]

def indexedSpan {n : ℕ} (a : Fin n → V) (s : Finset (Fin n)) : Submodule F₂ V :=
  span F₂ (Set.range (fun i : s => a i.val))

omit [Module.Finite F₂ V] in
private theorem indexedSpan_le_card {n : ℕ} (a : Fin n → V) (s : Finset (Fin n)) :
    finrank F₂ (indexedSpan a s) ≤ s.card := by
  change (Set.range (fun i : s => a i.val)).finrank F₂ ≤ s.card
  rw [← Fintype.card_coe s]
  exact finrank_range_le_card (R := F₂) (fun i : s => a i.val)

/-- Two of the 190 pair sums of twenty columns in a seven-dimensional binary
space coincide. The union of those pairs gives four positions with a dependence,
after adding positions if the pairs met. -/
theorem dependent_four_columns_of_choose {n : ℕ} (a : Fin n → V) (hdim : finrank F₂ V = 7)
    (hn : 4 ≤ n) (hpairs : 128 < Nat.choose n 2) :
    ∃ s : Finset (Fin n), s.card = 4 ∧ finrank F₂ (indexedSpan a s) ≤ 3 := by
  classical
  let : Fintype V := Fintype.ofEquiv _ (Module.finBasis F₂ V).equivFun.toEquiv.symm
  let pairs := (univ : Finset (Fin n)).powersetCard 2
  have hcard : (univ : Finset V).card < pairs.card := by
    rw [card_univ, ← Nat.card_eq_fintype_card, card_binary_space, hdim]
    rw [show pairs.card = Nat.choose n 2 by simp [pairs, card_powersetCard]]
    exact hpairs
  obtain ⟨s, hs, t, ht, hne, hst⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (f := fun s : Finset (Fin n) => ∑ i ∈ s, a i) hcard (fun _ _ => mem_univ _)
  have hs2 := (mem_powersetCard.mp hs).2
  have ht2 := (mem_powersetCard.mp ht).2
  have hcardU := card_union_le s t
  obtain ⟨u, hu, _, hu4⟩ := exists_subsuperset_card_eq
    (subset_univ (s ∪ t)) (by omega) (by simpa using hn : 4 ≤ (univ : Finset (Fin n)).card)
  refine ⟨u, hu4, ?_⟩
  by_contra! h
  have hd : finrank F₂ (indexedSpan a u) = 4 := by
    have := indexedSpan_le_card a u
    omega
  have hil : LinearIndepOn F₂ a (u : Set (Fin n)) := by
    change LinearIndependent F₂ (fun i : u => a i.val)
    apply linearIndependent_iff_card_eq_finrank_span.mpr
    rw [Fintype.card_coe, hu4, Set.finrank]
    exact hd.symm
  let indicator (z : Finset (Fin n)) (i : Fin n) : F₂ := if i ∈ z then 1 else 0
  have hsU : s ⊆ u := subset_union_left.trans hu
  have htU : t ⊆ u := subset_union_right.trans hu
  have hsum (z : Finset (Fin n)) (hz : z ⊆ u) :
      ∑ i ∈ u, indicator z i • a i = ∑ i ∈ z, a i := by
    simp only [indicator, ite_smul, one_smul, zero_smul, ← sum_filter]
    congr 1
    ext i
    exact ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨hz h, h⟩⟩
  have hcoef := linearIndepOn_finset_iffₛ.mp hil (indicator s) (indicator t)
    (by rwa [hsum s hsU, hsum t htU])
  apply hne
  ext i
  constructor
  · intro hi
    have hh := hcoef i (hsU hi)
    by_contra hni
    simp [indicator, hi, hni] at hh
  · intro hi
    have hh := hcoef i (htU hi)
    by_contra hni
    simp [indicator, hi, hni] at hh

theorem dependent_four_columns (a : Fin 20 → V) (hdim : finrank F₂ V = 7) :
    ∃ s : Finset (Fin 20), s.card = 4 ∧ finrank F₂ (indexedSpan a s) ≤ 3 :=
  dependent_four_columns_of_choose a hdim (by decide) (by decide)

private theorem enlarge_to_finrank (D : Submodule F₂ V) {n : ℕ}
    (hD : finrank F₂ D ≤ n) (hn : n ≤ finrank F₂ V) :
    ∃ E : Submodule F₂ V, D ≤ E ∧ finrank F₂ E = n := by
  induction n with
  | zero => exact ⟨D, le_rfl, Nat.eq_zero_of_le_zero hD⟩
  | succ n ih =>
    by_cases h : finrank F₂ D ≤ n
    · obtain ⟨E, hDE, hE⟩ := ih h (by omega)
      obtain ⟨v, hv⟩ := E.exists_of_finrank_lt (by omega)
      have hvE : v ∉ E := by simpa using hv 1 one_ne_zero
      exact ⟨E ⊔ span F₂ {v}, hDE.trans le_sup_left,
        (finrank_sup_span_singleton hvE).trans (congrArg (· + 1) hE)⟩
    · exact ⟨D, le_rfl, by omega⟩

/-- Column positions in a subspace, counted with multiplicity. -/
noncomputable def containedPositions {n : ℕ} (a : Fin n → V) (D : Submodule F₂ V) :
    Finset (Fin n) := by
  classical
  exact univ.filter (fun i => a i ∈ D)

/-- Some four-dimensional subspace contains at least six of the twenty columns.
Repeated columns and zero columns are allowed. -/
theorem six_columns_in_four_space (a : Fin 20 → V) (hdim : finrank F₂ V = 7) :
    ∃ E : Submodule F₂ V, finrank F₂ E = 4 ∧ 6 ≤ (containedPositions a E).card := by
  classical
  obtain ⟨s, hs4, hs⟩ := dependent_four_columns a hdim
  obtain ⟨D, hsD, hD⟩ := enlarge_to_finrank (indexedSpan a s) hs (by omega)
  let inside := containedPositions a D
  let outside := (univ : Finset (Fin 20)) \ inside
  have hsI : s ⊆ inside := by
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _, hsD (subset_span ⟨⟨i, hi⟩, rfl⟩)⟩
  have hI : 4 ≤ inside.card := hs4 ▸ card_le_card hsI
  have hIO : inside.card + outside.card = 20 := by
    have h := card_le_univ inside
    simp only [Fintype.card_fin] at h
    simp [outside, card_sdiff_of_subset (subset_univ inside), Nat.add_sub_of_le h]
  have not_mem_D (i) (hi : i ∈ outside) : a i ∉ D := by
    simpa [outside, inside, containedPositions] using hi
  by_cases hsix : 6 ≤ inside.card
  · obtain ⟨E, hDE, hE⟩ := enlarge_to_finrank D (by omega : finrank F₂ D ≤ 4) (by omega)
    refine ⟨E, hE, hsix.trans (card_le_card ?_)⟩
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _, hDE (mem_filter.mp hi).2⟩
  · by_cases hfive : inside.card = 5
    · obtain ⟨i, hi⟩ := card_pos.mp (by omega : 0 < outside.card)
      let E := D ⊔ span F₂ {a i}
      have hE : finrank F₂ E = 4 :=
        (finrank_sup_span_singleton (not_mem_D i hi)).trans (by omega)
      have hh : insert i inside ⊆ containedPositions a E := by
        intro j hj
        rcases mem_insert.mp hj with rfl | hj
        · exact mem_filter.mpr ⟨mem_univ _, mem_sup_right (subset_span (by simp))⟩
        · exact mem_filter.mpr ⟨mem_univ _, mem_sup_left (mem_filter.mp hj).2⟩
      have hiI : i ∉ inside := (mem_sdiff.mp hi).2
      have hm := card_le_card hh
      rw [card_insert_of_notMem hiI, hfive] at hm
      exact ⟨E, hE, hm⟩
    · have houtside : outside.card = 16 := by omega
      let : Fintype (V ⧸ D) := Fintype.ofEquiv _ (Module.finBasis F₂ (V ⧸ D)).equivFun.toEquiv.symm
      have hquot : finrank F₂ (V ⧸ D) = 4 := by
        have h := D.finrank_quotient_add_finrank
        omega
      have hqcard : ((univ : Finset (V ⧸ D)).erase 0).card = 15 := by
        rw [card_erase_of_mem (mem_univ _), card_univ, ← Nat.card_eq_fintype_card,
          card_binary_space, hquot]
        decide
      obtain ⟨i, hi, j, hj, hij, he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
        (f := fun i => D.mkQ (a i)) (t := (univ : Finset (V ⧸ D)).erase 0)
        (by rw [hqcard, houtside]; decide)
        (fun i hi => mem_erase.mpr ⟨fun h => not_mem_D i hi ((Quotient.mk_eq_zero D).mp h), mem_univ _⟩)
      let E := D ⊔ span F₂ {a i}
      have hE : finrank F₂ E = 4 :=
        (finrank_sup_span_singleton (not_mem_D i hi)).trans (by omega)
      have hiE : a i ∈ E := mem_sup_right (subset_span (by simp))
      have hji : a j - a i ∈ D := (Quotient.mk_eq_zero D).mp (by
        change D.mkQ (a j - a i) = 0
        rw [map_sub, he, sub_self])
      have hjE : a j ∈ E := by
        rw [← sub_add_cancel (a j) (a i)]
        exact E.add_mem (mem_sup_left hji) hiE
      have ht : insert j (insert i inside) ⊆ containedPositions a E := by
        intro k hk
        rcases mem_insert.mp hk with rfl | hk
        · exact mem_filter.mpr ⟨mem_univ _, hjE⟩
        · rcases mem_insert.mp hk with rfl | hk
          · exact mem_filter.mpr ⟨mem_univ _, hiE⟩
          · exact mem_filter.mpr ⟨mem_univ _, mem_sup_left (mem_filter.mp hk).2⟩
      have hiI : i ∉ inside := (mem_sdiff.mp hi).2
      have hjI : j ∉ insert i inside := by
        simp [hij.symm, (mem_sdiff.mp hj).2]
      have hm := card_le_card ht
      rw [card_insert_of_notMem hjI, card_insert_of_notMem hiI] at hm
      exact ⟨E, hE, by omega⟩

/-- Seventeen columns contain five in some four-dimensional subspace.
The pair-sum argument supplies four positions of span dimension at most three. -/
theorem five_seventeen_columns_in_four_space (a : Fin 17 → V) (hdim : finrank F₂ V = 7) :
    ∃ D : Submodule F₂ V, finrank F₂ D = 4 ∧ 5 ≤ (containedPositions a D).card := by
  classical
  obtain ⟨s, hs4, hs⟩ := dependent_four_columns_of_choose a hdim (by decide) (by decide)
  let rest := (univ : Finset (Fin 17)) \ s
  have hr : 0 < rest.card := by simp [rest, card_sdiff_of_subset (subset_univ s), hs4]
  obtain ⟨i, hi'⟩ := card_pos.mp hr
  have hi : i ∉ s := (mem_sdiff.mp hi').2
  let U := indexedSpan a s ⊔ span F₂ {a i}
  have hU : finrank F₂ U ≤ 4 := by
    have hh := finrank_add_le_finrank_add_finrank (indexedSpan a s) (span F₂ {a i})
    have hsingle : finrank F₂ (span F₂ {a i}) ≤ 1 := by
      rw [← show (({a i} : Finset V) : Set V) = {a i} by simp]
      exact (finrank_span_finset_le_card (R := F₂) ({a i} : Finset V)).trans (by simp)
    exact hh.trans (Nat.add_le_add hs hsingle)
  obtain ⟨D, hUD, hD⟩ := enlarge_to_finrank U hU (by omega)
  have hc : insert i s ⊆ containedPositions a D := by
    intro j hj
    apply mem_filter.mpr
    refine ⟨mem_univ _, hUD ?_⟩
    rcases mem_insert.mp hj with rfl | hj
    · exact mem_sup_right (subset_span (by simp))
    · exact mem_sup_left (subset_span ⟨⟨j, hj⟩, rfl⟩)
  have h := card_le_card hc
  rw [card_insert_of_notMem hi, hs4] at h
  exact ⟨D, hD, h⟩

/-- A four-dimensional subspace of the dual annihilates its contained
positions on a three-dimensional cut. -/
theorem cut_of_four_space {n : ℕ} (a : Fin n → GF128 →ₗ[F₂] F₂)
    (D : Submodule F₂ (Module.Dual F₂ GF128)) (hD : finrank F₂ D = 4) :
    ∃ e : (Fin 3 → F₂) →ₗ[F₂] GF128, Function.Injective e ∧
      (containedPositions a D).card + (restrictionSupport a e).card ≤ n := by
  classical
  let X := D.dualCoannihilator
  have hX : finrank F₂ X = 3 := by
    have hh := Subspace.finrank_add_finrank_dualCoannihilator_eq D
    change finrank F₂ D + finrank F₂ X = finrank F₂ GF128 at hh
    rw [hD, finrank_GF128] at hh
    omega
  let β := Module.finBasisOfFinrankEq F₂ X hX
  let e := X.subtype.comp β.equivFun.symm.toLinearMap
  have he : Function.Injective e :=
    Subtype.val_injective.comp β.equivFun.symm.injective
  refine ⟨e, he, ?_⟩
  have hdis : Disjoint (containedPositions a D) (restrictionSupport a e) := by
    apply Finset.disjoint_left.mpr
    intro i hi hR
    have hiD : a i ∈ D := (mem_filter.mp hi).2
    have hne : (a i).comp e ≠ 0 := (mem_filter.mp hR).2
    apply hne
    apply LinearMap.ext
    intro x
    exact (mem_dualCoannihilator _).mp (β.equivFun.symm x).2 _ hiD
  have hcard := card_union_of_disjoint hdis
  have hbound := card_le_univ (containedPositions a D ∪ restrictionSupport a e)
  rw [hcard, Fintype.card_fin] at hbound
  exact hbound

/-- Every length-20 first axis admits a three-dimensional restriction with at
most fourteen active terms. This applies also to the padded first axes. -/
theorem exists_cut_le_fourteen (a : Fin 20 → GF128 →ₗ[F₂] F₂) :
    ∃ e : (Fin 3 → F₂) →ₗ[F₂] GF128, Function.Injective e ∧
      (restrictionSupport a e).card ≤ 14 := by
  have hd : finrank F₂ (Module.Dual F₂ GF128) = 7 := by
    rw [Subspace.dual_finrank_eq, finrank_GF128]
  obtain ⟨D, hD, hSix⟩ := six_columns_in_four_space a hd
  obtain ⟨e, he, h⟩ := cut_of_four_space a D hD
  exact ⟨e, he, by omega⟩

/-- The pair-sum and rank-sum arguments already exclude every algorithm
of length at most seventeen. -/
theorem not_tensorRankLE_of_le_seventeen {r : ℕ} (hr : r ≤ 17) : ¬ TensorRankLE r := by
  intro h
  obtain ⟨a, b, c, hmul⟩ := (tensorRankLE_iff_bilinearRankLE 17).mp (h.mono hr)
  have hd : finrank F₂ (Module.Dual F₂ GF128) = 7 := by
    rw [Subspace.dual_finrank_eq, finrank_GF128]
  obtain ⟨D, hD, hFive⟩ := five_seventeen_columns_in_four_space a hd
  obtain ⟨e, he, hcap⟩ := cut_of_four_space a D hD
  have hlo := thirteen_le_restrictionSupport a b c hmul e he
  omega

theorem eighteen_le_tensorRank : 18 ≤ tensorRank := by
  by_contra! h
  exact not_tensorRankLE_of_le_seventeen (r := 17) (by decide)
    ((tensorRank_le_iff 17).mp (by omega))

end Lemmata.GF128Rank
