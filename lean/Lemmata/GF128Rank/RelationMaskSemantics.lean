module

public import Lemmata.GF128Rank.RelationMasksCompute
public meta import Lemmata.GF128Rank.RelationMasksCompute
public import Lemmata.GF128Rank.FanoRelations
public import Mathlib.Data.List.Sort
public import Lemmata.GF128Rank.CodeColumnSemantics
public import Lemmata.GF128Rank.Rank13Extension

/-! RelationMasks -/

@[expose] public section

namespace Lemmata.GF128Rank

theorem mem_sortedProjectionWords {xs : List ℕ} {n a : ℕ} (ha : a ≤ 8) :
    xs ∈ sortedProjectionWords n a ↔
      xs.length = n ∧ xs.Pairwise (· ≤ ·) ∧ ∀ x ∈ xs, a ≤ x ∧ x < 8 := by
  induction n generalizing xs a with
  | zero =>
    cases xs <;> simp [sortedProjectionWords]
  | succ n ih =>
    cases xs with
    | nil => simp [sortedProjectionWords]
    | cons x xs =>
      simp only [sortedProjectionWords, List.mem_flatMap, List.mem_map, List.cons.injEq,
        List.length_cons, Nat.succ.injEq, List.pairwise_cons, List.forall_mem_cons]
      constructor
      · rintro ⟨b, hb, ys, hys, rfl, rfl⟩
        obtain ⟨j, hj, hj'⟩ := List.mem_range'.mp hb
        have hax : a ≤ b := by omega
        have hx : b < 8 := by omega
        obtain ⟨hl, hs, hrest⟩ := (ih (by omega : b ≤ 8)).mp hys
        exact ⟨hl, ⟨fun u hu => (hrest u hu).1, hs⟩, ⟨hax, hx⟩,
          fun u hu => ⟨hax.trans (hrest u hu).1, (hrest u hu).2⟩⟩
      · rintro ⟨hl, ⟨hle, hs⟩, ⟨hax, hx⟩, hrest⟩
        refine ⟨x, List.mem_range'.mpr ⟨x - a, by omega, by omega⟩, xs,
          (ih (by omega : x ≤ 8)).mpr ⟨hl, hs, fun u hu => ⟨hle u hu, (hrest u hu).2⟩⟩,
          rfl, rfl⟩

set_option maxHeartbeats 0 in
private theorem repeatedProjectionShards_checkedAll :
    ((List.range' 1 7).all repeatedProjectionShard) = true := by native_decide

private theorem repeatedProjectionShards_checked (a : Fin 7) :
    repeatedProjectionShard (a.val + 1) = true :=
  List.all_eq_true.mp repeatedProjectionShards_checkedAll _ (List.mem_range'.mpr
    ⟨a.val, a.isLt, by omega⟩)

/-- An ordered membership profile with one two-term relation has at least
six three-term relations. With two pair relations, it has at least four. -/
theorem repeatedProjectionCounts_sorted (xs : List ℕ) (hl : xs.length = 7)
    (hs : xs.Pairwise (· ≤ ·)) (hn : ∀ x ∈ xs, 1 ≤ x ∧ x < 8) :
    checkRepeatedProjectionCounts (xs.map (BitVec.ofNat 3)) = true := by
  cases xs with
  | nil => simp at hl
  | cons a xs =>
    obtain ⟨h₁, h₈⟩ := hn a (by simp)
    let k : Fin 7 := ⟨a - 1, by omega⟩
    have hk : k.val + 1 = a := by change a - 1 + 1 = a; omega
    have hh := repeatedProjectionShards_checked k
    rw [hk] at hh
    apply List.all_eq_true.mp hh xs
    apply (mem_sortedProjectionWords (by omega : a ≤ 8)).mpr
    exact ⟨by simpa using hl, (List.pairwise_cons.mp hs).2,
      fun u hu => ⟨(List.pairwise_cons.mp hs).1 u hu, (hn u (List.mem_cons_of_mem _ hu)).2⟩⟩

end Lemmata.GF128Rank

end

/-! RelationMaskSemantics -/

@[expose] public section

namespace Lemmata.GF128Rank

open Finset Module

def relationSupport (w : BitVec 7) : Finset (Fin 7) :=
  Finset.univ.filter (fun i => w.getLsbD i.val = true)

theorem relationSupport_injective : Function.Injective relationSupport := by
  intro x y he
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  apply Bool.eq_iff_iff.mpr
  have hl := congrArg (fun s : Finset (Fin 7) => (⟨i,hi⟩ : Fin 7) ∈ s) he
  simp only [relationSupport, mem_filter, mem_univ, true_and] at hl
  exact iff_of_eq hl

theorem relationSupport_card (w : BitVec 7) :
    (List.ofFn (fun j : Fin 7 => w.getLsbD j.val)).count true = (relationSupport w).card := by
  rw [List.count_eq_length_filter, length_filter_get]
  let e : Fin ((List.ofFn (fun j : Fin 7 => w.getLsbD j.val)).length) ≃ Fin 7 :=
    finCongr List.length_ofFn
  apply card_bij (fun i _ => e i)
  · intro j hj
    simpa only [relationSupport, mem_filter, mem_univ, true_and, List.get_eq_getElem,
      List.getElem_ofFn, beq_iff_eq, e, finCongr_apply, Fin.val_cast] using hj
  · exact fun _ _ _ _ h => e.injective h
  · intro j hj
    obtain ⟨i,rfl⟩ := e.surjective j
    refine ⟨i, ?_, rfl⟩
    simpa only [relationSupport, mem_filter, mem_univ, true_and, List.get_eq_getElem,
      List.getElem_ofFn, beq_iff_eq, e, finCongr_apply, Fin.val_cast] using hj

theorem relationMasks_nodup (cols : List (BitVec 3)) (k : Nat) :
    (relationMasks cols k).Nodup := by
  apply List.Nodup.filter
  rw [List.nodup_ofFn]
  intro i j h
  exact Fin.ext (congrArg BitVec.toNat h)

/-- Every checked bit mask is an actual relation of the specified weight,
and every such relation is checked. -/
theorem mem_relationMasks_iff (cols : Fin 7 → BitVec 3) (k : Nat) (w : BitVec 7) :
    w ∈ relationMasks (List.ofFn cols) k ↔
      (relationSupport w).card = k ∧ ∑ i ∈ relationSupport w, rowVector (cols i) = 0 := by
  have hm : w ∈ List.ofFn (fun i : Fin 128 => (⟨i⟩ : BitVec 7)) :=
    List.mem_ofFn.mpr ⟨w.toFin, rfl⟩
  simp only [relationMasks, List.mem_filter, hm, true_and, Bool.and_eq_true, beq_iff_eq,
    relationSupport_card]
  apply and_congr_right
  intro _
  let ys (i : Fin 7) := if w.getLsbD i.val then cols i else (0 : BitVec 3)
  have hcol (i : Fin 7) : (List.ofFn cols)[i.val]?.getD 0 = cols i := by
    simp only [List.getElem?_ofFn, i.isLt, dite_true, Option.getD_some]
  simp only [hcol]
  change xorOfFn ys = 0 ↔ _
  rw [← rowVector_injective.eq_iff]
  rw [show rowVector (0 : BitVec 3) = 0 from rowVector_zero, rowVector_xorOfFn]
  have ht (i : Fin 7) : rowVector (ys i) = if w.getLsbD i.val then rowVector (cols i) else 0 := by
    cases h : w.getLsbD i.val <;> simp only [ys, h, Bool.false_eq_true, ite_false, ite_true]
    exact rowVector_zero
  simp only [ht, relationSupport, sum_filter]

theorem relationMasks_cover_support (cols : Fin 7 → BitVec 3) (s : Finset (Fin 7))
    (hs : ∑ i ∈ s, rowVector (cols i) = 0) :
    ∃ w ∈ relationMasks (List.ofFn cols) s.card, relationSupport w = s := by
  classical
  let w := packBits (n := 7) fun i => decide (i ∈ s)
  have hw : relationSupport w = s := by
    ext i
    simp only [relationSupport, mem_filter, mem_univ, true_and, w, getLsbD_packBits, decide_eq_true_eq]
  exact ⟨w, (mem_relationMasks_iff cols _ w).mpr (by simp [hw, hs]), hw⟩

theorem slots_of_repeated_projections (cols : Fin 7 → BitVec 3)
    {i j : Fin 7} (hij : i ≠ j) (hc : cols i = cols j) :
    1 ≤ (relationMasks (List.ofFn cols) 2).length := by
  have hsum : ∑ k ∈ ({i,j} : Finset (Fin 7)), rowVector (cols k) = 0 := by
    rw [sum_insert (by simpa using hij), sum_singleton, hc]
    funext j
    exact CharTwo.add_self_eq_zero _
  obtain ⟨w, hw, _⟩ := relationMasks_cover_support cols {i,j} hsum
  have hcard : ({i,j} : Finset (Fin 7)).card = 2 := by simp [hij]
  rw [hcard] at hw
  exact List.length_pos_of_mem hw

/-- A nonzero normalized projection multiset with repetitions has one of
the three short-relation count lower bounds used by the rank-13 sieve. -/
theorem repeated_short_relation_counts (cols : Fin 7 → BitVec 3)
    (hord : (List.ofFn cols).Pairwise (fun a b => a.toNat ≤ b.toNat))
    (hn : ∀ i, cols i ≠ 0) (hr : ¬ Function.Injective cols) :
    let n₂ := (relationMasks (List.ofFn cols) 2).length
    let n₃ := (relationMasks (List.ofFn cols) 3).length
    3 ≤ n₂ ∨ 2 ≤ n₂ ∧ 4 ≤ n₃ ∨ 1 ≤ n₂ ∧ 6 ≤ n₃ := by
  let xs := (List.ofFn cols).map BitVec.toNat
  have hx : (xs.map (BitVec.ofNat 3)) = List.ofFn cols := by simp [xs, Function.comp_def]
  have hs : xs.Pairwise (· ≤ ·) := List.pairwise_map.mpr hord
  have hNZ : ∀ x ∈ xs, 1 ≤ x ∧ x < 8 := by
    intro x hx
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hw
    have hp : (cols i).toNat ≠ 0 := fun h => hn i (BitVec.eq_of_toNat_eq h)
    exact ⟨by omega, (cols i).isLt⟩
  have hcheck := repeatedProjectionCounts_sorted xs (by simp [xs]) hs hNZ
  rw [hx] at hcheck
  obtain ⟨i,j,hc,hij⟩ := Function.not_injective_iff.mp hr
  have h₂ := slots_of_repeated_projections cols hij hc
  unfold checkRepeatedProjectionCounts at hcheck
  simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq] at hcheck
  obtain ⟨h₁,h₂'⟩ := hcheck
  dsimp only
  rcases h₁ with h₁ | h₁ <;> rcases h₂' with h₂' | h₂' <;> omega

end Lemmata.GF128Rank

end
