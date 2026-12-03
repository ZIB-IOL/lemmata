module

public import Lemmata.AlgebraicSymmetricEF.Defs
public import Mathlib.GroupTheory.Perm.Support

@[expose] public section

/-!
# Counting perfect matchings by their crossing edges

Let `A` and `B` be disjoint sets of vertices. The perfect matchings of `A ∪ B` are counted by the
number of their edges between `A` and `B`, with prescribed partners for the vertices of a set
`W`. Removing a matched pair gives a bijection with the matchings of the smaller sets; a
permutation that preserves `A` and `B` permutes the matchings; and counting the pairs of a
matching and one of its edges gives recurrences between the numbers for `A`, `B` and for the sets
without a pair of vertices.
-/

namespace Lemmata.AlgebraicSymmetricEF.Proof

open Lemmata.ExtendedFormulations Equiv

variable {V : Type*} [DecidableEq V]

/-! ### Crossing edges -/

section Crossing

variable {A B : Finset V} {μ : V → V}

theorem notMem_left_iff (hAB : Disjoint A B) (h : IsPerfectMatchingOn (A ∪ B) μ) {a : V}
    (ha : a ∈ A) : μ a ∉ A ↔ μ a ∈ B := by
  have h1 := (h.2.1 a (Finset.mem_union_left B ha)).1
  rw [Finset.mem_union] at h1
  constructor
  · intro hna
    exact h1.resolve_left hna
  · intro hb hna
    exact Finset.disjoint_left.mp hAB hna hb

theorem crossing_eq_filter (hAB : Disjoint A B) (h : IsPerfectMatchingOn (A ∪ B) μ) :
    crossing μ A = (A.filter fun a => μ a ∈ B).card := by
  unfold crossing
  congr 1
  exact Finset.filter_congr fun a ha => notMem_left_iff hAB h ha

/-- The crossing edges can be counted from either side. -/
theorem crossing_comm (hAB : Disjoint A B) (h : IsPerfectMatchingOn (A ∪ B) μ) :
    crossing μ B = crossing μ A := by
  have h' : IsPerfectMatchingOn (B ∪ A) μ := by rwa [Finset.union_comm]
  rw [crossing_eq_filter hAB h, crossing_eq_filter hAB.symm h']
  refine Finset.card_bij' (fun b _ => μ b) (fun a _ => μ a) ?_ ?_ ?_ ?_
  · intro b hb
    rw [Finset.mem_filter] at hb ⊢
    exact ⟨hb.2, by rw [h.1]; exact hb.1⟩
  · intro a ha
    rw [Finset.mem_filter] at ha ⊢
    exact ⟨ha.2, by rw [h.1]; exact ha.1⟩
  · intro b _
    exact h.1 b
  · intro a _
    exact h.1 a

theorem crossing_le (μ : V → V) (A : Finset V) : crossing μ A ≤ A.card :=
  Finset.card_filter_le _ _

end Crossing

/-! ### Removing a matched pair -/

/-- The map `μ` with the vertices `w` and `b` unmatched. -/
def unmatch (w b : V) (μ : V → V) : V → V := fun x => if x = w ∨ x = b then x else μ x

theorem unmatch_left (w b : V) (μ : V → V) : unmatch w b μ w = w := by
  simp [unmatch]

theorem unmatch_right (w b : V) (μ : V → V) : unmatch w b μ b = b := by
  simp [unmatch]

theorem unmatch_of_ne {w b x : V} (μ : V → V) (hw : x ≠ w) (hb : x ≠ b) :
    unmatch w b μ x = μ x := by
  simp [unmatch, hw, hb]

section Pair

variable {S : Finset V} {μ : V → V} {w b : V}

omit [DecidableEq V] in
/-- In a perfect matching in which `w` and `b` are partners, the partner of any other vertex is
neither `w` nor `b`. -/
theorem partner_ne (h : IsPerfectMatchingOn S μ) (hwb : μ w = b) {x : V} (hxw : x ≠ w)
    (hxb : x ≠ b) : μ x ≠ w ∧ μ x ≠ b := by
  have hbw : μ b = w := by rw [← hwb, h.1]
  constructor
  · intro e
    apply hxb
    rw [← h.1 x, e, hwb]
  · intro e
    apply hxw
    rw [← h.1 x, e, hbw]

/-- Unmatching a pair of partners gives a perfect matching of the remaining vertices. -/
theorem isPerfectMatchingOn_unmatch (h : IsPerfectMatchingOn S μ) (hwb : μ w = b) :
    IsPerfectMatchingOn ((S.erase w).erase b) (unmatch w b μ) := by
  refine ⟨fun x => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · by_cases hxw : x = w
    · rw [hxw, unmatch_left, unmatch_left]
    · by_cases hxb : x = b
      · rw [hxb, unmatch_right, unmatch_right]
      · have h1 := partner_ne h hwb hxw hxb
        rw [unmatch_of_ne μ hxw hxb, unmatch_of_ne μ h1.1 h1.2, h.1]
  · rw [Finset.mem_erase, Finset.mem_erase] at hx
    obtain ⟨hxb, hxw, hxS⟩ := hx
    have h1 := partner_ne h hwb hxw hxb
    rw [unmatch_of_ne μ hxw hxb]
    exact ⟨Finset.mem_erase.mpr ⟨h1.2, Finset.mem_erase.mpr ⟨h1.1, (h.2.1 x hxS).1⟩⟩,
      (h.2.1 x hxS).2⟩
  · by_cases hxw : x = w
    · rw [hxw, unmatch_left]
    · by_cases hxb : x = b
      · rw [hxb, unmatch_right]
      · rw [unmatch_of_ne μ hxw hxb]
        refine h.2.2 x fun hxS => hx ?_
        exact Finset.mem_erase.mpr ⟨hxb, Finset.mem_erase.mpr ⟨hxw, hxS⟩⟩

/-- Matching a pair again undoes the unmatching. -/
theorem addEdge_unmatch (h : IsPerfectMatchingOn S μ) (hwb : μ w = b) :
    addEdge w b (unmatch w b μ) = μ := by
  have hbw : μ b = w := by rw [← hwb, h.1]
  funext x
  by_cases hxw : x = w
  · rw [hxw, addEdge_left, hwb]
  · by_cases hxb : x = b
    · rw [hxb, addEdge_right, hbw]
    · rw [addEdge_of_ne _ hxw hxb, unmatch_of_ne μ hxw hxb]

/-- Unmatching undoes the matching of two unmatched vertices. -/
theorem unmatch_addEdge {ν : V → V} (hw : ν w = w) (hb : ν b = b) :
    unmatch w b (addEdge w b ν) = ν := by
  funext x
  by_cases hxw : x = w
  · rw [hxw, unmatch_left, hw]
  · by_cases hxb : x = b
    · rw [hxb, unmatch_right, hb]
    · rw [unmatch_of_ne _ hxw hxb, addEdge_of_ne ν hxw hxb]

end Pair

/-! ### The crossing edges after removing a pair -/

/-- The number of crossing edges among the pair `w`, `b`: one if exactly one of the two vertices
lies in `A`, and zero otherwise. -/
def delta (A : Finset V) (w b : V) : ℕ :=
  (if w ∈ A ∧ b ∉ A then 1 else 0) + (if b ∈ A ∧ w ∉ A then 1 else 0)

theorem sum_eq_ite_add_sum_erase (s : Finset V) (a : V) (f : V → ℕ) :
    ∑ x ∈ s, f x = (if a ∈ s then f a else 0) + ∑ x ∈ s.erase a, f x := by
  by_cases h : a ∈ s
  · rw [ite_eq_left h, Finset.add_sum_erase s f h]
  · rw [ite_eq_right h, zero_add, Finset.erase_eq_of_notMem h]

/-- Unmatching a pair of partners removes the crossing edges among the pair. -/
theorem crossing_eq_unmatch {S A : Finset V} {μ : V → V} {w b : V}
    (h : IsPerfectMatchingOn S μ) (hwb : μ w = b) (hne : w ≠ b) :
    crossing μ A = crossing (unmatch w b μ) ((A.erase w).erase b) + delta A w b := by
  have hbw : μ b = w := by rw [← hwb, h.1]
  unfold crossing
  rw [Finset.card_filter, Finset.card_filter, sum_eq_ite_add_sum_erase A w,
    sum_eq_ite_add_sum_erase (A.erase w) b]
  have hterm : ∀ x ∈ (A.erase w).erase b,
      (if unmatch w b μ x ∉ (A.erase w).erase b then 1 else 0) =
        if μ x ∉ A then 1 else 0 := by
    intro x hx
    rw [Finset.mem_erase, Finset.mem_erase] at hx
    obtain ⟨hxb, hxw, -⟩ := hx
    have h1 := partner_ne h hwb hxw hxb
    rw [unmatch_of_ne μ hxw hxb]
    have e : μ x ∈ (A.erase w).erase b ↔ μ x ∈ A := by
      rw [Finset.mem_erase, Finset.mem_erase]
      exact ⟨fun hh => hh.2.2, fun hh => ⟨h1.2, h1.1, hh⟩⟩
    simp only [e]
  rw [Finset.sum_congr rfl hterm, hwb, hbw]
  have hbmem : b ∈ A.erase w ↔ b ∈ A := by
    rw [Finset.mem_erase]
    exact ⟨fun hh => hh.2, fun hh => ⟨Ne.symm hne, hh⟩⟩
  unfold delta
  by_cases h1 : w ∈ A <;> by_cases h2 : b ∈ A <;> simp [h1, h2, hbmem] <;> omega

omit [DecidableEq V] in
/-- A perfect matching transported by a permutation of the vertices is a perfect matching of the
image. -/
theorem isPerfectMatchingOn_conjMap {S : Finset V} {μ : V → V} (h : IsPerfectMatchingOn S μ)
    (σ : Perm V) : IsPerfectMatchingOn (S.map σ.toEmbedding) (conjMap σ μ) := by
  refine ⟨fun x => by simp [h.1], fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
    change σ (μ (σ.symm (σ y))) ∈ _ ∧ σ (μ (σ.symm (σ y))) ≠ σ y
    rw [Equiv.symm_apply_apply]
    exact ⟨Finset.mem_map_of_mem _ (h.2.1 y hy).1, fun e => (h.2.1 y hy).2 (σ.injective e)⟩
  · have hx' : σ.symm x ∉ S := fun hm => hx (by
      have := Finset.mem_map_of_mem σ.toEmbedding hm
      simpa using this)
    change σ (μ (σ.symm x)) = x
    rw [h.2.2 _ hx', Equiv.apply_symm_apply]

omit [DecidableEq V] in
/-- A permutation that maps a set into itself maps it onto itself. -/
theorem map_eq_self {S : Finset V} {σ : Perm V} (h : ∀ x ∈ S, σ x ∈ S) :
    S.map σ.toEmbedding = S :=
  Finset.eq_of_subset_of_card_le (fun x hx => by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hx
    exact h u hu) (by rw [Finset.card_map])

/-! ### The sets of matchings -/

section Count

variable [Fintype V]

/-- The perfect matchings of `A ∪ B` with exactly `i` vertices of `A` whose partner is not in
`A`, in which every vertex `w` of `W` has the partner `φ w`. -/
noncomputable def pm (A B W : Finset V) (φ : V → V) (i : ℕ) : Finset (V → V) := by
  classical
  exact Finset.univ.filter fun μ =>
    IsPerfectMatchingOn (A ∪ B) μ ∧ crossing μ A = i ∧ ∀ w ∈ W, μ w = φ w

theorem mem_pm {A B W : Finset V} {φ : V → V} {i : ℕ} {μ : V → V} :
    μ ∈ pm A B W φ i ↔
      IsPerfectMatchingOn (A ∪ B) μ ∧ crossing μ A = i ∧ ∀ w ∈ W, μ w = φ w := by
  classical
  simp only [pm, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Without prescribed partners the map `φ` does not matter. -/
theorem pm_empty (A B : Finset V) (φ φ' : V → V) (i : ℕ) : pm A B ∅ φ i = pm A B ∅ φ' i := by
  ext μ
  simp [mem_pm]

/-- The two sides can be exchanged. -/
theorem pm_comm {A B : Finset V} (hAB : Disjoint A B) (W : Finset V) (φ : V → V) (i : ℕ) :
    pm B A W φ i = pm A B W φ i := by
  ext μ
  rw [mem_pm, mem_pm, Finset.union_comm B A]
  constructor
  · rintro ⟨h, hc, hW⟩
    exact ⟨h, by rw [← crossing_comm hAB h, hc], hW⟩
  · rintro ⟨h, hc, hW⟩
    exact ⟨h, by rw [crossing_comm hAB h, hc], hW⟩

/-- **Removing a matched pair.** The perfect matchings in which `w` and `b` are partners
correspond to the perfect matchings of the remaining vertices. -/
theorem card_filter_pair {A B : Finset V} {w b : V} (hne : w ≠ b) (hw : w ∈ A ∪ B)
    (hb : b ∈ A ∪ B) {W' : Finset V} (hwW : w ∉ W') (hbW : b ∉ W') (φ : V → V) (i : ℕ) :
    ((pm A B W' φ i).filter fun μ => μ w = b).card =
      if delta A w b ≤ i then
        (pm ((A.erase w).erase b) ((B.erase w).erase b) W' φ (i - delta A w b)).card
      else 0 := by
  have hunion : ((A ∪ B).erase w).erase b = (A.erase w).erase b ∪ (B.erase w).erase b := by
    rw [Finset.erase_union_distrib, Finset.erase_union_distrib]
  have hins : insert w (insert b (((A ∪ B).erase w).erase b)) = A ∪ B := by
    rw [Finset.insert_erase (Finset.mem_erase.mpr ⟨Ne.symm hne, hb⟩), Finset.insert_erase hw]
  split_ifs with hδ
  · refine Finset.card_bij' (fun μ _ => unmatch w b μ) (fun ν _ => addEdge w b ν) ?_ ?_ ?_ ?_
    · intro μ hμ
      rw [Finset.mem_filter, mem_pm] at hμ
      obtain ⟨⟨hM, hc, hW⟩, hwb⟩ := hμ
      rw [mem_pm]
      refine ⟨?_, ?_, fun x hx => ?_⟩
      · rw [← hunion]
        exact isPerfectMatchingOn_unmatch hM hwb
      · have := crossing_eq_unmatch (A := A) hM hwb hne
        omega
      · have hxw : x ≠ w := fun e => hwW (e ▸ hx)
        have hxb : x ≠ b := fun e => hbW (e ▸ hx)
        rw [unmatch_of_ne μ hxw hxb]
        exact hW x hx
    · intro ν hν
      rw [mem_pm] at hν
      obtain ⟨hM, hc, hW⟩ := hν
      rw [← hunion] at hM
      have hνw : ν w = w := hM.2.2 w (by simp)
      have hνb : ν b = b := hM.2.2 b (by simp)
      have hM' : IsPerfectMatchingOn (A ∪ B) (addEdge w b ν) := by
        have := hM.addEdge (a := w) (b := b) (by simp) (by simp) hne
        rwa [hins] at this
      rw [Finset.mem_filter, mem_pm]
      refine ⟨⟨hM', ?_, fun x hx => ?_⟩, addEdge_left w b ν⟩
      · have := crossing_eq_unmatch (A := A) hM' (addEdge_left w b ν) hne
        rw [unmatch_addEdge hνw hνb] at this
        omega
      · have hxw : x ≠ w := fun e => hwW (e ▸ hx)
        have hxb : x ≠ b := fun e => hbW (e ▸ hx)
        rw [addEdge_of_ne ν hxw hxb]
        exact hW x hx
    · intro μ hμ
      rw [Finset.mem_filter, mem_pm] at hμ
      exact addEdge_unmatch hμ.1.1 hμ.2
    · intro ν hν
      rw [mem_pm] at hν
      have hM := hν.1
      rw [← hunion] at hM
      exact unmatch_addEdge (hM.2.2 w (by simp)) (hM.2.2 b (by simp))
  · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro μ hμ
    rw [Finset.mem_filter, mem_pm] at hμ
    have := crossing_eq_unmatch (A := A) hμ.1.1 hμ.2 hne
    omega

/-! ### The numbers of matchings -/

/-- The number of perfect matchings of `A ∪ B` with `i` edges between `A` and `B`. -/
noncomputable def cnt (A B : Finset V) (i : ℕ) : ℕ := (pm A B ∅ id i).card

theorem cnt_comm {A B : Finset V} (hAB : Disjoint A B) (i : ℕ) : cnt B A i = cnt A B i := by
  rw [cnt, cnt, pm_comm hAB]

/-- The number of matchings does not change under a permutation of the vertices. -/
theorem cnt_map_le (σ : Perm V) (A B : Finset V) (i : ℕ) :
    cnt A B i ≤ cnt (A.map σ.toEmbedding) (B.map σ.toEmbedding) i := by
  refine Finset.card_le_card_of_injOn (fun μ => conjMap σ μ) ?_ ?_
  · intro μ hμ
    have hμ' := mem_pm.mp hμ
    refine mem_pm.mpr ⟨?_, ?_, fun w hw => absurd hw (Finset.notMem_empty w)⟩
    · rw [← Finset.map_union]
      exact isPerfectMatchingOn_conjMap hμ'.1 σ
    · rw [crossing_conjMap, hμ'.2.1]
  · intro μ _ ν _ h
    funext x
    have := congrFun h (σ x)
    simpa using this

theorem cnt_map (σ : Perm V) (A B : Finset V) (i : ℕ) :
    cnt (A.map σ.toEmbedding) (B.map σ.toEmbedding) i = cnt A B i := by
  refine le_antisymm ?_ (cnt_map_le σ A B i)
  have h := cnt_map_le σ.symm (A.map σ.toEmbedding) (B.map σ.toEmbedding) i
  have e : ∀ S : Finset V, (S.map σ.toEmbedding).map σ.symm.toEmbedding = S := fun S => by
    ext x
    simp
  rwa [e, e] at h

/-- A permutation that preserves `A` and `B` can be applied to the removed pair. -/
theorem cnt_erase_perm (σ : Perm V) {A B : Finset V} (hA : ∀ x ∈ A, σ x ∈ A)
    (hB : ∀ x ∈ B, σ x ∈ B) (w b : V) (i : ℕ) :
    cnt ((A.erase (σ w)).erase (σ b)) ((B.erase (σ w)).erase (σ b)) i =
      cnt ((A.erase w).erase b) ((B.erase w).erase b) i := by
  have e : ∀ S : Finset V, (∀ x ∈ S, σ x ∈ S) →
      ((S.erase w).erase b).map σ.toEmbedding = (S.erase (σ w)).erase (σ b) := by
    intro S hS
    rw [Finset.map_erase, Finset.map_erase, map_eq_self hS]
    rfl
  rw [← e A hA, ← e B hB, cnt_map]

end Count

end Lemmata.AlgebraicSymmetricEF.Proof
