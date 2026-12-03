module

public import Lemmata.ExtendedFormulations.Proof.Matching

@[expose] public section

/-!
# Perfect matchings of a set of vertices

Perfect matchings of the complete graph on a set `S` of vertices, as maps on all vertices. A
perfect matching of `S` and an edge outside `S` form a perfect matching of the larger set, a set
with an even number of vertices has a perfect matching, the permutations of `S` permute its
perfect matchings, and a perfect matching of `S` crosses a subset of odd size an odd number of
times.
-/

namespace Lemmata.ExtendedFormulations

variable {V : Type*}

/-- A perfect matching of the complete graph on all vertices is a perfect matching of the set of
all vertices, and conversely. -/
theorem isPerfectMatchingOn_univ_iff [Fintype V] {μ : V → V} :
    IsPerfectMatchingOn Finset.univ μ ↔ IsPerfectMatching μ :=
  ⟨fun h => ⟨h.1, fun v => (h.2.1 v (Finset.mem_univ v)).2⟩,
    fun h => ⟨h.1, fun v _ => ⟨Finset.mem_univ _, h.2 v⟩,
      fun v hv => absurd (Finset.mem_univ v) hv⟩⟩

theorem isPerfectMatchingOn_univ [Fintype V] {μ : V → V} (h : IsPerfectMatching μ) :
    IsPerfectMatchingOn Finset.univ μ :=
  isPerfectMatchingOn_univ_iff.mpr h

/-- A matching moved by a permutation that preserves the clique `S` is a perfect matching
of `S`. -/
theorem IsPerfectMatchingOn.conj {S : Finset V} {μ : V → V} (h : IsPerfectMatchingOn S μ)
    {σ : Equiv.Perm V} (hσ : ∀ v ∈ S, σ v ∈ S) (hσ' : ∀ v ∈ S, σ.symm v ∈ S) :
    IsPerfectMatchingOn S fun v => σ.symm (μ (σ v)) := by
  refine ⟨fun v => ?_, fun v hv => ⟨hσ' _ (h.2.1 _ (hσ v hv)).1, fun e => ?_⟩, fun v hv => ?_⟩
  · simp only [Equiv.apply_symm_apply, h.1, Equiv.symm_apply_apply]
  · have := congrArg σ e
    rw [Equiv.apply_symm_apply] at this
    exact (h.2.1 _ (hσ v hv)).2 this
  · have hv' : σ v ∉ S := fun hm => hv (by
      have := hσ' _ hm
      rwa [Equiv.symm_apply_apply] at this)
    change σ.symm (μ (σ v)) = v
    rw [h.2.2 _ hv', Equiv.symm_apply_apply]

variable [DecidableEq V]

/-- The matching `ν` with the additional edge `{a, b}`. -/
def addEdge (a b : V) (ν : V → V) : V → V :=
  fun x => if x = a then b else if x = b then a else ν x

theorem addEdge_left (a b : V) (ν : V → V) : addEdge a b ν a = b := by
  simp [addEdge]

theorem addEdge_right (a b : V) (ν : V → V) : addEdge a b ν b = a := by
  simp [addEdge]

theorem addEdge_of_ne {a b x : V} (ν : V → V) (ha : x ≠ a) (hb : x ≠ b) :
    addEdge a b ν x = ν x := by
  simp [addEdge, ha, hb]

/-- A perfect matching of the clique `S` and an edge outside `S` form a perfect matching of the
clique `S ∪ {a, b}`. -/
theorem IsPerfectMatchingOn.addEdge {S : Finset V} {ν : V → V} (h : IsPerfectMatchingOn S ν)
    {a b : V} (ha : a ∉ S) (hb : b ∉ S) (hab : a ≠ b) :
    IsPerfectMatchingOn (insert a (insert b S)) (addEdge a b ν) := by
  have hν : ∀ x, x ≠ a → x ≠ b → ν x ≠ a ∧ ν x ≠ b := by
    intro x hxa hxb
    by_cases hx : x ∈ S
    · exact ⟨fun e => ha (e ▸ (h.2.1 x hx).1), fun e => hb (e ▸ (h.2.1 x hx).1)⟩
    · rw [h.2.2 x hx]
      exact ⟨hxa, hxb⟩
  refine ⟨fun x => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · by_cases hxa : x = a
    · rw [hxa, addEdge_left, addEdge_right]
    · by_cases hxb : x = b
      · rw [hxb, addEdge_right, addEdge_left]
      · rw [addEdge_of_ne ν hxa hxb, addEdge_of_ne ν (hν x hxa hxb).1 (hν x hxa hxb).2, h.1]
  · by_cases hxa : x = a
    · rw [hxa, addEdge_left]
      exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), Ne.symm hab⟩
    · by_cases hxb : x = b
      · rw [hxb, addEdge_right]
        exact ⟨Finset.mem_insert_self _ _, hab⟩
      · have hxS : x ∈ S := by
          rw [Finset.mem_insert, Finset.mem_insert] at hx
          exact hx.resolve_left hxa |>.resolve_left hxb
        rw [addEdge_of_ne ν hxa hxb]
        exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (h.2.1 x hxS).1),
          (h.2.1 x hxS).2⟩
  · rw [Finset.mem_insert, Finset.mem_insert, not_or, not_or] at hx
    rw [addEdge_of_ne ν hx.1 hx.2.1, h.2.2 x hx.2.2]

/-- A clique with an even number of vertices has a perfect matching. -/
theorem exists_isPerfectMatchingOn :
    ∀ (n : ℕ) (S : Finset V), S.card = n → Even n → ∃ μ : V → V, IsPerfectMatchingOn S μ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro S hS hn
    by_cases h0 : S = ∅
    · exact ⟨id, fun _ => rfl, fun v hv => by rw [h0] at hv; simp at hv, fun _ _ => rfl⟩
    · obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr h0
      have h1 : 2 ≤ n := by
        have hpos : 0 < n := hS ▸ Finset.card_pos.mpr ⟨a, ha⟩
        obtain ⟨r, hr⟩ := hn
        omega
      obtain ⟨b, hb⟩ : ∃ b, b ∈ S.erase a := by
        refine Finset.card_pos.mp ?_
        rw [Finset.card_erase_of_mem ha]
        omega
      have hba : b ≠ a := Finset.ne_of_mem_erase hb
      have hbS : b ∈ S := Finset.mem_of_mem_erase hb
      have hcard : ((S.erase a).erase b).card = n - 2 := by
        rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem ha]
        omega
      obtain ⟨ν, hν⟩ := ih (n - 2) (by omega) _ hcard (by
        obtain ⟨r, hr⟩ := hn
        exact ⟨r - 1, by omega⟩)
      refine ⟨addEdge a b ν, ?_⟩
      have h2 := hν.addEdge (a := a) (b := b) (by simp) (by simp) (Ne.symm hba)
      have e : insert a (insert b ((S.erase a).erase b)) = S := by
        rw [Finset.insert_erase hb, Finset.insert_erase ha]
      rwa [e] at h2

/-- The vertices of a subset `U` of `S` whose partner lies in `U` come in pairs. -/
theorem IsPerfectMatchingOn.even_card_filter_mem {S : Finset V} {μ : V → V}
    (hμ : IsPerfectMatchingOn S μ) {U : Finset V} (hU : U ⊆ S) :
    Even (U.filter fun v => μ v ∈ U).card := by
  have h := Finset.sum_involution (s := U.filter fun v => μ v ∈ U) (f := fun _ => (1 : ZMod 2))
    (fun a _ => μ a) (fun _ _ => by decide)
    (fun a ha _ => (hμ.2.1 a (hU (Finset.mem_filter.mp ha).1)).2)
    (fun a ha => by
      rw [Finset.mem_filter] at ha ⊢
      exact ⟨ha.2, by rw [hμ.1]; exact ha.1⟩)
    (fun a _ => hμ.1 a)
  rw [Finset.sum_const, nsmul_eq_mul, mul_one] at h
  exact ZMod.natCast_eq_zero_iff_even.mp h

/-- **Parity, for a set of vertices.** A subset of `S` is crossed by an odd number of edges of a
perfect matching of `S` exactly when it has an odd number of elements. -/
theorem IsPerfectMatchingOn.odd_crossing_iff {S : Finset V} {μ : V → V}
    (hμ : IsPerfectMatchingOn S μ) {U : Finset V} (hU : U ⊆ S) :
    Odd (crossing μ U) ↔ Odd U.card := by
  have h1 := Finset.card_filter_add_card_filter_not (s := U) (fun v => μ v ∈ U)
  have h2 := hμ.even_card_filter_mem hU
  unfold crossing
  rw [← h1]
  constructor
  · intro h
    exact h2.add_odd h
  · intro h
    by_contra hne
    rw [Nat.not_odd_iff_even] at hne
    exact (Nat.not_odd_iff_even.mpr (h2.add hne)) h

end Lemmata.ExtendedFormulations
