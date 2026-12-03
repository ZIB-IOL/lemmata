module

public import Lemmata.MatchingSymmetricSDP.Proof.Derivations

@[expose] public section

/-!
# Perfect matchings of a clique

Perfect matchings of the complete graph on a set `S` of vertices, as maps on all vertices. A
perfect matching of `S` and an edge outside `S` form a perfect matching of the larger clique, a
clique with an even number of vertices has a perfect matching, and the permutations of the clique
permute its perfect matchings. The value of a polynomial at a matching depends only on the
variables that occur in it.
-/

namespace Lemmata.MatchingSymmetricSDP

open Lemmata.ExtendedFormulations MvPolynomial Equiv

variable {V : Type*} [DecidableEq V]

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

/-- On the edges inside `S`, the point of a matching does not change when an edge outside `S`
is added. -/
theorem edgeIndicator_addEdge {S : Finset V} {a b : V} (ha : a ∉ S) (hb : b ∉ S) (ν : V → V)
    {e : Edge V} (he : e ∈ edgesIn S) :
    edgeIndicator (addEdge a b ν) e = edgeIndicator ν e := by
  obtain ⟨x, y, hxy, rfl⟩ := Edge.exists_eq e
  have hx : x ∈ S := he x (Sym2.mem_mk_left x y)
  have hy : y ∈ S := he y (Sym2.mem_mk_right x y)
  change (if addEdge a b ν x = y ∧ addEdge a b ν y = x then (1 : ℝ) else 0) =
    if ν x = y ∧ ν y = x then 1 else 0
  have hxa : x ≠ a := fun e => ha (e ▸ hx)
  have hxb : x ≠ b := fun e => hb (e ▸ hx)
  have hya : y ≠ a := fun e => ha (e ▸ hy)
  have hyb : y ≠ b := fun e => hb (e ▸ hy)
  rw [addEdge_of_ne ν hxa hxb, addEdge_of_ne ν hya hyb]

/-- The value of a polynomial in the variables of `S` at a matching with an added edge outside
`S`. -/
theorem eval_addEdge {S : Finset V} {a b : V} (ha : a ∉ S) (hb : b ∉ S) (ν : V → V)
    {p : MvPolynomial (Edge V) ℝ} (hp : p ∈ supported ℝ (edgesIn S)) :
    eval (edgeIndicator (addEdge a b ν)) p = eval (edgeIndicator ν) p :=
  eval_congr_of_supported hp fun _ he => edgeIndicator_addEdge ha hb ν he

/-! ### Permutations of the clique -/

omit [DecidableEq V] in
/-- A matching moved by a permutation that preserves the clique `S` is a perfect matching
of `S`. -/
theorem IsPerfectMatchingOn.conj {S : Finset V} {μ : V → V} (h : IsPerfectMatchingOn S μ)
    {σ : Perm V} (hσ : ∀ v ∈ S, σ v ∈ S) (hσ' : ∀ v ∈ S, σ.symm v ∈ S) :
    IsPerfectMatchingOn S fun v => σ.symm (μ (σ v)) := by
  refine ⟨fun v => ?_, fun v hv => ⟨hσ' _ (h.2.1 _ (hσ v hv)).1, fun e => ?_⟩, fun v hv => ?_⟩
  · simp only [apply_symm_apply, h.1, symm_apply_apply]
  · have := congrArg σ e
    rw [apply_symm_apply] at this
    exact (h.2.1 _ (hσ v hv)).2 this
  · have hv' : σ v ∉ S := fun hm => hv (by
      have := hσ' _ hm
      rwa [symm_apply_apply] at this)
    change σ.symm (μ (σ v)) = v
    rw [h.2.2 _ hv', symm_apply_apply]

/-- The value of a moved polynomial at a matching is the value of the polynomial at the moved
matching. -/
theorem eval_permPoly (σ : Perm V) (μ : V → V) (F : MvPolynomial (Edge V) ℝ) :
    eval (edgeIndicator μ) (permPoly σ F) =
      eval (edgeIndicator fun v => σ.symm (μ (σ v))) F := by
  rw [permPoly, eval_rename]
  refine congrArg (fun g => eval g F) (funext fun e => ?_)
  obtain ⟨x, y, hxy, rfl⟩ := Edge.exists_eq e
  change (if μ (σ x) = σ y ∧ μ (σ y) = σ x then (1 : ℝ) else 0) =
    if σ.symm (μ (σ x)) = y ∧ σ.symm (μ (σ y)) = x then 1 else 0
  simp only [symm_apply_eq]

omit [DecidableEq V] in
/-- A permutation that preserves `S` maps the polynomials in the variables of `S` to
themselves. -/
theorem permPoly_mem_supported {S : Finset V} {σ : Perm V} (hσ : ∀ v ∈ S, σ v ∈ S)
    {F : MvPolynomial (Edge V) ℝ} (hF : F ∈ supported ℝ (edgesIn S)) :
    permPoly σ F ∈ supported ℝ (edgesIn S) := by
  rw [mem_supported] at hF ⊢
  intro e he
  obtain ⟨e', he', rfl⟩ := mem_vars_rename _ _ he
  intro x hx
  obtain ⟨y, hy, rfl⟩ := Sym2.mem_map.mp hx
  exact hσ y (hF he' y hy)

end Lemmata.MatchingSymmetricSDP
