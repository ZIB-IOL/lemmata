module

public import Lemmata.MatchingSymmetricSDP.Proof.Restriction

@[expose] public section

/-!
# A polynomial that vanishes on the perfect matchings and its image under a transposition

Let `F` be a polynomial of degree at most `d` that vanishes on the perfect matchings of the
clique `S`, and let `τ` be the transposition of two vertices `a` and `u` of `S`. Every monomial
of `F - τ F` contains an edge at `a` or at `u`. For `d = 1` this difference is a multiple of the
difference of the degree constraints at `a` and at `u`. For larger `d`, it is congruent, in
degree `d + 1`, to a combination `∑ R_{bw} x_{ab} x_{uw} + R₀ x_{au}` whose coefficients have
degree at most `d - 1`, live on the cliques without `a, b, u, w` and without `a, u`, and vanish
on their perfect matchings.
-/

namespace Lemmata.MatchingSymmetricSDP

open Lemmata.ExtendedFormulations MvPolynomial Equiv

variable {V : Type*} [DecidableEq V]

omit [DecidableEq V] in
theorem permPoly_mono (σ : Perm V) (m : Multiset (Edge V)) :
    permPoly σ (mono m) = mono (m.map (edgeMap σ.toEmbedding)) := by
  rw [mono, mono, map_multiset_prod, Multiset.map_map, Multiset.map_map]
  congr 1
  exact Multiset.map_congr rfl fun e _ => permPoly_X σ e

/-- The image under a transposition of two vertices of `S` of a polynomial that vanishes on the
perfect matchings of `S` vanishes on them. -/
theorem eval_permPoly_swap {S : Finset V} {a u : V} (ha : a ∈ S) (hu : u ∈ S)
    {F : MvPolynomial (Edge V) ℝ}
    (hF : ∀ μ, IsPerfectMatchingOn S μ → eval (edgeIndicator μ) F = 0) {μ : V → V}
    (hμ : IsPerfectMatchingOn S μ) : eval (edgeIndicator μ) (permPoly (swap a u) F) = 0 := by
  rw [eval_permPoly]
  exact hF _ (hμ.conj (fun v hv => swap_mem ha hu hv) fun v hv => by
    rw [symm_swap]
    exact swap_mem ha hu hv)

/-! ### Degree one -/

/-- For a polynomial `F` of degree at most one in the variables of `S`, the difference `F - τ F`
is a combination of the differences `x_{aw} - x_{uw}`. -/
theorem exists_sub_swap_eq {S : Finset V} (a u : V)
    {F : MvPolynomial (Edge V) ℝ} (hF : F ∈ supported ℝ (edgesIn S)) (hd : F.totalDegree ≤ 1) :
    ∃ δ : V → ℝ, F - permPoly (swap a u) F =
      ∑ w ∈ S \ {a, u}, δ w • (edgeVar a w - edgeVar u w) := by
  let A : Submodule ℝ (MvPolynomial (Edge V) ℝ) :=
    { carrier := {F | ∃ δ : V → ℝ, F - permPoly (swap a u) F =
        ∑ w ∈ S \ {a, u}, δ w • (edgeVar a w - edgeVar u w)}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := by
        rintro F G ⟨δ₁, h₁⟩ ⟨δ₂, h₂⟩
        refine ⟨δ₁ + δ₂, ?_⟩
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, ← h₁, ← h₂, map_add]
        ring
      smul_mem' := by
        rintro c F ⟨δ, h⟩
        refine ⟨c • δ, ?_⟩
        have e : ∑ w ∈ S \ {a, u}, (c • δ) w • (edgeVar a w - edgeVar u w) =
            c • ∑ w ∈ S \ {a, u}, δ w • (edgeVar a w - edgeVar u w) := by
          rw [Finset.smul_sum]
          exact Finset.sum_congr rfl fun w _ => by rw [Pi.smul_apply, smul_eq_mul, mul_smul]
        rw [e, ← h, map_smul, smul_sub] }
  refine mem_of_mono_mem A (edgesIn S) 1 (fun m hm hS => ?_) hF hd
  have hsingle : ∀ (y : V) (c : ℝ), y ∈ S \ {a, u} →
      ∑ w ∈ S \ {a, u}, (Pi.single y c : V → ℝ) w • (edgeVar a w - edgeVar u w) =
        c • (edgeVar a y - edgeVar u y) := by
    intro y c hy
    rw [Finset.sum_eq_single y]
    · rw [Pi.single_eq_same]
    · intro w _ hw
      rw [Pi.single_eq_of_ne hw, zero_smul]
    · intro h
      exact absurd hy h
  rcases Nat.lt_or_ge (Multiset.card m) 1 with h0 | h1
  · have hm0 : m = 0 := Multiset.card_eq_zero.mp (by omega)
    refine ⟨0, ?_⟩
    rw [hm0, mono_zero, map_one]
    simp
  · obtain ⟨e, rfl⟩ := Multiset.card_eq_one.mp (le_antisymm hm h1)
    have heS := hS e (Multiset.mem_singleton_self e)
    obtain ⟨x, y, hxy, rfl⟩ := Edge.exists_eq e
    have hxS : x ∈ S := heS x (Sym2.mem_mk_left x y)
    have hyS : y ∈ S := heS y (Sym2.mem_mk_right x y)
    have hmem : ∀ {z : V}, z ∈ S → z ≠ a → z ≠ u → z ∈ S \ {a, u} := fun hz h1 h2 => by
      rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hz, h1, h2⟩
    have hmono : mono ({⟨s(x, y), by simpa using hxy⟩} : Multiset (Edge V)) = edgeVar x y := by
      rw [← Multiset.cons_zero, mono_cons, mono_zero, mul_one, X_eq_edgeVar hxy]
    change ∃ δ : V → ℝ, _
    rw [hmono, permPoly_edgeVar]
    by_cases hxa : x = a
    · by_cases hyu : y = u
      · refine ⟨0, ?_⟩
        rw [hxa, hyu, swap_apply_left, swap_apply_right, edgeVar_comm u a]
        simp
      · have hya : y ≠ a := fun h => hxy (hxa.trans h.symm)
        refine ⟨Pi.single y 1, ?_⟩
        rw [hsingle y 1 (hmem hyS hya hyu), hxa, swap_apply_left, swap_apply_of_ne_of_ne hya hyu,
          one_smul]
    · by_cases hxu : x = u
      · by_cases hya : y = a
        · refine ⟨0, ?_⟩
          rw [hxu, hya, swap_apply_left, swap_apply_right, edgeVar_comm u a]
          simp
        · have hyu : y ≠ u := fun h => hxy (hxu.trans h.symm)
          refine ⟨Pi.single y (-1), ?_⟩
          rw [hsingle y (-1) (hmem hyS hya hyu), hxu, swap_apply_right,
            swap_apply_of_ne_of_ne hya hyu, neg_one_smul, neg_sub]
      · by_cases hya : y = a
        · refine ⟨Pi.single x 1, ?_⟩
          rw [hsingle x 1 (hmem hxS hxa hxu), hya, swap_apply_left,
            swap_apply_of_ne_of_ne hxa hxu, one_smul, edgeVar_comm x a, edgeVar_comm x u]
        · by_cases hyu : y = u
          · refine ⟨Pi.single x (-1), ?_⟩
            rw [hsingle x (-1) (hmem hxS hxa hxu), hyu, swap_apply_right,
              swap_apply_of_ne_of_ne hxa hxu, neg_one_smul, neg_sub, edgeVar_comm x a,
              edgeVar_comm x u]
          · refine ⟨0, ?_⟩
            rw [swap_apply_of_ne_of_ne hxa hxu, swap_apply_of_ne_of_ne hya hyu]
            simp

/-! ### Matchings through two given edges -/

section TwoEdges

variable {S : Finset V} {a b u w : V}

theorem mem_sdiff_pair (hb : b ∈ S \ {a, u}) : b ∈ S ∧ b ≠ a ∧ b ≠ u := by
  rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hb
  exact hb

theorem mem_erase_sdiff_pair (hw : w ∈ (S \ {a, u}).erase b) :
    w ≠ b ∧ w ∈ S ∧ w ≠ a ∧ w ≠ u := by
  rw [Finset.mem_erase] at hw
  exact ⟨hw.1, mem_sdiff_pair hw.2⟩

theorem insert_pair_sdiff (ha : a ∈ S) (hu : u ∈ S) : insert a (insert u (S \ {a, u})) = S := by
  ext x
  simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]
  constructor
  · rintro (rfl | rfl | h)
    · exact ha
    · exact hu
    · exact h.1
  · intro hx
    by_cases h1 : x = a
    · exact Or.inl h1
    · by_cases h2 : x = u
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr ⟨hx, fun h => h.elim h1 h2⟩)

theorem insert_four_eq (ha : a ∈ S) (hu : u ∈ S) (hb : b ∈ S \ {a, u})
    (hw : w ∈ (S \ {a, u}).erase b) :
    insert a (insert b (insert u (insert w (((S \ {a, u}).erase b).erase w)))) = S := by
  rw [Finset.insert_erase hw, Finset.insert_comm b u, Finset.insert_erase hb,
    insert_pair_sdiff ha hu]

theorem card_sdiff_pair (ha : a ∈ S) (hu : u ∈ S) (hau : a ≠ u) :
    (S \ {a, u}).card + 2 = S.card := by
  have hsub : ({a, u} : Finset V) ⊆ S := by
    intro x hx
    rw [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact ha
    · exact hu
  have h1 := Finset.card_sdiff_add_card_eq_card hsub
  rw [Finset.card_pair hau] at h1
  exact h1

theorem card_four (ha : a ∈ S) (hu : u ∈ S) (hau : a ≠ u) (hb : b ∈ S \ {a, u})
    (hw : w ∈ (S \ {a, u}).erase b) :
    (((S \ {a, u}).erase b).erase w).card + 4 = S.card := by
  have h1 := Finset.card_erase_add_one hw
  have h2 := Finset.card_erase_add_one hb
  have h3 := card_sdiff_pair ha hu hau
  omega

/-- A perfect matching of the clique without `a, b, u, w`, together with the edges `{a, b}` and
`{u, w}`, is a perfect matching of the clique. -/
theorem isPerfectMatchingOn_addEdge₂ (ha : a ∈ S) (hu : u ∈ S) (hau : a ≠ u)
    (hb : b ∈ S \ {a, u}) (hw : w ∈ (S \ {a, u}).erase b) {ν : V → V}
    (hν : IsPerfectMatchingOn (((S \ {a, u}).erase b).erase w) ν) :
    IsPerfectMatchingOn S (addEdge a b (addEdge u w ν)) := by
  obtain ⟨hbS, hba, hbu⟩ := mem_sdiff_pair hb
  obtain ⟨hwb, hwS, hwa, hwu⟩ := mem_erase_sdiff_pair hw
  have h1 := hν.addEdge (a := u) (b := w) (by simp) (by simp) (Ne.symm hwu)
  have h2 := h1.addEdge (a := a) (b := b)
    (by simp [hau, Ne.symm hwa])
    (by simp [hbu, Ne.symm hwb])
    (Ne.symm hba)
  rwa [insert_four_eq ha hu hb hw] at h2

theorem addEdge₂_apply_right (hau : a ≠ u) (hb : b ∈ S \ {a, u}) (ν : V → V) :
    addEdge a b (addEdge u w ν) u = w := by
  obtain ⟨-, -, hbu⟩ := mem_sdiff_pair hb
  rw [addEdge_of_ne _ (Ne.symm hau) (Ne.symm hbu), addEdge_left]

end TwoEdges

/-- **The transposition claim in degree one.** For a polynomial `F` of degree at most one that
vanishes on the perfect matchings of the clique `S`, the difference `F - τ F` is a multiple of
the difference of the degree constraints at the two vertices. -/
theorem sub_swap_mem_one {S : Finset V} (hS : Even S.card) {a u : V} (ha : a ∈ S) (hu : u ∈ S)
    (hau : a ≠ u) {F : MvPolynomial (Edge V) ℝ} (hF : F ∈ supported ℝ (edgesIn S))
    (hd : F.totalDegree ≤ 1)
    (hvan : ∀ μ, IsPerfectMatchingOn S μ → eval (edgeIndicator μ) F = 0) :
    F - permPoly (swap a u) F ∈ derivations S 1 := by
  obtain ⟨δ, hδ⟩ := exists_sub_swap_eq (S := S) a u hF hd
  -- the coefficients agree
  have hkey : ∀ w₁ ∈ S \ {a, u}, ∀ w₂ ∈ S \ {a, u}, w₁ ≠ w₂ → δ w₁ = δ w₂ := by
    intro w₁ hw₁ w₂ hw₂ hne
    have hw₂' : w₂ ∈ (S \ {a, u}).erase w₁ := Finset.mem_erase.mpr ⟨Ne.symm hne, hw₂⟩
    have hc := card_four ha hu hau hw₁ hw₂'
    obtain ⟨ν, hν⟩ := exists_isPerfectMatchingOn _ _ rfl (by
      obtain ⟨r, hr⟩ := hS
      exact ⟨r - 2, by omega⟩ : Even (((S \ {a, u}).erase w₁).erase w₂).card)
    have hμ := isPerfectMatchingOn_addEdge₂ ha hu hau hw₁ hw₂' hν
    have h0 : eval (edgeIndicator (addEdge a w₁ (addEdge u w₂ ν)))
        (F - permPoly (swap a u) F) = 0 := by
      rw [map_sub, hvan _ hμ, eval_permPoly_swap ha hu hvan hμ, sub_zero]
    rw [hδ, map_sum] at h0
    have hterm : ∀ x ∈ S \ {a, u},
        eval (edgeIndicator (addEdge a w₁ (addEdge u w₂ ν))) (δ x • (edgeVar a x - edgeVar u x)) =
          δ x * ((if w₁ = x then 1 else 0) - if w₂ = x then 1 else 0) := by
      intro x _
      rw [smul_eq_C_mul, map_mul, eval_C, map_sub, eval_edgeVar_of_mem hμ ha,
        eval_edgeVar_of_mem hμ hu, addEdge_left, addEdge₂_apply_right hau hw₁]
    rw [Finset.sum_congr rfl hterm] at h0
    simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, hw₁, hw₂, ite_true] at h0
    linarith
  by_cases hne : (S \ {a, u}).Nonempty
  · obtain ⟨w₀, hw₀⟩ := hne
    have hall : ∀ w ∈ S \ {a, u}, δ w = δ w₀ := by
      intro w hw
      by_cases h : w = w₀
      · rw [h]
      · exact hkey w hw w₀ hw₀ h
    have hsa : ∑ w ∈ S, edgeVar w a = edgeVar u a + ∑ w ∈ S \ {a, u}, edgeVar w a := by
      conv_lhs => rw [← insert_pair_sdiff ha hu]
      rw [Finset.sum_insert (by simp [hau]), Finset.sum_insert (by simp), edgeVar_self, zero_add]
    have hsu : ∑ w ∈ S, edgeVar w u = edgeVar a u + ∑ w ∈ S \ {a, u}, edgeVar w u := by
      conv_lhs => rw [← insert_pair_sdiff ha hu]
      rw [Finset.sum_insert (by simp [hau]), Finset.sum_insert (by simp), edgeVar_self, zero_add]
    have e0 : F - permPoly (swap a u) F =
        δ w₀ • ∑ w ∈ S \ {a, u}, (edgeVar a w - edgeVar u w) := by
      rw [hδ, Finset.smul_sum]
      exact Finset.sum_congr rfl fun w hw => by rw [hall w hw]
    have e1 : ∑ w ∈ S \ {a, u}, (edgeVar a w - edgeVar u w) =
        1 * (∑ w ∈ S, edgeVar w a - 1) - 1 * (∑ w ∈ S, edgeVar w u - 1) := by
      rw [hsa, hsu, edgeVar_comm u a, Finset.sum_sub_distrib,
        Finset.sum_congr rfl fun w _ => edgeVar_comm a w,
        Finset.sum_congr rfl fun w _ => edgeVar_comm u w]
      ring
    have e : F - permPoly (swap a u) F =
        δ w₀ • (1 * (∑ w ∈ S, edgeVar w a - 1) - 1 * (∑ w ∈ S, edgeVar w u - 1)) := by
      rw [e0, e1]
    rw [e]
    refine Submodule.smul_mem _ _ (Submodule.sub_mem _ ?_ ?_)
    · exact mul_sum_sub_one_mem ha (by rw [totalDegree_one])
    · exact mul_sum_sub_one_mem hu (by rw [totalDegree_one])
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hδ, hne, Finset.sum_empty]
    exact Submodule.zero_mem _

end Lemmata.MatchingSymmetricSDP
