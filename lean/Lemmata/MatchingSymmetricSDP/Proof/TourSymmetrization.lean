module

public import Lemmata.MatchingSymmetricSDP.Proof.TourDerivations

@[expose] public section

/-!
# Symmetrized tour polynomials are constant

The sum of the images of a polynomial of degree `d` under all permutations of the vertices is
congruent to a constant, by a derivation of degree `d` from the tour constraints (Corollary 4.8
of the paper). It suffices to treat a product of variables. If two of its cells share the vertex
or the position, the product reduces to a product of smaller degree or to zero. Otherwise let
`(u, i)` be one of its cells and `m'` the product of the others; the transpositions of `u` with
the vertices `w` that are not in a cell of `m'` map the product to `x_{w,i} m'`, and the sum of
these is congruent to `m'` by the constraint of the position `i`.
-/

namespace Lemmata.MatchingSymmetricSDP.Tour

open MvPolynomial Equiv

variable {U P : Type*} [DecidableEq U] [DecidableEq P]

/-- The symmetrization of a product of variables of cells of `S` and `T` is congruent to a
constant. -/
theorem tourSymm_mono_sub_const (S : Finset U) (T : Finset P) :
    ∀ (j : ℕ) (m : Multiset (U × P)), Multiset.card m = j → (∀ e ∈ m, e ∈ cellsIn S T) →
      ∃ c : ℝ, tourSymm S (mono m) - C c ∈ tourDerivations S T j := by
  intro j
  induction j with
  | zero =>
    intro m hm _
    rw [Multiset.card_eq_zero] at hm
    refine ⟨(Fintype.card (Perm {v // v ∈ S}) : ℝ), ?_⟩
    rw [hm, mono_zero, tourSymm_apply]
    simp only [map_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, map_natCast,
      sub_self]
    exact Submodule.zero_mem _
  | succ j ih =>
    intro m hm hS
    obtain ⟨e, he⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < Multiset.card m)
    obtain ⟨m', rfl⟩ := Multiset.exists_cons_of_mem he
    rw [Multiset.card_cons] at hm
    have hm' : Multiset.card m' = j := by omega
    have hS' : ∀ e' ∈ m', e' ∈ cellsIn S T := fun e' he' => hS e' (Multiset.mem_cons_of_mem he')
    obtain ⟨c', hc'⟩ := ih m' hm' hS'
    have hc'' : tourSymm S (mono m') - C c' ∈ tourDerivations S T (j + 1) :=
      derivations_mono S T (Nat.le_succ j) hc'
    obtain ⟨u, i⟩ := e
    have huS : u ∈ S := (hS _ (Multiset.mem_cons_self _ _)).1
    have hiT : i ∈ T := (hS _ (Multiset.mem_cons_self _ _)).2
    rw [mono_cons]
    by_cases hshare : ∃ e' ∈ m', e'.1 = u ∨ e'.2 = i
    · obtain ⟨e', he', hor⟩ := hshare
      obtain ⟨m'', rfl⟩ := Multiset.exists_cons_of_mem he'
      rw [Multiset.card_cons] at hm'
      have hdeg : (mono m'').totalDegree + 2 ≤ j + 1 := by
        have := totalDegree_mono_le m''
        omega
      obtain ⟨u', i'⟩ := e'
      have hu'S : u' ∈ S := (hS' _ (Multiset.mem_cons_self _ _)).1
      have hi'T : i' ∈ T := (hS' _ (Multiset.mem_cons_self _ _)).2
      by_cases hu : u' = u
      · by_cases hi : i' = i
        · -- the same cell twice
          refine ⟨c', ?_⟩
          have e1 : X (u, i) * mono ((u', i') ::ₘ m'') - mono ((u', i') ::ₘ m'') =
              mono m'' * (X (u, i) ^ 2 - X (u, i)) := by
            rw [mono_cons, hu, hi]
            ring
          have h1 : X (u, i) * mono ((u', i') ::ₘ m'') - mono ((u', i') ::ₘ m'') ∈
              tourDerivations S T (j + 1) := by
            rw [e1]
            exact mul_sq_sub_mem huS hiT hdeg
          have h2 := tourSymm_mem h1
          rw [map_sub] at h2
          have e2 : tourSymm S (X (u, i) * mono ((u', i') ::ₘ m'')) - C c' =
              (tourSymm S (X (u, i) * mono ((u', i') ::ₘ m'')) -
                tourSymm S (mono ((u', i') ::ₘ m''))) +
                (tourSymm S (mono ((u', i') ::ₘ m'')) - C c') := by ring
          rw [e2]
          exact Submodule.add_mem _ h2 hc''
        · -- one vertex at two positions
          refine ⟨0, ?_⟩
          have e1 : X (u, i) * mono ((u', i') ::ₘ m'') =
              mono m'' * (X (u, i) * X (u, i')) := by
            rw [mono_cons, hu]
            ring
          have h1 : X (u, i) * mono ((u', i') ::ₘ m'') ∈ tourDerivations S T (j + 1) := by
            rw [e1]
            exact mul_row_mem huS hiT hi'T (Ne.symm hi) hdeg
          rw [map_zero, sub_zero]
          exact tourSymm_mem h1
      · -- two vertices at one position
        have hi : i' = i := hor.resolve_left hu
        refine ⟨0, ?_⟩
        have e1 : X (u, i) * mono ((u', i') ::ₘ m'') =
            mono m'' * (X (u, i) * X (u', i)) := by
          rw [mono_cons, hi]
          ring
        have h1 : X (u, i) * mono ((u', i') ::ₘ m'') ∈ tourDerivations S T (j + 1) := by
          rw [e1]
          exact mul_col_mem huS hu'S hiT (Ne.symm hu) hdeg
        rw [map_zero, sub_zero]
        exact tourSymm_mem h1
    · -- no other cell has the vertex `u` or the position `i`
      push Not at hshare
      let Tl : Finset U := (m'.map Prod.fst).toFinset
      have hTl : ∀ x, x ∈ Tl ↔ ∃ e' ∈ m', e'.1 = x := by
        intro x
        simp only [Tl, Multiset.mem_toFinset, Multiset.mem_map]
      have huTl : u ∉ Tl := fun h => by
        obtain ⟨e', he', hx⟩ := (hTl u).mp h
        exact (hshare e' he').1 hx
      set R : Finset U := S \ Tl with hR
      have huR : u ∈ R := Finset.mem_sdiff.mpr ⟨huS, huTl⟩
      -- the transposition of `u` and `w` moves the product to `x_{w,i} m'`
      have hswap : ∀ w ∈ R, vertexPerm (swap u w) (X (u, i) * mono m') =
          X (w, i) * mono m' := by
        intro w hw
        have hwTl : w ∉ Tl := (Finset.mem_sdiff.mp hw).2
        rw [map_mul, vertexPerm_X, swap_apply_left, vertexPerm_mono_of_fixed]
        intro e' he'
        have hxT : e'.1 ∈ Tl := (hTl _).mpr ⟨e', he', rfl⟩
        exact swap_apply_of_ne_of_ne (fun h => huTl (h ▸ hxT)) (fun h => hwTl (h ▸ hxT))
      -- the sum over `R` is congruent to `m'`
      have hsum : ∑ w ∈ R, X (w, i) * mono m' - mono m' ∈ tourDerivations S T (j + 1) := by
        have hdeg' : (mono m').totalDegree + 1 ≤ j + 1 := by
          have := totalDegree_mono_le m'
          omega
        have h1 : mono m' * (∑ w ∈ S, X (w, i) - 1) ∈ tourDerivations S T (j + 1) :=
          mul_colSum_mem hiT hdeg'
        have h2 : ∀ w ∈ S \ R, mono m' * X (w, i) ∈ tourDerivations S T (j + 1) := by
          intro w hw
          rw [Finset.mem_sdiff, hR, Finset.mem_sdiff, not_and, not_not] at hw
          obtain ⟨e', he', hwe'⟩ := (hTl w).mp (hw.2 hw.1)
          obtain ⟨m'', rfl⟩ := Multiset.exists_cons_of_mem he'
          obtain ⟨w', i'⟩ := e'
          have hw' : w' = w := hwe'
          have hi' : i' ≠ i := (hshare _ (Multiset.mem_cons_self _ _)).2
          have hi'T : i' ∈ T := (hS' _ (Multiset.mem_cons_self _ _)).2
          have e1 : mono ((w', i') ::ₘ m'') * X (w, i) =
              mono m'' * (X (w, i') * X (w, i)) := by
            rw [mono_cons, hw']
            ring
          rw [e1]
          refine mul_row_mem hw.1 hi'T hiT hi' ?_
          rw [Multiset.card_cons] at hm'
          have := totalDegree_mono_le m''
          omega
        have e3 : ∑ w ∈ R, X (w, i) * mono m' - mono m' =
            mono m' * (∑ w ∈ S, X (w, i) - 1) - ∑ w ∈ S \ R, mono m' * X (w, i) := by
          have hsplit : ∑ w ∈ S, (X (w, i) : MvPolynomial (U × P) ℝ) =
              ∑ w ∈ S \ R, X (w, i) + ∑ w ∈ R, X (w, i) :=
            (Finset.sum_sdiff (Finset.sdiff_subset : R ⊆ S)).symm
          rw [hsplit, ← Finset.mul_sum, ← Finset.sum_mul]
          ring
        rw [e3]
        exact Submodule.sub_mem _ h1 (Submodule.sum_mem _ h2)
      have hsymm := tourSymm_mem hsum
      rw [map_sub, map_sum] at hsymm
      have hterm : ∀ w ∈ R, tourSymm S (X (w, i) * mono m') =
          tourSymm S (X (u, i) * mono m') := by
        intro w hw
        rw [← hswap w hw, tourSymm_swap S huS (Finset.mem_sdiff.mp hw).1]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const] at hsymm
      have hcard : (R.card : ℝ) ≠ 0 := by
        exact_mod_cast (Finset.card_pos.mpr ⟨u, huR⟩).ne'
      refine ⟨c' / R.card, ?_⟩
      have hadd := Submodule.add_mem _ hsymm hc''
      have e4 : tourSymm S (X (u, i) * mono m') - C (c' / R.card) =
          (R.card : ℝ)⁻¹ • (R.card • tourSymm S (X (u, i) * mono m') - tourSymm S (mono m') +
            (tourSymm S (mono m') - C c')) := by
        rw [sub_add_sub_cancel, smul_sub, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
          inv_mul_cancel₀ hcard, one_smul, smul_eq_C_mul, ← C_mul, inv_mul_eq_div]
      rw [e4]
      exact Submodule.smul_mem _ _ hadd

/-- **Corollary 4.8.** The symmetrization of a polynomial of degree at most `d` in the variables
of the cells of `S` and `T` is congruent to a constant, by a derivation of degree `d`. -/
theorem tourSymm_sub_const_mem (S : Finset U) (T : Finset P) (d : ℕ)
    {G : MvPolynomial (U × P) ℝ} (hG : G ∈ supported ℝ (cellsIn S T))
    (hd : G.totalDegree ≤ d) : ∃ c : ℝ, tourSymm S G - C c ∈ tourDerivations S T d := by
  let A : Submodule ℝ (MvPolynomial (U × P) ℝ) :=
    { carrier := {G | ∃ c : ℝ, tourSymm S G - C c ∈ tourDerivations S T d}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := by
        rintro F G ⟨c₁, h₁⟩ ⟨c₂, h₂⟩
        refine ⟨c₁ + c₂, ?_⟩
        have e : tourSymm S (F + G) - C (c₁ + c₂) =
            (tourSymm S F - C c₁) + (tourSymm S G - C c₂) := by
          rw [map_add, map_add]
          ring
        rw [e]
        exact Submodule.add_mem _ h₁ h₂
      smul_mem' := by
        rintro a F ⟨c, h⟩
        refine ⟨a * c, ?_⟩
        have e : tourSymm S (a • F) - C (a * c) = a • (tourSymm S F - C c) := by
          rw [map_smul, smul_sub, C_mul, smul_eq_C_mul (a := a) (p := C c)]
        rw [e]
        exact Submodule.smul_mem _ a h }
  refine mem_of_mono_mem A (cellsIn S T) d (fun m hm hS => ?_) hG hd
  obtain ⟨c, hc⟩ := tourSymm_mono_sub_const S T _ m rfl hS
  exact ⟨c, derivations_mono S T hm hc⟩

end Lemmata.MatchingSymmetricSDP.Tour
