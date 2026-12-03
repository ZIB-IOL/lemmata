module

public import Lemmata.MatchingSymmetricSDP.Proof.TourPolynomials

@[expose] public section

/-!
# Derivations from the tour constraints: the calculus

Multiplying a derivation for the vertices `S` and the positions `T` by the variable of a cell
`(a, b)` with a new vertex and a new position gives a derivation for the larger sets (the form of
Lemma 4.9 of the paper that the proof of Theorem 4.4 uses). The permutations of the vertices act
on the polynomials, and the permutations of `S` preserve the derivations.
-/

namespace Lemmata.MatchingSymmetricSDP.Tour

open MvPolynomial Equiv

variable {U P : Type*}

/-! ### A new cell -/

/-- **Lemma 4.9, for one cell.** A derivation of degree `d` for the vertices `S` and the
positions `T`, multiplied by the variable of a cell `(a, b)` with `a ∉ S` and `b ∉ T`, is a
derivation of degree `d + 1` for `S ∪ {a}` and `T ∪ {b}`. -/
theorem mul_X_mem [DecidableEq U] [DecidableEq P] {S : Finset U} {T : Finset P} {d : ℕ} {a : U}
    {b : P} (ha : a ∉ S) (hb : b ∉ T) {F : MvPolynomial (U × P) ℝ}
    (hF : F ∈ tourDerivations S T d) :
    F * X (a, b) ∈ tourDerivations (insert a S) (insert b T) (d + 1) := by
  have hS : ∀ {x}, x ∈ S → x ∈ insert a S := fun hx => Finset.mem_insert_of_mem hx
  have hT : ∀ {x}, x ∈ T → x ∈ insert b T := fun hx => Finset.mem_insert_of_mem hx
  have haS : a ∈ insert a S := Finset.mem_insert_self _ _
  have hbT : b ∈ insert b T := Finset.mem_insert_self _ _
  have hdeg : ∀ q : MvPolynomial (U × P) ℝ, (q * X (a, b)).totalDegree ≤ q.totalDegree + 1 :=
    fun q => (totalDegree_mul q _).trans (by rw [totalDegree_X])
  induction hF using Submodule.span_induction with
  | mem f hf =>
    rcases hf with ⟨q, p, hp, hq, rfl⟩ | ⟨q, p, hp, hq, rfl⟩
    · have hp' : p ∈ tourQuad (insert a S) (insert b T) := by
        rcases hp with ⟨u, hu, i, hi, j, hj, hij, rfl⟩ | ⟨u, hu, v, hv, i, hi, huv, rfl⟩ |
          ⟨u, hu, i, hi, rfl⟩
        · exact Or.inl ⟨u, hS hu, i, hT hi, j, hT hj, hij, rfl⟩
        · exact Or.inr (Or.inl ⟨u, hS hu, v, hS hv, i, hT hi, huv, rfl⟩)
        · exact Or.inr (Or.inr ⟨u, hS hu, i, hT hi, rfl⟩)
      rw [mul_right_comm]
      refine mul_quad_mem hp' ?_
      have := hdeg q
      omega
    · rcases hp with ⟨u, hu, rfl⟩ | ⟨i, hi, rfl⟩
      · have hua : u ≠ a := fun e => ha (e ▸ hu)
        have hsum : ∑ j ∈ insert b T, (X (u, j) : MvPolynomial (U × P) ℝ) =
            X (u, b) + ∑ j ∈ T, X (u, j) := Finset.sum_insert hb
        have e : q * (∑ j ∈ T, X (u, j) - 1) * X (a, b) =
            q * X (a, b) * (∑ j ∈ insert b T, X (u, j) - 1) - q * (X (u, b) * X (a, b)) := by
          rw [hsum]
          ring
        rw [e]
        refine Submodule.sub_mem _ ?_ ?_
        · refine mul_rowSum_mem (hS hu) ?_
          have := hdeg q
          omega
        · exact mul_col_mem (hS hu) haS hbT hua (by omega)
      · have hib : i ≠ b := fun e => hb (e ▸ hi)
        have hsum : ∑ u ∈ insert a S, (X (u, i) : MvPolynomial (U × P) ℝ) =
            X (a, i) + ∑ u ∈ S, X (u, i) := Finset.sum_insert ha
        have e : q * (∑ u ∈ S, X (u, i) - 1) * X (a, b) =
            q * X (a, b) * (∑ u ∈ insert a S, X (u, i) - 1) - q * (X (a, i) * X (a, b)) := by
          rw [hsum]
          ring
        rw [e]
        refine Submodule.sub_mem _ ?_ ?_
        · refine mul_colSum_mem (hT hi) ?_
          have := hdeg q
          omega
        · exact mul_row_mem haS (hT hi) hbT hib (by omega)
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add f g _ _ hf hg => rw [add_mul]; exact Submodule.add_mem _ hf hg
  | smul c f _ hf => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hf

/-! ### The action of the permutations of the vertices -/

theorem vertexPerm_X (σ : Perm U) (u : U) (i : P) :
    vertexPerm σ (X (u, i) : MvPolynomial (U × P) ℝ) = X (σ u, i) := by
  rw [vertexPerm, rename_X]
  rfl

theorem vertexPerm_mono (σ : Perm U) (m : Multiset (U × P)) :
    vertexPerm σ (mono m) = mono (m.map (Prod.map σ id)) := by
  rw [mono, mono, map_multiset_prod, Multiset.map_map, Multiset.map_map]
  congr 1
  exact Multiset.map_congr rfl fun e _ => by
    rw [Function.comp_apply, Function.comp_apply, vertexPerm, rename_X]

/-- A permutation that fixes the vertices of all cells of a multiset fixes the product of their
variables. -/
theorem vertexPerm_mono_of_fixed (σ : Perm U) (m : Multiset (U × P))
    (h : ∀ e ∈ m, σ e.1 = e.1) : vertexPerm σ (mono m) = mono m := by
  rw [vertexPerm_mono]
  congr 1
  conv_rhs => rw [← Multiset.map_id m]
  exact Multiset.map_congr rfl fun e he => Prod.ext (h e he) rfl

theorem vertexPerm_mul (σ τ : Perm U) (F : MvPolynomial (U × P) ℝ) :
    vertexPerm (σ * τ) F = vertexPerm σ (vertexPerm τ F) := by
  rw [vertexPerm, vertexPerm, vertexPerm, rename_rename]
  rfl

theorem vertexPerm_one (F : MvPolynomial (U × P) ℝ) : vertexPerm (1 : Perm U) F = F := by
  have h : (Prod.map (1 : Perm U) id : U × P → U × P) = id := by
    funext e
    rfl
  rw [vertexPerm, h, rename_id]
  rfl

theorem totalDegree_vertexPerm_le (σ : Perm U) (F : MvPolynomial (U × P) ℝ) :
    (vertexPerm σ F).totalDegree ≤ F.totalDegree :=
  totalDegree_rename_le _ _

/-- A permutation that maps `S` into itself preserves the derivations for `S` and `T`. -/
theorem vertexPerm_mem {S : Finset U} {T : Finset P} {d : ℕ} {σ : Perm U}
    (hσ : ∀ v ∈ S, σ v ∈ S) {F : MvPolynomial (U × P) ℝ} (hF : F ∈ tourDerivations S T d) :
    vertexPerm σ F ∈ tourDerivations S T d := by
  induction hF using Submodule.span_induction with
  | mem f hf =>
    rcases hf with ⟨q, p, hp, hq, rfl⟩ | ⟨q, p, hp, hq, rfl⟩
    · rw [map_mul]
      refine mul_quad_mem ?_ ((Nat.add_le_add_right (totalDegree_vertexPerm_le σ q) 2).trans hq)
      rcases hp with ⟨u, hu, i, hi, j, hj, hij, rfl⟩ | ⟨u, hu, v, hv, i, hi, huv, rfl⟩ |
        ⟨u, hu, i, hi, rfl⟩
      · refine Or.inl ⟨σ u, hσ u hu, i, hi, j, hj, hij, ?_⟩
        rw [map_mul, vertexPerm_X, vertexPerm_X]
      · refine Or.inr (Or.inl ⟨σ u, hσ u hu, σ v, hσ v hv, i, hi,
          fun e => huv (σ.injective e), ?_⟩)
        rw [map_mul, vertexPerm_X, vertexPerm_X]
      · refine Or.inr (Or.inr ⟨σ u, hσ u hu, i, hi, ?_⟩)
        rw [map_sub, map_pow, vertexPerm_X]
    · rw [map_mul]
      refine mul_lin_mem ?_ ((Nat.add_le_add_right (totalDegree_vertexPerm_le σ q) 1).trans hq)
      rcases hp with ⟨u, hu, rfl⟩ | ⟨i, hi, rfl⟩
      · refine Or.inl ⟨σ u, hσ u hu, ?_⟩
        rw [map_sub, map_sum, map_one]
        congr 1
        exact Finset.sum_congr rfl fun j _ => vertexPerm_X σ u j
      · refine Or.inr ⟨i, hi, ?_⟩
        rw [map_sub, map_sum, map_one]
        congr 1
        rw [← sum_perm_of_mapsTo hσ fun u => (X (u, i) : MvPolynomial (U × P) ℝ)]
        exact Finset.sum_congr rfl fun u _ => vertexPerm_X σ u i
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add f g _ _ hf hg => rw [map_add]; exact Submodule.add_mem _ hf hg
  | smul c f _ hf => rw [map_smul]; exact Submodule.smul_mem _ c hf

/-- A permutation that maps `S` into itself maps the polynomials in the variables of the cells
of `S` and `T` to themselves. -/
theorem vertexPerm_mem_supported {S : Finset U} {T : Finset P} {σ : Perm U}
    (hσ : ∀ v ∈ S, σ v ∈ S) {F : MvPolynomial (U × P) ℝ}
    (hF : F ∈ supported ℝ (cellsIn S T)) : vertexPerm σ F ∈ supported ℝ (cellsIn S T) := by
  rw [mem_supported] at hF ⊢
  intro e he
  obtain ⟨e', he', rfl⟩ := mem_vars_rename _ _ he
  exact ⟨hσ _ (hF he').1, (hF he').2⟩

/-- The value of a moved polynomial at the point of a map is the value of the polynomial at the
point of the map composed with the permutation. -/
theorem eval_vertexPerm [DecidableEq P] (σ : Perm U) (π : U → P)
    (F : MvPolynomial (U × P) ℝ) :
    eval (tourPoint π) (vertexPerm σ F) = eval (tourPoint (π ∘ σ)) F := by
  rw [vertexPerm, eval_rename]
  rfl

/-! ### Symmetrization -/

section Symm

variable [DecidableEq U]

theorem tourSymm_apply (S : Finset U) (F : MvPolynomial (U × P) ℝ) :
    tourSymm S F = ∑ σ : Perm {v // v ∈ S}, vertexPerm (Perm.ofSubtype σ) F := by
  simp [tourSymm]

/-- The symmetrization does not change when the polynomial is moved by a permutation of `S`. -/
theorem tourSymm_vertexPerm (S : Finset U) (τ : Perm {v // v ∈ S})
    (F : MvPolynomial (U × P) ℝ) :
    tourSymm S (vertexPerm (Perm.ofSubtype τ) F) = tourSymm S F := by
  rw [tourSymm_apply, tourSymm_apply]
  refine Fintype.sum_equiv (Equiv.mulRight τ) _ _ fun σ => ?_
  rw [Equiv.coe_mulRight, map_mul, vertexPerm_mul]

/-- The symmetrization does not change when the polynomial is moved by a transposition of two
vertices of `S`. -/
theorem tourSymm_swap (S : Finset U) {v w : U} (hv : v ∈ S) (hw : w ∈ S)
    (F : MvPolynomial (U × P) ℝ) : tourSymm S (vertexPerm (swap v w) F) = tourSymm S F := by
  have h := tourSymm_vertexPerm S (swap ⟨v, hv⟩ ⟨w, hw⟩) F
  rwa [Perm.ofSubtype_swap_eq] at h

theorem tourSymm_mem {S : Finset U} {T : Finset P} {d : ℕ} {F : MvPolynomial (U × P) ℝ}
    (hF : F ∈ tourDerivations S T d) : tourSymm S F ∈ tourDerivations S T d := by
  rw [tourSymm_apply]
  exact Submodule.sum_mem _ fun σ _ => vertexPerm_mem (fun v hv => ofSubtype_mem σ hv) hF

end Symm

end Lemmata.MatchingSymmetricSDP.Tour
