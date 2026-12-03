module

public import Lemmata.MatchingSymmetricSDP.Defs
public import Lemmata.MatchingSymmetricSDP.Proof.Monomials
public import Mathlib.Data.Set.Function

@[expose] public section

/-!
# The tour polynomials: variables and derivations

The value of a variable at the point of a map from vertices to positions, and the first rules for
derivations of bounded degree from the tour constraints: they form an increasing family of
subspaces, a derivation times a polynomial is a derivation of the sum of the degrees, and
derivations vanish at the tours.
-/

namespace Lemmata.MatchingSymmetricSDP.Tour

open MvPolynomial

variable {U P : Type*}

/-! ### The variables -/

theorem eval_var [DecidableEq P] (π : U → P) (u : U) (i : P) :
    eval (tourPoint π) (X (u, i)) = if π u = i then 1 else 0 := by
  rw [MvPolynomial.eval_X]
  rfl

theorem mem_cellsIn {S : Finset U} {T : Finset P} {u : U} {i : P} :
    (u, i) ∈ cellsIn S T ↔ u ∈ S ∧ i ∈ T :=
  Iff.rfl

theorem cellsIn_mono {S S' : Finset U} {T T' : Finset P} (hS : S ⊆ S') (hT : T ⊆ T') :
    cellsIn S T ⊆ cellsIn S' T' :=
  fun _ he => ⟨hS he.1, hT he.2⟩

/-! ### Derivations -/

theorem derivations_mono (S : Finset U) (T : Finset P) {d d' : ℕ} (h : d ≤ d') :
    tourDerivations S T d ≤ tourDerivations S T d' := by
  refine Submodule.span_mono (Set.union_subset_union ?_ ?_)
  · rintro f ⟨q, p, hp, hq, rfl⟩
    exact ⟨q, p, hp, hq.trans h, rfl⟩
  · rintro f ⟨q, p, hp, hq, rfl⟩
    exact ⟨q, p, hp, hq.trans h, rfl⟩

theorem mul_quad_mem {S : Finset U} {T : Finset P} {d : ℕ} {q p : MvPolynomial (U × P) ℝ}
    (hp : p ∈ tourQuad S T) (hq : q.totalDegree + 2 ≤ d) : q * p ∈ tourDerivations S T d :=
  Submodule.subset_span (Or.inl ⟨q, p, hp, hq, rfl⟩)

theorem mul_lin_mem {S : Finset U} {T : Finset P} {d : ℕ} {q p : MvPolynomial (U × P) ℝ}
    (hp : p ∈ tourLin S T) (hq : q.totalDegree + 1 ≤ d) : q * p ∈ tourDerivations S T d :=
  Submodule.subset_span (Or.inr ⟨q, p, hp, hq, rfl⟩)

/-- A polynomial of degree at most `e` times a derivation of degree `d` is a derivation of degree
`e + d`. -/
theorem mul_mem {S : Finset U} {T : Finset P} {d e : ℕ} {F q : MvPolynomial (U × P) ℝ}
    (hF : F ∈ tourDerivations S T d) (hq : q.totalDegree ≤ e) :
    q * F ∈ tourDerivations S T (e + d) := by
  induction hF using Submodule.span_induction with
  | mem f hf =>
    rcases hf with ⟨q', p, hp, hq', rfl⟩ | ⟨q', p, hp, hq', rfl⟩
    · rw [← mul_assoc]
      refine mul_quad_mem hp ?_
      have := totalDegree_mul q q'
      omega
    · rw [← mul_assoc]
      refine mul_lin_mem hp ?_
      have := totalDegree_mul q q'
      omega
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | add f g _ _ hf hg => rw [mul_add]; exact Submodule.add_mem _ hf hg
  | smul a f _ hf => rw [mul_smul_comm]; exact Submodule.smul_mem _ a hf

theorem mul_mem' {S : Finset U} {T : Finset P} {d e : ℕ} {F q : MvPolynomial (U × P) ℝ}
    (hF : F ∈ tourDerivations S T d) (hq : q.totalDegree ≤ e) :
    F * q ∈ tourDerivations S T (d + e) := by
  rw [mul_comm, add_comm]
  exact mul_mem hF hq

section Generators

variable {S : Finset U} {T : Finset P} {d : ℕ} {q : MvPolynomial (U × P) ℝ}

/-- One vertex at two positions: `q * x_{u,i} * x_{u,j}` is a derivation. -/
theorem mul_row_mem {u : U} {i j : P} (hu : u ∈ S) (hi : i ∈ T) (hj : j ∈ T) (hij : i ≠ j)
    (hq : q.totalDegree + 2 ≤ d) : q * (X (u, i) * X (u, j)) ∈ tourDerivations S T d :=
  mul_quad_mem (Or.inl ⟨u, hu, i, hi, j, hj, hij, rfl⟩) hq

/-- Two vertices at one position: `q * x_{u,i} * x_{v,i}` is a derivation. -/
theorem mul_col_mem {u v : U} {i : P} (hu : u ∈ S) (hv : v ∈ S) (hi : i ∈ T) (huv : u ≠ v)
    (hq : q.totalDegree + 2 ≤ d) : q * (X (u, i) * X (v, i)) ∈ tourDerivations S T d :=
  mul_quad_mem (Or.inr (Or.inl ⟨u, hu, v, hv, i, hi, huv, rfl⟩)) hq

/-- The square of a variable: `q * (x_{u,i}² - x_{u,i})` is a derivation. -/
theorem mul_sq_sub_mem {u : U} {i : P} (hu : u ∈ S) (hi : i ∈ T)
    (hq : q.totalDegree + 2 ≤ d) : q * (X (u, i) ^ 2 - X (u, i)) ∈ tourDerivations S T d :=
  mul_quad_mem (Or.inr (Or.inr ⟨u, hu, i, hi, rfl⟩)) hq

/-- The constraint of a vertex: `q * (∑_i x_{u,i} - 1)` is a derivation. -/
theorem mul_rowSum_mem {u : U} (hu : u ∈ S) (hq : q.totalDegree + 1 ≤ d) :
    q * (∑ i ∈ T, X (u, i) - 1) ∈ tourDerivations S T d :=
  mul_lin_mem (Or.inl ⟨u, hu, rfl⟩) hq

/-- The constraint of a position: `q * (∑_u x_{u,i} - 1)` is a derivation. -/
theorem mul_colSum_mem {i : P} (hi : i ∈ T) (hq : q.totalDegree + 1 ≤ d) :
    q * (∑ u ∈ S, X (u, i) - 1) ∈ tourDerivations S T d :=
  mul_lin_mem (Or.inr ⟨i, hi, rfl⟩) hq

end Generators

/-! ### Derivations vanish at tours -/

variable [DecidableEq P]

theorem eval_quad {S : Finset U} {T : Finset P} {π : U → P} (hπ : Set.BijOn π S T)
    {p : MvPolynomial (U × P) ℝ} (hp : p ∈ tourQuad S T) : eval (tourPoint π) p = 0 := by
  rcases hp with ⟨u, _, i, _, j, _, hij, rfl⟩ | ⟨u, hu, v, hv, i, _, huv, rfl⟩ | ⟨u, _, i, _, rfl⟩
  · rw [map_mul, eval_var, eval_var]
    by_cases h : π u = i
    · have h' : π u ≠ j := fun e => hij (h.symm.trans e)
      simp [h']
    · simp [h]
  · rw [map_mul, eval_var, eval_var]
    by_cases h : π u = i
    · have h' : π v ≠ i := fun e => huv (hπ.injOn hu hv (h.trans e.symm))
      simp [h']
    · simp [h]
  · rw [map_sub, map_pow, eval_var]
    by_cases h : π u = i <;> simp [h]

theorem eval_lin {S : Finset U} {T : Finset P} {π : U → P} (hπ : Set.BijOn π S T)
    {p : MvPolynomial (U × P) ℝ} (hp : p ∈ tourLin S T) : eval (tourPoint π) p = 0 := by
  rcases hp with ⟨u, hu, rfl⟩ | ⟨i, hi, rfl⟩
  · have hmem : π u ∈ T := hπ.mapsTo hu
    rw [map_sub, map_sum, map_one, sub_eq_zero, Finset.sum_congr rfl fun i _ => eval_var π u i,
      Finset.sum_ite_eq, ite_eq_left hmem]
  · rw [map_sub, map_sum, map_one, sub_eq_zero]
    obtain ⟨u₀, hu₀, hu₀i⟩ := hπ.surjOn hi
    rw [Finset.sum_eq_single u₀]
    · rw [eval_var, ite_eq_left hu₀i]
    · intro u hu hne
      rw [eval_var, ite_eq_right]
      exact fun e => hne (hπ.injOn hu hu₀ (e.trans hu₀i.symm))
    · intro h
      exact absurd hu₀ h

/-- **Derivations vanish at the tours.** -/
theorem eval_of_mem {S : Finset U} {T : Finset P} {d : ℕ} {π : U → P}
    (hπ : Set.BijOn π S T) {F : MvPolynomial (U × P) ℝ} (hF : F ∈ tourDerivations S T d) :
    eval (tourPoint π) F = 0 := by
  induction hF using Submodule.span_induction with
  | mem f hf =>
    rcases hf with ⟨q, p, hp, -, rfl⟩ | ⟨q, p, hp, -, rfl⟩
    · rw [map_mul, eval_quad hπ hp, mul_zero]
    · rw [map_mul, eval_lin hπ hp, mul_zero]
  | zero => exact map_zero _
  | add f g _ _ hf hg => rw [map_add, hf, hg, add_zero]
  | smul a f _ hf => rw [smul_eq_C_mul, map_mul, hf, mul_zero]

end Lemmata.MatchingSymmetricSDP.Tour
