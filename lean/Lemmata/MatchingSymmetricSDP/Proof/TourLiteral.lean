module

public import Lemmata.MatchingSymmetricSDP.Proof.TourPolynomials
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

@[expose] public section

/-!
# The degree of a term of a derivation from the tour constraints

The paper counts the degree of a term `q p` of a derivation as the degree of the product. Here it
is counted as the degree of `q` plus the degree two or one of the type of the constraint `p`. For
sets of vertices and positions of the same size the two counts give the same derivations: the
polynomial ring has no zero divisors, and a tour constraint has exactly the degree of its type.
-/

namespace Lemmata.MatchingSymmetricSDP.Tour

open MvPolynomial

variable {U P : Type*}

/-- A polynomial with two different values has degree at least one. -/
theorem one_le_totalDegree_of_eval_ne {ι : Type*} {p : MvPolynomial ι ℝ} {f g : ι → ℝ}
    (h : eval f p ≠ eval g p) : 1 ≤ p.totalDegree := by
  by_contra h0
  have h1 : p.totalDegree = 0 := by omega
  rw [totalDegree_eq_zero_iff_eq_C] at h1
  apply h
  rw [h1, eval_C, eval_C]

theorem totalDegree_quad_le {S : Finset U} {T : Finset P} {p : MvPolynomial (U × P) ℝ}
    (hp : p ∈ tourQuad S T) : p.totalDegree ≤ 2 := by
  rcases hp with ⟨u, -, i, -, j, -, -, rfl⟩ | ⟨u, -, v, -, i, -, -, rfl⟩ | ⟨u, -, i, -, rfl⟩
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X, totalDegree_X]
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X, totalDegree_X]
  · refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · refine (totalDegree_pow _ _).trans ?_
      rw [totalDegree_X]
    · rw [totalDegree_X]
      exact Nat.le_succ 1

theorem totalDegree_lin_le {S : Finset U} {T : Finset P} {p : MvPolynomial (U × P) ℝ}
    (hp : p ∈ tourLin S T) : p.totalDegree ≤ 1 := by
  rcases hp with ⟨u, -, rfl⟩ | ⟨i, -, rfl⟩
  · refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · exact totalDegree_finsetSum_le fun i _ => (totalDegree_X _).le
    · rw [totalDegree_one]
      exact Nat.zero_le 1
  · refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · exact totalDegree_finsetSum_le fun u _ => (totalDegree_X _).le
    · rw [totalDegree_one]
      exact Nat.zero_le 1

/-- A tour constraint of degree two has degree two. -/
theorem two_le_totalDegree_quad {S : Finset U} {T : Finset P} {p : MvPolynomial (U × P) ℝ}
    (hp : p ∈ tourQuad S T) : 2 ≤ p.totalDegree := by
  rcases hp with ⟨u, -, i, -, j, -, -, rfl⟩ | ⟨u, -, v, -, i, -, -, rfl⟩ | ⟨u, -, i, -, rfl⟩
  · rw [totalDegree_mul_of_isDomain (X_ne_zero _) (X_ne_zero _), totalDegree_X, totalDegree_X]
  · rw [totalDegree_mul_of_isDomain (X_ne_zero _) (X_ne_zero _), totalDegree_X, totalDegree_X]
  · have hne : eval (fun _ => (0 : ℝ)) (X (u, i) - 1 : MvPolynomial (U × P) ℝ) ≠
        eval (fun _ => (1 : ℝ)) (X (u, i) - 1 : MvPolynomial (U × P) ℝ) := by
      simp
    have h1 := one_le_totalDegree_of_eval_ne hne
    have h2 : (X (u, i) - 1 : MvPolynomial (U × P) ℝ) ≠ 0 := fun h => by
      rw [h, totalDegree_zero] at h1
      omega
    have e1 : (X (u, i) ^ 2 - X (u, i) : MvPolynomial (U × P) ℝ) =
        X (u, i) * (X (u, i) - 1) := by ring
    rw [e1, totalDegree_mul_of_isDomain (X_ne_zero _) h2, totalDegree_X]
    omega

/-- A sum of variables over a nonempty set, minus one, has degree one. -/
theorem one_le_totalDegree_sum_sub_one {ι κ : Type*} {A : Finset κ} (hA : A.Nonempty)
    (c : κ → ι) : 1 ≤ (∑ k ∈ A, X (c k) - 1 : MvPolynomial ι ℝ).totalDegree := by
  obtain ⟨k₀, hk₀⟩ := hA
  refine one_le_totalDegree_of_eval_ne (f := fun _ => (0 : ℝ)) (g := fun _ => (1 : ℝ)) ?_
  have h0 : eval (fun _ : ι => (0 : ℝ)) (∑ k ∈ A, X (c k) - 1 : MvPolynomial ι ℝ) = -1 := by
    simp
  have h1 : (0 : ℝ) ≤ eval (fun _ : ι => (1 : ℝ)) (∑ k ∈ A, X (c k) - 1 : MvPolynomial ι ℝ) := by
    have hpos : (1 : ℝ) ≤ A.card := by exact_mod_cast Finset.card_pos.mpr ⟨k₀, hk₀⟩
    simpa using hpos
  rw [h0]
  intro h
  rw [← h] at h1
  linarith

/-- A tour constraint of degree one of sets of the same size has degree one. -/
theorem one_le_totalDegree_lin {S : Finset U} {T : Finset P} (hST : S.card = T.card)
    {p : MvPolynomial (U × P) ℝ} (hp : p ∈ tourLin S T) : 1 ≤ p.totalDegree := by
  rcases hp with ⟨u, hu, rfl⟩ | ⟨i, hi, rfl⟩
  · have hT : T.Nonempty := Finset.card_pos.mp (hST ▸ Finset.card_pos.mpr ⟨u, hu⟩)
    exact one_le_totalDegree_sum_sub_one hT fun i => (u, i)
  · have hS : S.Nonempty := Finset.card_pos.mp (hST.symm ▸ Finset.card_pos.mpr ⟨i, hi⟩)
    exact one_le_totalDegree_sum_sub_one hS fun u => (u, i)

/-- **The two ways to count the degree agree.** For sets of vertices and positions of the same
size, the derivations of degree `d` are the combinations of the products `q p` of a polynomial
`q` and a tour constraint `p` with `deg (q p) ≤ d`. -/
theorem derivations_eq_span_mul {S : Finset U} {T : Finset P} (hST : S.card = T.card) (d : ℕ) :
    tourDerivations S T d = Submodule.span ℝ {f | ∃ q p,
      (p ∈ tourQuad S T ∨ p ∈ tourLin S T) ∧ (q * p).totalDegree ≤ d ∧ f = q * p} := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro f (⟨q, p, hp, hq, rfl⟩ | ⟨q, p, hp, hq, rfl⟩)
    · refine Submodule.subset_span ⟨q, p, Or.inl hp, ?_, rfl⟩
      have h1 := totalDegree_quad_le hp
      have := totalDegree_mul q p
      omega
    · refine Submodule.subset_span ⟨q, p, Or.inr hp, ?_, rfl⟩
      have h1 := totalDegree_lin_le hp
      have := totalDegree_mul q p
      omega
  · rintro f ⟨q, p, hp, hd, rfl⟩
    by_cases hq0 : q = 0
    · rw [hq0, zero_mul]
      exact Submodule.zero_mem _
    by_cases hp0 : p = 0
    · rw [hp0, mul_zero]
      exact Submodule.zero_mem _
    rw [totalDegree_mul_of_isDomain hq0 hp0] at hd
    rcases hp with hp | hp
    · have := two_le_totalDegree_quad hp
      exact mul_quad_mem hp (by omega)
    · have := one_le_totalDegree_lin hST hp
      exact mul_lin_mem hp (by omega)

end Lemmata.MatchingSymmetricSDP.Tour
