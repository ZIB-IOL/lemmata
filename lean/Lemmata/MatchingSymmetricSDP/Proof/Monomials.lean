module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.Supported
public import Mathlib.Algebra.MvPolynomial.Variables
public import Mathlib.Algebra.MvPolynomial.Monad
public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.Basic.Real.Basic
public import Mathlib.GroupTheory.Perm.Support
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

/-!
# Products of variables, substitutions and permutations of a finite set

General facts used for the matching polynomials and for the tour polynomials. They are about real
polynomials in variables indexed by an arbitrary type: a monomial is a constant times the product
of the variables of a multiset, so a statement that is linear in the polynomial can be checked on
these products; a substitution of polynomials of degree at most one for the variables does not
increase the degree; and the value of a polynomial depends only on the variables that occur in
it. The last section has three facts about permutations that map a finite set into itself.
-/

namespace Lemmata.MatchingSymmetricSDP

open MvPolynomial

variable {ι : Type*}

/-- The product of the variables of a multiset of indices. -/
noncomputable def mono (m : Multiset ι) : MvPolynomial ι ℝ := (m.map X).prod

theorem mono_zero : mono (0 : Multiset ι) = 1 := by
  simp [mono]

theorem mono_cons (e : ι) (m : Multiset ι) : mono (e ::ₘ m) = X e * mono m := by
  simp [mono]

theorem totalDegree_mono_le (m : Multiset ι) : (mono m).totalDegree ≤ Multiset.card m := by
  refine (totalDegree_multiset_prod _).trans ?_
  rw [Multiset.map_map]
  have h : (m.map (totalDegree ∘ (X : ι → MvPolynomial ι ℝ))) = m.map fun _ => 1 :=
    Multiset.map_congr rfl fun e _ => totalDegree_X e
  rw [h, Multiset.map_const', Multiset.sum_replicate, smul_eq_mul, mul_one]

/-- A product of variables of a set `T` is a polynomial in the variables of `T`. -/
theorem mono_mem_supported {T : Set ι} {m : Multiset ι} (h : ∀ e ∈ m, e ∈ T) :
    mono m ∈ supported ℝ T := by
  rw [mono]
  refine Subalgebra.multiset_prod_mem _ fun p hp => ?_
  obtain ⟨e, he, rfl⟩ := Multiset.mem_map.mp hp
  exact X_mem_supported.mpr (h e he)

/-- A monomial is a constant times the product of the variables of a multiset. -/
theorem monomial_eq_mono (s : ι →₀ ℕ) (a : ℝ) :
    monomial s a = a • mono (Finsupp.toMultiset s) := by
  rw [monomial_eq, mono, Finsupp.toMultiset_map, Finsupp.prod_toMultiset,
    Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
    smul_eq_C_mul]

/-- **Checking on monomials.** A subspace of polynomials that contains the products of the
variables of all multisets of at most `d` indices from a set `T` contains every polynomial of
degree at most `d` in the variables of `T`. -/
theorem mem_of_mono_mem (A : Submodule ℝ (MvPolynomial ι ℝ)) (T : Set ι) (d : ℕ)
    (h : ∀ m : Multiset ι, Multiset.card m ≤ d → (∀ e ∈ m, e ∈ T) → mono m ∈ A)
    {G : MvPolynomial ι ℝ} (hG : G ∈ supported ℝ T) (hd : G.totalDegree ≤ d) : G ∈ A := by
  rw [as_sum G]
  refine Submodule.sum_mem _ fun s hs => ?_
  rw [monomial_eq_mono]
  refine Submodule.smul_mem _ _ (h _ ?_ fun e he => ?_)
  · rw [Finsupp.card_toMultiset]
    exact (le_totalDegree hs).trans hd
  · rw [Finsupp.mem_toMultiset] at he
    exact (mem_supported.mp hG) ((mem_vars_iff_mem_support e).mpr ⟨s, hs, he⟩)

/-- The value of a polynomial depends only on the variables in which it is supported. -/
theorem eval_congr_of_supported {T : Set ι} {f g : ι → ℝ} {p : MvPolynomial ι ℝ}
    (hp : p ∈ supported ℝ T) (h : ∀ e ∈ T, f e = g e) : eval f p = eval g p :=
  eval₂Hom_congr' rfl (fun e he _ => h e (mem_supported.mp hp he)) rfl

section Substitution

variable {τ : Type*} (f : ι → MvPolynomial τ ℝ)

theorem aeval_mono (m : Multiset ι) : aeval f (mono m) = (m.map f).prod := by
  rw [mono, map_multiset_prod, Multiset.map_map]
  congr 1
  exact Multiset.map_congr rfl fun e _ => aeval_X f e

theorem totalDegree_aeval_mono_le (hf : ∀ e, (f e).totalDegree ≤ 1) (m : Multiset ι) :
    (aeval f (mono m)).totalDegree ≤ Multiset.card m := by
  rw [aeval_mono]
  refine (totalDegree_multiset_prod _).trans ?_
  rw [Multiset.map_map]
  calc (m.map (totalDegree ∘ f)).sum ≤ (m.map fun _ => 1).sum :=
        Multiset.sum_map_le_sum_map _ _ fun e _ => hf e
    _ = Multiset.card m := by simp

/-- A substitution of polynomials of degree at most one does not increase the degree. -/
theorem totalDegree_aeval_le (hf : ∀ e, (f e).totalDegree ≤ 1) (F : MvPolynomial ι ℝ) :
    (aeval f F).totalDegree ≤ F.totalDegree := by
  conv_lhs => rw [as_sum F]
  rw [map_sum]
  refine totalDegree_finsetSum_le fun s hs => ?_
  rw [monomial_eq_mono, map_smul]
  refine (totalDegree_smul_le _ _).trans ((totalDegree_aeval_mono_le f hf _).trans ?_)
  rw [Finsupp.card_toMultiset]
  exact le_totalDegree hs

/-- A substitution maps the polynomials in the variables of `T` into a subalgebra that contains
the images of these variables. -/
theorem aeval_mem_of_supported {B : Subalgebra ℝ (MvPolynomial τ ℝ)} {T : Set ι}
    (hf : ∀ e ∈ T, f e ∈ B) {F : MvPolynomial ι ℝ} (hF : F ∈ supported ℝ T) :
    aeval f F ∈ B := by
  refine mem_of_mono_mem (B.toSubmodule.comap (aeval f).toLinearMap) T F.totalDegree
    (fun m _ hm => ?_) hF le_rfl
  change aeval f (mono m) ∈ B
  rw [aeval_mono]
  refine B.multiset_prod_mem fun p hp => ?_
  obtain ⟨e, he, rfl⟩ := Multiset.mem_map.mp hp
  exact hf e (hm e he)

end Substitution

/-! ### Permutations of a finite set -/

section Permutations

open Equiv

variable {V : Type*}

/-- A permutation that maps `S` into itself permutes the sum over `S`. -/
theorem sum_perm_of_mapsTo {S : Finset V} {σ : Perm V} (hσ : ∀ v ∈ S, σ v ∈ S)
    {M : Type*} [AddCommMonoid M] (g : V → M) : ∑ u ∈ S, g (σ u) = ∑ u ∈ S, g u := by
  have hS : S.map σ.toEmbedding = S := by
    refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) (by rw [Finset.card_map])
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hx
    exact hσ u hu
  conv_rhs => rw [← hS, Finset.sum_map]
  rfl

variable [DecidableEq V]

theorem ofSubtype_mem {S : Finset V} (σ : Perm {v // v ∈ S}) {v : V} (hv : v ∈ S) :
    Perm.ofSubtype σ v ∈ S := by
  rw [Perm.ofSubtype_apply_of_mem σ hv]
  exact (σ ⟨v, hv⟩).2

theorem swap_mem {S : Finset V} {a u : V} (ha : a ∈ S) (hu : u ∈ S) {v : V} (hv : v ∈ S) :
    swap a u v ∈ S := by
  by_cases h1 : v = a
  · rw [h1, swap_apply_left]
    exact hu
  · by_cases h2 : v = u
    · rw [h2, swap_apply_right]
      exact ha
    · rwa [swap_apply_of_ne_of_ne h1 h2]

end Permutations

end Lemmata.MatchingSymmetricSDP
