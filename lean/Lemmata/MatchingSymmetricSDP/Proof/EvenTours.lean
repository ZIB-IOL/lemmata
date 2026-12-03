module

public import Lemmata.MatchingSymmetricSDP.Proof.Tours

@[expose] public section

/-!
# Tours of the doubled instance

Every vertex of a metric instance is replaced by two copies at distance zero. A tour `σ` of the
instance becomes the tour of the doubled instance that visits the two copies of each vertex one
after the other (Lemma 4.3 of the paper). It has the same value, any two such tours differ by an
even permutation of the vertices, and the doubled instance has the same optimum.
-/

namespace Lemmata.MatchingSymmetricSDP.Tour

open Equiv

variable {V : Type*} {n : ℕ}

theorem doubleTour_apply (σ : V ≃ Fin n) (v : V) (b : Fin 2) :
    doubleTour σ (v, b) = finProdFinEquiv (σ v, b) := rfl

theorem doubleTour_symm_apply (σ : V ≃ Fin n) (i : Fin n) (b : Fin 2) :
    (doubleTour σ).symm (finProdFinEquiv (i, b)) = (σ.symm i, b) := by
  rw [Equiv.symm_apply_eq, doubleTour_apply, Equiv.apply_symm_apply]

theorem doubleTour_injective : Function.Injective (doubleTour (V := V) (n := n)) := by
  intro σ₁ σ₂ h
  ext v
  have h1 := congrArg (fun τ : V × Fin 2 ≃ Fin (n * 2) => τ (v, 0)) h
  simp only [doubleTour_apply] at h1
  have h2 := finProdFinEquiv.injective h1
  exact congrArg Fin.val (congrArg Prod.fst h2)

/-- The position after the first copy is the second copy. -/
theorem nextPos_zero (i : Fin n) :
    nextPos (finProdFinEquiv (i, (0 : Fin 2))) = finProdFinEquiv (i, (1 : Fin 2)) := by
  apply Fin.ext
  change ((0 : Fin 2).1 + 2 * i.1 + 1) % (n * 2) = (1 : Fin 2).1 + 2 * i.1
  have hi := i.2
  rw [Nat.mod_eq_of_lt (by simp only [Fin.val_zero]; omega)]
  simp only [Fin.val_zero, Fin.val_one]
  omega

/-- The position after the second copy is the first copy at the next position. -/
theorem nextPos_one (i : Fin n) :
    nextPos (finProdFinEquiv (i, (1 : Fin 2))) = finProdFinEquiv (nextPos i, (0 : Fin 2)) := by
  apply Fin.ext
  change ((1 : Fin 2).1 + 2 * i.1 + 1) % (n * 2) = (0 : Fin 2).1 + 2 * ((i.1 + 1) % n)
  simp only [Fin.val_zero, Fin.val_one, zero_add]
  rw [show 1 + 2 * i.1 + 1 = 2 * (i.1 + 1) by ring, Nat.mul_comm n 2, Nat.mul_mod_mul_left]

/-- **Lemma 4.3 (1).** The doubled tour has the value of the tour. -/
theorem tourValue_doubleTour {d : V → V → ℝ} (hd : ∀ u, d u u = 0) (σ : V ≃ Fin n) :
    tourValue (doubleMetric d) (doubleTour σ) = tourValue d σ := by
  unfold tourValue
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_two, nextPos_zero, nextPos_one]
  simp only [doubleTour_symm_apply, doubleMetric, hd, zero_add]

/-- **Lemma 4.3 (3).** Any two doubled tours differ by an even permutation of the vertices. -/
theorem sign_doubleTour [Fintype V] [DecidableEq V] (σ₁ σ₂ : V ≃ Fin n) :
    Perm.sign ((doubleTour σ₁).trans (doubleTour σ₂).symm) = 1 := by
  have e : (doubleTour σ₁).trans (doubleTour σ₂).symm =
      Equiv.prodCongrLeft fun _ : Fin 2 => σ₁.trans σ₂.symm := by
    refine Equiv.ext fun x => ?_
    obtain ⟨v, b⟩ := x
    rw [Equiv.trans_apply, doubleTour_apply, doubleTour_symm_apply, Equiv.prodCongrLeft_apply]
    rfl
  rw [e, Perm.sign_prodCongrLeft, Fin.prod_univ_two, Int.units_mul_self]

/-- **The doubled instance has the same optimum.** -/
theorem tourOpt_doubleMetric [Fintype V] [DecidableEq V] {d : V → V → ℝ} (hd : IsMetric d)
    (n : ℕ) : tourOpt (n * 2) (doubleMetric d) = tourOpt n d := by
  by_cases hne : Nonempty (V ≃ Fin n)
  · have : Nonempty (V × Fin 2 ≃ Fin (n * 2)) := ⟨doubleTour hne.some⟩
    refine le_antisymm ?_ (le_tourOpt _ fun τ => ?_)
    · obtain ⟨σ, hσ⟩ := exists_tourValue_eq_tourOpt (n := n) d
      rw [← hσ, ← tourValue_doubleTour hd.2.1 σ]
      exact tourOpt_le _ _
    · obtain ⟨σ, hσ⟩ := exists_tourValue_le_double hd τ
      exact (tourOpt_le d σ).trans hσ
  · have h2 : IsEmpty (V × Fin 2 ≃ Fin (n * 2)) := ⟨fun τ => hne (by
      obtain ⟨σ, -⟩ := exists_tourValue_le_double hd τ
      exact ⟨σ⟩)⟩
    have := not_nonempty_iff.mp hne
    rw [tourOpt, tourOpt, Real.iInf_of_isEmpty, Real.iInf_of_isEmpty]

end Lemmata.MatchingSymmetricSDP.Tour
