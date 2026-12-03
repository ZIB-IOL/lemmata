module

public import Lemmata.AlgebraicSymmetricEF.Proof.Quadratic

@[expose] public section

/-!
# The quadratic lower bound for matroids

The independent set polytope of a matroid, given by the rank inequalities, with the group acting
on the ground set. The faces of the quadratic lower bound are the sets where the rank inequality
of a set `A j` is tight, and the points are the incidence vectors of independent sets `S j`
(Corollary 6.10 of the paper).
-/

namespace Lemmata.AlgebraicSymmetricEF.Proof

open Lemmata.ExtendedFormulations Equiv

variable {n : ℕ} {α : Type*}

/-- The incidence vector of a finite set. -/
def setVector [DecidableEq α] (S : Finset α) : α → ℝ := fun e => if e ∈ S then 1 else 0

/-- The slack of the rank inequality of the set `A`, as an affine function. -/
noncomputable def rankSlack (M : Matroid α) (A : Finset α) : (α → ℝ) →ᵃ[ℝ] ℝ :=
  AffineMap.const ℝ (α → ℝ) ((M.eRk (A : Set α)).toNat : ℝ) -
    (∑ e ∈ A, LinearMap.proj (R := ℝ) (φ := fun _ : α => ℝ) e).toAffineMap

theorem rankSlack_apply (M : Matroid α) (A : Finset α) (x : α → ℝ) :
    rankSlack M A x = ((M.eRk (A : Set α)).toNat : ℝ) - ∑ e ∈ A, x e := by
  simp [rankSlack]

theorem sum_setVector [DecidableEq α] (S A : Finset α) :
    ∑ e ∈ A, setVector S e = ((S ∩ A).card : ℝ) := by
  unfold setVector
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one,
    Finset.inter_comm, Finset.filter_mem_eq_inter]

/-- The rank of a finite set is finite. -/
theorem eRk_ne_top (M : Matroid α) (A : Finset α) : M.eRk (A : Set α) ≠ ⊤ :=
  ne_top_of_le_ne_top (by simp) (M.eRk_le_encard (A : Set α))

/-- The incidence vector of an independent set lies in the polytope. -/
theorem setVector_mem [DecidableEq α] (M : Matroid α) {S : Finset α}
    (hS : M.Indep (S : Set α)) : setVector S ∈ matroidPolytope M := by
  refine ⟨fun e => ?_, fun A => ?_⟩
  · unfold setVector
    split_ifs <;> norm_num
  · rw [sum_setVector]
    have h1 : ((S ∩ A : Finset α) : Set α).encard ≤ M.eRk (A : Set α) :=
      (hS.subset (by simp)).encard_le_eRk_of_subset (by simp)
    rw [Set.encard_coe_eq_coe_finsetCard] at h1
    have h2 := ENat.toNat_le_toNat h1 (eRk_ne_top M A)
    rw [ENat.toNat_natCast] at h2
    exact_mod_cast h2

/-- **Corollary 6.10.** The quadratic lower bound for the independent set polytope of a
matroid. -/
theorem matroid_bound [DecidableEq α] [MulAction (alternatingGroup (Fin n)) α] {F κ : Type*}
    [AddCommGroup F] [Module ℝ F] [Fintype κ] [MulAction (alternatingGroup (Fin n)) κ]
    {M : Matroid α} {L : AffineSubspace ℝ F} {s : κ → F →ᵃ[ℝ] ℝ} {π : F →ᵃ[ℝ] (α → ℝ)}
    {ρ : alternatingGroup (Fin n) →* (F ≃ᵃ[ℝ] F)} (hn : 10 ≤ n)
    (hsym : IsSymmetricExtension (alternatingGroup (Fin n)) (matroidPolytope M) L s π ρ
      (coordAction (alternatingGroup (Fin n)) α))
    (J : Finset ℕ) (hJ : ∀ j ∈ J, 1 ≤ j ∧ j < n) (H : ℕ → Subgroup (alternatingGroup (Fin n)))
    (ζ : ℕ → alternatingGroup (Fin n)) (A S : ℕ → Finset α)
    (hH : ∀ j ∈ J, HasSegmentOrbits (H j) j) (hζ : ∀ j ∈ J, IsExchange (ζ j) j)
    (hA : ∀ j ∈ J, ∀ h ∈ H j, ∀ e, h • e ∈ A j ↔ e ∈ A j)
    (hS : ∀ j ∈ J, M.Indep (S j : Set α))
    (hfull : ∀ j ∈ J, ∀ i ∈ J, ((S j ∩ A i).card : ℕ∞) = M.eRk (A i : Set α))
    (hless : ∀ j ∈ J, ((((S j).image fun e => ζ j • e) ∩ A j).card : ℕ∞) <
      M.eRk (A j : Set α)) :
    n * J.card ≤ 2 * Fintype.card κ := by
  refine quadratic_lower_bound_faces hn hsym J hJ H ζ (fun j => rankSlack M (A j))
    (fun j => setVector (S j)) hH hζ (fun j _ x hx => ?_) (fun j hj h hh x _ hx0 => ?_)
    (fun j hj => setVector_mem M (hS j hj)) (fun j hj i hi => ?_) (fun j hj => ?_)
  · rw [rankSlack_apply]
    exact sub_nonneg.mpr (hx.2 (A j))
  · rw [rankSlack_apply] at hx0 ⊢
    rw [← hx0]
    congr 1
    refine Finset.sum_nbij' (fun e => h⁻¹ • e) (fun e => h • e) (fun e he => ?_)
      (fun e he => ?_) (fun e _ => smul_inv_smul h e) (fun e _ => inv_smul_smul h e)
      (fun e _ => rfl)
    · rw [← hA j hj h hh, smul_inv_smul]
      exact he
    · exact (hA j hj h hh e).mpr he
  · rw [rankSlack_apply, sum_setVector, sub_eq_zero]
    have h1 := congrArg ENat.toNat (hfull j hj i hi)
    rw [ENat.toNat_natCast] at h1
    exact_mod_cast h1.symm
  · rw [rankSlack_apply]
    have hsum : ∑ e ∈ A j, coordAction (alternatingGroup (Fin n)) α (ζ j) (setVector (S j)) e =
        ((((S j).image fun e => ζ j • e) ∩ A j).card : ℝ) := by
      have hterm : ∀ e ∈ A j,
          coordAction (alternatingGroup (Fin n)) α (ζ j) (setVector (S j)) e =
            setVector ((S j).image fun e => ζ j • e) e := by
        intro e _
        rw [coordAction_apply]
        unfold setVector
        have hiff : (ζ j)⁻¹ • e ∈ S j ↔ e ∈ (S j).image fun e => ζ j • e := by
          rw [Finset.mem_image]
          constructor
          · intro h
            exact ⟨_, h, smul_inv_smul (ζ j) e⟩
          · rintro ⟨e', he', rfl⟩
            rw [inv_smul_smul]
            exact he'
        simp only [hiff]
      rw [Finset.sum_congr rfl hterm, sum_setVector]
    rw [hsum]
    have h1 := hless j hj
    rw [← ENat.natCast_toNat (eRk_ne_top M (A j)), Nat.cast_lt] at h1
    have h2 : ((((S j).image fun e => ζ j • e) ∩ A j).card : ℝ) <
        ((M.eRk (A j : Set α)).toNat : ℝ) := by exact_mod_cast h1
    exact (sub_pos.mpr h2).ne'

end Lemmata.AlgebraicSymmetricEF.Proof
