module

public import Lemmata.GF128Rank.Slices
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Basis.VectorSpace

@[expose] public section

namespace Lemmata.GF128Rank

open Finset Submodule

/-- The active product positions at a first-input message. -/
def active {r : ℕ} {V : Type*} [AddCommGroup V] [Module F₂ V]
    (a : Fin r → V →ₗ[F₂] F₂) (x : V) : Finset (Fin r) :=
  univ.filter (fun i => a i x ≠ 0)

/-- Every nonzero multiplication slice is surjective, so it activates at least
seven terms of any bilinear algorithm. -/
theorem seven_le_active {r : ℕ} {V : Type*} [AddCommGroup V] [Module F₂ V]
    (a : Fin r → V →ₗ[F₂] F₂) (b : Fin r → GF128 →ₗ[F₂] F₂) (c : Fin r → GF128)
    {x : V} {u : GF128} (hu : u ≠ 0)
    (h : ∀ y, u * y = ∑ i, (a i x * b i y) • c i) : 7 ≤ (active a x).card := by
  let C : active a x → GF128 := fun i => c i.val
  have ht : span F₂ (Set.range C) = ⊤ := by
    apply eq_top_iff.mpr
    intro z _
    let y := u⁻¹ * z
    have hz : u * y = z := by simp [y, hu]
    rw [← hz, h]
    rw [← sum_filter_of_ne (p := fun i => a i x ≠ 0)]
    · apply sum_mem
      intro i hi
      apply smul_mem
      exact subset_span ⟨⟨i, hi⟩, rfl⟩
    · intro i _ hne
      by_contra! hzero
      simp [hzero] at hne
  simpa [C, finrank_GF128, Fintype.card_coe] using finrank_le_of_span_eq_top ht

private theorem nonzero_eval_card {V : Type*} [AddCommGroup V] [Module F₂ V] [Fintype V]
    (f : V →ₗ[F₂] F₂) (hf : f ≠ 0) :
    (univ.filter (fun x => f x ≠ 0)).card * 2 = Fintype.card V := by
  classical
  have hsome : ∃ v, f v ≠ 0 := by
    by_contra! h
    exact hf (LinearMap.ext (by simpa using h))
  obtain ⟨v, hv⟩ := hsome
  have hv1 := (eq_zero_or_one _).resolve_left hv
  have hvv : v + v = 0 := by
    simp only [← two_smul F₂, (CharTwo.two_eq_zero (R := F₂)), zero_smul]
  have hcard : (univ.filter (fun x => f x ≠ 0)).card =
      (univ.filter (fun x => f x = 0)).card := by
    apply card_bij' (fun x _ => x + v) (fun x _ => x + v)
    · intro x hx
      simp only [mem_filter, mem_univ, true_and] at hx ⊢
      rw [map_add, hv1, (eq_zero_or_one _).resolve_left hx, CharTwo.add_self_eq_zero]
    · intro x hx
      simp only [mem_filter, mem_univ, true_and] at hx ⊢
      simp [hx, hv1]
    · intro x _
      simp [add_assoc, hvv]
    · intro x _
      simp [add_assoc, hvv]
  have htotal := card_filter_add_card_filter_not
    (s := (univ : Finset V)) (fun x => f x = 0)
  rw [← hcard] at htotal
  simpa [Nat.mul_two, add_comm] using htotal

noncomputable def supportOfForms {r : ℕ} {V : Type*} [AddCommGroup V] [Module F₂ V]
    (a : Fin r → V →ₗ[F₂] F₂) : Finset (Fin r) := by
  classical
  exact univ.filter (fun i => a i ≠ 0)

/-- The positions whose first forms are nonzero on the image of a message embedding. -/
noncomputable def restrictionSupport {r d : ℕ} (a : Fin r → GF128 →ₗ[F₂] F₂)
    (e : (Fin d → F₂) →ₗ[F₂] GF128) : Finset (Fin r) :=
  supportOfForms (fun i => (a i).comp e)

/-- The nonzero slices contribute seven each to the rank sum. Each surviving
term contributes once for each nonzero evaluation of a nonzero linear form. -/
private theorem rankSum {r d half : ℕ}
    (a : Fin r → (Fin d → F₂) →ₗ[F₂] F₂)
    (b : Fin r → GF128 →ₗ[F₂] F₂) (c : Fin r → GF128)
    (e : (Fin d → F₂) →ₗ[F₂] GF128) (he : Function.Injective e)
    (h : ∀ x y, e x * y = ∑ i, (a i x * b i y) • c i)
    (hhalf : half * 2 = 2 ^ d) :
    7 * (2 ^ d - 1) ≤ half * (supportOfForms a).card := by
  classical
  have hsize : Fintype.card (Fin d → F₂) = 2 ^ d := by
    rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]
  have hsplit : ∑ x : Fin d → F₂, (active a x).card =
      half * (supportOfForms a).card := by
    calc
      ∑ x : Fin d → F₂, (active a x).card =
          ∑ i : Fin r, (univ.filter (fun x : Fin d → F₂ => a i x ≠ 0)).card := by
        simp only [active, card_filter]
        exact sum_comm
      _ = ∑ i : Fin r, if a i ≠ 0 then half else 0 := by
        apply sum_congr rfl
        intro i _
        by_cases hp : a i ≠ 0
        · rw [ite_eq_left hp]
          have hc := nonzero_eval_card (a i) hp
          rw [hsize, ← hhalf] at hc
          change (univ.filter (fun x : Fin d → F₂ => a i x ≠ 0)).card * 2 = half * 2 at hc
          omega
        · have hz (x : Fin d → F₂) : a i x = 0 := DFunLike.congr_fun (not_not.mp hp) x
          simp [hp, hz]
      _ = _ := by
        rw [← sum_filter]
        simp [supportOfForms, Nat.mul_comm]
  have h7 : ∑ x ∈ (univ : Finset (Fin d → F₂)).erase 0, (7 : ℕ) ≤
      ∑ x ∈ (univ : Finset (Fin d → F₂)).erase 0, (active a x).card := by
    apply sum_le_sum
    intro x hx
    have hn : e x ≠ 0 := fun hh => (mem_erase.mp hx).1 (he (hh.trans e.map_zero.symm))
    exact seven_le_active a b c hn (h x)
  have hle : ∑ x ∈ (univ : Finset (Fin d → F₂)).erase 0, (active a x).card ≤
      ∑ x : Fin d → F₂, (active a x).card :=
    sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _ => Nat.zero_le _)
  have hc : ((univ : Finset (Fin d → F₂)).erase 0).card = 2 ^ d - 1 := by
    rw [card_erase_of_mem (mem_univ _), card_univ, hsize]
  simpa only [sum_const, Nat.nsmul_eq_mul, hc, Nat.mul_comm 7] using (h7.trans (hle.trans_eq hsplit))

/-- The active-term rank sum for an algorithm given directly on its
restricted first-input space. -/
theorem rankSum_on_restriction {r d half : ℕ}
    (a : Fin r → (Fin d → F₂) →ₗ[F₂] F₂) (b : Fin r → GF128 →ₗ[F₂] F₂) (c : Fin r → GF128)
    (e : (Fin d → F₂) →ₗ[F₂] GF128) (he : Function.Injective e)
    (h : ∀ x y, e x * y = ∑ i, (a i x * b i y) • c i)
    (hhalf : half * 2 = 2 ^ d) :
    7 * (2 ^ d - 1) ≤ half * (supportOfForms a).card :=
  rankSum a b c e he h hhalf

/-- Count active terms in a restriction of a full multiplication algorithm. -/
theorem rankSum_restriction {r d half : ℕ}
    (a b : Fin r → GF128 →ₗ[F₂] F₂) (c : Fin r → GF128)
    (h : ∀ x y, x * y = ∑ i, (a i x * b i y) • c i)
    (e : (Fin d → F₂) →ₗ[F₂] GF128) (he : Function.Injective e)
    (hhalf : half * 2 = 2 ^ d) :
    7 * (2 ^ d - 1) ≤ half * (restrictionSupport a e).card :=
  rankSum (fun i => (a i).comp e) b c e he (fun x => h (e x)) hhalf

/-- A rank-one span covering a restricted multiplication slice space must
satisfy its rank-sum bound, even without an ambient multiplication algorithm. -/
theorem rankSum_of_sliceSpan {r d half : ℕ} (A : Fin r → Operator) (hA : ∀ i, IsRankOne (A i))
    (e : (Fin d → F₂) →ₗ[F₂] GF128) (he : Function.Injective e)
    (hs : LinearMap.range (slice.comp e) ≤ span F₂ (Set.range A))
    (hhalf : half * 2 = 2 ^ d) : 7 * (2 ^ d - 1) ≤ half * r := by
  classical
  obtain ⟨a, b, c, h⟩ := decomposition_of_sliceSpan (Pi.basisFun F₂ (Fin d)) _ A hA hs
  have hh := rankSum a b c e he h hhalf
  apply hh.trans (Nat.mul_le_mul_left _ ?_)
  simpa only [supportOfForms, card_univ, Fintype.card_fin] using
    (card_filter_le (s := (univ : Finset (Fin r))) (fun i => a i ≠ 0))

/-- A three-dimensional restriction requires at least thirteen active terms. -/
theorem thirteen_le_restrictionSupport {r : ℕ}
    (a b : Fin r → GF128 →ₗ[F₂] F₂) (c : Fin r → GF128)
    (h : ∀ x y, x * y = ∑ i, (a i x * b i y) • c i)
    (e : (Fin 3 → F₂) →ₗ[F₂] GF128) (he : Function.Injective e) :
    13 ≤ (restrictionSupport a e).card := by
  have hsum := rankSum_restriction a b c h e he (half := 4) (by decide)
  omega

/-- A four-dimensional restriction requires at least fourteen active terms. -/
theorem fourteen_le_restrictionSupport {r : ℕ}
    (a b : Fin r → GF128 →ₗ[F₂] F₂) (c : Fin r → GF128)
    (h : ∀ x y, x * y = ∑ i, (a i x * b i y) • c i)
    (e : (Fin 4 → F₂) →ₗ[F₂] GF128) (he : Function.Injective e) :
    14 ≤ (restrictionSupport a e).card := by
  have hsum := rankSum_restriction a b c h e he (half := 8) (by decide)
  omega

/-- A subspace meeting the slices in dimension at least `d` covers an
embedded `d`-dimensional restriction. -/
theorem exists_slice_restriction_of_finrank (U : Submodule F₂ Operator) {d : ℕ}
    (hinter : d ≤ Module.finrank F₂ (U ⊓ sliceSpace : Submodule F₂ Operator)) :
    ∃ e : (Fin d → F₂) →ₗ[F₂] GF128, Function.Injective e ∧ LinearMap.range (slice.comp e) ≤ U := by
  let X := U ⊓ sliceSpace
  let : Module.Free F₂ X := Module.Free.of_divisionRing F₂ X
  have hd : Module.finrank F₂ (Fin d → F₂) = d := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hh : Module.finrank F₂ (Fin d → F₂) ≤ Module.finrank F₂ X := by
    rwa [hd]
  obtain ⟨f, hf⟩ := (finrank_le_iff_exists_linearMap (R := F₂)
    (M := Fin d → F₂) (M' := X)).mp hh
  have hXS : X ≤ sliceSpace := inf_le_right
  let inc : X →ₗ[F₂] sliceSpace := Submodule.inclusion hXS
  let eqv : GF128 ≃ₗ[F₂] sliceSpace := LinearEquiv.ofInjective slice slice_injective
  let e := eqv.symm.toLinearMap.comp (inc.comp f)
  have he : Function.Injective e :=
    eqv.symm.injective.comp ((Submodule.inclusion_injective hXS).comp hf)
  refine ⟨e, he, ?_⟩
  rintro _ ⟨x, rfl⟩
  have hx : slice (e x) = (f x : Operator) := by
    have hh := congrArg Subtype.val (eqv.apply_symm_apply (inc (f x)))
    exact hh
  change slice (e x) ∈ U
  rw [hx]
  exact (f x).2.1

theorem finrank_intersection_ge_of_slice_restriction (U : Submodule F₂ Operator) {d : ℕ}
    (e : (Fin d → F₂) →ₗ[F₂] GF128) (he : Function.Injective e)
    (hs : LinearMap.range (slice.comp e) ≤ U) :
    d ≤ Module.finrank F₂ (U ⊓ sliceSpace : Submodule F₂ Operator) := by
  have hr : Module.finrank F₂ (LinearMap.range (slice.comp e)) = d := by
    have hinj : Function.Injective (slice.comp e) := fun _ _ h => he (slice_injective h)
    rw [LinearMap.finrank_range_of_inj hinj,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  rw [← hr]
  exact finrank_mono (le_inf hs (by rintro _ ⟨x, rfl⟩; exact ⟨e x, rfl⟩))

/-- The rank-sum bound applies to each embedding supported in the intersection. -/
theorem rankSum_of_intersection {r d half : ℕ} (A : Fin r → Operator) (hA : ∀ i, IsRankOne (A i))
    (hinter : d ≤ Module.finrank F₂ (span F₂ (Set.range A) ⊓ sliceSpace : Submodule F₂ Operator))
    (hhalf : half * 2 = 2 ^ d) : 7 * (2 ^ d - 1) ≤ half * r := by
  obtain ⟨e, he, hs⟩ := exists_slice_restriction_of_finrank _ hinter
  exact rankSum_of_sliceSpan A hA e he hs hhalf

theorem rank13_intersection_le_three (A : Fin 13 → Operator) (hA : ∀ i, IsRankOne (A i)) :
    Module.finrank F₂ (span F₂ (Set.range A) ⊓ sliceSpace : Submodule F₂ Operator) ≤ 3 := by
  by_contra! h
  have hh := rankSum_of_intersection A hA (by omega : 4 ≤ _) (half := 8) (by decide)
  omega

end Lemmata.GF128Rank
