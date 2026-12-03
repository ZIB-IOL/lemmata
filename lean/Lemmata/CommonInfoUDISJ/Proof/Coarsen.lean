module

public import Lemmata.CommonInfoUDISJ.Proof.Submatrix

@[expose] public section

/-!
# Forgetting a part of the condition

A condition with the values `z` can be replaced by the event whose weight is the sum of the
weights over `z`. This does not decrease the information of a seed: given the row and the column,
the value of the condition is independent of the seed. For matrices whose row sets all have one
size and whose column sets all have one size, the sum of the condition of unique disjointness
over the coins is a multiple of the event that the row and the column are disjoint, so the common
information given this event is at least the common information given the condition of unique
disjointness.
-/

namespace Lemmata.CommonInfoUDISJ

open Real Lemmata.ExtendedFormulations

section General

variable {Λ I J K : Type*} [Fintype Λ] [Fintype I] [Fintype J] [Fintype K]

/-- The law of a random variable that does not depend on the first coordinate of a product
space. -/
theorem law_forget_fst {Ω' C : Type*} [Fintype Ω'] (P : Λ × Ω' → ℝ) (Y : Ω' → C) (c : C) :
    law P (fun x => Y x.2) c = ∑ z, law (fun ω' => P (z, ω')) Y c := by
  classical
  simp only [law, Set.indicator_apply, Set.mem_preimage, Set.mem_singleton_iff,
    Fintype.sum_prod_type]

/-- **Forgetting a condition.** The information of a seed given a condition is at most its
information given the event whose weight is the sum of the weights of the condition. -/
theorem seedInfo_le_sum_condition (ω : Λ → Matrix I J ℝ) (hω : ∀ z a b, 0 ≤ ω z a b)
    (T : Matrix I K ℝ) (U : Matrix K J ℝ) (hT : ∀ a k, 0 ≤ T a k) (hU : ∀ k b, 0 ≤ U k b) :
    seedInfo ω T U ≤
      seedInfo (fun _ : Unit => (fun a b => ∑ z, ω z a b : Matrix I J ℝ)) T U := by
  obtain ⟨P, hPdef⟩ : ∃ P, P = seedLaw ω T U := ⟨_, rfl⟩
  obtain ⟨ω', hω'⟩ : ∃ ω' : Unit → Matrix I J ℝ, ω' = fun _ a b => ∑ z, ω z a b := ⟨_, rfl⟩
  obtain ⟨P', hP'def⟩ : ∃ P', P' = seedLaw ω' T U := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = ∑ y, seedWeight ω T U y := ⟨_, rfl⟩
  have hP : ∀ x, 0 ≤ P x := fun x => by
    rw [hPdef]
    exact seedLaw_nonneg hω hT hU x
  have hWeq : ∑ y, seedWeight ω' T U y = W := by
    rw [hW, sum_seedWeight, sum_seedWeight, hω']
    simp only [Finset.univ_unique, Finset.sum_singleton]
    calc ∑ a, ∑ b, (∑ z, ω z a b) * ∑ k, T a k * U k b =
          ∑ a, ∑ b, ∑ z, ω z a b * ∑ k, T a k * U k b :=
          Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_mul _ _ _
      _ = ∑ a, ∑ z, ∑ b, ω z a b * ∑ k, T a k * U k b :=
          Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ z, ∑ a, ∑ b, ω z a b * ∑ k, T a k * U k b := Finset.sum_comm
  -- given the row and the column, the condition and the seed are independent
  have hinj : Function.Injective fun x : Λ × I × J × K =>
      (x.2.2.2, x.1, ((x.2.1, x.2.2.1), ())) := by
    rintro ⟨z₁, a₁, b₁, k₁⟩ ⟨z₂, a₂, b₂, k₂⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2, ⟨h3, h4⟩, -⟩ := h
    rw [h1, h2, h3, h4]
  have hprod : condMutualInfo P (fun x => x.2.2.2) (fun x => x.1)
      (fun x => ((x.2.1, x.2.2.1), ())) = 0 := by
    refine condMutualInfo_eq_zero_of_prod hP _ _ _
      (fun (k : K) (t : (I × J) × Unit) => T t.1.1 k * U k t.1.2 / W)
      (fun (z : Λ) (t : (I × J) × Unit) => ω z t.1.1 t.1.2) fun k z t => ?_
    obtain ⟨⟨a, b⟩, ⟨⟩⟩ := t
    have h := law_of_injective P hinj (z, a, b, k)
    simp only at h
    rw [h, hPdef, seedLaw, seedWeight, ← hW]
    ring
  have h1 := condMutualInfo_cond_le hP (fun x : Λ × I × J × K => x.2.2.2)
    (fun x => (x.2.1, x.2.2.1)) (fun x => x.1) (fun _ => ()) hprod
  -- the left-hand side
  have e1 : seedInfo ω T U = condMutualInfo P (fun x : Λ × I × J × K => x.2.2.2)
      (fun x => (x.2.1, x.2.2.1)) (fun x => (x.1, ())) := by
    rw [seedInfo, ← hPdef, condMutualInfo_comm hP]
    exact (condMutualInfo_congr_cond hP (Z := fun x : Λ × I × J × K => x.1)
      (Z' := fun x => (x.1, ())) (fun z => (z, ())) Prod.fst (fun _ => rfl) (fun _ => rfl)
      _ _).symm
  -- the right-hand side
  have hP'0 : ∀ x, 0 ≤ P' x := fun x => by
    rw [hP'def]
    refine seedLaw_nonneg (fun z a b => ?_) hT hU x
    rw [hω']
    exact Finset.sum_nonneg fun z _ => hω z a b
  have hinj2 : Function.Injective fun t : I × J × K => (t.2.2, (t.1, t.2.1), ()) := by
    rintro ⟨a₁, b₁, k₁⟩ ⟨a₂, b₂, k₂⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, ⟨h2, h3⟩, -⟩ := h
    rw [h1, h2, h3]
  have hinj3 : Function.Injective fun x : Unit × I × J × K =>
      (x.2.2.2, (x.2.1, x.2.2.1), x.1) := by
    rintro ⟨⟨⟩, a₁, b₁, k₁⟩ ⟨⟨⟩, a₂, b₂, k₂⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, ⟨h2, h3⟩, -⟩ := h
    rw [h1, h2, h3]
  have hlaw : law P (fun x : Λ × I × J × K => (x.2.2.2, (x.2.1, x.2.2.1), ())) =
      law P' fun x : Unit × I × J × K => (x.2.2.2, (x.2.1, x.2.2.1), x.1) := by
    funext t
    obtain ⟨k, ⟨a, b⟩, ⟨⟩⟩ := t
    have hl := law_forget_fst P (fun t : I × J × K => (t.2.2, (t.1, t.2.1), ())) (k, (a, b), ())
    have hterm : ∀ z, law (fun ω' : I × J × K => P (z, ω'))
        (fun t : I × J × K => (t.2.2, (t.1, t.2.1), ())) (k, (a, b), ()) = P (z, a, b, k) :=
      fun z => law_of_injective (fun ω' : I × J × K => P (z, ω')) hinj2 (a, b, k)
    rw [Finset.sum_congr rfl fun z _ => hterm z] at hl
    have hr := law_of_injective P' hinj3 ((), a, b, k)
    simp only at hr
    have hz : ∀ z, P (z, a, b, k) = ω z a b * (T a k * U k b) / W := fun z => by
      rw [hPdef, seedLaw, ← hW]
      rfl
    have hp' : P' ((), a, b, k) = (∑ z, ω z a b) * (T a k * U k b) / W := by
      rw [hP'def, seedLaw, hWeq, hω']
      rfl
    rw [hr, hp']
    refine hl.trans ?_
    rw [Finset.sum_congr rfl fun z _ => hz z, ← Finset.sum_div, ← Finset.sum_mul]
  have e2 : seedInfo ω' T U = condMutualInfo P (fun x : Λ × I × J × K => x.2.2.2)
      (fun x => (x.2.1, x.2.2.1)) (fun _ => ()) := by
    rw [seedInfo, ← hP'def, condMutualInfo_comm hP'0]
    exact (condMutualInfo_eq_of_law P P' _ _ _ _ _ _ hlaw).symm
  rw [← hω', e1, e2]
  exact h1

end General

end Lemmata.CommonInfoUDISJ
