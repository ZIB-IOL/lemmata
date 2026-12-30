module

public import Lemmata.MatmulRank23.Binary.SmallSpaces

@[expose] public section

namespace Lemmata.MatmulRank23.Binary

open Finset

variable {V : Type} [AddCommGroup V] [Module F₂ V] [Fintype V]
    {f : V →ₗ[F₂] Word} {F : Positions} {t : ℕ}

def missing (f : V →ₗ[F₂] Word) (i : Fin 22) : Finset V :=
  univ.filter fun x => f x i = 0

@[simp] theorem mem_missing {i : Fin 22} {x : V} :
    x ∈ missing f i ↔ f x i = 0 := by simp [missing]

theorem codim_one (l : V →ₗ[F₂] F₂) :
    Module.finrank F₂ V ≤ Module.finrank F₂ (LinearMap.ker l) + 1 := by
  have hh := l.finrank_range_add_finrank_ker
  have hr := l.range.finrank_le
  rw [Module.finrank_self] at hr
  omega

namespace Packing

variable (h : Packing f F t) {s : Positions} (hs : ∀ x, supp (f x) ⊆ s)
    (hd : 5 ≤ Module.finrank F₂ V) (hm : s.card ≤ 19)

include h hs hd hm in
theorem missing_count {i : Fin 22} (hi : i ∈ s) :
    3 ≤ 2 * (level f (missing f i) 6).card + (level f (missing f i) 8).card := by
  classical
  let l : V →ₗ[F₂] F₂ := (LinearMap.proj i).comp f
  let K := LinearMap.ker l
  have hk : 4 ≤ Module.finrank F₂ K := by
    have := codim_one l
    unfold K
    omega
  have hc : 16 ≤ Fintype.card K := by
    rw [binary_size]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have he (x : V) : x ∈ missing f i ↔ x ∈ K := mem_missing
  have hcard : (missing f i).card = Fintype.card K := by
    simpa using sum_subtype (missing f i) he (fun _ => (1 : ℕ))
  have hu : ∀ x : K, supp (f x.val) ⊆ s.erase i := by
    intro x j hj
    refine mem_erase.mpr ⟨?_, hs _ hj⟩
    rintro rfl
    exact mem_supp.mp hj x.property
  have hw := sum_weight_le (f.comp K.subtype) (s.erase i) hu
  have hsize : (s.erase i).card ≤ 18 := by rw [card_erase_of_mem hi]; omega
  have hh := hw.trans (Nat.mul_le_mul_right _ hsize)
  have hl := h.deficit (missing f i) (by simp)
  rw [hcard, sum_subtype (F := inferInstanceAs (Fintype K)) _ he] at hl
  change 2 * (∑ x : K, wt (f x.val)) ≤ _ at hh
  change 10 * Fintype.card K ≤ (∑ x : K, wt (f x.val)) + 10 + 4 * (level f (missing f i) 6).card + 2 * (level f (missing f i) 8).card at hl
  omega

end Packing
end Lemmata.MatmulRank23.Binary
