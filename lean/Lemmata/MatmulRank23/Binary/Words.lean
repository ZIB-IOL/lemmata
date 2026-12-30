module

public import Lemmata.MatmulRank23.Binary.Cut

@[expose] public section

namespace Lemmata.MatmulRank23.Binary

open Finset

abbrev Positions := Finset (Fin 22)
abbrev Word := Fin 22 → F₂

def supp (w : Word) : Positions := univ.filter (fun i => w i ≠ 0)
abbrev wt (w : Word) := (supp w).card

@[simp] theorem mem_supp {w : Word} {i : Fin 22} : i ∈ supp w ↔ w i ≠ 0 := by
  simp [supp]

@[simp] theorem wt_zero : wt 0 = 0 := by simp [wt, supp]

theorem union_weight (x y : Word) :
    2 * (supp x ∪ supp y).card = wt x + wt y + wt (x + y) := by
  have he : supp x ∪ supp y = univ.filter (fun i => x i ≠ 0 ∨ y i ≠ 0) := by
    ext; simp
  rw [he]
  simp only [wt, supp, card_filter, mul_sum, ← sum_add_distrib, Pi.add_apply]
  apply sum_congr rfl
  intro i _
  exact (show ∀ a b : F₂, 2 * (if a ≠ 0 ∨ b ≠ 0 then 1 else 0 : ℕ) =
    (if a ≠ 0 then 1 else 0) + (if b ≠ 0 then 1 else 0) +
      (if a + b ≠ 0 then 1 else 0) from by decide) (x i) (y i)

def encode (a : Labels) : Mat 3 →ₗ[F₂] Word where
  toFun x i := eval (a i) x
  map_add' x y := funext (fun i => eval_add (a i) x y)
  map_smul' t x := by
    ext i
    simp [eval, mul_sum, mul_left_comm]

variable {V : Type} [AddCommGroup V] [Module F₂ V]

theorem sum_weight_le [Fintype V] (f : V →ₗ[F₂] Word) (s : Positions)
    (hs : ∀ x, supp (f x) ⊆ s) :
    2 * (∑ x, wt (f x)) ≤ s.card * Fintype.card V := by
  have hw (x : V) : wt (f x) = ∑ i ∈ s, if f x i = 0 then 0 else 1 := by
    have he : supp (f x) = s.filter (fun i => f x i ≠ 0) := by
      ext i
      exact ⟨fun h => mem_filter.mpr ⟨hs x h, mem_supp.mp h⟩,
        fun h => mem_supp.mpr (mem_filter.mp h).2⟩
    rw [wt, he, card_filter]
    simp
  simp_rw [hw]
  rw [sum_comm, mul_sum]
  exact (sum_le_sum (s := s) (fun i _ =>
    twice_sum_bit_le (fun x => f x i) (by intros; rw [map_add]; rfl))).trans (by simp)

theorem private_bound [Module.Finite F₂ V] (f : V →ₗ[F₂] Word)
    (s : Finset V) (hp : ∀ x ∈ s, ∃ i ∈ supp (f x), ∀ y ∈ s, i ∈ supp (f y) → x = y) :
    s.card ≤ Module.finrank F₂ V := by
  classical
  have hi : LinearIndependent F₂ (fun x : s => x.val) := by
    apply Fintype.linearIndependent_iff.mpr
    intro g hg x
    obtain ⟨i, hi, hu⟩ := hp x x.property
    have hh := congrArg (fun z => f z i) hg
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_zero,
      Pi.zero_apply] at hh
    rw [sum_eq_single x] at hh
    · exact (mul_eq_zero.mp hh).resolve_right (mem_supp.mp hi)
    · intro y _ hy
      have hz : i ∉ supp (f y) := fun h => hy (Subtype.ext (hu y y.property h).symm)
      simp [show f y i = 0 by simpa using hz]
    · simp
  simpa using hi.fintype_card_le_finrank

end Lemmata.MatmulRank23.Binary
