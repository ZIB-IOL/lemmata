module

public import Lemmata.MatmulRank23.Binary.FourCost

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I : Type} [Fintype I] [DecidableEq I] {a b : PlaneRows F₂ I}
    {n : Axis × Axis → I → F₂} {q : Axis → I → F₂} (h : Slice a b n q)

def combine (n : Axis × Axis → I → F₂) (c : Axis × Axis → F₂) : I → F₂ :=
  ∑ p, c p • n p

def column (n : Axis × Axis → I → F₂) (l : Vec) (j : Axis) : I → F₂ :=
  ∑ i, l i • n (i,j)

omit [Fintype I] [DecidableEq I] in
theorem absent {s : Finset I} (hn : width (rows n) s < 9) :
    ∃ c ≠ 0, ∀ j ∈ s, combine n c j = 0 := by
  by_contra! h
  have he : LinearIndependent F₂ (onSet n s) := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc
    by_contra hn
    obtain ⟨j,hj,hj'⟩ := h c (fun he => hn fun i => congrFun he i)
    apply hj'
    have hh := congrFun hc ⟨j,hj⟩
    simpa [combine,Finset.sum_apply,onSet,restrict] using hh
  have hh := finrank_span_eq_card he
  rw [Fintype.card_prod,Fintype.card_fin] at hh
  rw [width,← rows_onSet] at hn
  unfold rows at hn
  omega

include h

omit [DecidableEq I] in
theorem Slice.combine_pair (r t i j c) : (a r i * b t j) ⬝ᵥ combine n c =
    if r = t then c (i,j) else 0 := by
  by_cases hr : r = t <;> simp [combine,dotProduct_sum,dotProduct_smul,h.pairing,hr]

omit [DecidableEq I] in
theorem Slice.column_pair (r t i j l k) : (a r i * b t j) ⬝ᵥ column n l k =
    if r = t ∧ j = k then l i else 0 := by
  by_cases hr : r = t <;> by_cases hj : j = k <;>
    simp [column,dotProduct_sum,dotProduct_smul,h.pairing,hr,hj]

theorem Slice.dual_outside {s : Finset I} {c : Axis × Axis → F₂}
    (hc : ∀ j ∈ s, combine n c j = 0) (j : Axis) (r t : Fin 2) (i : Axis) :
    restrict F₂ sᶜ (b t j * combine n c) ⬝ᵥ restrict F₂ sᶜ (a r i) =
      if r = t then c (i,j) else 0 := by
  rw [restricted_dot,sum_subset (subset_univ sᶜ) (by intro k _ hk; simp [hc k (by simpa using hk)])]
  rw [← h.combine_pair]
  simp [dotProduct,mul_comm,mul_assoc]

end Lemmata.MatmulRank23.Binary.Code
