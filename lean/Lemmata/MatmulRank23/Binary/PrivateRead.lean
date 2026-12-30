module

public import Lemmata.MatmulRank23.Binary.PrivateAxis

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

noncomputable section

variable {I A : Type} [Fintype I] [Fintype A] {g : Grid I}
    {b : PlaneRows F₂ I} {n : A → I → F₂} {q : Axis → I → F₂}
    {u : ShortIndex → A} (h : Square g b n q u) {w : I → Ext} (hw : w ∈ rows (extend ∘ n))

def topRead (g : Grid I) (b : PlaneRows F₂ I) := readout (extend ∘ g 0) (extend ∘ b 0)

include h hw

theorem Square.wide_read (r s i j) :
    (extend (g r i) * extend (b s j)) ⬝ᵥ w =
      if r = s then topRead g b w i j else 0 := by
  obtain ⟨c,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ext).mp hw
  change _ = if r = s then (extend (g 0 i) * extend (b 0 j)) ⬝ᵥ _ else 0
  by_cases hr : r = s
  · subst r
    simp [dotProduct_sum,dotProduct_smul,extend_mul_dot,h.balanced s s]
  · simp [dotProduct_sum,dotProduct_smul,extend_mul_dot,h.balanced r s,hr]

theorem Square.wide_pure {s : Finset I} (hs : ∀ i ∉ s, w i = 0) (i) :
    topRead g b w i ∈ pureAxes (wideSpan (inputs b q) s) := by
  have he (r : Fin 2) : embedAxis r (topRead g b w i) =
      ∑ j : s, (extend (g r i) j * w j) • extend (atPos (inputs b q) j) := by
    funext l
    rw [Finset.sum_apply]
    have hu : ∑ j : s, ((extend (g r i) j * w j) • extend (atPos (inputs b q) j)) l =
        (extend (g r i) * extend (inputs b q l)) ⬝ᵥ w := by
      rw [dotProduct,← sum_subset (subset_univ s) (by intro j _ hj; simp [hs j hj]),
        ← sum_coe_sort s]
      apply sum_congr rfl
      intro j _
      exact mul_right_comm (extend (g r i) j) (w j) (extend (inputs b q l) j)
    rw [hu]
    rcases l with ⟨a,j⟩|j
    · change _ = (extend (g r i) * extend (b a j)) ⬝ᵥ w
      rw [h.wide_read hw]
      simp [embedAxis,eq_comm]
    · change 0 = (extend (g r i) * extend (q j)) ⬝ᵥ w
      symm
      apply dot_zero_rows _ hw
      intro p
      simp [extend_mul_dot,h.rel]
  rw [pureAxes,Submodule.mem_inf,Submodule.mem_comap,Submodule.mem_comap,he,he]
  constructor <;>
    exact Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (row_mem _ j))

end

end Lemmata.MatmulRank23.Binary.Code
