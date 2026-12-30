module

public import Lemmata.MatmulRank23.Binary.ArrayCounts

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I A : Type}

/-- Column of a two-square coefficient. -/
def ray (x : Cell) (i : Fin 2) : Pair := fun r => x r i

/-- A column direction paired with a label. -/
def beam (v : Pair) : (A → F₂) →ₗ[F₂] (Fin 2 × A → F₂) where
  toFun w p := v p.1 * w p.2
  map_add' _ _ := by ext; simp [mul_add]
  map_smul' _ _ := by ext; simp [mul_left_comm]

def atPos (m : A → I → F₂) (j : I) := fun l => m l j

def beams (g : Grid I) (m : A → I → F₂) (s : Finset I) : Code F₂ (Fin 2 × A) :=
  rows (fun p : s × Fin 2 => beam (ray (cell g p.1) p.2) (atPos m p.1))

variable {g : Grid I} {m : A → I → F₂} {s t : Finset I} {D : Code F₂ (Fin 2 × A)}

theorem beam_mem (g : Grid I) (m : A → I → F₂) {j : I} (hj : j ∈ s) (i : Fin 2) :
    beam (ray (cell g j) i) (atPos m j) ∈ beams g m s :=
  row_mem _ ((⟨j,hj⟩ : s),i)

theorem beams_le (h : ∀ j ∈ s, ∀ i, beam (ray (cell g j) i) (atPos m j) ∈ D) :
    beams g m s ≤ D := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨j,i⟩,rfl⟩
  exact h j j.property i

theorem beams_mono (g : Grid I) (m : A → I → F₂) (h : s ⊆ t) : beams g m s ≤ beams g m t :=
  beams_le fun _ hj i => beam_mem g m (h hj) i

theorem beams_union [DecidableEq I] (g : Grid I) (m : A → I → F₂) (s t : Finset I) :
    beams g m (s ∪ t) = beams g m s ⊔ beams g m t := by
  refine le_antisymm (beams_le ?_) (sup_le (beams_mono _ _ subset_union_left)
    (beams_mono _ _ subset_union_right))
  intro j hj i
  rcases mem_union.mp hj with hj|hj
  · exact Submodule.mem_sup_left (beam_mem _ _ hj _)
  · exact Submodule.mem_sup_right (beam_mem _ _ hj _)

theorem span_at [Fintype A] (m : A → I → F₂) (s : Finset I) :
    finrank F₂ (rows (fun j : s => atPos m j.val)) = width (rows m) s := by
  rw [width,puncture_rows,rows_flip]; rfl

end Lemmata.MatmulRank23.Binary.Code
