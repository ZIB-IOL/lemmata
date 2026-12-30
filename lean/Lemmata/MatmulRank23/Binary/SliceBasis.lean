module

public import Lemmata.MatmulRank23.Binary.AxisBasis
public import Lemmata.MatmulRank23.Binary.Slice

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Finset Module

variable {I : Type} {a b : PlaneRows F₂ I} {n : Axis × Axis → I → F₂}
    {q : Axis → I → F₂}

noncomputable def reframe (e : Frame) (a : PlaneRows F₂ I) : PlaneRows F₂ I :=
  fun r i => ∑ l, covec e i l • a r l

noncomputable def reindexRows (e : Frame) (n : Axis × Axis → I → F₂) (p : Axis × Axis) : I → F₂ :=
  ∑ l, e p.1 l • n (l,p.2)

theorem reframe_entry (e : Frame) (a : PlaneRows F₂ I) (r i j) :
    reframe e a r i j = e.coord i (label a j r) := by
  rw [← covec_dot]
  simp [reframe,label,dotProduct,Finset.sum_apply]

theorem reframe_eq (e : Frame) (a : PlaneRows F₂ I) (j r) (y : Vec) :
    label a j r = y ↔ ∀ i, reframe e a r i j = e.coord i y := by
  simp only [reframe_entry,Basis.coord_apply,← Finsupp.ext_iff,EmbeddingLike.apply_eq_iff_eq]

theorem Slice.reframe [Fintype I] (h : Slice a b n q) (e : Frame) :
    Slice (Code.reframe e a) b (reindexRows e n) q := by
  constructor
  · intro r s i j p
    obtain ⟨k,l⟩ := p
    by_cases hr : r = s <;> by_cases hj : j = l
    · subst s l
      have hp := covec_pair e i k
      rw [dotProduct_comm] at hp
      unfold dotProduct at hp
      simpa [Code.reframe,reindexRows,sum_mul,sum_dotProduct,dotProduct_sum,
        smul_dotProduct,dotProduct_smul,h.pairing] using hp
    all_goals simp [Code.reframe,reindexRows,sum_mul,sum_dotProduct,dotProduct_sum,
      smul_dotProduct,dotProduct_smul,h.pairing,hr,hj]
  · intro r i j p
    simp [Code.reframe,reindexRows,sum_mul,sum_dotProduct,dotProduct_sum,
      smul_dotProduct,dotProduct_smul,h.rel]

end Lemmata.MatmulRank23.Binary.Code
