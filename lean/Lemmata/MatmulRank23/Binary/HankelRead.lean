module

public import Lemmata.MatmulRank23.Binary.LevelField

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code.Hankel

open Module Finset

variable {k I : Type} [Field k] [Fintype I] {a : Axis → I → k}
    {f : Fin 2 → I → k} {b : PlaneRows k I}
    {n : Axis × Axis → I → k} {Q : Code k I} (h : Hankel a f b n Q)
include h

theorem last_read (r u j) (c : Axis × Axis → k) :
    (f r * b u j) ⬝ᵥ (∑ p, c p • n p) = if r = u then c (2,j) else 0 := by
  by_cases hr : r = u <;> simp [dotProduct_sum,dotProduct_smul,h.last,hr]

theorem first_read (t j) (c : Axis × Axis → k) :
    (pencil a f t 0 * b 0 j) ⬝ᵥ (∑ p, c p • n p) = c (0,j) + t * c (1,j) := by
  simp [dotProduct_sum,dotProduct_smul,h.read_top,mul_add,sum_add_distrib]; ring

theorem free_read (t j) (c : Axis × Axis → k) :
    (pencil a f t 1 * b 0 j) ⬝ᵥ (∑ p, c p • n p) = c (2,j) := by
  simp [dotProduct_sum,dotProduct_smul,h.read_free]

theorem overlap {x y : I → k} (hx : x ∈ rows n) (hy : y ∈ rows n)
    (he : f 0 * x = f 1 * y) (t : k) :
    ∀ j, (pencil a f t 1 * b 0 j) ⬝ᵥ x = 0 ∧ (pencil a f t 1 * b 0 j) ⬝ᵥ y = 0 := by
  intro j
  have hh (r) : (f 0 * b r j) ⬝ᵥ x = (f 1 * b r j) ⬝ᵥ y := by
    have hu (z w : I → k) : (z * b r j) ⬝ᵥ w = (z * w) ⬝ᵥ b r j := by simp [dotProduct,mul_right_comm]
    rw [hu,he,hu (f 1)]
  obtain ⟨c,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp hx
  obtain ⟨d,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp hy
  rw [h.free_read,h.free_read]
  constructor
  · simpa [h.last_read] using hh 0
  · simpa [h.last_read] using (hh 1).symm

end Lemmata.MatmulRank23.Binary.Code.Hankel
