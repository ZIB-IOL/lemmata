module

public import Lemmata.MatmulRank23.Binary.Ratio
public import Lemmata.MatmulRank23.Binary.TwoTight

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {k I A : Type} [Field k] [CharP k 2] [Fintype I]

structure SquarePair (m : Fin 2 → I → k) (w : Axis → I → k) (n : A → I → k)
    (Q : Code k I) (u : ShortIndex → A) (c : k) : Prop where
  ne : c ≠ 0
  rel : Q ≤ perp (rows n) / rows (squared m)
  pair : ∀ i j p, (squared m i * w j) ⬝ᵥ n (u p) = if (i,j) = p then c else 0

namespace SquarePair

variable {m : Fin 2 → I → k} {w : Axis → I → k} {n : A → I → k}
    {Q : Code k I} {u : ShortIndex → A} {c : k} (h : SquarePair m w n Q u c)

include h

theorem single {f : I → k} (hf : f ∈ rows w ⊔ Q) (r s : k)
    (hne : r ≠ 0 ∨ s ≠ 0) (hz : (r • m 0 + s • m 1) * f = 0) : f ∈ Q := by
  obtain ⟨y,hy,q,hq,rfl⟩ := Submodule.mem_sup.mp hf
  obtain ⟨g,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp hy
  let L := r • m 0 + s • m 1
  have he : L * L = r^2 • squared m 0 + s^2 • squared m 1 := by
    funext j
    simp only [L,squared,Pi.mul_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,← pow_two,CharTwo.add_sq,mul_pow,Pi.pow_apply]
  have hc : L * L * (∑ j, g j • w j) = -(L * L * q) := by
    apply eq_neg_of_add_eq_zero_left
    rw [← mul_add,mul_assoc]
    exact (congrArg (L * ·) hz).trans (mul_zero _)
  have hl : L ∈ rows m := Submodule.add_mem _ (Submodule.smul_mem _ _ (row_mem m _))
    (Submodule.smul_mem _ _ (row_mem m _))
  have ho (p) : (L * L * (∑ j, g j • w j)) ⬝ᵥ n (u p) = 0 := by
    rw [hc,neg_dotProduct,dotProduct_comm]
    exact neg_eq_zero.mpr (mem_div.mp (h.rel hq) _ (square_mem hl) _ (row_mem _ _))
  have hg (j : Axis) : g j = 0 := by
    rcases hne with hr|hs
    · have hh := ho (0,j)
      simp [he,Finset.mul_sum,add_mul,sum_dotProduct,add_dotProduct,smul_dotProduct,h.pair,
        h.ne,hr] at hh
      exact hh
    · have hh := ho (1,j)
      simp [he,Finset.mul_sum,add_mul,sum_dotProduct,add_dotProduct,smul_dotProduct,h.pair,
        h.ne,hs] at hh
      exact hh
  simpa [hg] using hq

end SquarePair
end Lemmata.MatmulRank23.Binary.Code
