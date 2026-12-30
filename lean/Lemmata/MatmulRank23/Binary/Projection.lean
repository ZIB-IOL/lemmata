module

public import Lemmata.MatmulRank23.Binary.ShortSection

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Module

variable {k I : Type} [Field k] [Fintype I]

def project (p : Axis) (l : Axis → k) (v : Axis → I → k) (i : Fin 2) : I → k :=
  l p • v (p.succAbove i) + l (p.succAbove i) • v p

noncomputable def testRows (p : Axis) (l : Axis → k) (v : Axis → I → k) (i : Fin 2) :=
  (l p)⁻¹ • project p l v i

noncomputable def diffRows (p : Axis) (l dl : Axis → k) (v dv : Axis → I → k) (i : Fin 2) :=
  (l p)⁻¹ • (project p dl v i + project p l dv i)

def dropIndex (p : Axis) (i : ShortIndex) : Axis × Axis := (p.succAbove i.1, i.2)

namespace Full

variable [CharP k 2] {a b : PlaneRows k I} {n : Axis × Axis → I → k} {Q : Code k I}
    (h : Full a b n Q)
include h

theorem projected (t : k) (p : Axis) (l dl : Axis → k) (hl : l p ≠ 0) :
    ShortSection (testRows p l (moving a t)) (diffRows p l dl (moving a t) (a 1))
      (vanishing b t) (b 0) n Q (dropIndex p) := by
  have hm (i j : Axis) (u : Axis × Axis) : (moving a t i * vanishing b t j) ⬝ᵥ n u = 0 := by
    rw [h.mixed, CharTwo.add_self_eq_zero, zero_mul]
  have hv (i j : Axis) (u : Axis × Axis) :
      (moving a t i * b 0 j) ⬝ᵥ n u = if (i,j) = u then 1 else 0 := h.physical t (i,j) u
  have hd (i j : Axis) (u : Axis × Axis) :
      (a 1 i * vanishing b t j) ⬝ᵥ n u = (moving a t i * b 0 j) ⬝ᵥ n u :=
    (h.tangent t).derivative _ (row_mem n u) i j
  have hq (i : Axis) (q : I → k) (hq : q ∈ Q) (u : Axis × Axis) :
      (moving a t i * q) ⬝ᵥ n u = 0 := by
    simp [moving, add_mul, add_dotProduct, smul_dotProduct, h.rel _ _ q hq]
  constructor
  · intro i j u
    simp [testRows, project, add_mul, add_dotProduct, smul_dotProduct, hm]
  · intro i q hq' u
    simp [testRows, project, add_mul, add_dotProduct, smul_dotProduct, hq _ q hq']
  · intro i j u
    simp [testRows, diffRows, project, add_mul, add_dotProduct, smul_dotProduct, hm, hd]
  · intro i q hq' u
    simp [diffRows, project, add_mul, add_dotProduct, smul_dotProduct,
      hq _ q hq', h.rel _ _ q hq']
  · intro i j u
    have hne := (Fin.succAbove_ne p u.1).symm
    simp [testRows, project, add_mul, add_dotProduct, smul_dotProduct, hv, dropIndex,
      hne, hl, Prod.ext_iff]

end Full
end Lemmata.MatmulRank23.Binary.Code
