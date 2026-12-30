module

public import Lemmata.MatmulRank23.Binary.HankelField

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I A : Type} [Fintype I] [DecidableEq I]

omit [Fintype I] in
theorem extend_mask (s : Finset I) (w : I → F₂) :
    extend (mask s w) = indicator Ext s * extend w := by
  funext i
  by_cases hi : i ∈ s <;> simp [extend,mask,indicator,hi]

theorem Rigid.lift_level {m : Fin 2 → I → Ext} {v : Axis → I → Ext}
    {n : A → I → F₂} {W : Code Ext I} (h : Rigid m v (rows (extend ∘ n)) W)
    (hm : Covers m) {s : Finset I} (hs : ∀ i, i ∈ s ↔ m 1 i ≠ 0)
    {x y : I → F₂} (hx : x ∈ rows n) (hy : y ∈ rows n)
    {t : Ext} (ht : Regular t) (hz : readout m v (extend x + t • extend y) = 0)
    (g : Ext → Ext) :
    (g ∘ (m 0 / m 1)) * extend (mask s x) ∈ rows (extend ∘ n) ∧
    (g ∘ (m 0 / m 1)) * extend (mask s y) ∈ rows (extend ∘ n) := by
  classical
  have hw : extend x + t • extend y ∈ rows (extend ∘ n) :=
    Submodule.add_mem _ (extend_mem hx) (Submodule.smul_mem _ t (extend_mem hy))
  have he (c : Ext) :
      let u := s.filter (fun i => (m 0 / m 1) i = c)
      mask u x ∈ rows n ∧ mask u y ∈ rows n := by
    intro u
    apply recover_binary ht
    rw [extend_mask,extend_mask,← mul_smul_comm,← mul_add]
    exact h.ratio_level hm hs c hw hz
  rw [extend_mask,extend_mask]
  constructor
  · apply on_levels
    intro c
    rw [← extend_mask]
    exact extend_mem (he c).1
  · apply on_levels
    intro c
    rw [← extend_mask]
    exact extend_mem (he c).2

end Lemmata.MatmulRank23.Binary.Code
