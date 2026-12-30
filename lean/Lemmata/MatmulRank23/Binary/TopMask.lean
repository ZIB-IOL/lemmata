module

public import Lemmata.MatmulRank23.Binary.HankelDetect

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I A : Type} [Fintype I] [DecidableEq I]

def topRows (n : Axis × Axis → I → F₂) (p : ShortIndex) := n (idx p.1,p.2)

namespace Hankel

variable {a : Axis → I → F₂} {f : Fin 2 → I → F₂} {b : PlaneRows F₂ I}
    {n : Axis × Axis → I → F₂} {q : A → I → F₂}
    (h : Hankel a f b n (rows q)) {t : Ext} (ht : Regular t)
    {W : Code Ext I} (hr : Rigid (sampleRows a f t) (extend ∘ b 0) (rows (extend ∘ n)) W)
    (hm : Covers (sampleRows a f t))
    {s : Finset I} (hs : ∀ i, i ∈ s ↔ sampleRows a f t 1 i ≠ 0)

include h

omit [DecidableEq I] in
theorem kernel (t : Ext) (j : Axis) :
    readout (sampleRows a f t) (extend ∘ b 0)
      (extend (n (1,j)) + t • extend (n (0,j))) = 0 := by
  funext r i
  change (sampleRows a f t r * extend (b 0 i)) ⬝ᵥ _ = 0
  rw [dotProduct_add,dotProduct_smul]
  have hh (p) : (sampleRows a f t 0 * extend (b 0 i)) ⬝ᵥ extend (n p) =
      (if (0,i) = p then 1 else 0) + t * (if (1,i) = p then 1 else 0) :=
    h.over_field.read_top _ _ _
  have he (p) : (sampleRows a f t 1 * extend (b 0 i)) ⬝ᵥ extend (n p) =
      if (2,i) = p then 1 else 0 := h.over_field.read_free _ _ _
  fin_cases r <;> simp [hh,he,CharTwo.add_self_eq_zero]

include ht hr hm hs

theorem top_mask {x : I → F₂} (hx : x ∈ rows (topRows n)) (g : Ext → Ext) :
    (g ∘ (sampleRows a f t 0 / sampleRows a f t 1)) * extend (mask s x) ∈ rows (extend ∘ n) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨r,j⟩,rfl⟩ := hx
    have hh := hr.lift_level hm hs (row_mem n (1,j)) (row_mem n (0,j)) ht (h.kernel t j) g
    fin_cases r
    · exact hh.2
    · exact hh.1
  | zero =>
    simp [show extend (mask s (0 : I → F₂)) = 0 by ext; simp [extend,mask]]
  | add x y _ _ hx hy =>
    have he : extend (mask s (x+y)) = extend (mask s x) + extend (mask s y) := by
      funext i
      by_cases hi : i ∈ s <;> simp [extend,mask,hi]
    rw [he,mul_add]
    exact Submodule.add_mem _ hx hy
  | smul r x _ hx =>
    rcases bits r with hr|hr
    · simp [hr,show extend (mask s (0 : I → F₂)) = 0 by ext; simp [extend,mask]]
    · simpa [hr] using hx

end Hankel
end Lemmata.MatmulRank23.Binary.Code
