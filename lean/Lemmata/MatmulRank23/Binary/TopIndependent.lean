module

public import Lemmata.MatmulRank23.Binary.TopMask

public import Lemmata.MatmulRank23.Binary.Pivot
@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I A : Type} [Fintype I] [DecidableEq I]

namespace Hankel

variable {a : Axis → I → F₂} {f : Fin 2 → I → F₂} {b : PlaneRows F₂ I}
    {n : Axis × Axis → I → F₂} {q : A → I → F₂}
    (h : Hankel a f b n (rows q)) {t : Ext} (ht : Regular t)
    {W : Code Ext I} (hr : Rigid (sampleRows a f t) (extend ∘ b 0) (rows (extend ∘ n)) W)
    (hm : Covers (sampleRows a f t))
    {s : Finset I} (hs : ∀ i, i ∈ s ↔ sampleRows a f t 1 i ≠ 0)

include h ht hr hm hs

theorem independent {x y : s → F₂} (hx : x ∈ puncture (rows (topRows n)) s)
    (hy : y ∈ puncture (rows (topRows n)) s) (he : onSet f s 0 * x = onSet f s 1 * y) :
    x = 0 ∧ y = 0 := by
  obtain ⟨x,hx,rfl⟩ := hx
  obtain ⟨y,hy,rfl⟩ := hy
  let m := sampleRows a f t
  let z := m 0 / m 1
  have hc : extend (f 0) * extend (mask s x) = extend (f 1) * extend (mask s y) := by
    funext j
    by_cases hj : j ∈ s
    · have hh : f 0 j * x j = f 1 j * y j := congrFun he ⟨j,hj⟩
      simp [extend,mask,hj,← map_mul,hh]
    · simp [extend,mask,hj]
  have hl {u} (hu : u ∈ rows (topRows n)) : extend (mask s u) ∈ rows (extend ∘ n) := by
    have hh := h.top_mask ht hr hm hs hu (fun _ => 1)
    simpa using (show (1 : I → Ext) * extend (mask s u) ∈ rows (extend ∘ n) from hh)
  have hc' : extend (f 0) * (z * extend (mask s x)) =
      extend (f 1) * (z * extend (mask s y)) := by
    rw [mul_left_comm,hc,mul_left_comm]
  have hu := h.over_field.overlap (hl hx) (hl hy) hc t
  have hv := h.over_field.overlap (h.top_mask ht hr hm hs hx id) (h.top_mask ht hr hm hs hy id) hc' t
  have hz (w : I → F₂) (i) (hi : m 1 i = 0) : mask s w i = 0 := by
    have hh : i ∉ s := (hs i).not.mpr (not_not.mpr hi)
    simp [mask,hh]
  have h1 := h.detect_ratio ht (descend (hl hx)) (hz x) (fun j => (hu j).1) (fun j => (hv j).1)
  have h2 := h.detect_ratio ht (descend (hl hy)) (hz y) (fun j => (hu j).2) (fun j => (hv j).2)
  exact ⟨funext fun j => by simpa [mask,j.property,restrict] using congrFun h1 j.val,
    funext fun j => by simpa [mask,j.property,restrict] using congrFun h2 j.val⟩

end Hankel
end Lemmata.MatmulRank23.Binary.Code
