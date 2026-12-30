module

public import Lemmata.MatmulRank23.Binary.HankelSection

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I A : Type} [Fintype I] {a : Axis → I → F₂}
    {f : Fin 2 → I → F₂} {b : PlaneRows F₂ I} {n : Axis × Axis → I → F₂}
    {q : A → I → F₂}

theorem extend_relation {x y : I → F₂} (h : ∀ i, (x * q i) ⬝ᵥ y = 0)
    {w : I → Ext} (hw : w ∈ rows (extend ∘ q)) : (extend x * w) ⬝ᵥ extend y = 0 := by
  have hh : (extend x * extend y) ⬝ᵥ w = 0 := by
    apply dot_zero_rows _ hw
    intro j
    rw [Function.comp_apply,extend_mul_dot]
    have he : (x * y) ⬝ᵥ q j = (x * q j) ⬝ᵥ y := by simp [dotProduct,mul_right_comm]
    rw [he,h,map_zero]
  simpa [dotProduct,mul_right_comm] using hh

theorem Hankel.over_field (h : Hankel a f b n (rows q)) :
    Hankel (extend ∘ a) (extend ∘ f) (fun r => extend ∘ b r) (extend ∘ n) (rows (extend ∘ q)) := by
  constructor
  · intro i r j p
    simp [extend_mul_dot,h.top,apply_ite inc,inc]
  · intro r s j p
    simp [extend_mul_dot,h.last,apply_ite inc,inc]
  · intro i w hw p
    exact extend_relation (fun j => h.atop i _ (row_mem _ j) p) hw
  · intro i w hw p
    exact extend_relation (fun j => h.alast i _ (row_mem _ j) p) hw

noncomputable abbrev sampleRows (a : Axis → I → F₂) (f : Fin 2 → I → F₂) (t : Ext) :=
  pencil (extend ∘ a) (extend ∘ f) t

omit [Fintype I] in
theorem sample_square (t : Ext) :
    squared (sampleRows a f t) = sampleRows a f (t*t) := by
  funext r j
  have he (x : I → F₂) : extend x j * extend x j = extend x j := congrFun (extend_binary x) j
  fin_cases r <;>
    simp [squared,sampleRows,pencil,← pow_two,CharTwo.add_sq,mul_pow,show ∀ x, extend x j ^ 2 = extend x j
      from fun x => (pow_two _).trans (he x)]

end Lemmata.MatmulRank23.Binary.Code
