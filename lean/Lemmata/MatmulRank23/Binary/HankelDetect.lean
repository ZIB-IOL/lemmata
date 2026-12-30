module

public import Lemmata.MatmulRank23.Binary.HankelRead

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I A : Type} [Fintype I]

omit [Fintype I] in
theorem extend_combination (n : Axis × Axis → I → F₂) (c : Axis × Axis → F₂) :
    extend (∑ p, c p • n p) = ∑ p, inc (c p) • extend (n p) := by
  funext j
  simp only [extend,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Function.comp_apply,map_sum,map_mul,inc]

namespace Hankel

variable {a : Axis → I → F₂} {f : Fin 2 → I → F₂} {b : PlaneRows F₂ I}
    {n : Axis × Axis → I → F₂} {q : A → I → F₂}
    (h : Hankel a f b n (rows q)) {t : Ext} (ht : Regular t)
include h ht

theorem detect {x : I → F₂} (hx : x ∈ rows n)
    (hz : ∀ r j, (sampleRows a f t r * extend (b 0 j)) ⬝ᵥ extend x = 0) : x = 0 := by
  obtain ⟨c,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F₂).mp hx
  have hh (j) := hz 0 j
  have he (j) := hz 1 j
  simp only [extend_combination] at hh he
  have hc (p : Axis × Axis) : c p = 0 := by
    obtain ⟨i,j⟩ := p
    have hu := h.over_field.first_read t j (inc ∘ c)
    have hv := h.over_field.free_read t j (inc ∘ c)
    have hh' : inc (c (0,j)) + t * inc (c (1,j)) = 0 := hu.symm.trans (hh j)
    have he' : inc (c (2,j)) = 0 := hv.symm.trans (he j)
    fin_cases i
    · exact (ht.separate hh').1
    · exact (ht.separate hh').2
    · simpa using he'
  simp [hc]

theorem detect_ratio {x : I → F₂} (hx : x ∈ rows n)
    (hs : ∀ j, sampleRows a f t 1 j = 0 → x j = 0)
    (hz : ∀ j, (sampleRows a f t 1 * extend (b 0 j)) ⬝ᵥ extend x = 0)
    (hw : ∀ j, (sampleRows a f t 1 * extend (b 0 j)) ⬝ᵥ
      (sampleRows a f t 0 / sampleRows a f t 1 * extend x) = 0) : x = 0 := by
  apply h.detect ht hx
  intro r j
  fin_cases r
  · refine Eq.trans ?_ (hw j)
    apply sum_congr rfl
    intro i _
    change sampleRows a f t 0 i * extend (b 0 j) i * extend x i =
      sampleRows a f t 1 i * extend (b 0 j) i * ((sampleRows a f t 0 i / sampleRows a f t 1 i) * extend x i)
    by_cases hi : sampleRows a f t 1 i = 0
    · simp [extend,hs i hi]
    · field_simp
  · exact hz j

end Hankel
end Lemmata.MatmulRank23.Binary.Code
