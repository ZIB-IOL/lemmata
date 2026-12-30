module

public import Lemmata.MatmulRank23.Binary.SliceBasis
public import Lemmata.MatmulRank23.Binary.HankelSupport

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Finset Module

variable {I : Type} [Fintype I] {a b : PlaneRows F₂ I} {n : Axis × Axis → I → F₂}
    {q : Axis → I → F₂}

def sym (a : PlaneRows F₂ I) : Axis → I → F₂ :=
  ![a 0 0,a 0 1 + a 1 0,a 1 1]

def free (a : PlaneRows F₂ I) : Fin 2 → I → F₂ := fun r => a r 2

theorem Slice.symmetric (h : Slice a b n q) : Hankel (sym a) (free a) b n (rows q) := by
  have he (r i w) (hw : w ∈ rows q) (p) : (a r i * w) ⬝ᵥ n p = 0 := by
    obtain ⟨c,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F₂).mp hw
    simp [Finset.mul_sum,sum_dotProduct,smul_dotProduct,h.rel]
  constructor
  · intro i r j p
    obtain ⟨l,k⟩ := p
    fin_cases i <;> fin_cases r <;> fin_cases l <;>
      simp [sym,edge,add_mul,add_dotProduct,h.pairing]
  · exact fun _ _ _ _ => h.pairing _ _ _ _ _
  · intro i w hw p
    fin_cases i <;> simp [sym,add_mul,add_dotProduct,he _ _ w hw]
  · exact fun _ _ hw _ => he _ _ _ hw _

theorem Hankel.restrict_to {a : Axis → I → F₂} {f : Fin 2 → I → F₂}
    (h : Hankel a f b n (rows q)) {s : Finset I} (ha : ∀ j ∉ s, ∀ i, a i j = 0)
    (hf : ∀ j ∉ s, ∀ r, f r j = 0) :
    Hankel (onSet a s) (onSet f s) (fun r => onSet (b r) s) (onSet n s) (rows (onSet q s)) := by
  constructor
  · intro i r j p
    exact (restricted_triple (fun l hl => ha l hl i) _ _).trans (h.top i r j p)
  · intro r u j p
    exact (restricted_triple (fun l hl => hf l hl r) _ _).trans (h.last r u j p)
  · intro i w hw p
    rw [rows_onSet] at hw
    obtain ⟨v,hv,rfl⟩ := hw
    exact (restricted_triple (fun l hl => ha l hl i) _ _).trans (h.atop i v hv p)
  · intro r w hw p
    rw [rows_onSet] at hw
    obtain ⟨v,hv,rfl⟩ := hw
    exact (restricted_triple (fun l hl => hf l hl r) _ _).trans (h.alast r v hv p)

end Lemmata.MatmulRank23.Binary.Code
