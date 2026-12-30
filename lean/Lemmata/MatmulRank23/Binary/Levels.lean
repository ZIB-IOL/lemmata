module

public import Lemmata.MatmulRank23.Binary.TwoBranches

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {k I : Type} [Field k] [Fintype I] [DecidableEq I]

theorem Rigid.zero_set [Infinite k] {m : Fin 2 → I → k} {v : Axis → I → k}
    {N W : Code k I} (h : Rigid m v N W) (hm : Covers m) {s : Finset I}
    {f : I → k} (hf : f ∈ rows m) (hs : ∀ i, i ∈ s ↔ f i = 0)
    {w : I → k} (hw : w ∈ N) (hz : readout m v w = 0) : indicator k s * w ∈ N := by
  obtain ⟨y,hy,hn⟩ := hm.everywhere
  have hp := ratio_cut hy hn h.1 s
    (fun i hi => ⟨f,hf,mt (hs _).mpr hi,fun j hj => (hs _).mp hj⟩)
  exact mul_div_le _ _ (hp.2 w (h.2.1 ⟨hw,hz⟩))

theorem Rigid.ratio_level [Infinite k] [DecidableEq k] {m : Fin 2 → I → k} {v : Axis → I → k}
    {N W : Code k I} (h : Rigid m v N W) (hm : Covers m) {s : Finset I}
    (hs : ∀ i, i ∈ s ↔ m 1 i ≠ 0) (c : k)
    {w : I → k} (hw : w ∈ N) (hz : readout m v w = 0) :
    indicator k (s.filter (fun i => (m 0 / m 1) i = c)) * w ∈ N := by
  apply h.zero_set hm (Submodule.sub_mem _ (row_mem m 0) (Submodule.smul_mem _ c (row_mem m 1))) _ hw hz
  intro i
  rw [mem_filter,hs,Pi.div_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sub_eq_zero]
  by_cases hi : m 1 i = 0
  · have hh : m 0 i ≠ 0 := by
      obtain ⟨r,hr⟩ := hm i
      fin_cases r
      · exact hr
      · exact absurd hi hr
    simp [hi,hh]
  · simp [hi,div_eq_iff]

omit [Fintype I] in
theorem on_levels [DecidableEq k] {C : Code k I} {w f : I → k} {s : Finset I}
    (h : ∀ c, indicator k (s.filter (fun i => f i = c)) * w ∈ C) (g : k → k) :
    (g ∘ f) * (indicator k s * w) ∈ C := by
  let L := s.image f
  have he : (g ∘ f) * (indicator k s * w) =
      ∑ c ∈ L, g c • (indicator k (s.filter (fun i => f i = c)) * w) := by
    funext j
    by_cases hj : j ∈ s
    · have hh : f j ∈ L := mem_image_of_mem f hj
      simp [Finset.sum_apply,indicator,hj,hh,ite_mul]
    · simp [Finset.sum_apply,indicator,hj]
  rw [he]
  exact Submodule.sum_mem _ (fun c _ => Submodule.smul_mem _ _ (h c))

end Lemmata.MatmulRank23.Binary.Code
