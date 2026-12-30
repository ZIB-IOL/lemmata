module

public import Lemmata.MatmulRank23.Binary.TriangleBound

@[expose] public section

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

structure Middle (a : Labels) : Prop where
  three : Capacity a 3 3
  four : Capacity a 4 5
  five : Capacity a 5 8

variable {a b c : Labels}

theorem Middle.short (h : Middle a) : Threshold a univ 4 :=
  ⟨fun d x hx s _ => h.three d x hx s, fun d x hx s _ => h.four d x hx s,
    fun he => absurd he (by decide)⟩

namespace Decomposes

variable (h : Decomposes 3 22 a b c) (hb : Middle b) (hc : Middle c)
include h hb hc

theorem seven_table {x : Test} (hx : rk x = 1) (hw : weight a x ≤ 7) :
    2 * (rowsOn b (active a x)).rank ≤ weight a x + 3 ∧
    2 * (rowsOn c (active a x)).rank ≤ weight a x + 3 := by
  have hh := h.threshold_table (Or.inl rfl) (fun _ => subset_univ _) hb.short hc.short hx
  have hs := h.selected_rank x
  change _ + _ ≤ rk x * 3 + weight a x at hs
  have hl := hb.four _ x hx _ (h.forward x)
  have hr := hc.four _ x hx _ (h.rotate.rotate.forward.reverse x)
  change _ → weight a x ≤ 5 at hl hr
  omega

theorem middle_local : EvenDyads a 8 ∧ PencilBound a 10 := by
  have he : EvenDyads a 8 :=
    (h.threshold_local (Or.inl rfl) (fun _ => subset_univ _) hb.short hc.short).1
  refine ⟨he,?_⟩
  intro R hr T ht hd
  by_contra! hlt
  obtain ⟨U,hu,hdu,heu⟩ := even_subspace a T
  obtain ⟨x,hx,hne⟩ := nonzero_of_dim (S := U) (by omega)
  obtain ⟨y,hy,hny,hnxy⟩ := third_point hd x
  have hxy := T.add_mem (hu hx) hy
  have h1 := he x (hr.one (ht (hu hx)) hne) (heu x hx)
  have hy1 := hr.one (ht hy) hny
  have hxy1 := hr.one (ht hxy) hnxy
  have h2 := h.threshold_table (Or.inl rfl) (fun _ => subset_univ _) hb.short hc.short hy1
  have h3 := h.threshold_table (Or.inl rfl) (fun _ => subset_univ _) hb.short hc.short hxy1
  have h4 := union_weight (encode a y) (encode a (x+y))
  have hyx : y + (x+y) = x := by rw [← add_assoc, add_comm y x, add_assoc,
    ZModModule.add_self, add_zero]
  rw [← map_add, hyx] at h4
  let s := active a y ∪ active a (x+y)
  change 2 * s.card = weight a y + weight a (x+y) + weight a x at h4
  have h5 : weight a x ≤ s.card := by
    apply card_le_card
    intro i hi
    by_contra hn
    have hh : i ∉ active a y ∧ i ∉ active a (x+y) := by simpa [s] using hn
    simp [active, eval_add] at hh
    exact (mem_filter.mp hi).2 (by simpa [hh.1] using hh.2)
  have hupp : s.card ≤ (silent a T)ᶜ.card :=
    card_le_card (union_subset (active_silent hy) (active_silent hxy))
  rw [card_compl, Fintype.card_fin] at hupp
  have hl := h.seven_table hb hc hy1 (by omega)
  have hm := h.seven_table hb hc hxy1 (by omega)
  obtain ⟨d,hd⟩ := hr.common_block
  have eq := hd y (ht hy) hny (x+y) (ht hxy) hnxy
  have bound (b' : Labels) (hb' : Middle b') (had : Adjacent d a b')
      (hby : 2 * (rowsOn b' (active a y)).rank ≤ weight a y + 3)
      (hbz : 2 * (rowsOn b' (active a (x+y))).rank ≤ weight a (x+y) + 3) : False := by
    have hh := combined_rank had hy1 eq
    change (rowsOn b' s).rank + 3 ≤ _ at hh
    have hks : K b' s ≤ block d y := by
      unfold s
      rw [K_union]
      exact inf_le_left.trans (had y)
    have := hb'.five d y hy1 s hks (by omega)
    have := hb'.four d y hy1 s hks
    omega
  cases d
  · exact bound c hc h.rotate.rotate.forward.reverse hl.2 hm.2
  · exact bound b hb h.forward hl.1 hm.1

end Decomposes

theorem middle_physical (hm : Globally Middle) : Globally (fun a => PhysicalBound a 8) :=
  physical_eight (fun h => (h.middle_local (hm h.rotate) (hm h.rotate.rotate)).2)
    (fun h => (h.middle_local (hm h.rotate) (hm h.rotate.rotate)).1)

end Lemmata.MatmulRank23.Binary
