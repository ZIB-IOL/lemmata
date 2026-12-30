module

public import Lemmata.MatmulRank23.Binary.RulingCut

@[expose] public section

namespace Lemmata.MatmulRank23.Binary

open Finset

def Limited (a : Labels) (S : Positions) (j m : ℕ) : Prop :=
  ∀ (d : Bool) (x : Test), rk x = 1 → ∀ s ⊆ S, K a s ≤ block d x →
    (rowsOn a s).rank ≤ j → s.card ≤ m

def Threshold (a : Labels) (S : Positions) (k : ℕ) : Prop :=
  Limited a S 3 3 ∧ Limited a S 4 5 ∧ (k = 5 → Limited a S 5 7)

variable {a b c : Labels} {S : Positions} {k : ℕ} {d : Bool}

theorem Threshold.at_end (h : Threshold a S k) (hk : k = 4 ∨ k = 5) :
    Limited a S k (2*k-3) := by
  rcases hk with rfl | rfl
  · exact h.2.1
  · exact h.2.2 rfl

theorem Adjacent.from_threshold (h : Adjacent d a b) (hb : Threshold b S k)
    {x : Test} (hx : rk x = 1) (ha : active a x ⊆ S) :
    let r := (rowsOn b (active a x)).rank
    3 ≤ r ∧ (r ≤ 3 → weight a x ≤ 3) ∧ (r ≤ 4 → weight a x ≤ 5) ∧
      (k = 5 → r ≤ 5 → weight a x ≤ 7) := by
  have hh := h.rank_le x
  rw [hx] at hh
  exact ⟨hh,hb.1 d x hx _ ha (h x),hb.2.1 d x hx _ ha (h x),
    fun he => hb.2.2 he d x hx _ ha (h x)⟩

namespace Decomposes

variable (h : Decomposes 3 22 a b c) (hk : k = 4 ∨ k = 5)
    (ha : ∀ x, active a x ⊆ S) (hb : Threshold b S k) (hc : Threshold c S k)
include h hk ha hb hc

theorem threshold_table {x : Test} (hx : rk x = 1) :
    3 ≤ weight a x ∧ (2 ∣ weight a x → 2*k ≤ weight a x) ∧
    (weight a x ≤ 2*k-3 →
      2 * (rowsOn b (active a x)).rank ≤ weight a x + 3 ∧
      2 * (rowsOn c (active a x)).rank ≤ weight a x + 3) := by
  have hs := h.selected_rank x
  change _ + _ ≤ rk x * 3 + weight a x at hs
  have hw : rk x * 3 ≤ weight a x := h.weight_ge x
  have hl := h.forward.from_threshold hb hx (ha _)
  have hr := h.rotate.rotate.forward.reverse.from_threshold hc hx (ha _)
  dsimp only at hl hr
  omega

theorem threshold_local : EvenDyads a (2*k) ∧ PencilBound a (2*k+1) := by
  have he : EvenDyads a (2*k) := fun _ hx => (h.threshold_table hk ha hb hc hx).2.1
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
  have h2 := h.threshold_table hk ha hb hc hy1
  have h3 := h.threshold_table hk ha hb hc hxy1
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
  have hl := h2.2.2 (by omega)
  have hm := h3.2.2 (by omega)
  obtain ⟨d,hd⟩ := hr.common_block
  have eq := hd y (ht hy) hny (x+y) (ht hxy) hnxy
  have bound (b' : Labels) (hb' : Threshold b' S k) (had : Adjacent d a b')
      (hby : 2 * (rowsOn b' (active a y)).rank ≤ weight a y + 3)
      (hbz : 2 * (rowsOn b' (active a (x+y))).rank ≤ weight a (x+y) + 3) : False := by
    have hh := combined_rank had hy1 eq
    change (rowsOn b' s).rank + 3 ≤ _ at hh
    have hks : K b' s ≤ block d y := by
      unfold s
      rw [K_union]
      exact inf_le_left.trans (had y)
    have := hb'.at_end hk d y hy1 s (union_subset (ha _) (ha _)) hks (by omega)
    omega
  cases d
  · exact bound c hc h.rotate.rotate.forward.reverse hl.2 hm.2
  · exact bound b hb h.forward hl.1 hm.1

end Decomposes
end Lemmata.MatmulRank23.Binary
