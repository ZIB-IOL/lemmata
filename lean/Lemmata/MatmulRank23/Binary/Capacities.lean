module

public import Lemmata.MatmulRank23.Binary.Odd

@[expose] public section

namespace Lemmata.MatmulRank23.Binary

open Finset

variable {a b : Labels} {d : Bool} {s : Positions} {x : Test}

theorem even_kernel (a : Labels) (s : Positions) :
    ∃ T : Space, T ≤ K a s ∧ 8 ≤ dim T + (rowsOn a s).rank ∧
      (∀ z ∈ T, 2 ∣ weight a z) ∧ (∀ z ∈ K a s, 2 ∣ weight a z → z ∈ T) := by
  classical
  let S := K a s
  let l := (parity a).domRestrict S
  let U := LinearMap.ker l
  refine ⟨U.map S.subtype, Submodule.map_subtype_le _ _, ?_, ?_, ?_⟩
  · rw [dim, Submodule.finrank_map_subtype_eq]
    have hc : dim (K a s) ≤ Module.finrank F₂ U + 1 := codim_one l
    have := K_dim a s
    omega
  · rintro _ ⟨z,hz,rfl⟩
    exact (parity_weight _ _).mp hz
  · intro z hz he
    exact ⟨⟨z,hz⟩,(parity_weight _ _).mpr he,rfl⟩

namespace Side

variable (h : Side d a b) (ha : EvenDyads a 10) (hb : EvenDyads b 10)
    (hx : x ≠ 0) (hk : K a s ≤ block (!d) x)
include h ha hb hx hk

theorem first_caps (hp : PencilBound b 11) :
    ((rowsOn a s).rank ≤ 3 → s.card ≤ 2) ∧
    ((rowsOn a s).rank ≤ 4 → s.card ≤ 4) := by
  classical
  obtain ⟨T,ht,hd,he,_⟩ := even_kernel a s
  obtain ⟨F,hf⟩ := h.packing ha hb hp le_rfl hx (ht.trans hk) he
  have hs : ∀ z : T, supp ((encode a).domRestrict T z) ⊆ sᶜ :=
    fun z => active_compl (ht z.property)
  constructor
  · intro hr
    have := hf.five_space hs (show 5 ≤ dim T by omega)
    rw [card_compl, Fintype.card_fin] at this
    omega
  · intro hr
    have := hf.four_space hs (show 4 ≤ dim T by omega)
    rw [card_compl, Fintype.card_fin] at this
    omega

theorem last_caps (h7 : Dyads a 7) (hp : PencilBound b 12) :
    ((rowsOn a s).rank ≤ 5 → s.card ≤ 6) ∧
    ((rowsOn a s).rank ≤ 6 → s.card ≤ 8) := by
  classical
  obtain ⟨T,ht,hd,he,he'⟩ := even_kernel a s
  obtain ⟨F,hf⟩ := h.packing ha hb hp (by decide) hx (ht.trans hk) he
  have hs : ∀ z : T, supp ((encode a).domRestrict T z) ⊆ sᶜ :=
    fun z => active_compl (ht z.property)
  constructor
  · intro hr
    have := hf.three_space hs (by decide) (show 3 ≤ dim T by omega)
    rw [card_compl, Fintype.card_fin] at this
    omega
  · intro hr
    have hu : ∀ z ∈ K a s, z ∉ T → 7 ≤ weight a z := by
      intro z hz hn
      have hne : ¬2 ∣ weight a z := fun hw => hn (he' z hz hw)
      have hz0 : z ≠ 0 := by
        intro heq
        exact hn (heq.symm ▸ T.zero_mem)
      have hw := h.floor z
      have := rk_pos hz0
      by_cases h1 : rk z = 1
      · exact h7 _ h1
      · omega
    have hh := extend_total a ht hu (hf.even_total (show 2 ≤ dim T by omega))
    have hc : 8 ≤ Fintype.card (K a s) := by
      rw [binary_size]
      have := K_dim a s
      exact Nat.pow_le_pow_right (by decide : 0 < 2) (show 3 ≤ dim (K a s) by omega)
    have hw := weight_sum_le a (fun z : K a s => z.val) (by intros; rfl) sᶜ
      (fun z => active_compl z.property)
    rw [card_compl, Fintype.card_fin] at hw
    by_contra! hle
    have hl := hw.trans (Nat.mul_le_mul_right _ (show 22 - s.card ≤ 13 by omega))
    unfold weight at hh
    omega

end Side
end Lemmata.MatmulRank23.Binary
