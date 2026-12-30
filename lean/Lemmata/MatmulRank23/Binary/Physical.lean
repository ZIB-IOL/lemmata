module

public import Lemmata.MatmulRank23.Binary.Pencils
public import Lemmata.MatmulRank23.Binary.FiveSpace

@[expose] public section

namespace Lemmata.MatmulRank23.Binary

open Finset

variable {a b c : Labels} {d : Bool}

theorem Adjacent.six_capacity (h : Adjacent d a b) {z : Test} (hz : rk z = 2)
    (he : (rowsOn b (active a z)).rank ≤ 6) :
    active a z ⊆ silent b (block d z) := by
  have hh : K b (active a z) = block d z := by
    apply Submodule.eq_of_le_of_finrank_le (h z)
    change dim _ ≤ dim _
    have := block_dim d z
    have := K_dim b (active a z)
    omega
  rw [← hh]
  exact subset_silent _ _

theorem Adjacent.seven_rank (h : Adjacent d a b) (hb : EvenDyads b 10)
    {z : Test} (hz : rk z = 2) (hw : weight a z = 8) :
    7 ≤ (rowsOn b (active a z)).rank := by
  by_contra! hle
  have hc := card_le_card (h.six_capacity hz (by omega))
  have := physical_bound hb (rank_two_ruling d hz)
  unfold weight at hw
  omega

/-- The selected span estimate needed on one side of a block. -/
structure Side (d : Bool) (a b : Labels) : Prop where
  adj : Adjacent d a b
  floor : ∀ x, rk x * 3 ≤ weight a x
  short : ∀ z, rk z = 2 → weight a z = 6 ∨ weight a z = 8 →
    2 * (rowsOn b (active a z)).rank ≤ 6 + weight a z

theorem Decomposes.sides (h : Decomposes 3 22 a b c)
    (hb : EvenDyads b 10) (hc : EvenDyads c 10) :
    Side true a b ∧ Side false a c := by
  have h1 := h.forward
  have h2 : Adjacent false a c := h.rotate.rotate.forward.reverse
  refine ⟨⟨h1,h.weight_ge,?_⟩,⟨h2,h.weight_ge,?_⟩⟩
  all_goals
    intro z hz hw
    have hh := h.selected_rank z
    change _ + _ ≤ rk z * 3 + weight a z at hh
    rcases hw with he | he
    · have := h1.rank_le z
      have := h2.rank_le z
      omega
    · have := h1.seven_rank hb hz he
      have := h2.seven_rank hc hz he
      omega

theorem Side.short_rank (h : Side d a b) (ha : EvenDyads a 10)
    {z : Test} (hne : z ≠ 0) (he : 2 ∣ weight a z) (hw : weight a z < 10) :
    rk z = 2 := by
  have := h.floor z
  have := rk_pos hne
  by_cases hz : rk z = 1
  · have := ha z hz he
    omega
  omega

theorem Side.packing (h : Side d a b) (ha : EvenDyads a 10) (hb : EvenDyads b 10)
    {p : ℕ} (hp : PencilBound b p) (hpl : 11 ≤ p)
    {x : Test} (hx : x ≠ 0) {T : Space} (ht : T ≤ block (!d) x)
    (he : ∀ z ∈ T, 2 ∣ weight a z) :
    ∃ F, Packing ((encode a).domRestrict T) F (22 - p) := by
  obtain ⟨R,hr,hrz⟩ := common_ruling (!d) hx
  simp only [Bool.not_not] at hrz
  have hn (z : T) (hz : weight a z = 6 ∨ weight a z = 8) : rk z = 2 := by
    apply h.short_rank ha _ (he _ z.property) (by omega)
    intro h0
    have hh : weight a z = 0 := by rw [h0]; exact wt_zero.trans rfl
    omega
  have hk (z : T) (hz : weight a z = 8) :
      K b (active a z) ≤ R ∧ 2 ≤ dim (K b (active a z)) := by
    have h2 := hn z (Or.inr hz)
    have hl := h.short z h2 (Or.inr hz)
    have := K_dim b (active a z)
    exact ⟨(h.adj z).trans (hrz z (ht z.property) h2).le, by omega⟩
  refine ⟨silent b R, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := physical_bound hb hr
    omega
  · omega
  · intro z hz
    change weight a z = 6 ∨ weight a z = 8 ∨ 10 ≤ weight a z
    by_cases hw : weight a z < 10
    · have hd := he _ z.property
      have h2 := h.short_rank ha (fun h0 => hz (Subtype.ext h0)) hd hw
      have := h.floor z
      omega
    · omega
  · intro z hz
    change weight a z = 6 at hz
    have h2 := hn z (Or.inl hz)
    have hl := h.short z h2 (Or.inl hz)
    rw [← hrz z (ht z.property) h2]
    exact h.adj.six_capacity (z := z.val) h2 (by omega)
  · intro z hz
    obtain ⟨hl,hd⟩ := hk z hz
    have hc := hp R hr _ hl hd
    exact (card_le_card (union_subset (silent_anti hl)
      (subset_silent b (active a z)))).trans (by omega)
  · intro z w hz hw i hi hj ho
    obtain ⟨hl,hd⟩ := hk z hz
    obtain ⟨hl',hd'⟩ := hk w hw
    have hc := hp R hr _ hl hd
    have hy := subset_silent b (active a w)
    have eq := same_pencil hr hl hl' hd hd' ho (subset_silent b (active a z) hi) (hy hj)
    rw [← eq] at hy
    exact (card_le_card (union_subset (subset_silent b (active a z)) hy)).trans (by omega)

end Lemmata.MatmulRank23.Binary
