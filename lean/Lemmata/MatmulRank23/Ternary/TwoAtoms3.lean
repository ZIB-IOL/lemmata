module

public import Lemmata.MatmulRank23.Ternary.TwoAtoms2

/-!
# Disjoint atoms in different slots (3 of 5)
-/

@[expose] public section

namespace Lemmata.MatmulRank23.Ternary.Ds

open Matrix Module Submodule Finset Splice
open scoped Classical

noncomputable section

section

variable {K I : Type} [Field K] [Fintype I] {U V E F A B C D S R : Space K I}
    {x y z w u v : I → K} {i j k : I} {s t r : Set I}

section

variable {a b c : I → M F₃} {P Q L : Lines F₃} {X Y Z : M F₃}
    {H G : Family F₃} {d e : Set I}

/-- For two disjoint atoms there are at least two positions outside
    the supports of both associated rulings. -/
theorem Stage.at_least_two (h : Stage a b c P Q s d e) :
    2 ≤ (same (cRead a s (normal Q)) (rRead c s (normal P))).ncard := by
  apply h.frame.at_least_two
  intro hk
  refine ⟨h.broad hk,?_⟩
  have hh := h.swap.broad
  rw [reverse_cols,reverse_rows,reverse_cols,reverse_rows,joint_symm] at hh
  exact hh hk

end

def Strong (U E F : Space K I) (x : I → K) :=
  (band U x).ncard ≤ cost (crossed E F) (band U x)

structure Penalty (U V E F : Space F₃ I) : Prop extends OpenGap U V E F where
  low : finrank F₃ (joint U V E F) = 6
  more : 2 ≤ (same U V).ncard

section

variable {U V E F A B C D S R : Space F₃ I} {x y z w u v : I → F₃}

namespace Penalty

variable (h : Penalty U V E F)
include h

theorem pair_good (hx : Lane U x) (hy : Lane U y) (ha : Apart F₃ x y) :
    Strong U E F x ∨ Strong U E F y := by
  have hh := h.lower (band U x ∪ band U y)
  rw [h.low,Set.ncard_union_eq (band_disjoint h.two hx.mem hy.mem ha)] at hh
  have := cost_split (crossed E F) (band U x) (band U y)
  unfold Strong
  omega

theorem strong_pair :
    ∃ x y z, Trio U x y z ∧ Strong U E F x ∧ Strong U E F y := by
  obtain ⟨x,y,z,ht⟩ := h.trio h.far
  rcases h.pair_good ht.fst ht.snd ht.left with hx|hy
  · rcases h.pair_good ht.snd ht.last ht.tail with hy|hz
    · exact ⟨_,_,_,ht,hx,hy⟩
    exact ⟨_,_,_,ht.cycle.cycle,hz,hx⟩
  rcases h.pair_good ht.fst ht.last ht.right with hx|hz
  · exact ⟨_,_,_,ht,hx,hy⟩
  exact ⟨_,_,_,ht.cycle,hy,hz⟩

theorem axis : ∃ v ∈ V, v ≠ 0 ∧ absent U ⊆ zeros v := by
  have hh := cost_increase V (show gap U V ⊆ spots E from fun i _ => h.face.full i)
  rw [cross_comm,h.charges.2] at hh
  have hk := Frame.gap_limit U V E F
  rw [h.low,h.short] at hk
  obtain ⟨v,hv,hv0,he⟩ := annihilating_word h.two' (t := gap U V) (by omega)
  refine ⟨v,hv,hv0,fun _ hi hn => ?_⟩
  exact he ⟨hi,supp_sub hv hn⟩ hn

theorem count_axis (hv : v ∈ V) (hv0 : v ≠ 0) (he : absent U ⊆ zeros v) :
    (spots U ∩ zeros v).ncard ≤ 4 := by
  have := pair_ncard he (show spots U ∩ zeros v ⊆ zeros v from Set.inter_subset_right)
    (Set.disjoint_left.mpr fun _ hi hj => hi hj.1)
  have := (h.back.weight v hv hv0).1
  have := zeros_card v
  have := h.size
  have := h.far
  omega

theorem matches_two (hv : v ∈ V) (he : absent U ⊆ zeros v)
    (hx : Lane U x) (hc : Strong U E F x) :
    2 ≤ (band U x ∩ zeros v).ncard := by
  obtain ⟨t,ht,hd⟩ := hx.duo h.toLocked h.far
  have hm : t.ncard ≤ cost (crossed E F) t := by
    have hh := cost_split (crossed E F) t (band U x \ t)
    rw [Set.union_sdiff_self,Set.union_eq_self_of_subset_left ht] at hh
    have := cost_le (crossed E F) (band U x \ t)
    have := Set.ncard_sdiff_add_ncard_of_subset ht
    unfold Strong at hc
    omega
  have hh := h.match_gap hv (Set.inter_subset_left.trans he) hd
    ((subcost U ht).trans (one_band h.two hx.mem hx.ne)) hm
  exact hd.size.ge.trans (Set.ncard_mono (Set.subset_inter ht hh))

theorem all_three (ht : Trio U x y z)
    (hx : Strong U E F x) (hy : Strong U E F y) (hz : Strong U E F z) : False := by
  obtain ⟨v,hv,hv0,he⟩ := h.axis
  have hm := triple_ncard (t := spots U ∩ zeros v)
    (show band U x ∩ zeros v ⊆ _ from Set.inter_subset_inter_left _ Set.sdiff_subset)
    (show band U y ∩ zeros v ⊆ _ from Set.inter_subset_inter_left _ Set.sdiff_subset)
    (show band U z ∩ zeros v ⊆ _ from Set.inter_subset_inter_left _ Set.sdiff_subset)
    (Disjoint.mono Set.inter_subset_left Set.inter_subset_left
      (band_disjoint h.two ht.fst.mem ht.snd.mem ht.left))
    (Disjoint.mono Set.inter_subset_left Set.inter_subset_left
      (band_disjoint h.two ht.fst.mem ht.last.mem ht.right))
    (Disjoint.mono Set.inter_subset_left Set.inter_subset_left
      (band_disjoint h.two ht.snd.mem ht.last.mem ht.tail))
  have := h.matches_two hv he ht.fst hx
  have := h.matches_two hv he ht.snd hy
  have := h.matches_two hv he ht.last hz
  have := h.count_axis hv hv0 he
  omega

theorem low_four (hx : Lane U x) (hc : Strong U E F x) (hs : (band U x).ncard = 4) :
    cost V (band U x) ≤ 1 := by
  by_contra! hh
  have he := h.joint_band hx.mem hx.ne
  rw [h.short,h.low] at he
  have := h.price hx.mem hx.ne
  have := cost_mono (show crossed E V ≤ joint U V E F from le_sup_right) (band U x)
  unfold Strong at hc
  rw [cost_replaced E h.right ((h.price hx.mem hx.ne).trans hh)] at hc
  omega

theorem twice (hx : Lane U x) (hy : Lane U y) (ha : Apart F₃ x y)
    (hc : Strong U E F x) (hd : Strong U E F y) (hs : (band U x).ncard = 4) :
    2 ≤ (band U x ∩ absent V).ncard := by
  obtain ⟨v,hv,hv0,he⟩ := h.axis
  have hm := h.matches_two hv he hy hd
  have hh : ¬ band U x ⊆ zeros v := by
    intro hn
    have := pair_ncard (show band U x ⊆ spots U ∩ zeros v from Set.subset_inter
      Set.sdiff_subset hn) (show band U y ∩ zeros v ⊆ spots U ∩ zeros v from
        Set.inter_subset_inter_left _ Set.sdiff_subset)
      (Disjoint.mono_right Set.inter_subset_left (band_disjoint h.two hx.mem hy.mem ha))
    have := h.count_axis hv hv0 he
    omega
  obtain ⟨i,hi,hi'⟩ := Set.not_subset.mp hh
  refine (h.matches_two hv he hx hc).trans (Set.ncard_mono ?_)
  exact fun _ hj => ⟨hj.1,fun hn => hj.2
    (one_support (h.low_four hx hc hs) hv hi (not_not.mp hi') hj.1 hn)⟩

theorem impossible : False := by
  obtain ⟨x,y,z,ht,hx,hy⟩ := h.strong_pair
  have hf := h.filled h.far ht (by
    intro w hw ha hb hc
    exact h.all_three ⟨ht.fst,ht.snd,hw,ht.left,ha,hb⟩ hx hy
      ((h.pair_good ht.last hw hc).resolve_left (h.all_three ht hx hy)))
  have hh : (band U x ∩ absent V).ncard + (band U y ∩ absent V).ncard ≤
      (gap V U).ncard := pair_ncard (fun _ hi => ⟨hi.2,hi.1.1⟩)
        (fun _ hi => ⟨hi.2,hi.1.1⟩)
        (Disjoint.mono Set.inter_subset_left Set.inter_subset_left
          (band_disjoint h.two ht.fst.mem ht.snd.mem ht.left))
  have hk := gap_card V U
  rw [same,Set.inter_comm,← same] at hk
  have := h.more
  have := h.back.few
  have := h.twice ht.fst ht.snd ht.left hx hy hf.1
  have := h.twice ht.snd ht.fst ht.left.symm hy hx hf.2.1
  omega

end Penalty

theorem Frame.extra_seven (h : Frame U V E F) (ht : 2 ≤ (same U V).ncard)
    (hf : (same U V).ncard < (absent U).ncard) :
    finrank F₃ (joint U V E F) = 7 := by
  by_contra hn
  have hg : (gap U V).Nonempty :=
    Set.nonempty_of_ncard_ne_zero (by have := gap_card U V;omega)
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h.low_extra (by have := h.seven;omega) hg
  have hh : Locked U V E F := ⟨h,h₃,h₂⟩
  have he : (absent U).ncard = 4 := by
    by_cases h₅ : (same U V).ncard ≤ 2
    · exact hh.four h₅
    have := h.face.few
    omega
  exact Penalty.impossible ⟨⟨hh,he,by omega⟩,h₁,ht⟩

end

/-- The outstanding low-rank scenario with the same missing columns
    on both sides, oriented to make F restriction injective. -/
structure Equal (U V E F : Space F₃ I) : Prop extends Frame U V E F where
  low : finrank F₃ (joint U V E F) ≤ 6
  fee : cost F (spots U) = 5
  coincide : spots U = spots V

section

variable {U V E F A B C D S R : Space F₃ I} {x y z w u v : I → F₃}

theorem Frame.equal_case (h : Frame U V E F) (ht : 2 ≤ (same U V).ncard)
    (hl : finrank F₃ (joint U V E F) ≤ 6) : Equal U V E F ∨ Equal V U F E := by
  have hh {U V E F : Space F₃ I} (h : Frame U V E F) (ht : 2 ≤ (same U V).ncard)
      (hl : finrank F₃ (joint U V E F) ≤ 6) : spots V ⊆ spots U := by
    intro i hi
    by_contra hn
    have := (show (gap U V).Nonempty from ⟨i,hn,hi⟩).ncard_pos
    have := gap_card U V
    have := h.extra_seven ht (by omega)
    omega
  have hl' : finrank F₃ (joint V U F E) ≤ 6 := by rw [joint_symm];exact hl
  have he := Set.Subset.antisymm (hh h.swap (by rw [same,Set.inter_comm];exact ht) hl')
    (hh h ht hl)
  by_cases hn : cost F (spots U) = 5
  · exact Or.inl ⟨h,hl,hn,he⟩
  refine Or.inr ⟨h.swap,hl',?_,he.symm⟩
  have h₁ := h.one_private
  have h₂ := h.swap.one_private
  have h₃ := cost_bound F (spots U)
  have h₄ := cost_bound E (spots V)
  rw [← he] at h₂ h₄ ⊢
  have := h.five
  have := h.five'
  by_contra hc
  have := h.lower (spots U)
  have hu := (h.upper (spots U)).trans (Nat.add_le_add_right (cost_bound _ _) _)
  have hv : cost V (spots U) = 2 := (cost_clear_on he.ge).trans h.two'
  rw [hv,cost_clear_on (Set.Subset.refl _),h.two,
    show cost E (spots U) = 4 by omega,show cost F (spots U) = 4 by omega] at hu
  have := h.long
  omega

namespace Equal

variable (h : Equal U V E F)
include h

theorem six : finrank F₃ (crossed U F) = 6 ∧ finrank F₃ (joint U V E F) = 6 := by
  have := h.gain
  have := h.low
  have := h.fee
  have := finrank_mono (show crossed U F ≤ joint U V E F from le_sup_left)
  omega

theorem same_products : joint U V E F = crossed U F :=
  (Submodule.eq_of_le_of_finrank_eq le_sup_left (h.six.1.trans h.six.2.symm)).symm

theorem cross_le : crossed E V ≤ crossed U F := h.same_products ▸
  (show crossed E V ≤ joint U V E F from le_sup_right)

theorem partners (hx : x ∈ U) (hx0 : x ≠ 0) : cost F (band U x) ≤ 2 := by
  have := h.band_upper hx hx0
  have := h.fee
  have := h.six
  omega

theorem coactive (hx : x ∈ U) (hx0 : x ≠ 0) :
    cost E (band U x) ≤ cost F (band U x) :=
  (cost_increase E (s := band U x) (Set.sdiff_subset.trans h.coincide.le)).trans
    ((cost_mono h.cross_le _).trans (cost_compressed (one_band h.two hx hx0) _))

theorem double_bar (hx : x ∈ U) (hx0 : x ≠ 0) (hh : 2 ≤ cost V (band U x)) :
    cost (crossed E F) (band U x) ≤ 2 := by
  rw [cost_replaced E h.right ((h.partners hx hx0).trans hh)]
  exact (cost_mono h.cross_le _).trans
    ((cost_compressed (one_band h.two hx hx0) F).trans (h.partners hx hx0))

theorem cheap (hx : x ∈ U) (hx0 : x ≠ 0) (hh : cost F (band U x) ≤ 1) :
    cost (crossed E F) (band U x) ≤ 1 :=
  (cost_compressed ((h.coactive hx hx0).trans hh) F).trans hh

theorem limit (hx : x ∈ U) (hx0 : x ≠ 0) :
    cost (crossed E F) (band U x) ≤ 3 := by
  by_cases hv : 2 ≤ cost V (band U x)
  · exact (h.double_bar hx hx0 hv).trans (by decide)
  by_cases hg : cost F (band U x) ≤ 1
  · exact (h.cheap hx hx0 hg).trans (by decide)
  obtain ⟨i,hi⟩ := Set.nonempty_of_ncard_ne_zero
    (show (band U x).ncard ≠ 0 by have := cost_le F (band U x);omega)
  have hh := h.upper (band U x)
  rw [h.same_products] at hh
  have := cost_pos hi hi.1
  have := cost_pos hi (show Hit V i from h.coincide.le hi.1)
  have := h.partners hx hx0
  have := h.coactive hx hx0
  have := cost_compressed (one_band h.two hx hx0) F
  have hm := Nat.mul_le_mul
    (show cost E (band U x) - cost U (band U x) ≤ 1 by omega)
    (show cost F (band U x) - cost V (band U x) ≤ 1 by omega)
  omega

end Equal

namespace Quartet

variable (q : Quartet U)

omit [Fintype I] in
theorem cover_four : q.set 0 ∪ q.set 1 ∪ q.set 2 ∪ q.set 3 = spots U := by
  refine Set.Subset.antisymm (Set.union_subset
    (Set.union_subset (Set.union_subset (q.sub _) (q.sub _)) (q.sub _)) (q.sub _)) ?_
  rw [← q.cover]
  apply Set.iUnion_subset
  intro i
  rcases (show ∀ i : Fin 4, i=0 ∨ i=1 ∨ i=2 ∨ i=3 by decide) i with rfl|rfl|rfl|rfl
  · exact Set.subset_union_left.trans (Set.subset_union_left.trans Set.subset_union_left)
  · exact Set.subset_union_right.trans (Set.subset_union_left.trans Set.subset_union_left)
  · exact Set.subset_union_right.trans Set.subset_union_left
  exact Set.subset_union_right

theorem cost_sum (A : Space F₃ I) :
    cost A (spots U) ≤ cost A (q.set 0) + cost A (q.set 1) +
      cost A (q.set 2) + cost A (q.set 3) := by
  rw [← q.cover_four]
  have := cost_split A (q.set 0 ∪ q.set 1 ∪ q.set 2) (q.set 3)
  have := cost_split A (q.set 0 ∪ q.set 1) (q.set 2)
  have := cost_split A (q.set 0) (q.set 1)
  omega

end Quartet

abbrev Rich (q : Quartet U) (E F : Space F₃ I) (i : Fin 4) :=
  3 ≤ cost (crossed E F) (q.set i)

namespace Equal

variable (h : Equal U V E F) (q : Quartet U)
include h q

theorem local_total :
    11 ≤ cost (crossed E F) (spots U) ∧ (spots U).ncard ≤ 13 := by
  have hh (i : Fin 4) : cost (crossed E F) (q.set i) ≤ 3 := h.limit (q.mem i) (q.nz i)
  have := hh 0
  have := hh 1
  have := hh 2
  have := hh 3
  have := q.cost_sum (crossed E F)
  have := h.lower (spots U)
  have := h.six
  have := h.long
  omega

theorem two_partner (i : Fin 4) : cost F (q.set i) = 2 := by
  by_contra hn
  have he : cost (crossed E F) (q.set i) ≤ 1 := h.cheap (q.mem i) (q.nz i)
    (by have := h.partners (q.mem i) (q.nz i);unfold Quartet.set at hn;omega)
  have hh (i : Fin 4) : cost (crossed E F) (q.set i) ≤ 3 := h.limit (q.mem i) (q.nz i)
  have := hh 0
  have := hh 1
  have := hh 2
  have := hh 3
  have := q.cost_sum (crossed E F)
  have := h.local_total q
  rcases (show ∀ i : Fin 4, i=0 ∨ i=1 ∨ i=2 ∨ i=3 by decide) i with rfl|rfl|rfl|rfl <;> omega

theorem rich : ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
    Rich q E F i ∧ Rich q E F j ∧ Rich q E F k := by
  have hh (i : Fin 4) : cost (crossed E F) (q.set i) ≤ 3 := h.limit (q.mem i) (q.nz i)
  have := hh 0
  have := hh 1
  have := hh 2
  have := hh 3
  have := q.cost_sum (crossed E F)
  have := h.local_total q
  by_contra! hn
  have := hn 0 1 2 (by decide) (by decide) (by decide)
  have := hn 0 1 3 (by decide) (by decide) (by decide)
  have := hn 0 2 3 (by decide) (by decide) (by decide)
  have := hn 1 2 3 (by decide) (by decide) (by decide)
  unfold Rich at *
  omega

theorem rich_kill {i : Fin 4} (hi : Rich q E F i) :
    ∃ v ∈ V, v ≠ 0 ∧ q.set i ⊆ zeros v := by
  apply annihilating_word h.two'
  by_contra! hh
  have := h.double_bar (q.mem i) (q.nz i) hh
  exact Nat.not_succ_le_self _ (hi.trans this)

theorem rich_pair {i j : Fin 4} (hi : Rich q E F i) (hj : Rich q E F j) (hne : i ≠ j)
    (_hu : u ∈ V) (hu' : u ≠ 0) (hi' : q.set i ⊆ zeros u)
    (hv : v ∈ V) (hv' : v ≠ 0) (hj' : q.set j ⊆ zeros v) :
    Apart F₃ u v := by
  refine ⟨hu',fun hn => ?_⟩
  obtain ⟨r,rfl⟩ := mem_span_singleton.mp hn
  have hk := pair_ncard (t := band V (r • u))
    (show q.set i ⊆ band V (r • u) from fun k hk =>
      ⟨h.coincide.le (q.sub i hk),not_not.mpr (by rw [Pi.smul_apply,miss_zero.mp (hi' hk),smul_zero])⟩)
    (fun _ hk => ⟨h.coincide.le (q.sub j hk),hj' hk⟩) (q.disjoint hne)
  have := h.toFrame.swap.line_size (t := band V (r • u)) Set.sdiff_subset (one_band h.two' hv hv')
  have := hi.trans (cost_le _ _)
  have := hj.trans (cost_le _ _)
  have := h.local_total q
  have := h.size
  have he := seats_card V
  rw [← h.coincide] at he
  omega

end Equal

end

theorem mute_cost (A : Space K I) (s t : Set I) :
    cost (mute A s) t + cost A s = cost A (s ∪ t) := by
  have he : mute (mute A s) t = mute A (s ∪ t) := by
    refine le_antisymm ?_ ?_
    · exact fun _ hx => ⟨hx.1.1,Splice.discard.mpr fun _ hi => hi.elim
        (Splice.discard.mp hx.1.2 _) (Splice.discard.mp hx.2 _)⟩
    exact fun _ hx => ⟨⟨hx.1,Splice.discard.mpr fun _ hi =>
      Splice.discard.mp hx.2 _ (Or.inl hi)⟩,Splice.discard.mpr fun _ hi =>
      Splice.discard.mp hx.2 _ (Or.inr hi)⟩
  have := cost_pay A s
  have := cost_pay A (s ∪ t)
  have := cost_pay (mute A s) t
  unfold mute at *
  rw [← he] at *
  omega

section

variable {U V E F A B C D S R : Space F₃ I} {x y z w u v : I → F₃}

namespace Equal

variable (h : Equal U V E F) (q : Quartet U)
include h q

theorem private_word (g : Fin 4) :
    ∃ x ∈ F, ∃ i ∈ q.set g, x i ≠ 0 ∧ ∀ l, g ≠ l → ∀ j ∈ q.set l, x j = 0 := by
  have hh := band_sum F (q.mem g)
  change _ + cost F (q.set g) ≤ _ at hh
  rw [h.two_partner q g,h.six.1] at hh
  obtain ⟨x,hx,hx0,hx'⟩ := short_word (A := F) (t := supp (q.word g))
    (by rw [h.five'];omega)
  have hr : ∃ i ∈ spots U, x i ≠ 0 := by
    by_contra! hz
    exact hx0 (h.none_zero h.fee.ge hx hz)
  obtain ⟨i,hi,hi'⟩ := hr
  exact ⟨_,hx,_,⟨hi,hx' hi'⟩,hi',fun _ hn _ hj => by_contra fun hd =>
    Set.disjoint_left.mp (q.disjoint hn) ⟨hj.1,hx' hd⟩ hj⟩

theorem combined_cost {g l : Fin 4} (hne : g ≠ l) :
    cost F (q.set g ∪ q.set l) ≤ 3 := by
  obtain ⟨a,b,ha,hb,hc,hd,he⟩ :=
    (show ∀ g l : Fin 4, g ≠ l → ∃ a b, a ≠ b ∧ a ≠ g ∧ a ≠ l ∧ b ≠ g ∧ b ≠ l
      by decide) g l hne
  obtain ⟨x,hx,i,hi,hi',hx'⟩ := h.private_word q a
  obtain ⟨y,hy,j,hj,hj',hy'⟩ := h.private_word q b
  let T := q.set g ∪ q.set l
  have hx'' : x ∈ mute F T :=
    ⟨hx,Splice.discard.mpr fun _ hk => hk.elim (hx' _ hb _) (hx' _ hc _)⟩
  have hy'' : y ∈ mute F T :=
    ⟨hy,Splice.discard.mpr fun _ hk => hk.elim (hy' _ hd _) (hy' _ he _)⟩
  have hp : Pair (mute F T) i j := ⟨⟨_,hx'',hi'⟩,y,⟨hy'',hy' _ ha.symm _ hi⟩,hj'⟩
  have := hp.loss
  have := cost_pay F T
  have := h.five'
  unfold T mute at *
  omega

theorem shared_cost (g l : Fin 4) :
    cost (mute F (q.set g)) (q.set l) ≤ 1 := by
  have hh := mute_cost F (q.set g) (q.set l)
  rw [h.two_partner q g] at hh
  by_cases hn : g = l
  · subst l
    rw [Set.union_self,h.two_partner q g] at hh
    omega
  have := h.combined_cost q hn
  omega

theorem shared (g l : Fin 4) (hx : x ∈ F) (hx' : ∀ i ∈ q.set g, x i = 0)
    (hy : y ∈ F) (hy' : ∃ i ∈ q.set l, y i ≠ 0)
    (hy'' : ∀ j, l ≠ j → ∀ k ∈ q.set j, y k = 0) :
    ∃ r : F₃, ∀ i ∈ q.set l, x i = r*y i := by
  by_cases hn : l = g
  · exact ⟨0,fun _ hi => by rw [zero_mul];exact hx' _ (hn ▸ hi)⟩
  obtain ⟨i,hi,hi'⟩ := hy'
  exact cost_one (h.shared_cost q g l) (show y ∈ _ from ⟨hy,Splice.discard.mpr (hy'' _ hn)⟩)
    hi hi' ⟨hx,Splice.discard.mpr hx'⟩

theorem private_line (l : Fin 4) :
    ∃ x ∈ F, (∃ i ∈ q.set l, x i ≠ 0) ∧
      (∀ j, l ≠ j → ∀ i ∈ q.set j, x i = 0) ∧
      (∀ v ∈ V, ∃ r : F₃, ∀ i ∈ q.set l, v i = r*x i) := by
  obtain ⟨x,hx,i,hi,hi',he⟩ := h.private_word q l
  obtain ⟨g,k,_,hne,_,_,hg,hk,_⟩ := h.rich q
  obtain ⟨u,hu,hu',hu''⟩ := h.rich_kill q hg
  obtain ⟨v,hv,hv',hv''⟩ := h.rich_kill q hk
  have ha := h.rich_pair q hg hk hne hu hu' hu'' hv hv' hv''
  obtain ⟨r,hr⟩ := h.shared q g l (h.right hu) (fun _ hi => miss_zero.mp (hu'' hi))
    hx ⟨_,hi,hi'⟩ he
  obtain ⟨s,hs⟩ := h.shared q k l (h.right hv) (fun _ hi => miss_zero.mp (hv'' hi))
    hx ⟨_,hi,hi'⟩ he
  refine ⟨x,hx,⟨_,hi,hi'⟩,he,?_⟩
  intro w hw
  obtain ⟨a,b,rfl⟩ := ha.expand h.two' hu hv hw
  exact ⟨a*r+b*s,fun j hj => by
    rw [Pi.add_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,hr j hj,hs j hj,
      add_mul,mul_assoc,mul_assoc]⟩

theorem unit (l : Fin 4) : cost V (q.set l) = 1 := by
  obtain ⟨x,_,⟨i,hi,_⟩,_,he⟩ := h.private_line q l
  exact le_antisymm (cost_by he) (cost_pos hi (h.coincide.le (q.sub _ hi)))

theorem shared_local (g l : Fin 4) (hx : x ∈ F) (hx' : ∀ i ∈ q.set g, x i = 0) :
    retain F₃ (q.set l) x ∈ localWords V (q.set l) := by
  obtain ⟨y,hy,⟨i,hi,hi'⟩,he,hh⟩ := h.private_line q l
  obtain ⟨r,hr⟩ := h.shared q g l hx hx' hy ⟨_,hi,hi'⟩ he
  obtain ⟨v,hv,hv'⟩ := h.coincide.le (q.sub _ hi)
  obtain ⟨s,hs⟩ := hh _ hv
  have hn := left_ne_zero_of_mul (show s * y i ≠ 0 by rw [← hs i hi];exact hv')
  refine ⟨(r/s) • v,smul_mem _ _ hv,retained ?_⟩
  exact fun j hj => by
    rw [Pi.smul_apply,smul_eq_mul,hs j hj,hr j hj,← mul_assoc,div_mul_cancel₀ _ hn]

theorem through (g l : Fin 4) :
    localWords (V ⊔ mute F (q.set g)) (q.set l) = localWords V (q.set l) := by
  refine le_antisymm ?_ (Submodule.map_mono le_sup_left)
  rw [localWords,Submodule.map_sup]
  apply sup_le le_rfl
  rintro _ ⟨x,hx,rfl⟩
  exact h.shared_local q g l hx.1 (Splice.discard.mp hx.2)

end Equal

end

omit [Fintype I] in
theorem local_crossing (hx : x ∈ A) (hy : retain K s y ∈ localWords B s) :
    retain K s (x*y) ∈ localWords (crossed A B) s := by
  obtain ⟨z,hz,he⟩ := hy
  exact ⟨_,crossing hx hz,retained fun _ hi => congrArg (_ * ·) (agree_iff.mp he _ hi)⟩

omit [Fintype I] in
theorem local_join (hx : x ∈ A) (hy : retain K s y ∈ localWords B s)
    (hz : z ∈ A) (hw : retain K s w ∈ localWords B s) :
    retain K s (x*y + z*w) ∈ localWords (crossed A B) s := by
  rw [map_add]
  exact add_mem (local_crossing hx hy) (local_crossing hz hw)

section

variable {U V E F A B C D S R : Space F₃ I} {x y z w u v : I → F₃}

namespace Equal

variable (h : Equal U V E F) (q : Quartet U)
include h q

theorem on_two {i j : Fin 4} (hne : i ≠ j) (l : Fin 4) (hx : x ∈ crossed U F)
    (hi : ∀ k ∈ q.set i, x k = 0) (hj : ∀ k ∈ q.set j, x k = 0) :
    retain F₃ (q.set l) x ∈ localWords (crossed U V) (q.set l) := by
  rw [cross_comm,cross_two _ q.dim (q.mem i) (q.mem j) (q.apart _ _ hne)] at hx
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_sup.mp hx
  obtain ⟨y,hy,rfl⟩ := lifted ha
  obtain ⟨z,hz,rfl⟩ := lifted hb
  refine local_join (q.mem i) (h.shared_local q j l hy ?_)
    (q.mem j) (h.shared_local q i l hz ?_)
  · intro k hk
    have hh := hj k hk
    rw [Pi.add_apply,Pi.mul_apply,Pi.mul_apply,not_not.mp hk.2,zero_mul,add_zero] at hh
    exact (mul_eq_zero.mp hh).resolve_left
      (hit_band q.dim (q.mem j) (q.mem i) (q.apart _ _ hne.symm) hk)
  intro k hk
  have hh := hi k hk
  rw [Pi.add_apply,Pi.mul_apply,Pi.mul_apply,not_not.mp hk.2,zero_mul,zero_add] at hh
  exact (mul_eq_zero.mp hh).resolve_left
    (hit_band q.dim (q.mem i) (q.mem j) (q.apart _ _ hne) hk)

theorem propagate {i j k : Fin 4} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hj : Rich q E F j) (hk : Rich q E F k) (l : Fin 4) :
    localWords (crossed (U ⊔ mute E (q.set i)) V) (q.set l) ≤
      localWords (crossed U V) (q.set l) := by
  obtain ⟨u,hu,hu',hu''⟩ := h.rich_kill q hj
  obtain ⟨v,hv,hv',hv''⟩ := h.rich_kill q hk
  have ha := h.rich_pair q hj hk hjk hu hu' hu'' hv hv' hv''
  rw [localWords,localWords,map_le_iff_le_comap,Splice.cross_le]
  intro x hx y hy
  obtain ⟨p,hp,w,hw,rfl⟩ := mem_sup.mp hx
  rw [add_mul]
  have hi (n) (hn : n ∈ q.set i) : w n = 0 := Splice.discard.mp hw.2 _ hn
  refine add_mem (Submodule.mem_comap.mpr ⟨_,crossing hp hy,rfl⟩) ?_
  obtain ⟨a,b,rfl⟩ := ha.expand h.two' hu hv hy
  rw [mul_add,mul_smul_comm,mul_smul_comm,mem_comap,map_add,map_smul,map_smul]
  exact add_mem (smul_mem _ _ (h.on_two q hij l (h.cross_le (crossing hw.1 hu))
      (fun _ hn => mul_eq_zero_of_left (hi _ hn) _)
      (fun _ hn => mul_eq_zero_of_right _ (miss_zero.mp (hu'' hn)))))
    (smul_mem _ _ (h.on_two q hik l (h.cross_le (crossing hw.1 hv))
      (fun _ hn => mul_eq_zero_of_left (hi _ hn) _)
      (fun _ hn => mul_eq_zero_of_right _ (miss_zero.mp (hv'' hn)))))

theorem through_other {i j k : Fin 4} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hj : Rich q E F j) (hk : Rich q E F k) (l : Fin 4) :
    localWords (U ⊔ mute E (q.set i)) (q.set l) = localWords U (q.set l) := by
  symm
  apply Submodule.eq_of_le_of_finrank_le (Submodule.map_mono le_sup_left)
  have he := cost_increase (U ⊔ mute E (q.set i)) ((q.sub l).trans h.coincide.le)
  have hu := cost_compressed (h.unit q l).le U
  rw [cross_comm] at hu
  exact he.trans ((finrank_mono (h.propagate q hij hik hjk hj hk l)).trans hu)

end Equal

end

theorem left_over (hu : U ≤ E) (ht : cost U t = 1) (he : cost E t ≤ 2) :
    finrank K E ≤ finrank K (U ⊔ mute E t : Space K I) + 1 := by
  have hh := finrank_sup_add_finrank_inf_eq U (mute E t)
  have heq : U ⊓ mute E t = mute U t := by rw [mute,mute,← inf_assoc,inf_eq_left.mpr hu]
  rw [heq] at hh
  have := cost_pay U t
  have := cost_pay E t
  unfold mute at *
  omega

section

variable {U V E F A B C D S R : Space F₃ I} {x y z w u v : I → F₃}

namespace Equal

variable (h : Equal U V E F) (q : Quartet U)
include h q

theorem limit_local {i j k : Fin 4} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hj : Rich q E F j) (hk : Rich q E F k) (l : Fin 4) :
    cost (joint (U ⊔ mute E (q.set i)) (V ⊔ mute F (q.set i)) E F) (q.set l) ≤ 2 := by
  have he := h.through_other q hij hik hjk hj hk l
  have hf := h.through q i l
  have hh : cost (joint (U ⊔ mute E (q.set i)) (V ⊔ mute F (q.set i)) E F) (q.set l) =
      cost (joint U V E F) (q.set l) := by
    unfold joint cost
    unfold localWords at he hf
    rw [Submodule.map_sup,Submodule.map_sup,retained_product,retained_product,he,hf,
      ← retained_product,← retained_product]
  rw [hh,h.same_products]
  exact (cost_compressed (one_band h.two (q.mem l) (q.nz l)) F).trans (h.two_partner q l).le

theorem impossible : False := by
  obtain ⟨i,j,k,hij,hik,hjk,_,hj,hk⟩ := h.rich q
  let A := U ⊔ mute E (q.set i)
  let B := V ⊔ mute F (q.set i)
  have ha : A ≤ E := sup_le h.left inf_le_left
  have hb : B ≤ F := sup_le h.right inf_le_left
  have hm := h.limit_local q hij hik hjk hj hk
  have he : cost (joint A B E F) (spots U) ≤ 8 :=
    (q.cost_sum _).trans (by have := hm 0;have := hm 1;have := hm 2;have := hm 3
                             unfold A B; omega)
  have hu : cost U (q.set i) = 1 := by
    obtain ⟨_,_,p,hp,_⟩ := h.private_word q i
    exact le_antisymm (one_band h.two (q.mem i) (q.nz i)) (cost_pos hp hp.1)
  have h₁ : finrank F₃ E ≤ finrank F₃ A + 1 :=
    left_over h.left hu ((h.coactive (q.mem i) (q.nz i)).trans (h.two_partner q i).le)
  have h₂ : finrank F₃ F ≤ finrank F₃ B + 1 := left_over h.right (h.unit q i) (h.two_partner q i).le
  have h₃ := cost_gap ha (spots U)
  have h₄ := cost_gap hb (spots U)
  have h₅ := cost_bound_product ha hb le_sup_right le_sup_left (spots U)
  change _ ≤ cost (joint A B E F) (spots U) + _ at h₅
  have h₆ := Nat.mul_le_mul (show cost E (spots U) - cost A (spots U) ≤ 1 by omega)
    (show cost F (spots U) - cost B (spots U) ≤ 1 by omega)
  have := h.local_total q
  omega

end Equal

theorem Frame.seven_eq (h : Frame U V E F) (ht : 2 ≤ (same U V).ncard) :
    finrank F₃ (joint U V E F) = 7 := by
  by_contra hn
  rcases h.equal_case ht (by have := h.seven;omega) with hh|hh
  · exact hh.impossible (quartet h.two).some
  exact hh.impossible (quartet h.two').some

variable {a b c : I → M F₃} {P Q L : Lines F₃} {X Y Z : M F₃}
    {H G : Family F₃} {d e : Set I}

theorem Stage.relations (h : Stage a b c P Q s d e) :
    joint (cRead a s (normal Q)) (rRead c s (normal P))
      (cRead a s P) (rRead c s Q) = (synth b s).ker :=
  Output.exact_recovery h.toSkew (h.frame.seven_eq h.at_least_two)

end

section

open High

theorem word_dot (b : I → M K) (Y : M K) {x : s → K} :
    trace (synth b s x * Y) = x ⬝ᵥ words b s Y := by
  simp only [Fintype.linearCombination_apply,Matrix.sum_mul,trace_sum,Matrix.smul_mul,
    trace_smul,smul_eq_mul]
  rfl

theorem all_lifts (b : I → M K) (s : Set I) :
    (words b s).range = ann (synth b s).ker := by
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro _ ⟨Y,rfl⟩
    exact mem_ann.mpr (fun x hx => by
      rw [dotProduct_comm,← word_dot,LinearMap.mem_ker.mp hx,Matrix.zero_mul,trace_zero])
  have he := ann_dim (synth b s).ker
  rw [Set.fintypeCard_eq_ncard] at he
  rw [read_rank]
  have := synth_dim b s
  omega

omit [Fintype I] in
theorem dark (hi : i ∈ same U V) (hx : x ∈ joint U V E F) : x i = 0 := by
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_sup.mp hx
  rw [cross_comm E V] at hb
  have hh : a i = 0 := by_contra fun hn => hi.1 (hit_cross ⟨_,ha,hn⟩)
  have he : b i = 0 := by_contra fun hn => hi.2 (hit_cross ⟨_,hb,hn⟩)
  rw [Pi.add_apply,hh,he,add_zero]

variable {a b c : I → M F₃} {P Q L : Lines F₃} {X Y Z : M F₃}
    {H G : Family F₃} {d e : Set I} {p q : Lemmata.MatmulRank23.Ternary.V F₃} {o o' : s}

abbrev both (a c : I → M F₃) (P Q : Lines F₃) (s : Set I) :=
  same (cRead a s (normal Q)) (rRead c s (normal P))

abbrev crossCode (a c : I → M F₃) (P Q : Lines F₃) (s : Set I) :=
  joint (cRead a s (normal Q)) (rRead c s (normal P)) (cRead a s P) (rRead c s Q)

omit [Fintype I] in
theorem turn_both (a c : I → M F₃) (P Q : Lines F₃) (s : Set I) :
    both (flipList c) (flipList a) Q P s = both a c P Q s := by
  rw [both,reverse_cols,reverse_rows,same,Set.inter_comm]
  rfl

namespace Stage

variable (h : Stage a b c P Q s d e)
include h

theorem lift_space : (words b s).range = ann (crossCode a c P Q s) := by
  rw [all_lifts,← h.relations]

theorem injective : Function.Injective (words b s) := by
  apply LinearMap.ker_eq_bot.mp
  apply Submodule.finrank_eq_zero.mp
  have hh := (words b s).finrank_range_add_finrank_ker
  rw [read_rank,dimM] at hh
  have := h.toSkew.wide
  omega

theorem lift_point [DecidableEq I] (ho : o ∈ both a c P Q s) :
    ∃ Y, words b s Y = Pi.single o 1 := by
  have hh : Pi.single o (1 : F₃) ∈ ann (crossCode a c P Q s) :=
    mem_ann.mpr fun x hx => by
      rw [single_dotProduct,one_mul]
      exact dark ho hx
  exact h.lift_space.ge hh

theorem recovery (hx : X ∈ byCols P) (hz : Z ∈ byRows Q) (Y : M F₃) :
    trace (Z * X * Y) = (words c s Z * words a s X) ⬝ᵥ words b s Y := by
  rw [← h.toSkew.product hx hz,word_dot]

theorem recovery_point [DecidableEq I] (hx : X ∈ byCols P) (hz : Z ∈ byRows Q)
    (hy : words b s Y = Pi.single o 1) :
    trace (Z * X * Y) = trace (c o * Z) * trace (a o * X) := by
  rw [h.recovery hx hz,hy,dotProduct_single_one]
  rfl

end Stage

end

section

variable {a b c : I → M F₃} {P Q L : Lines F₃} {X Y Z : M F₃}
    {H G : Family F₃} {d e : Set I} {p q : Lemmata.MatmulRank23.Ternary.V F₃} {o o' : s}

abbrev Vec := Lemmata.MatmulRank23.Ternary.V F₃

namespace Stage

omit [Fintype I] in
theorem dy_trace {r : Vec} : trace (X * dy p r) = r ⬝ᵥ (X *ᵥ p) := by
  rw [dy,mul_vecMulVec,trace_vecMulVec,dotProduct_comm]

variable (h : Stage a b c P Q s d e)
include h

theorem transverse : ∃ p ∈ P, ∃ q ∈ Q, q ⬝ᵥ p = 1 := by
  obtain ⟨p,hp,hp'⟩ := outside (A := P) (B := normal Q)
    (by rw [h.plane,normal_line h.other];decide)
  rw [normal_mem] at hp'
  push Not at hp'
  obtain ⟨q,hq,hq'⟩ := hp'
  refine ⟨p,hp,(q ⬝ᵥ p)⁻¹ • q,smul_mem _ _ hq,?_⟩
  rw [smul_dotProduct,smul_eq_mul,inv_mul_cancel₀]
  rw [dotProduct_comm]
  exact hq'

theorem point_entry [DecidableEq I] (hp : p ∈ P) (hq : q ∈ Q)
    (he : q ⬝ᵥ p = 1) (hy : words b s Y = Pi.single o 1) (x z : Vec) :
    x ⬝ᵥ (Y *ᵥ z) = (q ⬝ᵥ (c o *ᵥ z)) * (x ⬝ᵥ (a o *ᵥ p)) := by
  have hh := h.recovery_point (dy_cols hp x) (dy_rows hq z) hy
  rw [trace_mul_comm _ Y,dy_trace,dy_trace] at hh
  rwa [dy,dy,vecMulVec_mul_vecMulVec,he,one_smul,mul_vecMulVec,trace_vecMulVec,dotProduct_comm] at hh

theorem point_matrix [DecidableEq I] (hp : p ∈ P) (hq : q ∈ Q)
    (he : q ⬝ᵥ p = 1) (hy : words b s Y = Pi.single o 1) :
    Y = dy (a o *ᵥ p) (q ᵥ* c o) := by
  ext i j
  have hh := h.point_entry hp hq he hy (Pi.single i 1) (Pi.single j 1)
  rw [single_dotProduct,one_mul,single_dotProduct,one_mul,dotProduct_mulVec,
    dotProduct_single_one,mulVec_single_one,mul_comm] at hh
  exact hh

omit h [Fintype I] in
theorem point_active [DecidableEq I] (hy : words b s Y = Pi.single o 1) :
    o.val ∈ seen b Y ∧ ∀ i ∈ s, i ∈ seen b Y → i = o.val := by
  constructor
  · have hh := congrFun hy o
    rw [Pi.single_eq_same] at hh
    exact show words b s Y o ≠ 0 by rw [hh];decide
  intro i hi he
  by_contra hn
  have hh := congrFun hy ⟨i,hi⟩
  rw [Pi.single_eq_of_ne (by intro h;exact hn (congrArg Subtype.val h))] at hh
  exact he hh

omit h [Fintype I] in
theorem point_nonzero [DecidableEq I] (hy : words b s Y = Pi.single o 1) : Y ≠ 0 := by
  rintro rfl
  exact (point_active hy).1 (by simp)

theorem point_rank [DecidableEq I] (hy : words b s Y = Pi.single o 1) : Y.rank = 1 := by
  obtain ⟨p,hp,q,hq,he⟩ := h.transverse
  have hh := h.point_matrix hp hq he hy
  have hn := point_nonzero hy
  rw [hh] at hn ⊢
  exact dy_rank (fun h => hn (by simp [dy,h])) (fun h => hn (by simp [dy,h]))

end Stage

theorem mixed (h : Formula a b c) (hs : seen a X ∩ seen b Y ⊆ s) :
    synth c s (words a s X * words b s Y) = X * Y := by
  rw [h.output,Fintype.linearCombination_apply]
  refine Eq.trans (sum_subtype (p := (· ∈ s)) s.toFinset (fun i => Set.mem_toFinset)
    (fun i => (trace (a i * X) * trace (b i * Y)) • c i)).symm ?_
  refine Fintype.sum_subset ?_
  intro i hi
  apply Set.mem_toFinset.mpr
  by_contra hn
  by_cases hx : trace (a i * X) = 0
  · exact hi (by simp [hx])
  have hy : trace (b i * Y) = 0 := by_contra fun hy => hn (hs ⟨hx,hy⟩)
  exact hi (by simp [hy])

namespace Stage

variable (h : Stage a b c P Q s d e)
include h

theorem right_atom : ∃ Z ∈ byRows (normal P), Z.rank = 1 ∧ wt c Z = 3 ∧
    seen c Z = e ∧ Disjoint s e := by
  obtain ⟨Z,hz,hr,hw,he,hd⟩ := h.swap.exact_atom
  have hh : seen c Zᵀ = e := by rw [← seen_transpose,transpose_transpose];exact he
  exact ⟨Zᵀ,by rwa [← turn_cols,turn_mem,transpose_transpose],by rw [rank_transpose];exact hr,
    by rw [wt,hh,h.right],hh,hd⟩

theorem s_left : Disjoint s d := by
  obtain ⟨_,_,_,_,_,hd⟩ := h.exact_atom
  exact hd

theorem s_right : Disjoint s e := h.swap.s_left

theorem turns : Disjoint d e := by
  obtain ⟨X,hx,_,_,he,_⟩ := h.exact_atom
  obtain ⟨Z,hz,_,_,hf,_⟩ := h.right_atom
  exact Set.disjoint_left.mpr fun _ hi hj => Set.disjoint_left.mp h.s_left
    (h.scope ⟨⟨_,cols_sub h.dual.align hx,he.ge hi⟩,_,rows_sub h.align hz,hf.ge hj⟩) hi

theorem partition : s ∪ (d ∪ e) = Set.univ := by
  have hn := Set.ncard_union_eq (Set.disjoint_union_right.mpr ⟨h.s_left,h.s_right⟩)
  rw [Set.ncard_union_eq h.turns,h.left,h.right,h.size] at hn
  apply Set.eq_of_subset_of_ncard_le (Set.subset_univ _)
  rw [Set.ncard_univ,Nat.card_eq_fintype_card]
  have := h.length
  omega

theorem casing (i : I) : i ∈ s ∨ i ∈ d ∨ i ∈ e := by
  change i ∈ s ∪ (d ∪ e)
  rw [h.partition]
  exact Set.mem_univ _

theorem d_width : width c d = d.ncard := by
  obtain ⟨X,_,hx,hw,he,_⟩ := h.exact_atom
  rw [← he]
  exact Near.independent h.formula hx hw

theorem d_visible
    (hx : X ∈ byCols (normal Q))
    (hf : ∀ i ∈ s, i ∈ seen b Y → i ∉ active a (byCols (normal Q))) :
    synth c d (words a d X * words b d Y) = X * Y :=
  mixed h.formula fun _ hi =>
    (h.outer ⟨_,cols_sub h.dual.align hx,hi.1⟩).resolve_left fun hs => hf _ hs hi.2 ⟨_,hx,hi.1⟩

end Stage

def Confined (a b : I → M F₃) (Q : Lines F₃) (s : Set I) (Y : M F₃) : Prop :=
  ∀ i ∈ s, i ∈ seen b Y → i ∉ active a (byCols (normal Q))

abbrev part (b : I → M F₃) (Y : M F₃) (d : Set I) := d ∩ seen b Y

namespace Stage

variable (h : Stage a b c P Q s d e)
include h

theorem shown (hf : Confined a b Q s Y) (hy : Y ≠ 0) : (part b Y d).Nonempty := by
  by_contra hn
  obtain ⟨p,hp,hp0⟩ := nonzero_of_dim (A := normal Q) (by rw [normal_line h.other];decide)
  apply hy
  ext i j
  have he := h.d_visible (dy_cols hp (Pi.single i 1)) hf
  have hh : words b d Y = 0 := by
    funext k
    exact by_contra fun hh => hn ⟨k.val,k.property,hh⟩
  rw [hh,mul_zero,map_zero,dy,vecMulVec_mul,single_one_vecMul] at he
  exact congrFun (dy_inj hp0 (he.symm.trans (vecMulVec_zero p).symm)) j

theorem read_d (hf : Confined a b Q s Y) (hi : i ∈ part b Y d)
    (hx : X ∈ byCols (normal Q)) (he : X * Y = 0) :
    trace (a i * X) = 0 := by
  have hm := h.d_visible hx hf
  have hh := synth_dim c d
  rw [h.d_width] at hh
  have hinj : Function.Injective (synth c d) :=
    LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (by omega))
  have hz : words a d X * words b d Y = 0 := hinj (by rw [hm,he,map_zero])
  exact (mul_eq_zero.mp (show trace (a i * X) * trace (b i * Y) = 0 from
    congrFun hz ⟨i,hi.1⟩)).resolve_right hi.2

theorem shown_column (hf : Confined a b Q s Y) (hi : i ∈ part b Y d)
    (hp : p ∈ normal Q) : a i *ᵥ p ∈ cPart Y := by
  rw [← normal_normal (cPart Y)]
  refine normal_mem.mpr ?_
  intro r hr
  rw [dotProduct_comm,← dy_trace]
  exact h.read_d hf hi (dy_cols hp r)
    (normal_product (columns Y) (dy_rows hr p))

theorem shared_column (hf : Confined a b Q s Y) (hf' : Confined a b Q s Z)
    (hy : Y.rank = 1) (hz : Z.rank = 1)
    (hi : i ∈ part b Y d) (hj : i ∈ part b Z d) : cPart Y = cPart Z := by
  obtain ⟨X,hx,hx',_,he,_⟩ := h.exact_atom
  obtain ⟨p,q,_,hq,rfl⟩ := as_dy hx'
  have hp := (dy_cols_iff hq).mp hx
  have hn : a i *ᵥ p ≠ 0 := by
    intro hn
    exact he.ge hi.1 (by rw [dy_trace,hn,dotProduct_zero])
  have hl := (span_singleton_le_iff_mem _ _).mpr (h.shown_column hf hi hp)
  have hr := (span_singleton_le_iff_mem _ _).mpr (h.shown_column hf' hj hp)
  exact (Submodule.eq_of_le_of_finrank_eq hl (by rw [finrank_span_singleton hn,cPart_dim,hy])).symm.trans
    (Submodule.eq_of_le_of_finrank_eq hr (by rw [finrank_span_singleton hn,cPart_dim,hz]))

end Stage

/-- The unique normalized input whose restriction to s is one simultaneous zero. -/
structure Spot (a b c : I → M F₃) (P Q : Lines F₃) (s : Set I) (o : s) (Y : M F₃) : Prop where
  place : o ∈ both a c P Q s
  point : words b s Y = Pi.single o 1

namespace Spot

variable (h : Spot a b c P Q s o Y)
include h

omit [Fintype I] in
theorem swap : Spot (flipList c) (flipList b) (flipList a) Q P s o Yᵀ :=
  ⟨by rw [turn_both];exact h.place,by rw [tri_words_turn];exact h.point⟩

omit [Fintype I] in
theorem ne : Y ≠ 0 := Stage.point_nonzero h.point

omit [Fintype I] in
theorem active : o.val ∈ seen b Y ∧ ∀ i ∈ s, i ∈ seen b Y → i = o.val :=
  Stage.point_active h.point

omit [Fintype I] in
theorem confined : Confined a b Q s Y := by
  intro i hi he
  rw [h.active.2 i hi he]
  exact fun hn => h.place.1 ((hit_read _ _ o).mpr hn)

omit [Fintype I] in
theorem apart (k : Spot a b c P Q s o' Z) (hne : o ≠ o') : Apart F₃ Y Z :=
  ⟨h.ne,fun hn => by
    obtain ⟨r,rfl⟩ := mem_span_singleton.mp hn
    have hh := k.point
    rw [map_smul,h.point] at hh
    have hm := congrFun hh o'
    rw [Pi.smul_apply,Pi.single_eq_of_ne hne.symm,smul_zero,Pi.single_eq_same] at hm
    exact zero_ne_one hm⟩

end Spot

namespace Stage

variable (h : Stage a b c P Q s d e)
include h

theorem spot (ho : o ∈ both a c P Q s) : ∃ Y, Spot a b c P Q s o Y := by
  obtain ⟨Y,hy⟩ := h.lift_point ho
  exact ⟨Y,ho,hy⟩

theorem spot_rank (hy : Spot a b c P Q s o Y) : Y.rank = 1 := h.point_rank hy.point

theorem on_outside (hy : Spot a b c P Q s o Y) : seen b Y ⊆ d ∪ e ∪ {o.val} :=
  fun i hi => (h.casing i).elim (fun hs => Or.inr (hy.active.2 i hs hi)) Or.inl

theorem spot_length (hy : Spot a b c P Q s o Y) :
    wt b Y = (part b Y d).ncard + (part b Y e).ncard + 1 := by
  have he : seen b Y = part b Y d ∪ part b Y e ∪ {o.val} := by
    ext i
    refine ⟨fun hi => ?_,fun hi => ?_⟩
    · rcases h.on_outside hy hi with (hd|he)|hh
      · exact Or.inl (Or.inl ⟨hd,hi⟩)
      · exact Or.inl (Or.inr ⟨he,hi⟩)
      exact Or.inr hh
    rcases hi with (hd|he)|rfl
    · exact hd.2
    · exact he.2
    exact hy.active.1
  have hd : Disjoint (part b Y d ∪ part b Y e) {o.val} := by
    refine Set.disjoint_left.mpr ?_
    rintro i hi rfl
    exact hi.elim (fun h₁ => Set.disjoint_left.mp h.s_left o.property h₁.1)
      (fun h₁ => Set.disjoint_left.mp h.s_right o.property h₁.1)
  rw [wt,he,Set.ncard_union_eq hd,Set.ncard_singleton,
    Set.ncard_union_eq (Disjoint.mono Set.inter_subset_left Set.inter_subset_left h.turns)]

theorem no_pencil (hy : Spot a b c P Q s o Y) (hz : Spot a b c P Q s o' Z)
    (hne : o ≠ o') : cPart Y ≠ cPart Z := by
  intro he
  let T := F₃ ∙ Y ⊔ F₃ ∙ Z
  have hp := hy.apart hz hne
  have ht : T ≤ byCols (cPart Y) :=
    sup_le ((span_singleton_le_iff_mem _ _).mpr (columns _))
      ((span_singleton_le_iff_mem _ _).mpr (by rw [he];exact columns _))
  have hm := h.caps.pencil h.formula.cycle ((cPart_dim _).trans (h.spot_rank hy)) ht
    hp.dim.ge (hp.seen_union hp.dim (mem_sup_left (mem_span_singleton_self _))
      (mem_sup_right (mem_span_singleton_self _)) b).symm
  have hc : seen b Y ∪ seen b Z ⊆ d ∪ e ∪ {o.val,o'.val} := by
    refine Set.union_subset ((h.on_outside hy).trans ?_) ((h.on_outside hz).trans ?_)
    · exact Set.union_subset_union_right _ (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
    exact Set.union_subset_union_right _ (Set.singleton_subset_iff.mpr (Set.mem_insert_of_mem _ rfl))
  have hh := hm.1.trans ((Set.ncard_mono hc).trans (Set.ncard_union_le _ _))
  rw [Set.ncard_union_eq h.turns,h.left,h.right,Set.ncard_pair (fun hh => hne (Subtype.ext hh))] at hh
  contradiction

theorem distinct_spots (hy : Spot a b c P Q s o Y) (hz : Spot a b c P Q s o' Z)
    (hne : o ≠ o') : Disjoint (part b Y d) (part b Z d) :=
  Set.disjoint_left.mpr fun _ hi hj => h.no_pencil hy hz hne
    (h.shared_column hy.confined hz.confined (h.spot_rank hy) (h.spot_rank hz) hi hj)

end Stage

omit [Fintype I] in
theorem part_symm (b : I → M F₃) (Y : M F₃) (t : Set I) :
    part (flipList b) Yᵀ t = part b Y t := by rw [part,seen_transpose]

namespace Stage

variable (h : Stage a b c P Q s d e)
include h

theorem hits (hy : Spot a b c P Q s o Y) :
    (part b Y d).Nonempty ∧ (part b Y e).Nonempty := by
  refine ⟨h.shown hy.confined hy.ne,?_⟩
  rw [← part_symm]
  exact h.swap.shown hy.swap.confined hy.swap.ne

theorem positive (hy : Spot a b c P Q s o Y) :
    1 ≤ (part b Y d).ncard ∧ 1 ≤ (part b Y e).ncard :=
  ⟨(h.hits hy).1.ncard_pos,(h.hits hy).2.ncard_pos⟩

theorem hit_limit (hy : Spot a b c P Q s o Y) (hz : Spot a b c P Q s o' Z)
    (hne : o ≠ o') : (part b Y d).ncard + (part b Z d).ncard ≤ 3 ∧
    (part b Y e).ncard + (part b Z e).ncard ≤ 3 := by
  refine ⟨(pair_ncard Set.inter_subset_left Set.inter_subset_left
    (h.distinct_spots hy hz hne)).trans h.left.le,?_⟩
  rw [← part_symm,← part_symm b Z]
  exact (pair_ncard Set.inter_subset_left Set.inter_subset_left
    (h.swap.distinct_spots hy.swap hz.swap hne)).trans h.right.le

theorem rare (hy : Spot a b c P Q s o Y) (hz : Spot a b c P Q s o' Z)
    (hne : o ≠ o') : wt b Y = 3 ∨ wt b Y = 5 ∧
      (part b Y d).ncard = 2 ∧ (part b Y e).ncard = 2 ∧ wt b Z = 3 := by
  rcases Residual.dyad h.formula.cycle h.length (h.spot_rank hy) with hw|hw
  · exact Or.inl hw
  right
  have := h.hit_limit hy hz hne
  have := h.spot_length hy
  have := h.spot_length hz
  have := h.positive hz
  omega

theorem sole_hit {o'' : s}
    (hy : Spot a b c P Q s o Y) (hz : Spot a b c P Q s o' Z) (hx : Spot a b c P Q s o'' X)
    (hne : o ≠ o') (hnf : o ≠ o'') (hng : o' ≠ o'') :
    (part b Y d).ncard = 1 := by
  have hm := triple_ncard Set.inter_subset_left Set.inter_subset_left Set.inter_subset_left
    (h.distinct_spots hy hz hne) (h.distinct_spots hy hx hnf) (h.distinct_spots hz hx hng)
  have := h.positive hy
  have := h.positive hz
  have := h.positive hx
  have := h.left
  unfold part at *
  omega

theorem light {o'' : s}
    (hy : Spot a b c P Q s o Y) (hz : Spot a b c P Q s o' Z) (hx : Spot a b c P Q s o'' X)
    (hne : o ≠ o') (hnf : o ≠ o'') (hng : o' ≠ o'') :
    wt b Y = 3 := by
  have := h.sole_hit hy hz hx hne hnf hng
  have := h.rare hy hz hne
  omega

end Stage

def Node (a : I → M F₃) (t : Set I) := ∃ X : M F₃, X.rank = 1 ∧ wt a X = 3 ∧ seen a X = t

abbrev Touch (s t : Set I) := (s ∩ t).Nonempty

omit [Fintype I] in
theorem Touch.symm (h : Touch s t) : Touch t s := by rwa [Touch,Set.inter_comm]

theorem bypass (ht : 3 ≤ t.ncard) (i : I) :
    ∃ j ∈ t, ∃ k ∈ t, i ≠ j ∧ i ≠ k ∧ j ≠ k := by
  obtain ⟨j,hj,k,hk,hjk⟩ := (Set.one_lt_ncard (s := t \ {i})).mp (by
    have := Set.ncard_mono (show t ⊆ t \ {i} ∪ {i} by grind)
    have hu := Set.ncard_union_le (t \ {i}) {i}
    rw [Set.ncard_singleton] at hu
    omega)
  exact ⟨j,hj.1,k,hk.1,Ne.symm hj.2,Ne.symm hk.2,hjk⟩

namespace Node

variable (ha : Node a s)
include ha

omit [Fintype I] in
theorem size : s.ncard = 3 := by
  obtain ⟨X,hx,hw,rfl⟩ := ha
  exact hw

omit [Fintype I] in
theorem flip : Node (flipList a) s := by
  obtain ⟨X,hx,hw,rfl⟩ := ha
  exact ⟨Xᵀ,(rank_transpose _).trans hx,(wt_transpose _ _).trans hw,seen_transpose _ _⟩

theorem unique (h : Formula a b c) (H : AtCaps I) (ht : Node a t)
    (hi : i ∈ s) (hj : i ∈ t) : s = t := by
  obtain ⟨X,hx,hw,rfl⟩ := ha
  obtain ⟨Y,hy,hu,rfl⟩ := ht
  by_contra hn
  have hp : Apart F₃ X Y := ⟨by rintro rfl;simp at hx,fun hh => hn
    (Set.eq_of_subset_of_ncard_le (High.seen_le_span a hh) (hu.trans hw.symm).ge).symm⟩
  have he := (Near.atom_columns h hx hw hi).symm.trans (Near.atom_columns h hy hu hj)
  have hl : F₃ ∙ X ⊔ F₃ ∙ Y ≤ byCols (cPart X) := by
    refine sup_le ((span_singleton_le_iff_mem _ _).mpr (columns _)) ?_
    rw [he]
    exact (span_singleton_le_iff_mem _ _).mpr (columns _)
  have hm := (H.pencil h ((cPart_dim _).trans hx) hl hp.dim.ge
    (hp.seen_union hp.dim (mem_sup_left (mem_span_singleton_self _))
      (mem_sup_right (mem_span_singleton_self _)) a).symm).1
  have := Set.ncard_union_le (seen a X) (seen a Y)
  unfold wt at *
  omega

theorem only (h : Formula a b c) (hb : Node b t) (hi : i ∈ s) (hj : i ∈ t)
    (hk : k ∈ s) (hl : k ∈ t) : i = k := by
  obtain ⟨X,hx,hw,rfl⟩ := ha
  obtain ⟨Y,hy,hu,rfl⟩ := hb
  exact (Set.ncard_le_one).mp (Near.atom_meet h hx hw hy hu) _ ⟨hi,hj⟩ _ ⟨hk,hl⟩

theorem closure (h : Formula a b c) (hb : Node b t) (hc : Node c r)
    (hi : i ∈ s) (hj : i ∈ t) (h₁ : Touch s r) (h₂ : Touch t r) : i ∈ r := by
  obtain ⟨X,hx,hw,rfl⟩ := ha
  obtain ⟨Y,hy,hu,rfl⟩ := hb
  obtain ⟨Z,hz,hv,rfl⟩ := hc
  intro hn
  have hxy : X * Y ≠ 0 := fun he =>
    h.zero_on_independent (Set.Subset.refl _) he (Near.independent h hx hw) hi hj
  obtain ⟨j,hj',hj''⟩ := h₂
  have hyz : Y * Z ≠ 0 := fun he =>
    h.cycle.zero_on_independent (Set.Subset.refl _) he (Near.independent h.cycle hy hu) hj' hj''
  obtain ⟨k,hk,hk'⟩ := h₁
  have hzx : Z * X ≠ 0 := fun he =>
    h.cycle.cycle.zero_on_independent (Set.Subset.refl _) he (Near.independent h.cycle.cycle hz hv) hk' hk
  apply Near.triple hx hy hz hxy hyz hzx
  rw [h X Y Z]
  apply Finset.sum_eq_zero
  intro l _
  by_cases ha : l ∈ seen a X
  · by_cases hb : l ∈ seen b Y
    · have he := (Set.ncard_le_one).mp (Near.atom_meet h hx hw hy hu) _ ⟨ha,hb⟩ _ ⟨hi,hj⟩
      rw [he,hn,mul_zero]
    rw [not_not.mp hb,mul_zero,zero_mul]
  rw [not_not.mp ha,zero_mul,zero_mul]

end Node

/-- Every disjoint pair across slots admits a witness through each position. -/
def Cover (I : Type) [Fintype I] :=
  ∀ {a b c : I → M F₃} {d e : Set I} {i : I}, Formula a b c →
    Node a d → Node c e → Disjoint d e → i ∈ d →
    ∃ t, Node b t ∧ i ∈ t ∧ Touch t e

def Triple (I : Type) [Fintype I] :=
  ∀ {a b c : I → M F₃} {P Q : Lines F₃} {s d e : Set I},
    Stage a b c P Q s d e → 3 ≤ (both a c P Q s).ncard

theorem Stage.cover (h : Stage a b c P Q s d e) (ht : 3 ≤ (both a c P Q s).ncard)
    (hi : i ∈ d) : ∃ t, Node b t ∧ i ∈ t ∧ Touch t e := by
  obtain ⟨p,hp⟩ := Set.nonempty_of_ncard_ne_zero (show (both a c P Q s).ncard ≠ 0 by omega)
  obtain ⟨q,hq,r,hr,hpq,hpr,hqr⟩ := bypass ht p
  obtain ⟨X,hx⟩ := h.spot hp
  obtain ⟨Y,hy⟩ := h.spot hq
  obtain ⟨Z,hz⟩ := h.spot hr
  have hd : d = part b X d ∪ part b Y d ∪ part b Z d := by
    refine (Set.eq_of_subset_of_ncard_le (Set.union_subset
      (Set.union_subset Set.inter_subset_left Set.inter_subset_left) Set.inter_subset_left) ?_).symm
    rw [Set.ncard_union_eq (Set.disjoint_union_left.mpr
      ⟨h.distinct_spots hx hz hpr,h.distinct_spots hy hz hqr⟩),
      Set.ncard_union_eq (h.distinct_spots hx hy hpq),h.left]
    have := h.positive hx
    have := h.positive hy
    have := h.positive hz
    unfold part at *
    omega
  rw [hd] at hi
  rcases hi with (hi|hi)|hi
  · exact ⟨_,⟨X,h.spot_rank hx,h.light hx hy hz hpq hpr hqr,rfl⟩,hi.2,
      Touch.symm (h.hits hx).2⟩
  · exact ⟨_,⟨Y,h.spot_rank hy,h.light hy hx hz hpq.symm hqr hpr,rfl⟩,hi.2,
      Touch.symm (h.hits hy).2⟩
  exact ⟨_,⟨Z,h.spot_rank hz,h.light hz hx hy hpr.symm hqr.symm hpq,rfl⟩,hi.2,
    Touch.symm (h.hits hz).2⟩

theorem Triple.cover (g : Triple I) (H : AtCaps I) (hn : Fintype.card I ≤ 22) : Cover I := by
  rintro a b c d e i h ⟨X,hx,hw,rfl⟩ ⟨Z,hz,hu,rfl⟩ hd hi
  have h' := stage H hn h hx hw hz hu hd
  exact h'.cover (g h') hi

theorem Cover.reverse (g : Cover I) (h : Formula a b c) (hd : Node a d) (he : Node c e)
    (hs : Disjoint d e) (hi : i ∈ e) : ∃ t, Node b t ∧ i ∈ t ∧ Touch t d := by
  obtain ⟨t,ht,hi,hk⟩ := g h.cycle.cycle.flip he.flip hd.flip hs.symm hi
  have hh := ht.flip
  rw [show flipList (flipList b) = b from funext fun _ => transpose_transpose _] at hh
  exact ⟨t,hh,hi,hk⟩

namespace Cover

variable (g : Cover I) (h : Formula a b c) (cap : AtCaps I)
include g h cap

theorem no_other (hd : Node a d) (he : Node c e) (hs : Disjoint d e)
    (hr : Node c r) : Disjoint d r := by
  by_contra hn
  obtain ⟨i,hi,hir⟩ := Set.not_disjoint_iff.mp hn
  obtain ⟨j,hj,k,hk,hij,hik,hjk⟩ := bypass hd.size.ge i
  obtain ⟨t,ht,hjt,l,hlt,hle⟩ := g h hd he hs hj
  obtain ⟨u,hu,hku,hm⟩ := g h hd he hs hk
  have hh : ∀ {w : Set I} {m : I}, Node b w → i ≠ m → m ∈ d → m ∈ w → Disjoint r w := by
    intro w m hw him hmd hmw
    by_contra hn
    have hmr := hd.closure h hw hr hmd hmw ⟨_,hi,hir⟩ (Set.not_disjoint_iff_nonempty_inter.mp (fun h => hn h.symm))
    exact him (hr.only h.cycle.cycle hd hir hi hmr hmd)
  obtain ⟨w,hw,hlw,n,hnw,hnr⟩ := g.reverse h.cycle.cycle hr ht (hh ht hij hj hjt) hlt
  obtain ⟨w',hw',hn',hw'u⟩ := g h.cycle.cycle hr hu (hh hu hik hk hku) hnr
  have hww := hw.unique h cap hw' hnw hn'
  subst w'
  have hlu := he.closure h.cycle.cycle hw hu hle hlw (Touch.symm hm) hw'u
  have htu := ht.unique h.cycle cap hu hlt hlu
  subst u
  exact hjk (hd.only h ht hj hjt hk hku)

theorem no_other' (hd : Node a d) (he : Node c e) (hs : Disjoint d e)
    (hr : Node a r) : Disjoint e r :=
  g.no_other h.cycle.cycle.flip cap he.flip hd.flip hs.symm hr.flip

theorem all_left (hd : Node a d) (ht : Node b t) (hd' : Node a r) (ha : Touch d t) :
    Touch r t := by
  by_contra hn
  have hs : Disjoint t r := (not_not.mp (mt Set.not_disjoint_iff_nonempty_inter.mp hn)).symm
  exact (Set.not_disjoint_iff_nonempty_inter.mpr (Touch.symm ha))
    (g.no_other h.cycle cap ht hd' hs hd)

theorem all_right (he : Node c e) (ht : Node b t) (he' : Node c r) (ha : Touch t e) :
    Touch t r := by
  by_contra hn
  have hs := not_not.mp (mt Set.not_disjoint_iff_nonempty_inter.mp hn)
  exact (Set.not_disjoint_iff_nonempty_inter.mpr ha)
    (g.no_other' h.cycle.cycle cap he' ht hs.symm he)

end Cover

theorem three_only (ht : t.ncard = 3) (hd : Touch d t) (he : Touch t e)
    (hs : Touch s t) (hr : Touch t r)
    (h₁ : Disjoint d e) (h₂ : Disjoint d s) (h₃ : Disjoint e s)
    (h₄ : Disjoint d r) (h₅ : Disjoint e r) (h₆ : Disjoint s r) : False := by
  obtain ⟨i,hi,hi'⟩ := hd
  obtain ⟨j,hj',hj⟩ := he
  obtain ⟨k,hk,hk'⟩ := hs
  have heq : t = {i,j,k} := by
    refine (Set.eq_of_subset_of_ncard_le (Set.insert_subset hi'
      (Set.insert_subset hj' (Set.singleton_subset_iff.mpr hk'))) ?_).symm
    rw [ht,Set.ncard_eq_three.mpr ⟨i,j,k,fun h => Set.disjoint_left.mp h₁ (h ▸ hi) hj,
      fun h => Set.disjoint_left.mp h₂ (h ▸ hi) hk,fun h => Set.disjoint_left.mp h₃ (h ▸ hj) hk,rfl⟩]
  rw [heq] at hr
  obtain ⟨l,hl,hl'⟩ := hr
  rcases hl with rfl|rfl|rfl
  · exact Set.disjoint_left.mp h₄ hi hl'
  · exact Set.disjoint_left.mp h₅ hj hl'
  exact Set.disjoint_left.mp h₆ hk hl'

namespace Cover

variable (g : Cover I) (h : Formula a b c) (cap : AtCaps I)
include g h cap

theorem single (hd : Node a d) (he : Node c e) (hs : Disjoint d e)
    (ht : Node b t) (hi : Touch d t) (hj : Touch t e) :
    (∀ s, Node a s → s = d) ∨ ∀ r, Node c r → r = e := by
  by_contra! hh
  obtain ⟨⟨s,hsa,hsd⟩,r,hr,hre⟩ := hh
  have h₁ : Disjoint d s := Set.disjoint_left.mpr fun _ hi hj => hsd (hsa.unique h cap hd hj hi)
  have h₂ : Disjoint e r := Set.disjoint_left.mpr fun _ hi hj =>
    hre (hr.unique h.cycle.cycle cap he hj hi)
  have h₃ := g.no_other' h cap hd he hs hsa
  exact three_only ht.size hi hj (g.all_left h cap hd ht hsa hi) (g.all_right h cap he ht hr hj)
    hs h₁ h₃ (g.no_other h cap hd he hs hr) h₂ (g.no_other h cap hsa he h₃.symm hr)

theorem pin (hd : Node a d) (he : Node c e) (hs : Disjoint d e)
    (ht : Node b t) (hi : Touch d t) (hj : Touch t e) : AtPin I := by
  rcases g.single h cap hd he hs ht hi hj with ha|hc
  · obtain ⟨i,hid,hit⟩ := hi
    obtain ⟨Y,hy,hw,rfl⟩ := ht
    refine ⟨_,_,_,_,i,h.cycle.cycle,hy,hw,hit,?_,?_⟩
    · intro Z hz hu
      exact Set.not_disjoint_iff_nonempty_inter.mpr (Touch.symm
        (g.all_right h cap he ⟨Y,hy,hw,rfl⟩ ⟨Z,hz,hu,rfl⟩ hj))
    intro X hx hu
    rwa [ha _ ⟨X,hx,hu,rfl⟩]
  obtain ⟨i,hit,hie⟩ := hj
  obtain ⟨Y,hy,hw,rfl⟩ := ht
  refine ⟨_,_,_,_,i,h.flip,(rank_transpose _).trans hy,(wt_transpose _ _).trans hw,
    (seen_transpose _ _).ge hit,?_,?_⟩
  · intro X hx hu
    rw [seen_transpose]
    apply Set.not_disjoint_iff_nonempty_inter.mpr
    have hh := (show Node (flipList a) (seen (flipList a) X) from ⟨X,hx,hu,rfl⟩).flip
    rw [show flipList (flipList a) = a from funext fun _ => transpose_transpose _] at hh
    exact g.all_left h cap hd ⟨Y,hy,hw,rfl⟩ hh hi
  intro Z hz hu
  have hh := (show Node (flipList c) (seen (flipList c) Z) from ⟨Z,hz,hu,rfl⟩).flip
  rw [show flipList (flipList c) = c from funext fun _ => transpose_transpose _] at hh
  rwa [hc _ hh]

end Cover

theorem Triple.meeting (g : Triple I) (cap : AtCaps I) (hn : Fintype.card I ≤ 22)
    (hd : Residual.DisjointPair I) : AtPin I := by
  obtain ⟨a,b,c,X,Y,h,hx,hw,hy,hu,hd⟩ := hd
  have ha : Node a (seen a X) := ⟨X,hx,hw,rfl⟩
  have hb : Node b (seen b Y) := ⟨Y,hy,hu,rfl⟩
  obtain ⟨i,hi⟩ := Set.nonempty_of_ncard_ne_zero (show (seen b Y).ncard ≠ 0 by rw [hb.size];decide)
  have hh : Cover I := g.cover cap hn
  obtain ⟨t,ht,hi',hj⟩ := hh h.cycle hb ha hd.symm hi
  exact hh.pin h.cycle cap hb ha hd.symm ht ⟨_,hi,hi'⟩ hj

end

/-- Number of monomials of degree two on n generators. -/
def quadratic (n : ℕ) : ℕ := Nat.rec 0 (fun i r => r + (i+1)) n

theorem quadratic_zero : quadratic 0 = 0 := rfl
theorem quadratic_succ (n : ℕ) : quadratic (n+1) = quadratic n + (n+1) := rfl

theorem square_gap (ha : A ≤ B) :
    finrank K (crossed B B) ≤ finrank K (crossed A B) +
      quadratic (finrank K B - finrank K A) := by
  induction A using WellFounded.induction
    (measure (fun A : Space K I => finrank K B - finrank K A)).wf with
  | h A ih =>
    by_cases h : finrank K B ≤ finrank K A
    · rw [Submodule.eq_of_le_of_finrank_le ha h]
      omega
    obtain ⟨x,hx,hx'⟩ := outside (lt_of_not_ge h)
    let L := A ⊔ K ∙ x
    have hl : L ≤ B := sup_le ha ((span_singleton_le_iff_mem _ _).mpr hx)
    have hl' : finrank K L = finrank K A + 1 := dim_extend hx'
    have hlt : finrank K B - finrank K L < finrank K B - finrank K A := by omega
    have ht := ih L hlt hl
    have hc : crossed B A ≤ crossed A B := (cross_comm B A).le
    have hm : finrank K (crossed L B ⊔ crossed A B : Space K I) + finrank K A ≤
        finrank K (crossed A B) + finrank K B := one_more hx ha hc le_rfl
    rw [sup_eq_left.mpr (cross_mono (show A ≤ L from le_sup_left) le_rfl)] at hm
    rw [show finrank K B - finrank K A = finrank K B - finrank K L + 1 by omega,quadratic_succ]
    omega

theorem square_rank (A : Space K I) :
    finrank K (crossed A A) ≤ quadratic (finrank K A) := by
  have hh := square_gap (bot_le : (⊥ : Space K I) ≤ A)
  have := cross_bound (⊥ : Space K I) A
  rw [finrank_bot,zero_mul] at this
  rw [finrank_bot,Nat.sub_zero] at hh
  omega

theorem local_square (A : Space K I) (s : Set I) :
    cost (crossed A A) s ≤ quadratic (cost A s) := by
  rw [cost,retained_product]
  exact square_rank _

omit [Fintype I] in
theorem cross_join (A B C : Space K I) :
    crossed (A ⊔ B) C = crossed A C ⊔ crossed B C := by
  refine le_antisymm (cross_le.mpr ?_) (sup_le (cross_mono le_sup_left le_rfl)
    (cross_mono le_sup_right le_rfl))
  intro x hx y hy
  obtain ⟨u,hu,v,hv,rfl⟩ := mem_sup.mp hx
  rw [add_mul]
  exact add_mem (mem_sup_left (crossing hu hy)) (mem_sup_right (crossing hv hy))

theorem cross_gap (ha : A ≤ B) (U : Space K I) :
    finrank K (crossed U B) ≤ finrank K (crossed U A) + finrank K U * (finrank K B - finrank K A) := by
  have he : crossed ⊥ B ≤ crossed U A := cross_le.mpr fun x hx y _ => by
    rw [(mem_bot _).mp hx,zero_mul]
    exact zero_mem _
  have := products_bound (bot_le : (⊥ : Space K I) ≤ U) ha le_rfl he
  rwa [finrank_bot,Nat.sub_zero] at this

omit [Fintype I] in
theorem retain_self (hx : x ∈ A) (ha : spots A ⊆ s) : retain K s x = x := by
  funext i
  rw [hold]
  split
  · rfl
  · exact Eq.symm (by_contra fun hn => ‹i ∉ s› (ha ⟨_,hx,hn⟩))

omit [Fintype I] in
theorem local_eq (h : spots A ⊆ s) : localWords A s = A := by
  refine le_antisymm ?_ fun x hx => ⟨_,hx,retain_self hx h⟩
  rintro _ ⟨x,hx,rfl⟩
  rwa [retain_self hx h]

omit [Fintype I] in
theorem retain_spots (A : Space K I) (s : Set I) : spots (localWords A s) ⊆ s := by
  rintro i ⟨_,⟨x,hx,rfl⟩,hi⟩
  rw [hold] at hi
  by_contra hn
  exact hi (ite_eq_right hn)

omit [Fintype I] in
theorem local_sub (ha : spots A ⊆ s) (h : A ≤ B) :
    A ≤ localWords B s :=
  (local_eq ha).ge.trans (Submodule.map_mono h)

omit [Fintype I] in
theorem local_twice (A : Space K I) (h : s ⊆ t) :
    localWords (localWords A t) s = localWords A s := by
  have he (x : I → K) : retain K s (retain K t x) = retain K s x :=
    retained fun i hi => by rw [hold,ite_eq_left (h hi)]
  refine le_antisymm ?_ ?_
  · rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨x,hx,(he x).symm⟩
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨_,⟨_,hx,rfl⟩,he x⟩

omit [Fintype I] in
theorem cost_twice (A : Space K I) (h : s ⊆ t) :
    cost (localWords A t) s = cost A s :=
  congrArg (fun B : Space K I => finrank K B) (local_twice A h)

section

variable {U V E F A B C D S R : Space F₃ I} {x y z w u v : I → F₃}

namespace Quartet

variable (q : Quartet U) (A : Space F₃ I)

abbrev piece (g : Fin 4) := mute A (supp (q.word g))
abbrev pieces := ⨆ g, q.piece A g
abbrev count (g : Fin 4) := finrank F₃ (q.piece A g)

omit [Fintype I] in
theorem piece_sub (g : Fin 4) : q.piece A g ≤ q.pieces A := le_iSup _ g

omit [Fintype I] in
theorem pieces_sub : q.pieces A ≤ A := iSup_le fun _ => inf_le_left

omit [Fintype I] in
theorem contained (h : spots A ⊆ spots U) (g : Fin 4) :
    spots (q.piece A g) ⊆ q.set g := by
  rintro i ⟨x,hx,he⟩
  exact ⟨h ⟨_,hx.1,he⟩,fun hi => he (muted hx hi)⟩

theorem inc (h : spots A ⊆ spots U) (g : Fin 4) (hd : Disjoint (q.set g) s) :
    cost (q.pieces A) s + q.count A g ≤ cost (q.pieces A) (s ∪ q.set g) := by
  have hs : q.piece A g ≤ mute (q.pieces A) s :=
    fun x hx => ⟨q.piece_sub A g hx,Splice.discard.mpr fun _ hi => by_contra fun hn =>
      Set.disjoint_left.mp hd (q.contained A h g ⟨_,hx,hn⟩) hi⟩
  have hh := cost_mono hs (q.set g)
  rw [cost_clear_on (q.contained A h g)] at hh
  rw [← mute_cost,add_comm]
  exact Nat.add_le_add_right hh _

theorem local_pieces (h : spots A ⊆ spots U) (g : Fin 4) :
    localWords (q.pieces A) (q.set g) = q.piece A g := by
  refine le_antisymm ?_ (local_sub (q.contained A h g) (q.piece_sub A g))
  rw [localWords,map_le_iff_le_comap,pieces]
  refine iSup_le ?_
  intro j x hx
  rw [mem_comap]
  by_cases hn : j = g
  · subst j
    rw [retain_self hx (q.contained A h g)]
    exact hx
  have he : retain F₃ (q.set g) x = 0 := by
    apply LinearMap.mem_ker.mp
    apply Splice.discard.mpr
    exact fun _ hi => by_contra fun hp => Set.disjoint_left.mp (q.disjoint hn)
      (q.contained A h j ⟨_,hx,hp⟩) hi
  rw [he];exact zero_mem _

theorem cost_pieces (h : spots A ⊆ spots U) (g : Fin 4) :
    cost (q.pieces A) (q.set g) = q.count A g :=
  congrArg (fun B : Space F₃ I => finrank F₃ B) (q.local_pieces A h g)

theorem sum_pieces (h : spots A ⊆ spots U) :
    q.count A 0 + q.count A 1 + q.count A 2 + q.count A 3 = finrank F₃ (q.pieces A) := by
  have h₁ := q.inc A h 1 (q.disjoint (by decide : (1:Fin 4) ≠ 0))
  rw [q.cost_pieces A h 0] at h₁
  have h₂ := q.inc A h 2 (s := q.set 0 ∪ q.set 1)
    (Set.disjoint_union_right.mpr ⟨q.disjoint (by decide),q.disjoint (by decide)⟩)
  have h₃ := q.inc A h 3 (s := q.set 0 ∪ q.set 1 ∪ q.set 2)
    (Set.disjoint_union_right.mpr ⟨Set.disjoint_union_right.mpr
      ⟨q.disjoint (by decide),q.disjoint (by decide)⟩,q.disjoint (by decide)⟩)
  rw [q.cover_four] at h₃
  have hh := q.cost_sum (q.pieces A)
  simp only [q.cost_pieces A h] at hh
  have he : spots (q.pieces A) ⊆ spots U := by
    rintro i ⟨x,hx,he⟩
    exact h ⟨x,q.pieces_sub A hx,he⟩
  rw [cost_clear_on he] at h₃ hh
  omega

theorem piece_cost (h : spots A ⊆ spots U) :
    finrank F₃ (crossed U (q.pieces A)) ≤ finrank F₃ (q.pieces A) := by
  have hh := q.cost_sum (crossed U (q.pieces A))
  rw [cost_clear_on (show spots (crossed U (q.pieces A)) ⊆ spots U by
    rw [cross_sites];exact Set.inter_subset_left)] at hh
  have he (g) : cost (crossed U (q.pieces A)) (q.set g) ≤ q.count A g :=
    (cost_compressed (one_band q.dim (q.mem g) (q.nz g)) _).trans (q.cost_pieces A h g).le
  rw [← q.sum_pieces A h]
  exact hh.trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (he _) (he _)) (he _)) (he _))

theorem piece_upper (h : spots A ⊆ spots U) :
    finrank F₃ (crossed U A) + finrank F₃ (q.pieces A) ≤ 2 * finrank F₃ A := by
  have hh := cross_gap (q.pieces_sub A) U
  rw [q.dim] at hh
  have := q.piece_cost A h
  have := finrank_mono (q.pieces_sub A)
  omega

theorem piece_lower (g : Fin 4) :
    cost A (q.set g) + finrank F₃ A ≤ q.count A g + finrank F₃ (crossed U A) := by
  have hh := band_sum A (q.mem g)
  change _ + cost A (q.set g) ≤ _ at hh
  have := cost_pay A (supp (q.word g))
  unfold count piece mute
  omega

theorem rank_sum (h : spots A ⊆ spots U) :
    cost A (q.set 0) + cost A (q.set 1) + cost A (q.set 2) + cost A (q.set 3) +
      2 * finrank F₃ A ≤ 3 * finrank F₃ (crossed U A) := by
  have := q.piece_lower A 0
  have := q.piece_lower A 1
  have := q.piece_lower A 2
  have := q.piece_lower A 3
  have := q.piece_upper A h
  have := q.sum_pieces A h
  omega

theorem ranks :
    cost A (q.set 0) + cost A (q.set 1) + cost A (q.set 2) + cost A (q.set 3) +
      2 * cost A (spots U) ≤ 3 * finrank F₃ (crossed U A) := by
  have hh := q.rank_sum (localWords A (spots U)) (retain_spots _ _)
  have he : crossed U (localWords A (spots U)) = crossed U A := by
    conv => lhs; lhs; rw [← local_eq (Set.Subset.refl (spots U))]
    rw [localWords,localWords,← retained_product]
    exact local_eq (by rw [cross_sites];exact Set.inter_subset_left)
  rw [he,cost_twice _ (q.sub 0),cost_twice _ (q.sub 1),cost_twice _ (q.sub 2),
    cost_twice _ (q.sub 3)] at hh
  exact hh

theorem at_most_three (h : spots A ⊆ spots U) (hd : finrank F₃ A = 6)
    (hc : finrank F₃ (crossed U A) ≤ 7) (hm : ∀ i, cost A (q.set i) ≤ 3)
    (hf : ∀ i, (q.set i).ncard ≤ cost (crossed A A) (q.set i))
    (hs : ∀ i, (q.set i).ncard ≤ 5) (g : Fin 4) :
    (q.set g).ncard ≤ 2 * q.count A g + 1 ∧
    2 * cost (crossed (q.pieces A) A) (q.set g) ≤ 5 * q.count A g ∧
    ((q.set g).ncard ≤ 4 → cost (crossed (q.pieces A) A) (q.set g) ≤ 2 * q.count A g) := by
  have hh := cost_cross_bound (q.pieces A) A (q.set g)
  rw [q.cost_pieces A h] at hh
  have he := q.piece_lower A g
  have hs₁ := hf g
  have hs₂ := hs g
  have ht := local_square A (q.set g)
  have := cost_le (crossed (q.pieces A) A) (q.set g)
  have h₃ := hm g
  interval_cases h₄ : cost A (q.set g) <;> rw [h₄] at * <;>
    simp only [quadratic_zero,quadratic_succ] at ht <;> omega

theorem six_dim (h : spots A ⊆ spots U) (hd : 6 ≤ finrank F₃ A)
    (hc : finrank F₃ (crossed U A) ≤ 7) (hm : ∀ i, cost A (q.set i) ≤ 3)
    (hf : ∀ i, (q.set i).ncard ≤ cost (crossed A A) (q.set i))
    (hs : ∀ i, (q.set i).ncard ≤ 5) (hn : 12 ≤ (spots U).ncard) :
    finrank F₃ A = 6 ∧ 7 ≤ finrank F₃ (crossed U A) := by
  have he (g) : 3 * (q.set g).ncard ≤ 5 * cost A (q.set g) := by
    have := hf g
    have := hs g
    have ht := local_square A (q.set g)
    have h₃ := hm g
    interval_cases h₄ : cost A (q.set g) <;> rw [h₄] at * <;>
      simp only [quadratic_zero,quadratic_succ] at ht <;> omega
  have := he 0
  have := he 1
  have := he 2
  have := he 3
  have := q.total
  have := q.rank_sum A h
  omega

/-- A square with at least twelve independent coordinates forces
  a group of five, and permits at most thirteen coordinates. -/
theorem square_size (h : spots A ⊆ spots U) (hd : 6 ≤ finrank F₃ A)
    (hc : finrank F₃ (crossed U A) ≤ 7) (hm : ∀ i, cost A (q.set i) ≤ 3)
    (hf : ∀ t, t ⊆ spots U → t.ncard ≤ cost (crossed A A) t)
    (hs : ∀ i, (q.set i).ncard ≤ 5) (hn : 12 ≤ (spots U).ncard) :
    (spots U).ncard ≤ 13 ∧ ¬ ∀ i, (q.set i).ncard ≤ 4 := by
  obtain ⟨hh,hy⟩ := q.six_dim A h hd hc hm (fun i => hf _ (q.sub i)) hs hn
  have hk := q.at_most_three A h hh hc hm (fun i => hf _ (q.sub i)) hs
  have he := q.piece_upper A h
  have hl := q.sum_pieces A h
  have hu := q.total
  have hl₀ := hk 0
  have hl₁ := hk 1
  have hl₂ := hk 2
  have hl₃ := hk 3
  have h₄ : 4 ≤ finrank F₃ (q.pieces A) := by omega
  have h₅ : finrank F₃ (q.pieces A) ≤ 5 := by omega
  have hm := square_gap (q.pieces_sub A)
  rw [hh] at hm
  have hf₁ := (hf _ (Set.Subset.refl _)).trans (cost_bound _ _)
  have he := q.cost_sum (crossed (q.pieces A) A)
  rw [cost_clear_on (show spots (crossed (q.pieces A) A) ⊆ spots U by
    rw [cross_sites];exact Set.inter_subset_right.trans h)] at he
  interval_cases h₀ : finrank F₃ (q.pieces A) <;>
    norm_num [quadratic_zero,quadratic_succ] at hm <;>
    refine ⟨by omega,fun ht => ?_⟩ <;>
    have h₀' := ht 0 <;> have h₁' := ht 1 <;> have h₂' := ht 2 <;> have h₃' := ht 3 <;> omega

end Quartet

end

omit [Fintype I] in
theorem cross_act (A B : Space K I) (x : I → K) :
    crossed (action A x) B = action (crossed A B) x := by
  refine le_antisymm (cross_le.mpr ?_) ?_
  · rintro _ ⟨y,hy,rfl⟩ z hz
    exact ⟨_,crossing hy hz,(mul_assoc x y z).symm⟩
  rw [action,map_le_iff_le_comap,cross_le]
  intro y hy z hz
  change x * (y*z) ∈ crossed (action A x) B
  rw [← mul_assoc]
  exact crossing (act x hy) hz

omit [Fintype I] in
theorem cross_cut (h : spots A ⊆ s) (B : Space K I) :
    crossed A (localWords B s) = crossed A B := by
  conv => lhs; lhs; rw [← local_eq h]
  rw [localWords,localWords,← retained_product]
  exact local_eq (by rw [cross_sites];exact Set.inter_subset_left.trans h)

omit [Fintype I] in
theorem act_cover (A : Space K I) (h : supp x ⊆ s) :
    spots (action A x) ⊆ s := fun _ hi => h (hit_action hi).2

theorem plane_ratio (h : Frame U V E F) (hd : finrank K (crossed U V) = 3)
    (hg : x ∈ U) (hu : y ∈ U) (ha : Apart K x y) :
    ∃ l ∈ V, ∃ v ∈ V, Apart K l v ∧ y*l = x*v := by
  have hh := finrank_sup_add_finrank_inf_eq (action V y) (action V x)
  rw [← cross_two V h.two hu hg ha.symm,cross_comm,hd,
    action_size h.clean.symm hu ha.ne,action_size h.clean.symm hg ha.1,h.two'] at hh
  obtain ⟨w,hw,hw'⟩ := nonzero_of_dim (A := action V y ⊓ action V x) (by omega)
  obtain ⟨l,hl,rfl⟩ := lifted hw.1
  obtain ⟨v,hv,he⟩ := lifted hw.2
  refine ⟨l,hl,v,hv,⟨fun h => hw' (by rw [h,mul_zero]),fun h' => ?_⟩,he.symm⟩
  obtain ⟨t,rfl⟩ := mem_span_singleton.mp h'
  apply h.clean _ (sub_mem hu (smul_mem _ t hg)) _ _ hl _ _
  · intro hn
    exact ha.2 (mem_span_singleton.mpr ⟨t,(sub_eq_zero.mp hn).symm⟩)
  · intro hn; exact hw' (by rw [hn,mul_zero])
  rw [sub_mul,smul_mul_assoc,← he,mul_smul_comm,sub_self]

theorem Frame.ratio (h : Frame U V E F) (hd : finrank K (crossed U V) = 3)
    (huv : spots U ⊆ spots V) :
    ∃ r, supp r = spots U ∧ action U r = localWords V (spots U) := by
  obtain ⟨x,hx,y,hy,ha⟩ := some_pair h.two.ge
  obtain ⟨u,hu,v,hv,hb,he⟩ := plane_ratio h hd hx hy ha
  have hh (i : I) : ∃ t : K, (t ≠ 0 ↔ i ∈ spots U) ∧
      (i ∈ spots U → t*x i = u i ∧ t*y i = v i) := by
    by_cases hi : i ∈ spots U
    · have hxy : x i ≠ 0 ∨ y i ≠ 0 := by
        by_contra! hn
        obtain ⟨z,hz,hz'⟩ := hi
        obtain ⟨a,b,rfl⟩ := ha.expand h.two hx hy hz
        exact hz' (by simp [hn])
      have huv : u i ≠ 0 ∨ v i ≠ 0 := by
        by_contra! hn
        obtain ⟨z,hz,hz'⟩ := huv hi
        obtain ⟨a,b,rfl⟩ := hb.expand h.two' hu hv hz
        exact hz' (by simp [hn])
      have hz : y i * u i = x i * v i := congrFun he i
      obtain ⟨t,ht,ht'⟩ : ∃ t, t*x i = u i ∧ t*y i = v i := by
        rcases hxy with hh|hh
        · exact ⟨u i / x i,div_mul_cancel₀ _ hh,(div_mul_eq_mul_div _ _ _).trans
            ((div_eq_iff hh).mpr (by rw [mul_comm,hz,mul_comm]))⟩
        exact ⟨v i / y i,(div_mul_eq_mul_div _ _ _).trans
          ((div_eq_iff hh).mpr (by rw [mul_comm,← hz,mul_comm])),div_mul_cancel₀ _ hh⟩
      exact ⟨t,iff_of_true (by intro ht'';rw [ht'',zero_mul] at ht ht';tauto) hi,
        fun _ => ⟨ht,ht'⟩⟩
    exact ⟨0,iff_of_false (not_not.mpr rfl) hi,fun hh => False.elim (hi hh)⟩
  choose r hr hr' using hh
  have hs : supp r = spots U := Set.ext hr
  refine ⟨r,hs,?_⟩
  have he (a b : K) : r * (a • x + b • y) = retain K (spots U) (a • u + b • v) := by
    funext i
    rw [Pi.mul_apply,hold]
    by_cases hi : i ∈ spots U
    · simp only [hi,ite_true,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,
        mul_left_comm (r i), (hr' i hi).1,(hr' i hi).2]
    have hn := not_not.mp (mt (hr i).mp hi)
    rw [hn,zero_mul,ite_eq_right hi]
  refine le_antisymm ?_ ?_
  · rintro _ ⟨z,hz,rfl⟩
    obtain ⟨a,b,rfl⟩ := ha.expand h.two hx hy hz
    exact ⟨_,add_mem (smul_mem _ a hu) (smul_mem _ b hv),(he a b).symm⟩
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨a,b,rfl⟩ := hb.expand h.two' hu hv hz
  exact ⟨_,add_mem (smul_mem _ a hx) (smul_mem _ b hy),he a b⟩

structure Aligned (U V E F : Space K I) (x : I → K) : Prop extends Frame U V E F where
  phase : supp x = spots U
  matched : action U x = localWords V (spots U)
  rich : finrank K (joint U V E F) = 7

def combinedWords (U E F : Space K I) (x : I → K) :=
  localWords F (spots U) ⊔ action E x

namespace Aligned

variable (h : Aligned U V E F x)
include h

theorem support : spots (combinedWords U E F x) ⊆ spots U := by
  rintro i ⟨y,hy,hi⟩
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_sup.mp hy
  by_contra hn
  have ha' : a i = 0 := by_contra fun hp => hn (retain_spots _ _ ⟨_,ha,hp⟩)
  have hb' : b i = 0 := by_contra fun hp => hn (act_cover _ h.phase.le ⟨_,hb,hp⟩)
  exact hi (by simp [ha',hb'])

theorem products : crossed U (combinedWords U E F x) =
    localWords (joint U V E F) (spots U) := by
  rw [cross_comm,combinedWords,cross_join,cross_act,cross_comm E U,
    ← cross_act,h.matched,joint]
  unfold localWords
  rw [Submodule.map_sup,retained_product,retained_product]
  change crossed (localWords F _) U ⊔ crossed (localWords V _) E =
    crossed (localWords U _) _ ⊔ crossed (localWords E _) _
  rw [local_eq (Set.Subset.refl (spots U)),cross_comm _ U,
    ← cross_cut (retain_spots V (spots U)) E,cross_comm (localWords V (spots U))]

theorem square_lower (ht : t ⊆ spots U) :
    t.ncard ≤ cost (crossed (combinedWords U E F x) (combinedWords U E F x)) t := by
  have hh : action (crossed E F) x ≤
      crossed (combinedWords U E F x) (combinedWords U E F x) := by
    rw [← cross_act,← cross_cut (act_cover _ h.phase.le) F]
    exact cross_mono le_sup_right le_sup_left
  refine le_trans ?_ (cost_mono hh _)
  rw [cost_faithful _ (fun i hi => h.phase.ge (ht hi))]
  have := h.lower t
  have := h.rich
  omega

theorem bilinear :
    finrank K (crossed U (combinedWords U E F x)) ≤ 7 := by
  rw [h.products]
  exact (cost_bound _ _).trans h.rich.le

theorem six (hn : 14 ≤ (spots U).ncard) :
    6 ≤ finrank K (combinedWords U E F x) := by
  let L := combinedWords U E F x
  have hl : action U x ≤ L := (act_mono _ h.left).trans le_sup_right
  have hh := square_gap hl
  have he : finrank K (action U x) = 2 := by
    rw [act_cost,h.phase,cost_clear_on (Set.Subset.refl _),h.two]
  rw [he,cross_act] at hh
  have hf : finrank K (action (crossed U L) x) ≤ 7 := (act_bound _ _).trans h.bilinear
  have hm : 14 ≤ finrank K (crossed L L) :=
    hn.trans ((h.square_lower (Set.Subset.refl _)).trans (cost_bound _ _))
  have := (finrank_mono hl)
  by_contra! hsmall
  change finrank K L < 6 at hsmall
  interval_cases hk : finrank K L <;> norm_num [quadratic_zero,quadratic_succ] at hh <;> omega

end Aligned

section

variable {U V E F A B C D S R : Space F₃ I} {x y z w u v : I → F₃}

/-- The gap-free case with exactly two simultaneous zeros. -/
structure Twin (U V E F : Space F₃ I) : Prop extends Frame U V E F where
  parallel : (same U V).ncard = 2
  agree : spots U = spots V

namespace Twin

variable (h : Twin U V E F)
include h

theorem swap : Twin V U F E :=
  ⟨h.toFrame.swap,by rw [same,Set.inter_comm];exact h.parallel,h.agree.symm⟩

theorem short : (absent U).ncard = 2 := by
  have hh := h.parallel
  rw [same,absent,absent,← h.agree,Set.inter_self] at hh
  exact hh

theorem fourteens : (spots U).ncard = 14 := by
  have := seats_card U
  have := h.short
  have := h.size
  omega

theorem exact : finrank F₃ (joint U V E F) = 7 := h.seven_eq h.parallel.ge

theorem fee : cost F (spots U) = 5 := by
  have := cost_bound F (spots U)
  have := h.five'
  by_contra hn
  have := h.alt_private (by omega)
  have := h.short
  omega

theorem free : t.ncard ≤ cost (crossed E F) t := by
  have := h.lower t
  have := h.exact
  omega

theorem line (ht : t ⊆ spots U) (hc : cost U t ≤ 1) : t.ncard ≤ 5 := by
  obtain ⟨x,hx,hx0,hx'⟩ := annihilating_word h.two hc
  have hh := Set.ncard_mono (show t ⊆ band U x from fun _ hi => ⟨ht hi,hx' hi⟩)
  have := h.group_rank hx hx0 h.fee.ge
  have := h.short
  omega

theorem gain_six : 6 ≤ finrank F₃ (crossed U F) := by
  have := h.gain
  have := h.fee
  omega

theorem price (ht : t ⊆ spots U) (hc : cost U t ≤ 1) (hl : finrank F₃ (crossed U F) ≤ 6) :
    cost F t ≤ 2 := by
  have := h.price_limit ht hc
  have := h.fee
  omega

theorem value (ht : t ⊆ spots U) (hc : cost U t ≤ 1)
    (hl : finrank F₃ (crossed U F) ≤ 6) (hr : finrank F₃ (crossed V E) ≤ 6)
    (hm : 4 ≤ t.ncard) : t.ncard = 4 ∧ cost V t ≤ 1 ∧
      3 ≤ cost (joint U V E F) t := by
  obtain ⟨i,hi⟩ := Set.nonempty_of_ncard_ne_zero (show t.ncard ≠ 0 by omega)
  have hf := h.price ht hc hl
  have hp := cost_compressed hc F
  have hu := cost_gap (show crossed U F ≤ joint U V E F from le_sup_left) t
  have hh : t.ncard ≤ cost (crossed E F) t := h.free
  have := h.exact
  have := h.gain_six
  have hv : cost V t ≤ 1 := by
    by_contra! hh'
    rw [cost_replaced E h.right (hf.trans hh')] at hh
    have := cost_mono (show crossed E V ≤ joint U V E F from le_sup_right) t
    omega
  have he := h.swap.price (ht.trans h.agree.le) hv hr
  have := (cost_cross_bound E F t).trans (Nat.mul_le_mul he hf)
  have := h.upper t
  have := cost_pos hi (ht hi)
  have := cost_pos hi (h.agree.le (ht hi))
  have := Nat.mul_le_mul (show cost E t - cost U t ≤ 1 by omega)
    (show cost F t - cost V t ≤ 1 by omega)
  omega

end Twin

end

theorem full_drop (h : A ≤ B) (hd : finrank K B + cost A t ≤ finrank K A + cost B t) :
    mute B t ≤ A := by
  have he : mute A t = mute B t := Submodule.eq_of_le_of_finrank_le
    (inf_le_inf h le_rfl) (by unfold mute;have := cost_pay A t;have := cost_pay B t;omega)
  rw [← he]
  exact inf_le_left

section

variable {U V E F A B C D S R : Space F₃ I} {x y z w u v : I → F₃}

namespace Twin

variable (h : Twin U V E F)
include h

theorem consumed (ht : t ⊆ spots U) (hc : cost U t ≤ 1)
    (hl : finrank F₃ (crossed U F) ≤ 6) (hr : finrank F₃ (crossed V E) ≤ 6)
    (hm : 4 ≤ t.ncard) (hv : v ∈ V) (hz : t ⊆ zeros v) :
    action E v ≤ crossed U F := by
  have hh := h.value ht hc hl hr hm
  have he : mute (joint U V E F) t ≤ crossed U F := full_drop le_sup_left
    (by have := h.exact;have := h.gain_six;have := cost_compressed hc F;have := h.price ht hc hl;omega)
  refine fun x hx => he ⟨mem_sup_right (action_sub hv hx),Splice.discard.mpr ?_⟩
  obtain ⟨e,he,rfl⟩ := lifted hx
  exact fun _ hi => mul_eq_zero_of_left (miss_zero.mp (hz hi)) _

theorem consumed' (ht : t ⊆ spots U) (hc : cost U t ≤ 1)
    (hl : finrank F₃ (crossed U F) ≤ 6) (hr : finrank F₃ (crossed V E) ≤ 6)
    (hm : 4 ≤ t.ncard) (hv : v ∈ V) (hz : action E v ≤ crossed U F) :
    t ⊆ zeros v := by
  intro i hi he
  have hh := h.value ht hc hl hr hm
  have hy : cost V t ≤ cost (F₃ ∙ v) t := hh.2.1.trans
    (cost_pos hi ⟨_,mem_span_singleton_self _,he⟩)
  have he : crossed E (F₃ ∙ v) ≤ crossed U F := by
    refine cross_le.mpr ?_
    intro x hx y hy
    obtain ⟨r,rfl⟩ := mem_span_singleton.mp hy
    rw [mul_smul_comm,mul_comm]
    exact smul_mem _ _ (hz (act v hx))
  have hlc : localWords (crossed E V) t ≤ localWords (crossed U F) t := by
    have hh := Submodule.eq_of_le_of_finrank_le
      (Submodule.map_mono (show F₃ ∙ v ≤ V from (span_singleton_le_iff_mem _ _).mpr hv)) hy
    unfold localWords
    rw [retained_product,← hh,← retained_product]
    exact Submodule.map_mono he
  have hm : cost (joint U V E F) t = cost (crossed U F) t := by
    unfold cost joint
    rw [Submodule.map_sup,sup_eq_left.mpr hlc]
  have := cost_compressed hc F
  have := h.price ht hc (by omega)
  omega

theorem unique_four (hl : finrank F₃ (crossed U F) ≤ 6) (hr : finrank F₃ (crossed V E) ≤ 6)
    (q : Quartet U) {i j : Fin 4} (hne : i ≠ j)
    (hi : 4 ≤ (q.set i).ncard) (hj : 4 ≤ (q.set j).ncard) : False := by
  have h₁ := one_band h.two (q.mem i) (q.nz i)
  have h₂ := one_band h.two (q.mem j) (q.nz j)
  obtain ⟨v,hv,hv',hz⟩ := annihilating_word h.two' (h.value (q.sub i) h₁ hl hr hi).2.1
  have hm := h.consumed (q.sub i) h₁ hl hr hi hv hz
  have hn := h.consumed' (q.sub j) h₂ hl hr hj hv hm
  have hh : q.set i ∪ q.set j ⊆ spots V := (Set.union_subset (q.sub i) (q.sub j)).trans h.agree.le
  have he : q.set i ∪ q.set j ⊆ band V v := Set.subset_inter hh (Set.union_subset hz hn)
  have hp := h.swap.line hh ((subcost _ he).trans (one_band h.two' hv hv'))
  rw [Set.ncard_union_eq (q.disjoint hne)] at hp
  omega

theorem orient : finrank F₃ (crossed U F) = 7 ∨ finrank F₃ (crossed V E) = 7 := by
  by_contra! hn
  have hl : finrank F₃ (crossed U F) ≤ 6 := by have := h.seven_left;omega
  have hr : finrank F₃ (crossed V E) ≤ 6 := by have := h.swap.seven_left;omega
  obtain ⟨q⟩ := quartet h.two
  have hh (i : Fin 4) : (q.set i).ncard ≤ 4 := by
    by_cases hm : 4 ≤ (q.set i).ncard
    · exact (h.value (q.sub i) (one_band h.two (q.mem i) (q.nz i)) hl hr hm).1.le
    omega
  have := hh 0
  have := hh 1
  have := hh 2
  have := hh 3
  have := q.total
  have := h.fourteens
  have hp {i j : Fin 4} (hij : i ≠ j) : (q.set i).ncard < 4 ∨ (q.set j).ncard < 4 := by
    by_contra! h₁;exact h.unique_four hl hr q hij h₁.1 h₁.2
  have := hp (i := 0) (j := 1) (by decide)
  have := hp (i := 0) (j := 2) (by decide)
  have := hp (i := 0) (j := 3) (by decide)
  have := hp (i := 1) (j := 2) (by decide)
  have := hp (i := 1) (j := 3) (by decide)
  have := hp (i := 2) (j := 3) (by decide)
  omega

end Twin

structure Primary (U V E F : Space F₃ I) : Prop extends Twin U V E F where
  all : finrank F₃ (crossed U F) = 7

theorem Twin.primary (h : Twin U V E F) : Primary U V E F ∨ Primary V U F E :=
  h.orient.imp (fun hl => ⟨h,hl⟩) (fun hr => ⟨h.swap,hr⟩)

namespace Primary

variable (h : Primary U V E F)
include h

theorem products : joint U V E F = crossed U F :=
  (Submodule.eq_of_le_of_finrank_eq le_sup_left (h.all.trans h.exact.symm)).symm

theorem forced : crossed E V ≤ crossed U F :=
  le_sup_right.trans h.products.le

theorem easy (ht : t ⊆ spots U) (hc : cost U t ≤ 1) :
    cost E t ≤ cost F t :=
  (cost_increase E (ht.trans h.agree.le)).trans
    ((cost_mono h.forced _).trans (cost_compressed hc _))

theorem price' (ht : t ⊆ spots U) (hc : cost U t ≤ 1) : cost F t ≤ 3 :=
  h.line_limit ht hc h.parallel.le

theorem independent : finrank F₃ (crossed U V) = 4 := by
  by_contra hn
  have hd : finrank F₃ (crossed U V) = 3 := by have := h.uv;omega
  obtain ⟨r,hr,he⟩ := h.ratio hd h.agree.le
  have hh : Aligned U V E F r := ⟨h.toFrame,hr,he,h.exact⟩
  let L := combinedWords U E F r
  have hm : 6 ≤ finrank F₃ L := hh.six h.fourteens.ge
  obtain ⟨q⟩ := quartet h.two
  have h₁ (i : Fin 4) : cost L (q.set i) ≤ 3 := by
    have hc := cost_increase L (q.sub i)
    rw [cross_comm,hh.products,cost_twice _ (q.sub i),h.products] at hc
    exact hc.trans ((cost_compressed (one_band q.dim (q.mem i) (q.nz i)) _).trans
      (h.price' (q.sub i) (one_band q.dim (q.mem i) (q.nz i))))
  have := q.square_size L hh.support hm hh.bilinear h₁
    (fun _ ht => hh.square_lower ht)
    (fun i => h.line (q.sub i) (one_band q.dim (q.mem i) (q.nz i))) h.long
  have := h.fourteens
  omega

end Primary

end

/-- Words of B that agree with some word of A on t. -/
def slide (A B : Space K I) (t : Set I) := A ⊔ mute B t

omit [Fintype I] in
theorem slide_le (h : A ≤ B) (t : Set I) : slide A B t ≤ B :=
  sup_le h inf_le_left

omit [Fintype I] in
theorem in_slide (h : A ≤ B) (hx : x ∈ B) :
    x ∈ slide A B t ↔ retain K t x ∈ localWords A t := by
  refine ⟨?_,?_⟩
  · intro hn
    obtain ⟨y,hy,z,hz,rfl⟩ := mem_sup.mp hn
    exact ⟨_,hy,retained fun _ hi => by rw [Pi.add_apply,muted hz hi,add_zero]⟩
  rintro ⟨y,hy,he⟩
  exact mem_sup.mpr ⟨y,hy,x-y,⟨sub_mem hx (h hy),Splice.discard.mpr fun _ hi =>
    sub_eq_zero.mpr (agree_iff.mp he _ hi).symm⟩,add_sub_cancel _ _⟩

theorem slide_size (h : A ≤ B) (t : Set I) :
    finrank K (slide A B t) + cost B t = finrank K B + cost A t := by
  have he : A ⊓ mute B t = mute A t := by rw [mute,mute,← inf_assoc,inf_eq_left.mpr h]
  have hh := finrank_sup_add_finrank_inf_eq A (mute B t)
  rw [he] at hh
  have := cost_pay A t
  have := cost_pay B t
  unfold slide
  unfold mute at *
  omega

omit [Fintype I] in
theorem slide_sub (h : A ≤ B) (hs : C ≤ B) (ht : localWords C t ≤ localWords A t) :
    C ≤ slide A B t := fun _ hx => (in_slide h (hs hx)).mpr (ht ⟨_,hx,rfl⟩)

theorem slide_test (h : A ≤ B) (ha : A ≤ C) (hc : C ≤ B) (ht : cost C t ≤ cost A t) :
    C ≤ slide A B t :=
  slide_sub h hc (Submodule.eq_of_le_of_finrank_le (Submodule.map_mono ha) ht).ge

abbrev channel (U V F : Space K I) (t : Set I) :=
  slide (crossed U V) (crossed U F) t

omit [Fintype I] in
theorem channel_prod (x : I → K) (hx : x ∈ U) (hy : y ∈ slide V F t) :
    x*y ∈ channel U V F t := by
  obtain ⟨v,hv,f,hf,rfl⟩ := mem_sup.mp hy
  rw [mul_add]
  exact add_mem (mem_sup_left (crossing hx hv))
    (mem_sup_right ⟨crossing hx hf.1,Splice.discard.mpr fun _ hi =>
      mul_eq_zero_of_right _ (muted hf hi)⟩)

theorem line_values (hx : x ∈ U) (ht : t ⊆ supp x) (hu : cost U t ≤ 1) (F : Space K I)
    (hy : y ∈ crossed U F) :
    ∃ z ∈ F, ∀ i ∈ t, y i = x i * z i := by
  rw [cross_comm] at hy
  have he : localWords (crossed F U) t ≤ localWords (action F x) t :=
    line_cover hx hu ht (fun w hw => by rw [mul_comm];exact act x hw)
  obtain ⟨a,ha,he⟩ := he (show retain K t y ∈ localWords (crossed F U) t from ⟨_,hy,rfl⟩)
  obtain ⟨z,hz,rfl⟩ := lifted ha
  exact ⟨_,hz,fun _ hi => (agree_iff.mp he _ hi).symm⟩

theorem channel_cancel (h : V ≤ F) (hx : x ∈ U) (ht : t ⊆ supp x)
    (hu : cost U t ≤ 1) (hy : y ∈ F) (he : x*y ∈ channel U V F t) :
    y ∈ slide V F t := by
  obtain ⟨a,ha,b,hb,hh⟩ := mem_sup.mp he
  obtain ⟨z,hz,hz'⟩ := line_values hx ht hu V ha
  apply (in_slide h hy).mpr
  refine ⟨z,hz,retained fun i hi => mul_left_cancel₀ (ht hi) ?_⟩
  have he := congrFun hh i
  rw [Pi.add_apply,muted hb hi,add_zero,hz' i hi] at he
  exact he

theorem line_amount (ht : t ⊆ spots U) (hu : cost U t ≤ 1) (F : Space K I) :
    cost (crossed U F) t = cost F t := by
  refine le_antisymm (cost_compressed hu _) ?_
  rw [cross_comm]
  exact cost_increase F ht

theorem channel_size (h : V ≤ F) (ht : t ⊆ spots U) (hu : cost U t ≤ 1) :
    finrank K (channel U V F t) + cost F t =
      finrank K (crossed U F) + cost V t := by
  rw [← line_amount ht hu F,← line_amount ht hu V]
  exact slide_size (cross_mono le_rfl h) t

omit [Fintype I] in
theorem cross_slide (U V F : Space K I) (t : Set I) :
    crossed U (slide V F t) ≤ channel U V F t := cross_le.mpr fun _ hx _ hy =>
  channel_prod _ hx hy

section

variable {U V E F A B C D S R : Space F₃ I} {x y z w u v : I → F₃}

namespace Quartet

variable (q : Quartet U) {i j k l : Fin 4}

theorem one (g : Fin 4) : cost U (q.set g) ≤ 1 :=
  one_band q.dim (q.mem g) (q.nz g)

theorem carries (hij : i ≠ j) : q.set i ⊆ supp (q.word j) :=
  fun _ hk => hit_band q.dim (q.mem i) (q.mem j) (q.apart _ _ hij) hk

theorem whole (V F : Space F₃ I) (hij : i ≠ j) (hv : V ≤ F) :
    channel U V F (q.set i) ⊔ channel U V F (q.set j) = crossed U F := by
  refine le_antisymm (sup_le (slide_le (cross_mono le_rfl hv) _)
    (slide_le (cross_mono le_rfl hv) _)) ?_
  have he (k : Fin 4) : action F (q.word k) ≤ channel U V F (q.set k) := by
    rintro _ ⟨x,hx,rfl⟩
    exact mem_sup_right ⟨crossing (q.mem _) hx,Splice.discard.mpr fun _ hi =>
      mul_eq_zero_of_left (not_not.mp hi.2) _⟩
  rw [cross_comm U F,cross_two _ q.dim (q.mem i) (q.mem j) (q.apart _ _ hij)]
  exact sup_le_sup (he i) (he j)

theorem pair_rise (hv : V ≤ F) (hij : i ≠ j) :
    finrank F₃ (crossed U V) + cost F (q.set i) + cost F (q.set j) ≤
      finrank F₃ (crossed U F) + cost V (q.set i) + cost V (q.set j) := by
  have hh := finrank_sup_add_finrank_inf_eq (channel U V F (q.set i)) (channel U V F (q.set j))
  rw [q.whole _ _ hij hv] at hh
  have := finrank_mono (show crossed U V ≤ channel U V F (q.set i) ⊓ channel U V F (q.set j) from
    le_inf le_sup_left le_sup_left)
  have := channel_size hv (q.sub i) (q.one i)
  have := channel_size hv (q.sub j) (q.one j)
  omega

theorem tight_pair (hv : V ≤ F) (hij : i ≠ j)
    (he : finrank F₃ (crossed U F) + cost V (q.set i) + cost V (q.set j) ≤
      finrank F₃ (crossed U V) + cost F (q.set i) + cost F (q.set j)) :
    channel U V F (q.set i) ⊓ channel U V F (q.set j) = crossed U V := by
  refine (Submodule.eq_of_le_of_finrank_le (show crossed U V ≤ channel U V F (q.set i) ⊓ channel U V F (q.set j) from le_inf le_sup_left le_sup_left) ?_).symm
  have hh := finrank_sup_add_finrank_inf_eq (channel U V F (q.set i)) (channel U V F (q.set j))
  rw [q.whole _ _ hij hv] at hh
  have := channel_size hv (q.sub i) (q.one i)
  have := channel_size hv (q.sub j) (q.one j)
  omega

end Quartet

end

/-- The subspace of words agreeing with S on t. -/
def shadow (S : Space K I) (t : Set I) :=
  (localWords S t).comap (retain K t)

omit [Fintype I] in
theorem shadow_mem : y ∈ shadow S t ↔ ∃ z ∈ S, ∀ i ∈ t, y i = z i := by
  refine ⟨?_,?_⟩
  · rintro ⟨z,hz,he⟩
    exact ⟨_,hz,fun _ hi => (agree_iff.mp he _ hi).symm⟩
  rintro ⟨z,hz,he⟩
  exact ⟨_,hz,(retained he).symm⟩

omit [Fintype I] in
theorem shadow_in (S : Space K I) (t : Set I) : S ≤ shadow S t :=
  fun _ hy => ⟨_,hy,rfl⟩

omit [Fintype I] in
theorem shadow_pull (hy : y ∈ S) (he : ∀ i ∈ t, x i = y i) :
    x ∈ shadow S t := shadow_mem.mpr ⟨_,hy,he⟩

omit [Fintype I] in
theorem shadow_zero (he : ∀ i ∈ t, x i = 0) : x ∈ shadow S t :=
  shadow_pull (zero_mem _) he

omit [Fintype I] in
theorem shadow_mono (h : A ≤ B) (t : Set I) : shadow A t ≤ shadow B t :=
  Submodule.comap_mono (Submodule.map_mono h)

omit [Fintype I] in
theorem shadow_slide (h : A ≤ B) (hx : x ∈ B) :
    x ∈ shadow A t ↔ x ∈ slide A B t := (in_slide h hx).symm

theorem cost_shadow (h : A ≤ shadow B t) : cost A t ≤ cost B t :=
  finrank_mono (show localWords A t ≤ localWords B t from map_le_iff_le_comap.mpr h)

theorem all_sup (h : A ≤ B) (hy : y ∈ B) (hy' : y ∉ A) (ht : finrank K B ≤ finrank K A + 1) :
    A ⊔ K ∙ y = B := by
  refine Submodule.eq_of_le_of_finrank_le
    (sup_le h ((span_singleton_le_iff_mem _ _).mpr hy)) ?_
  rw [dim_extend hy']
  exact ht

theorem split_product (h : A ≤ F) (hy : y ∈ F) (hy' : y ∉ A)
    (ht : finrank K F ≤ finrank K A + 1)
    (hh : x ∈ crossed E F) : ∃ a ∈ E, x - a*y ∈ crossed E A := by
  have he : crossed E F ≤ crossed E A ⊔ action E y := by
    conv => lhs; rhs; rw [← all_sup h hy hy' ht]
    refine cross_le.mpr ?_
    intro z hz w hw
    obtain ⟨b,hb,c,hc,rfl⟩ := mem_sup.mp hw
    obtain ⟨r,rfl⟩ := mem_span_singleton.mp hc
    rw [mul_add,mul_smul_comm,mul_comm z y]
    exact add_mem (mem_sup_left (crossing hz hb)) (mem_sup_right (smul_mem _ r (act y hz)))
  obtain ⟨p,hp,q,hq,rfl⟩ := mem_sup.mp (he hh)
  obtain ⟨a,ha,rfl⟩ := lifted hq
  exact ⟨_,ha,by rw [mul_comm a y,add_sub_cancel_right];exact hp⟩

omit [Fintype I] in
theorem shadow_cross (h : x ∈ shadow A t) (k : y ∈ shadow B t) :
    x*y ∈ shadow (crossed A B) t := by
  obtain ⟨a,ha,he⟩ := shadow_mem.mp h
  obtain ⟨b,hb,hf⟩ := shadow_mem.mp k
  exact shadow_pull (crossing ha hb) fun i hi => by rw [Pi.mul_apply,he i hi,hf i hi,Pi.mul_apply]

omit [Fintype I] in
theorem shadow_down (hs : s ⊆ t) : shadow A t ≤ shadow A s := by
  intro y hy
  obtain ⟨z,hz,he⟩ := shadow_mem.mp hy
  exact shadow_pull hz fun _ hi => he _ (hs hi)

omit [Fintype I] in
theorem cross_of_slide (hf : V ≤ F) (E : Space K I) (t : Set I) :
    crossed E (slide V F t) ≤ shadow (crossed E V) t := by
  refine cross_le.mpr ?_
  intro x hx y hy
  exact shadow_cross (shadow_in _ _ hx) ((shadow_slide hf (slide_le hf _ hy)).mpr hy)

theorem one_term (hf : V ≤ F)
    (hw : w ∈ F) (hn : w ∉ slide V F t) (hd : cost F t ≤ cost V t + 1)
    (hx : x ∈ F) : ∃ y ∈ V, ∃ r : K, ∀ i ∈ t, x i = y i + r * w i := by
  have he := all_sup (slide_le hf t) hw hn (by have := slide_size hf t; omega)
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_sup.mp (he.ge hx)
  obtain ⟨r,rfl⟩ := mem_span_singleton.mp hb
  obtain ⟨y,hy,hy'⟩ := shadow_mem.mp ((shadow_slide hf (slide_le hf t ha)).mpr ha)
  exact ⟨y,hy,r,fun i hi => by rw [Pi.add_apply,hy' i hi,Pi.smul_apply,smul_eq_mul]⟩

theorem shadow_one (hf : V ≤ F) (hp : crossed E V ≤ S)
    (hw : w ∈ F) (hn : w ∉ slide V F t) (hd : cost F t ≤ cost V t + 1)
    (he : ∀ x ∈ E, x*w ∈ shadow S t) : crossed E F ≤ shadow S t := by
  intro x hx
  obtain ⟨a,ha,he'⟩ := split_product (slide_le hf t) hw hn (by
    have := slide_size hf t; omega) hx
  exact (sub_mem_iff_left _ (he a ha)).mp (shadow_mono hp _ (cross_of_slide hf E t he'))

section

variable {g : I → K}

/-- One product outside the smaller neutral space in a group where
the local F dimension is one above the local V dimension. -/
theorem one_trace (hf : V ≤ F) (hp : crossed E V ≤ crossed U F)
    (hw : w ∈ F) (hn : w ∉ slide V F t) (hd : cost F t ≤ cost V t + 1)
    (hg : g ∈ U) (ht : t ⊆ supp g) (hu : cost U t ≤ 1) (hx : x ∈ E) (hv : v ∈ V)
    (he : x*v ∉ shadow (crossed U V) t) :
    crossed E F ≤ shadow (crossed U F ⊔ K ∙ (x*w)) t := by
  obtain ⟨f,hf',he'⟩ := line_values hg ht hu _ (hp (crossing hx hv))
  obtain ⟨a,ha,r,hr⟩ := one_term hf hw hn hd hf'
  have hr0 : r ≠ 0 := by
    rintro rfl
    exact he (shadow_pull (crossing hg ha) fun i hi => by
      rw [he' _ hi,hr _ hi,zero_mul,add_zero,Pi.mul_apply])
  apply shadow_one hf (hp.trans le_sup_left) hw hn hd
  intro z hz
  obtain ⟨f',hf'',he''⟩ := line_values hg ht hu _ (hp (crossing hz hv))
  obtain ⟨b,hb,s,hs⟩ := one_term hf hw hn hd hf''
  have hh : r • (z*w) ∈ shadow (crossed U F ⊔ K ∙ (x*w)) t := by
    refine shadow_pull (add_mem (mem_sup_left (sub_mem (hp (crossing hx hb))
      (hp (crossing hz ha)))) (mem_sup_right (smul_mem _ s (mem_span_singleton_self _)))) ?_
    intro i hi
    have hh := he' i hi
    have hk := he'' i hi
    rw [hr i hi,Pi.mul_apply] at hh
    rw [hs i hi,Pi.mul_apply] at hk
    simp only [Pi.smul_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul]
    apply mul_left_cancel₀ (ht hi)
    linear_combination x i * hk - z i * hh
  simpa only [inv_smul_smul₀ hr0] using smul_mem _ r⁻¹ hh

theorem one_trace_cost (hf : V ≤ F) (hp : crossed E V ≤ crossed U F)
    (hw : w ∈ F) (hn : w ∉ slide V F t) (hd : cost F t ≤ cost V t + 1)
    (hg : g ∈ U) (ht : t ⊆ supp g) (hu : cost U t ≤ 1) (hx : x ∈ E) (hv : v ∈ V)
    (he : x*v ∉ shadow (crossed U V) t) :
    cost (crossed E F) t ≤ cost F t + 1 := by
  have hh := cost_shadow (one_trace hf hp hw hn hd hg ht hu hx hv he)
  have := cost_gap (show crossed U F ≤ crossed U F ⊔ K ∙ (x*w) from le_sup_left) t
  have := cost_compressed hu F
  have := dim_join (crossed U F) (K ∙ (x*w))
  have hh0 : finrank K (K ∙ (x*w)) ≤ 1 := by
    by_cases hn : x*w = 0
    · rw [span_singleton_eq_bot.mpr hn,finrank_bot]; decide
    rw [finrank_span_singleton hn]
  omega

end

variable {U V E F A B C D S R : Space F₃ I} {x y z w u v : I → F₃}

namespace Quartet

variable (q : Quartet U)

abbrev extra (V F : Space F₃ I) (i : Fin 4) :=
  cost F (q.set i) - cost V (q.set i)

abbrev loss (F : Space F₃ I) (i : Fin 4) :=
  (q.set i).ncard - cost F (q.set i)

abbrev base (V F : Space F₃ I) (i : Fin 4) :=
  slide V F (q.set i)

abbrev strip (V F : Space F₃ I) (i : Fin 4) :=
  channel U V F (q.set i)

theorem base_dim (hv : V ≤ F) (i : Fin 4) :
    finrank F₃ (q.base V F i) + q.extra V F i = finrank F₃ F := by
  have := slide_size hv (q.set i)
  have := cost_mono hv (q.set i)
  unfold extra base
  omega

theorem strip_dim (hv : V ≤ F) (i : Fin 4) :
    finrank F₃ (q.strip V F i) + q.extra V F i = finrank F₃ (crossed U F) := by
  have := channel_size hv (q.sub i) (q.one i)
  have := cost_mono hv (q.set i)
  unfold extra strip
  omega

omit [Fintype I] in
theorem strip_one (V F : Space F₃ I) (i : Fin 4) :
    action F (q.word i) ≤ q.strip V F i := by
  rintro _ ⟨x,hx,rfl⟩
  exact mem_sup_right ⟨crossing (q.mem _) hx,Splice.discard.mpr fun _ hi =>
    mul_eq_zero_of_left (not_not.mp hi.2) _⟩

theorem line (i : Fin 4) : ∃ g ∈ U, q.set i ⊆ supp g := by
  by_cases hn : i = 0
  · exact ⟨_,q.mem 1,q.carries (by subst i; decide)⟩
  exact ⟨_,q.mem 0,q.carries hn⟩

end Quartet

namespace Primary

variable (h : Primary U V E F) (q : Quartet U) {i j k l : Fin 4}
include h

theorem group_size (i : Fin 4) : (q.set i).ncard ≤ 5 := h.line (q.sub i) (q.one i)
theorem price (i : Fin 4) : cost F (q.set i) ≤ 3 := h.price' (q.sub i) (q.one i)
theorem expense (i : Fin 4) : cost E (q.set i) ≤ cost F (q.set i) := h.easy (q.sub i) (q.one i)

theorem local_defect (i : Fin 4) : q.loss F i ≤
    (cost E (q.set i) - cost U (q.set i)) * q.extra V F i := by
  have hh := h.upper (q.set i)
  rw [h.products,line_amount (q.sub i) (q.one i)] at hh
  have : (q.set i).ncard ≤ cost (crossed E F) (q.set i) := h.free
  unfold Quartet.loss Quartet.extra
  omega

theorem positive (hi : 0 < q.loss F i) : 0 < q.extra V F i := by
  have hh := h.local_defect q i
  by_contra! hn
  rw [Nat.eq_zero_of_le_zero hn,mul_zero] at hh
  omega

theorem value (i : Fin 4) : q.extra V F i ≤ 2 := by
  unfold Quartet.extra
  by_cases hn : (q.set i).Nonempty
  · obtain ⟨p,hp⟩ := hn
    have := cost_pos hp (h.agree.le (q.sub _ hp))
    have := h.price q i
    omega
  rw [Set.not_nonempty_iff_eq_empty.mp hn]
  have := cost_le F (∅ : Set I)
  rw [Set.ncard_empty] at this
  omega

theorem pick (hi : 0 < q.extra V F i) :
    ∃ w ∈ F, w ∉ q.base V F i :=
  outside (by have := q.base_dim h.right i;omega)

theorem loss_one (hi : q.extra V F i ≤ 1) : q.loss F i ≤ 1 := by
  by_contra! hn
  obtain ⟨w,hw,hw'⟩ := h.pick q (h.positive q (by omega : 0 < q.loss F i))
  have hs : crossed E V ≤ shadow (crossed U V) (q.set i) := by
    refine cross_le.mpr ?_
    intro x hx v hv
    by_contra he
    obtain ⟨g,hg,ht⟩ := q.line i
    have := one_trace_cost h.right h.forced hw hw'
      (by unfold Quartet.extra at hi;omega) hg ht (q.one i) hx hv he
    have : (q.set i).ncard ≤ cost (crossed E F) (q.set i) := h.free
    unfold Quartet.loss at hn
    omega
  have hc : cost E (q.set i) ≤ 2 :=
    (cost_increase E ((q.sub i).trans h.agree.le)).trans
      ((cost_shadow hs).trans ((cost_compressed (q.one i) _).trans
        ((cost_bound _ _).trans h.two'.le)))
  obtain ⟨p,hp⟩ := Set.nonempty_of_ncard_ne_zero
    (show (q.set i).ncard ≠ 0 by unfold Quartet.loss at hn; omega)
  have := cost_pos hp (q.sub i hp)
  have := h.local_defect q i
  have := Nat.mul_le_mul (show cost E (q.set i) - cost U (q.set i) ≤ 1 by omega) hi
  omega

theorem at_two (hi : q.extra V F i = 2) :
    cost F (q.set i) = 3 ∧ cost V (q.set i) = 1 ∧ q.loss F i ≤ 2 := by
  unfold Quartet.extra at hi
  obtain ⟨p,hp⟩ := Set.nonempty_of_ncard_ne_zero
    (show (q.set i).ncard ≠ 0 by have := cost_le F (q.set i); omega)
  have := cost_pos hp (h.agree.le (q.sub _ hp))
  have := h.price q i
  have := h.group_size q i
  unfold Quartet.loss
  omega

theorem two_only (hij : i ≠ j) (hi : q.extra V F i = 2) :
    q.extra V F j ≤ 1 := by
  have := q.pair_rise h.right hij
  have := h.all
  have := h.independent
  unfold Quartet.extra at *
  omega

theorem two_tight (hij : i ≠ j) (hi : q.extra V F i = 2) (hj : 0 < q.extra V F j) :
    q.strip V F i ⊓ q.strip V F j = crossed U V := by
  apply q.tight_pair h.right hij
  have := h.all
  have := h.independent
  unfold Quartet.extra at *
  omega

theorem groups :
    3 ≤ q.loss F 0 + q.loss F 1 + q.loss F 2 + q.loss F 3 := by
  have := q.total
  have := q.ranks F
  have := h.fee
  have := h.all
  have := h.fourteens
  unfold Quartet.loss
  omega

theorem total : crossed E F = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  rw [h.exact_size,h.exact,finrank_fintype_fun_eq_card,h.size]

theorem localized (hi : 0 < q.loss F i) (hd : q.extra V F i = 1)
    (hw : w ∈ F) (hn : w ∉ q.base V F i) (hx : x ∈ E) (hv : v ∈ V)
    (he : x*w ∈ shadow (crossed U F) (q.set i)) :
    x*v ∈ q.strip V F i := by
  apply (shadow_slide (cross_mono le_rfl h.right) (h.forced (crossing hx hv))).mp
  by_contra ht
  obtain ⟨g,hg,hg'⟩ := q.line i
  have hh := one_trace h.right h.forced hw hn (by unfold Quartet.extra at hd;omega)
    hg hg' (q.one i) hx hv ht
  have hk : crossed E F ≤ shadow (crossed U F) (q.set i) := by
    refine hh.trans ?_
    intro z hz
    obtain ⟨p,hp,hz⟩ := shadow_mem.mp hz
    have hh : p ∈ shadow (crossed U F) (q.set i) :=
      sup_le (shadow_in _ _) ((span_singleton_le_iff_mem _ _).mpr he) hp
    obtain ⟨b,hb,hb'⟩ := shadow_mem.mp hh
    exact shadow_pull hb fun _ hi => (hz _ hi).trans (hb' _ hi)
  have := cost_shadow hk
  have := cost_compressed (q.one i) F
  have : (q.set i).ncard ≤ cost (crossed E F) (q.set i) := h.free
  unfold Quartet.loss at hi
  omega

theorem isolate (hd : q.extra V F i = 1) (hw : w ∈ F) (hn : w ∉ q.base V F i)
    (_hx : x ∈ E) : ∃ a ∈ E, (x-a)*w ∈ shadow (crossed U F) (q.set i) ∧
      ∀ j, i ≠ j → q.base V F i = q.base V F j → a*w ∈ shadow (crossed U F) (q.set j) := by
  let y := (q.set i).indicator (x*w)
  have hy : y ∈ crossed E F := by rw [h.total];exact mem_top
  obtain ⟨a,ha,he⟩ := split_product (slide_le h.right (q.set i)) hw hn (by
    have := q.base_dim h.right i;unfold Quartet.base at *; omega) hy
  have hs (j : Fin 4) (heq : q.base V F i = q.base V F j) :
      y - a*w ∈ shadow (crossed U F) (q.set j) := by
    apply shadow_mono h.forced
    apply cross_of_slide h.right E
    rw [← show q.base V F i = slide V F (q.set j) from heq]
    exact he
  refine ⟨_,ha,?_,?_⟩
  · obtain ⟨b,hb,hb'⟩ := shadow_mem.mp (hs i rfl)
    exact shadow_pull hb fun k hk => by
      rw [sub_mul,← hb' _ hk,Pi.sub_apply,Pi.sub_apply,show y k = (x*w) k from Set.indicator_of_mem hk _]
  intro j hij heq
  have hz : y ∈ shadow (crossed U F) (q.set j) :=
    shadow_zero fun _ hk => Set.indicator_of_notMem (Set.disjoint_right.mp (q.disjoint hij) hk) _
  exact (sub_mem_iff_right _ hz).mp (hs j heq)

theorem strip_inter (hij : i ≠ j) (hi : q.extra V F i = 1) (hj : q.extra V F j = 1) :
    finrank F₃ (q.strip V F i ⊓ q.strip V F j : Space F₃ I) = 5 := by
  have hh := finrank_sup_add_finrank_inf_eq (q.strip V F i) (q.strip V F j)
  rw [show q.strip V F i ⊔ q.strip V F j = crossed U F from q.whole _ _ hij h.right] at hh
  have := q.strip_dim h.right i
  have := q.strip_dim h.right j
  have := h.all
  omega

theorem strip_test (hw : w ∈ F) (hn : w ∉ q.base V F i)
    (hx : x ∈ U) (hp : x*w ∈ q.strip V F i) : x ∈ F₃ ∙ q.word i := by
  by_contra ht
  have hh : Apart F₃ (q.word i) x := ⟨q.nz _,ht⟩
  exact hn (channel_cancel h.right hx
    (fun _ hi => hit_band q.dim (q.mem _) hx hh hi) (q.one i) hw hp)

theorem strip_pair (hij : i ≠ j) (hi : q.extra V F i = 1)
    (he : q.base V F i = q.base V F j) :
    q.strip V F i ⊓ q.strip V F j = crossed U (q.base V F i) := by
  have hl : crossed U (q.base V F i) ≤ q.strip V F i ⊓ q.strip V F j :=
    le_inf (cross_slide _ _ _ _) (by rw [he];exact cross_slide _ _ _ _)
  refine le_antisymm ?_ hl
  intro x hx
  obtain ⟨w,hw,hn⟩ := h.pick q hi.ge
  obtain ⟨u,hu,hu'⟩ := split_product (slide_le h.right (q.set i)) hw hn (by
    have := q.base_dim h.right i;unfold Quartet.base at *;omega)
    (slide_le (cross_mono le_rfl h.right) _ hx.1)
  have hy := (sub_mem_iff_right _ hx).mp (hl hu')
  obtain ⟨a,ha⟩ := mem_span_singleton.mp (h.strip_test q hw hn hu hy.1)
  obtain ⟨b,hb⟩ := mem_span_singleton.mp (h.strip_test q hw (he ▸ hn) hu hy.2)
  have hh := (q.apart _ _ hij).cancel a (-b) (by rw [neg_smul,ha,hb,add_neg_cancel])
  rw [← ha,hh.1,zero_smul,zero_mul,sub_zero] at hu'
  exact hu'

theorem out_strip (hij : i ≠ j) (hi : q.extra V F i = 1) (hj : q.extra V F j = 1) :
    ¬ crossed E V ≤ q.strip V F i ⊓ q.strip V F j := by
  intro hh
  have he := finrank_mono hh
  rw [cross_comm,h.strip_inter q hij hi hj] at he
  have := h.toTwin.swap.gain_six
  omega

theorem twice_local (hij : i ≠ j) (hi : q.extra V F i = 1) (hj : q.extra V F j = 1)
    (li : 0 < q.loss F i) (lj : 0 < q.loss F j) (he : q.base V F i = q.base V F j)
    (hw : w ∈ F) (hn : w ∉ q.base V F i) (hx : x ∈ E) (hv : v ∈ V)
    (h₁ : x*w ∈ shadow (crossed U F) (q.set i)) (h₂ : x*w ∈ shadow (crossed U F) (q.set j)) :
    x*v ∈ crossed U (q.base V F i) := by
  rw [← h.strip_pair q hij hi he]
  exact ⟨h.localized q li hi hw hn hx hv h₁,h.localized q lj hj hw (he ▸ hn) hx hv h₂⟩

theorem three_strips (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : q.extra V F i = 1) (hj : q.extra V F j = 1) (hk : q.extra V F k = 1)
    (li : 0 < q.loss F i) (lj : 0 < q.loss F j) (lk : 0 < q.loss F k)
    (he : q.base V F i = q.base V F j) (hf : q.base V F i = q.base V F k) : False := by
  apply h.out_strip q hij hi hj
  rw [h.strip_pair q hij hi he]
  refine cross_le.mpr ?_
  intro x hx v hv
  obtain ⟨w,hw,hn⟩ := h.pick q hi.ge
  obtain ⟨a,ha,ha',ha''⟩ := h.isolate q hi hw hn hx
  obtain ⟨b,hb,hb',hb''⟩ := h.isolate q hj hw (he ▸ hn) (sub_mem hx ha)
  have he' := he.symm.trans hf
  have hh : a*v ∈ crossed U (q.base V F i) := by
    rw [he]
    exact h.twice_local q hjk hj hk lj lk he' hw (he ▸ hn) ha hv
      (ha'' _ hij he) (ha'' _ hik hf)
  have hk' := h.twice_local q hik hi hk li lk hf hw hn hb hv
      (hb'' _ hij.symm he.symm) (hb'' _ hjk he')
  have hz : (x-a-b)*w ∈ shadow (crossed U F) (q.set i) := by
    rw [sub_mul]
    exact sub_mem ha' (hb'' _ hij.symm he.symm)
  have hz' := h.twice_local q hij hi hj li lj he hw hn (sub_mem (sub_mem hx ha) hb) hv hz hb'
  rw [sub_mul,sub_mul,sub_mem_iff_left _ hk',sub_mem_iff_left _ hh] at hz'
  exact hz'

theorem two_partner (hij : i ≠ j) (hik : i ≠ k)
    (hi : q.extra V F i = 2) (hj : 0 < q.extra V F j) :
    q.base V F j ≤ q.base V F k := by
  intro x hx
  have hf : x ∈ F := slide_le h.right _ hx
  have hh : q.word i * x ∈ crossed U V := by
    rw [← h.two_tight q hij hi hj]
    exact ⟨q.strip_one _ _ _ (act _ hf),channel_prod _ (q.mem _) hx⟩
  exact channel_cancel h.right (q.mem _) (q.carries hik.symm) (q.one k) hf (mem_sup_left hh)

theorem two_partners (hij : i ≠ j) (hik : i ≠ k)
    (hi : q.extra V F i = 2) (hj : 0 < q.extra V F j) (hk : 0 < q.extra V F k) :
    q.base V F j = q.base V F k :=
  le_antisymm (h.two_partner q hij hik hi hj) (h.two_partner q hik hij hi hk)

theorem shared (hij : i ≠ j) (hkl : k ≠ l)
    (hi : q.extra V F i = 1) (hj : q.extra V F j = 1)
    (he : q.base V F i = q.base V F j) :
    q.base V F i ≤ q.base V F k ∨ q.base V F i ≤ q.base V F l := by
  by_cases hm : crossed U (q.base V F i) ≤ q.strip V F k
  · left
    intro x hx
    exact channel_cancel h.right (q.mem l) (q.carries hkl) (q.one k)
      (slide_le h.right _ hx) (hm (crossing (q.mem _) hx))
  right
  have ht : crossed U (q.base V F i) ⊓ q.strip V F k = crossed U V := by
    refine (Submodule.eq_of_le_of_finrank_le
      (le_inf (cross_mono le_rfl le_sup_left) le_sup_left) ?_).symm
    have hh := Submodule.finrank_lt_finrank_of_lt
      (show crossed U (q.base V F i) ⊓ q.strip V F k < crossed U (q.base V F i) from
        inf_lt_left.mpr hm)
    rw [← h.strip_pair q hij hi he,h.strip_inter q hij hi hj] at hh
    rw [h.independent,← h.strip_pair q hij hi he]
    exact Nat.le_of_lt_succ hh
  intro x hx
  have hf : x ∈ F := slide_le h.right _ hx
  have hh : q.word k * x ∈ crossed U V := by
    rw [← ht]
    exact ⟨crossing (q.mem _) hx,q.strip_one _ _ _ (act _ hf)⟩
  exact channel_cancel h.right (q.mem _) (q.carries hkl.symm) (q.one l) hf (mem_sup_left hh)

theorem first_zero (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : q.extra V F i = 2) (lj : 0 < q.loss F j) (lk : 0 < q.loss F k)
    (hv : v ∈ V) (ht : q.set i ⊆ zeros v) :
    action E v ≤ crossed U V := by
  have hj : q.extra V F j = 1 := by have := h.positive q lj;have := h.two_only q hij hi;omega
  have hk : q.extra V F k = 1 := by have := h.positive q lk;have := h.two_only q hik hi;omega
  have he := h.two_partners q hij hik hi hj.ge hk.ge
  obtain ⟨w,hw,hn⟩ := h.pick q hj.ge
  have hl (x) (hx : x ∈ E) : x*v ∈ q.strip V F i := by
    refine mem_sup_right ⟨h.forced (crossing hx hv),Splice.discard.mpr ?_⟩
    exact fun _ hh => mul_eq_zero_of_right _ (miss_zero.mp (ht hh))
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨a,ha,ha',ha''⟩ := h.isolate q hj hw hn hx
  have h₁ : (x-a)*v ∈ crossed U V := by
    rw [← h.two_tight q hij hi hj.ge]
    exact ⟨hl _ (sub_mem hx ha),h.localized q lj hj hw hn (sub_mem hx ha) hv ha'⟩
  have h₂ : a*v ∈ crossed U V := by
    rw [← h.two_tight q hik hi hk.ge]
    exact ⟨hl _ ha,h.localized q lk hk hw (he ▸ hn) ha hv (ha'' _ hjk he)⟩
  rw [sub_mul,sub_mem_iff_left _ h₂,mul_comm] at h₁
  exact h₁

omit h in
theorem below (i : Fin 4) (ht : action E v ≤ crossed U V)
    (hs : s ⊆ q.set i) (hs' : s ⊆ supp v) : cost E s ≤ cost V s := by
  have hh := cost_mono ht s
  rw [cost_faithful _ (fun _ hi => hs' hi)] at hh
  exact hh.trans (cost_compressed ((subcost U hs).trans (q.one i)) _)

theorem covered (hi : q.extra V F i = 1) (he : ¬crossed E V ≤ q.strip V F i) :
    ∀ s ⊆ q.set i, cost F s ≤ cost (crossed E V) s := by
  have hh : crossed E V ⊔ q.strip V F i = crossed U F := by
    apply Submodule.eq_of_le_of_finrank_le
      (sup_le h.forced (slide_le (cross_mono le_rfl h.right) _))
    have := Submodule.finrank_lt_finrank_of_lt
      (show q.strip V F i < crossed E V ⊔ q.strip V F i from right_lt_sup.mpr he)
    have := q.strip_dim h.right i
    change finrank F₃ (crossed U F) ≤ finrank F₃ (crossed E V ⊔ q.strip V F i : Space F₃ I)
    omega
  intro s hs
  rw [← line_amount (hs.trans (q.sub i)) ((subcost U hs).trans (q.one i))]
  have hl : q.strip V F i ≤ shadow (crossed E V) s :=
    (show q.strip V F i ≤ shadow (crossed U V) (q.set i) from
      fun _ hx => (shadow_slide (cross_mono le_rfl h.right)
        (slide_le (cross_mono le_rfl h.right) _ hx)).mpr hx).trans
      ((shadow_down hs).trans (shadow_mono (cross_mono h.left le_rfl) _))
  apply cost_shadow
  rw [← hh]
  exact sup_le (shadow_in _ _) hl

theorem one_after_zero (i : Fin 4) (hv : v ∈ V) (hn : v ≠ 0)
    (ht : action E v ≤ crossed U V) (he : ¬ q.set i ⊆ supp v) :
    (q.set i ∩ supp v).ncard ≤ 2 := by
  obtain ⟨p,hp,hp'⟩ := Set.not_subset.mp he
  obtain ⟨g,hg,hg'⟩ := q.line i
  apply h.face.small
  apply cost_by (x := g)
  intro x hx
  obtain ⟨y,hy,hy'⟩ := line_values hg hg' (q.one i) _ (ht (act _ hx))
  have hm : y ∈ F₃ ∙ v := by
    by_contra ht
    have hh : Apart F₃ v y := ⟨hn,ht⟩
    have hne := hit_band h.two' hv hy hh ⟨h.agree.le (q.sub i hp),hp'⟩
    have ha := hy' p hp
    rw [Pi.mul_apply,show v p = 0 from not_not.mp hp',zero_mul] at ha
    exact (mul_ne_zero (hg' hp) hne) ha.symm
  obtain ⟨r,rfl⟩ := mem_span_singleton.mp hm
  refine ⟨r,fun k hk => ?_⟩
  have hh := hy' k hk.1
  rw [Pi.mul_apply,Pi.smul_apply,smul_eq_mul] at hh
  apply mul_left_cancel₀ hk.2
  rw [hh]
  ring

theorem no_duo (i : Fin 4) (hi : q.extra V F i = 1) (he : ¬crossed E V ≤ q.strip V F i)
    (ht : action E v ≤ crossed U V) (hs : s ⊆ q.set i) (hs' : s ⊆ supp v)
    (hd : Duo V s) : False := by
  have hl := (below q i ht hs hs').trans hd.cost
  have hh := (h.covered q hi he s hs).trans ((cost_compressed hl _).trans hd.cost)
  have := cost_compressed hl F
  have : s.ncard ≤ cost (crossed E F) s := h.free
  have := hd.size
  omega

theorem next_zero (hi : q.extra V F i = 1) (li : 0 < q.loss F i)
    (he : ¬crossed E V ≤ q.strip V F i)
    (hv : v ∈ V) (hn : v ≠ 0) (ht : action E v ≤ crossed U V) :
    2 ≤ (q.set i ∩ zeros v).ncard := by
  have hf := h.price q i
  have hh := h.loss_one q hi.le
  have hu := h.expense q i
  have hl := h.local_defect q i
  rw [hi,mul_one] at hl
  obtain ⟨p,hp⟩ := Set.nonempty_of_ncard_ne_zero
    (show (q.set i).ncard ≠ 0 by unfold Quartet.loss at li;omega)
  have hp' := cost_pos hp (q.sub i hp)
  by_cases hs : q.set i ⊆ supp v
  · have := below q i ht (Set.Subset.refl _) hs
    have hb : cost V (q.set i) = 2 := by unfold Quartet.extra at hi;omega
    obtain ⟨s,hs',hd⟩ := four_match hb
      (by unfold Quartet.extra Quartet.loss at *;omega) hv hs
    exact (h.no_duo q i hi he ht hs' (hs'.trans hs) hd).elim
  have hb : (q.set i ∩ supp v).ncard ≤ 2 := h.one_after_zero q i hv hn ht hs
  have hh' : (q.set i ∩ supp v).ncard + (q.set i ∩ zeros v).ncard = (q.set i).ncard := by
    rw [← Set.ncard_union_eq (by unfold zeros;grind),← Set.inter_union_distrib_left]
    simp [zeros]
  by_cases ha : cost V (q.set i) ≤ 1
  · have hf := one_split ha hv ((q.sub i).trans h.agree.le)
    rw [Set.inter_eq_left.mpr (hf.resolve_left hs)]
    unfold Quartet.loss at li hl
    omega
  unfold Quartet.extra Quartet.loss at *
  omega

end Primary

end

/-- A relabeling of the four groups. -/
structure Quad (i j k l : Fin 4) : Prop where
  ij : i ≠ j
  ik : i ≠ k
  il : i ≠ l
  jk : j ≠ k
  jl : j ≠ l
  kl : k ≠ l

namespace Quad

variable {i j k l : Fin 4} (r : Quad i j k l)
include r

theorem flip : Quad i k j l := ⟨r.ik,r.ij,r.il,r.jk.symm,r.kl,r.jl⟩
theorem turn : Quad i j l k := ⟨r.ij,r.il,r.ik,r.jl,r.jk,r.kl.symm⟩
theorem swap : Quad j i k l := ⟨r.ij.symm,r.jk,r.jl,r.ik,r.il,r.kl⟩
theorem rot : Quad j k l i := ⟨r.jk,r.jl,r.ij.symm,r.kl,r.ik.symm,r.il.symm⟩

theorem total (p : Fin 4) : p = i ∨ p = j ∨ p = k ∨ p = l := by
  obtain ⟨_,_,_,_,_,_⟩ := r
  omega

theorem sum (f : Fin 4 → ℕ) :
    f i + f j + f k + f l = f 0 + f 1 + f 2 + f 3 := by
  have he : ({i,j,k,l} : Finset (Fin 4)) = univ := by ext p;simp [r.total p]
  have hh : ({0,1,2,3} : Finset (Fin 4)) = univ := by decide
  have hs := congrArg (fun s => ∑ p ∈ s, f p) (he.trans hh.symm)
  simp [sum_insert,r.ij,r.ik,r.il,r.jk,r.jl,r.kl] at hs
  simpa only [add_assoc] using hs

theorem sort3 (f : Fin 4 → ℕ) :
    ∃ j k l, Quad i j k l ∧ f l ≤ f k ∧ f k ≤ f j := by
  rcases le_total (f j) (f k) with h|h
  · rcases le_total (f j) (f l) with hl|hl
    · rcases le_total (f k) (f l) with hk|hk
      · exact ⟨_,_,_,r.turn.flip.turn, h,hk⟩
      exact ⟨_,_,_,r.flip.turn,hl,hk⟩
    exact ⟨_,_,_,r.flip,hl,h⟩
  rcases le_total (f k) (f l) with hl|hl
  · rcases le_total (f j) (f l) with hj|hj
    · exact ⟨_,_,_,r.turn.flip,h,hj⟩
    exact ⟨_,_,_,r.turn,hl,hj⟩
  exact ⟨_,_,_,r,hl,h⟩

end Quad

theorem sort_around (i : Fin 4) (f : Fin 4 → ℕ) :
    ∃ j k l, Quad i j k l ∧ f l ≤ f k ∧ f k ≤ f j := by
  have h : Quad 0 1 2 3 := ⟨by decide,by decide,by decide,by decide,by decide,by decide⟩
  fin_cases i
  · exact h.sort3 f
  · exact h.rot.sort3 f
  · exact h.rot.rot.sort3 f
  exact h.rot.rot.rot.sort3 f

variable {K I : Type} [Field K] [Fintype I] {U V E F A B C D S R : Space K I}
    {x y z w u v : I → K} {i j k : I} {s t r : Set I}
variable {U V E F A B C D S R : Space F₃ I} {x y z w u v : I → F₃}

namespace Primary

variable (h : Primary U V E F) (q : Quartet U) {i j k l : Fin 4}
include h

theorem consumed (hij : i ≠ j) (hi : q.extra V F i = 2)
    (hj : q.extra V F j = 1) (lj : 0 < q.loss F j)
    (he : ¬crossed E V ≤ q.strip V F j)
    (hv : v ∈ V) (hn : v ≠ 0) (ht : action E v ≤ crossed U V)
    (hz : q.set i ⊆ zeros v) : q.loss F i = 0 := by
  have hs : q.set i ∪ (q.set j ∩ zeros v) ⊆ band V v := by
    refine Set.union_subset (fun _ hp => ⟨h.agree.le (q.sub i hp),hz hp⟩) ?_
    exact fun _ hp => ⟨h.agree.le (q.sub j hp.1),hp.2⟩
  have hh := h.toTwin.swap.line (hs.trans Set.sdiff_subset)
    ((subcost V hs).trans (one_band h.two' hv hn))
  rw [Set.ncard_union_eq (Disjoint.mono_right Set.inter_subset_left (q.disjoint hij))] at hh
  have := h.next_zero q hj lj he hv hn ht
  have := (h.at_two q hi).1
  unfold Quartet.loss
  omega

theorem no_pair (hh : Quad i j k l) (hi : q.extra V F i = 2)
    (lj : 0 < q.loss F j) (lk : 0 < q.loss F k) : False := by
  have hj : q.extra V F j = 1 := by have := h.positive q lj;have := h.two_only q hh.ij hi;omega
  have hk : q.extra V F k = 1 := by have := h.positive q lk;have := h.two_only q hh.ik hi;omega
  obtain ⟨v,hv,hn,ht⟩ := annihilating_word h.two' (h.at_two q hi).2.1.le
  have ha := h.first_zero q hh.ij hh.ik hh.jk hi lj lk hv ht
  have h0 : q.loss F i = 0 := by
    by_cases he : crossed E V ≤ q.strip V F j
    · exact h.consumed q hh.ik hi hk lk (fun he' =>
        h.out_strip q hh.jk hj hk (le_inf he he')) hv hn ha ht
    exact h.consumed q hh.ij hi hj lj he hv hn ha ht
  have := h.groups q
  have := hh.sum (q.loss F)
  have := h.loss_one q hj.le
  have := h.loss_one q hk.le
  have ll : 0 < q.loss F l := by omega
  have hl : q.extra V F l = 1 := by have := h.positive q ll;have := h.two_only q hh.il hi;omega
  exact h.three_strips q hh.jk hh.jl hh.kl hj hk hl lj lk ll
    (h.two_partners q hh.ij hh.ik hi hj.ge hk.ge) (h.two_partners q hh.ij hh.il hi hj.ge hl.ge)

theorem double_data (hh : Quad i j k l) (hi : q.extra V F i = 2) :
    q.loss F i = 2 ∧ q.loss F j + q.loss F k + q.loss F l = 1 := by
  have := (h.at_two q hi).2.2
  have := h.loss_one q (h.two_only q hh.ij hi)
  have := h.loss_one q (h.two_only q hh.ik hi)
  have := h.loss_one q (h.two_only q hh.il hi)
  have := h.groups q
  have := hh.sum (q.loss F)
  have : q.loss F j = 0 ∨ q.loss F k = 0 := by by_contra! h0;exact h.no_pair q hh hi (by omega) (by omega)
  have : q.loss F j = 0 ∨ q.loss F l = 0 := by by_contra! h0;exact h.no_pair q hh.turn hi (by omega) (by omega)
  have : q.loss F k = 0 ∨ q.loss F l = 0 := by by_contra! h0;exact h.no_pair q hh.flip.turn hi (by omega) (by omega)
  omega

end Primary

/-- A nonzero word on the U positions confined to a single group. -/
structure Beam (q : Quartet U) (F : Space F₃ I) (i : Fin 4) (x : I → F₃) : Prop where
  mem : x ∈ F
  off : supp x ⊆ zeros (q.word i)
  on : ∃ p ∈ q.set i, x p ≠ 0

namespace Beam

variable {q : Quartet U} {i j k l : Fin 4} (h : Beam q F i x)
include h

omit [Fintype I] in
theorem ne : x ≠ 0 := by
  obtain ⟨p,hp,hx⟩ := h.on
  exact fun he => hx (congrFun he _)

theorem muted_on (hij : i ≠ j) : x ∈ mute F (q.set j) :=
  ⟨h.mem,Splice.discard.mpr fun _ hp => by_contra fun hp' => h.off hp' (q.carries hij.symm hp)⟩

theorem apart (hy : Beam q F j y) (hij : i ≠ j) : Apart F₃ x y := by
  refine ⟨h.ne,?_⟩
  rintro hh
  obtain ⟨p,hp,hp'⟩ := hy.on
  obtain ⟨r,rfl⟩ := mem_span_singleton.mp hh
  exact hp' (by rw [Pi.smul_apply,muted (h.muted_on hij) hp,smul_zero])

theorem third (hy : Beam q F j y) (hz : Beam q F k z) (hik : i ≠ k) (hjk : j ≠ k) :
    z ∉ F₃ ∙ x ⊔ F₃ ∙ y := by
  intro hh
  obtain ⟨p,hp,hp'⟩ := hz.on
  have he : F₃ ∙ x ⊔ F₃ ∙ y ≤ mute F (q.set k) := sup_le
    ((span_singleton_le_iff_mem _ _).mpr (h.muted_on hik))
    ((span_singleton_le_iff_mem _ _).mpr (hy.muted_on hjk))
  exact hp' (muted (he hh) hp)

theorem triple (hy : Beam q F j y) (hz : Beam q F k z)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    finrank F₃ (F₃ ∙ x ⊔ F₃ ∙ y ⊔ F₃ ∙ z : Space F₃ I) = 3 := by
  rw [dim_extend (h.third hy hz hik hjk),(h.apart hy hij).dim]

theorem spread (hij : i ≠ j) (hik : i ≠ k) (hy : Beam q F j y)
    (hf : finrank F₃ F = 5) (hjk : j ≠ k) (hk : cost F (q.set k) = 3) :
    F₃ ∙ x ⊔ F₃ ∙ y = mute F (q.set k) := by
  refine Submodule.eq_of_le_of_finrank_le (sup_le
    ((span_singleton_le_iff_mem _ _).mpr (h.muted_on hik))
    ((span_singleton_le_iff_mem _ _).mpr (hy.muted_on hjk))) ?_
  rw [(h.apart hy hij).dim]
  have := cost_pay F (q.set k)
  unfold mute
  omega

end Beam

namespace Primary

variable (h : Primary U V E F) (q : Quartet U) {i j k l : Fin 4}
include h

theorem beam (hi : cost F (q.set i) = 3) : ∃ x, Beam q F i x := by
  have ha := band_sum F (q.mem i)
  have := h.all
  have := h.five'
  change _ + cost F (q.set i) ≤ _ at ha
  obtain ⟨x,hx,hx',ht⟩ := short_word (A := F) (t := supp (q.word i)) (by omega)
  refine ⟨x,hx,ht,?_⟩
  by_contra! hh
  refine hx' (h.none_zero h.fee.ge hx ?_)
  intro p hp
  by_contra hp'
  exact hp' (hh p ⟨hp,ht hp'⟩)

theorem double_sorted (hh : Quad i j k l) (hi : q.extra V F i = 2)
    (h₁ : cost F (q.set l) ≤ cost F (q.set k))
    (h₂ : cost F (q.set k) ≤ cost F (q.set j)) :
    cost F (q.set j) = 3 ∧ cost F (q.set k) = 3 ∧ cost F (q.set l) = 2 := by
  have := h.double_data q hh hi
  have := hh.sum (fun i => (q.set i).ncard)
  have := h.fourteens
  have := q.total
  have := h.price q j
  have := h.price q k
  have := h.price q l
  have := (h.at_two q hi).1
  have := cost_le F (q.set i)
  have := cost_le F (q.set j)
  have := cost_le F (q.set k)
  have := cost_le F (q.set l)
  unfold Quartet.loss at *
  omega

theorem single_extra (i : Fin 4) : q.extra V F i ≤ 1 := by
  by_contra! ht
  have hi : q.extra V F i = 2 := by have := h.value q i;omega
  obtain ⟨j,k,l,hh,h₁,h₂⟩ := sort_around i (fun j => cost F (q.set j))
  obtain ⟨hj,hk,hl⟩ := h.double_sorted q hh hi h₁ h₂
  obtain ⟨x,hx⟩ := h.beam q hj
  obtain ⟨y,hy⟩ := h.beam q hk
  obtain ⟨v,hv,hn,hz⟩ := annihilating_word h.two' (h.at_two q hi).2.1.le
  have he : mute F (q.set i) ≤ mute F (q.set l) := by
    rw [← hx.spread hh.jk hh.ij.symm hy h.five' hh.ik.symm (h.at_two q hi).1]
    exact sup_le ((span_singleton_le_iff_mem _ _).mpr (hx.muted_on hh.jl))
      ((span_singleton_le_iff_mem _ _).mpr (hy.muted_on hh.kl))
  have hz' : q.set l ⊆ zeros v := fun _ hp => miss_zero.mpr
    (muted (he ⟨h.right hv,Splice.discard.mpr fun _ hp => miss_zero.mp (hz hp)⟩) hp)
  have hs : q.set i ∪ q.set l ⊆ band V v := Set.union_subset
    (fun _ hp => ⟨h.agree.le (q.sub i hp),hz hp⟩)
    (fun _ hp => ⟨h.agree.le (q.sub l hp),hz' hp⟩)
  have hm := h.toTwin.swap.line (hs.trans Set.sdiff_subset)
    ((subcost V hs).trans (one_band h.two' hv hn))
  rw [Set.ncard_union_eq (q.disjoint hh.il)] at hm
  have := (h.double_data q hh hi).1
  have := (h.at_two q hi).1
  have := cost_le F (q.set l)
  unfold Quartet.loss at *
  omega

end Primary

end

end Lemmata.MatmulRank23.Ternary.Ds
