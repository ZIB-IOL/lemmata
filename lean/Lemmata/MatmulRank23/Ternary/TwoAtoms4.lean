module

public import Lemmata.MatmulRank23.Ternary.AtomFrame
public import Lemmata.MatmulRank23.Ternary.TwoAtoms3

/-!
# Disjoint atoms in different slots (4 of 5)
-/

@[expose] public section

namespace Lemmata.MatmulRank23.Ternary.Ds

open Matrix Module Submodule Finset Splice
open scoped Classical

noncomputable section

variable {K I : Type} [Field K] [Fintype I] {U V E F A B C D S R : Space K I}
    {x y z w u v : I → K} {i j k : I} {s t r : Set I}

section

variable {U V E F A B C D S R : Space F₃ I} {x y z w u v : I → F₃}

namespace Primary

variable (h : Primary U V E F) (q : Quartet U) {i j k l : Fin 4}
include h

theorem loss_all (i : Fin 4) : q.loss F i ≤ 1 := h.loss_one q (h.single_extra q i)

theorem low (hi : 0 < q.loss F i) : 2 ≤ cost F (q.set i) := by
  by_contra! hn
  have hh := cost_compressed (h.expense q i |>.trans (by omega)) F
  have : (q.set i).ncard ≤ cost (crossed E F) (q.set i) := h.free
  unfold Quartet.loss at hi
  omega

theorem equal_base (hi : q.extra V F i = 1) (hj : q.extra V F j = 1)
    (he : q.base V F i ≤ q.base V F j) :
    q.base V F i = q.base V F j :=
  Submodule.eq_of_le_of_finrank_le he (by
    have := q.base_dim h.right i;have := q.base_dim h.right j;omega)

theorem all_base (he : ∀ i j, q.base V F i = q.base V F j) : False := by
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image univ (q.loss F) univ_nonempty
  obtain ⟨j,k,l,hh,h₁,h₂⟩ := sort_around i (q.loss F)
  have := hi j (mem_univ _)
  have := h.groups q
  have := hh.sum (q.loss F)
  have := h.loss_all q i
  have := h.loss_all q j
  have hp (m : Fin 4) (hm : 0 < q.loss F m) : q.extra V F m = 1 := by
    have := h.positive q hm; have := h.single_extra q m;omega
  exact h.three_strips q hh.ij hh.ik hh.jk (hp i (by omega)) (hp j (by omega)) (hp k (by omega))
    (by omega) (by omega) (by omega) (he _ _) (he _ _)

theorem triple_price (hh : Quad i j k l) (hj : cost F (q.set j) = 3)
    (hk : cost F (q.set k) = 3) (hl : cost F (q.set l) = 2) :
    cost (mute F (q.set l)) (q.set i) ≤ 1 := by
  obtain ⟨x,hx⟩ := h.beam q hj
  obtain ⟨y,hy⟩ := h.beam q hk
  let A := F₃ ∙ x ⊔ F₃ ∙ y
  have ht : A ≤ mute F (q.set l) :=
    sup_le ((span_singleton_le_iff_mem _ _).mpr (hx.muted_on hh.jl))
      ((span_singleton_le_iff_mem _ _).mpr (hy.muted_on hh.kl))
  have hs : A ≤ mute F (q.set i) :=
    sup_le ((span_singleton_le_iff_mem _ _).mpr (hx.muted_on hh.ij.symm))
      ((span_singleton_le_iff_mem _ _).mpr (hy.muted_on hh.ik.symm))
  have hc : cost A (q.set i) = 0 := by
    refine cost_zero ?_
    rintro p hp ⟨a,ha,hp'⟩
    exact hp' (muted (hs ha) hp)
  have := cost_gap ht (q.set i)
  have := (hx.apart hy hh.jk).dim
  have := cost_pay F (q.set l)
  have := h.five'
  unfold A mute at *
  omega

theorem triple_nonzero (hh : Quad i j k l)
    (hi : cost F (q.set i) = 3) (hj : cost F (q.set j) = 3)
    (hk : cost F (q.set k) = 3) (hl : cost F (q.set l) = 2) :
    ∃ v ∈ V, v ≠ 0 ∧ q.set l ⊆ zeros v := by
  let A := mute F (q.set l)
  have hc : finrank F₃ A = 3 := by
    have := cost_pay F (q.set l);have := h.five';unfold A mute;omega
  have hm : 3 ≤ finrank F₃ (crossed U A) := by
    have ht : cost A (spots U) = 3 :=
      (cost_clear (A := A) (T := spots U) fun _ hx => h.none_zero h.fee.ge hx.1).trans hc
    rw [cross_comm]
    exact ht.ge.trans ((cost_increase A (Set.Subset.refl _)).trans (cost_bound _ _))
  have hs : cost (crossed A E) (spots U) ≤ 9 := by
    have he (m : Fin 4) (h₁ : cost A (q.set m) ≤ 1) :
        cost (crossed A E) (q.set m) ≤ 3 :=
      (cost_compressed h₁ _).trans ((h.expense q m).trans (h.price q m))
    have ht : cost (crossed A E) (q.set l) = 0 := by
      refine cost_void _ _ ?_
      rintro p hp ⟨x,hx,hx'⟩
      exact hx' (muted hx hp)
    have := he i (h.triple_price q hh hj hk hl)
    have := he j (h.triple_price q hh.swap hi hk hl)
    have := he k (h.triple_price q hh.flip.swap hi hj hl)
    have := hh.sum (fun m => cost (crossed A E) (q.set m))
    have := q.cost_sum (crossed A E)
    omega
  by_contra! hn
  have hd : Disjoint A V := by
    refine Submodule.disjoint_def.mpr ?_
    intro x hx hv
    by_contra he
    exact hn x hv he (fun _ hp => miss_zero.mpr (muted hx hp))
  have he := h.big_plane (show A ≤ F from inf_le_left) hd
  rw [cross_comm E A] at he
  have := cost_drop (crossed A E) (spots U)
  have := h.fourteens
  have := h.size
  omega

theorem triple_base (hh : Quad i j k l)
    (hi : cost F (q.set i) = 3) (hj : cost F (q.set j) = 3)
    (hk : cost F (q.set k) = 3) (hl : cost F (q.set l) = 2)
    (hv : v ∈ V) (hn : v ≠ 0) (hz : q.set l ⊆ zeros v) :
    q.base V F l ≤ q.base V F i := by
  have ht : v ∈ mute F (q.set l) :=
    ⟨h.right hv,Splice.discard.mpr fun _ hp => miss_zero.mp (hz hp)⟩
  have hp : ∃ p ∈ q.set i, v p ≠ 0 := by
    by_contra! hh
    have he : finrank F₃ (mute V (q.set i)) = 0 := by
      have := cost_pay V (q.set i)
      have := h.two'
      have := h.single_extra q i
      unfold Quartet.extra mute at *
      omega
    exact hn ((mem_bot _).mp ((Submodule.finrank_eq_zero.mp he).le ⟨hv,Splice.discard.mpr hh⟩))
  obtain ⟨p,hp,hp'⟩ := hp
  have he : localWords (F₃ ∙ v) (q.set i) = localWords (mute F (q.set l)) (q.set i) :=
    Submodule.eq_of_le_of_finrank_le
      (Submodule.map_mono ((span_singleton_le_iff_mem _ _).mpr ht))
      ((h.triple_price q hh hj hk hl).trans (cost_pos hp ⟨_,mem_span_singleton_self _,hp'⟩))
  exact sup_le le_sup_left (slide_sub h.right inf_le_left (he.ge.trans
    (Submodule.map_mono ((span_singleton_le_iff_mem _ _).mpr hv))))

theorem no_eleven (hh : Quad i j k l)
    (hi : cost F (q.set i) = 3) (hj : cost F (q.set j) = 3)
    (hk : cost F (q.set k) = 3) (hl : cost F (q.set l) = 2) : False := by
  obtain ⟨v,hv,hn,hz⟩ := h.triple_nonzero q hh hi hj hk hl
  have hd : q.extra V F l = 1 := by
    have := h.single_extra q l
    have hb := cost_pay V (q.set l)
    have hm := finrank_mono ((span_singleton_le_iff_mem _ _).mpr
      (show v ∈ mute V (q.set l) from ⟨hv,Splice.discard.mpr fun _ hp => miss_zero.mp (hz hp)⟩))
    rw [finrank_span_singleton hn] at hm
    have := h.two'
    unfold Quartet.extra mute at *
    omega
  have he (m : Fin 4) (hm : cost F (q.set m) = 3) : q.extra V F m = 1 := by
    have := cost_bound V (q.set m)
    have := h.two'
    have := h.single_extra q m
    unfold Quartet.extra at *
    omega
  have ha (m : Fin 4) : q.base V F l = q.base V F m := by
    rcases hh.total m with rfl|rfl|rfl|rfl
    · exact h.equal_base q hd (he _ hi) (h.triple_base q hh hi hj hk hl hv hn hz)
    · exact h.equal_base q hd (he _ hj) (h.triple_base q hh.swap hj hi hk hl hv hn hz)
    · exact h.equal_base q hd (he _ hk) (h.triple_base q hh.flip.swap hk hi hj hl hv hn hz)
    exact rfl
  exact h.all_base q (fun m n => (ha m).symm.trans (ha n))

theorem forced_one (hi : 0 < q.loss F i) : q.extra V F i = 1 := by
  have := h.single_extra q i
  have := h.positive q hi
  omega

theorem unequal_pair (hh : Quad i j k l)
    (li : 0 < q.loss F i) (lj : 0 < q.loss F j) (lk : 0 < q.loss F k)
    (ll : 0 < q.loss F l) : q.base V F i ≠ q.base V F j := by
  intro he
  have hi := h.forced_one q li
  have hj := h.forced_one q lj
  have hk := h.forced_one q lk
  have hl := h.forced_one q ll
  rcases h.shared q hh.ij hh.kl hi hj he with h₁|h₂
  · exact h.three_strips q hh.ij hh.ik hh.jk hi hj hk li lj lk he (h.equal_base q hi hk h₁)
  exact h.three_strips q hh.ij hh.il hh.jl hi hj hl li lj ll he (h.equal_base q hi hl h₂)

theorem no_ten (hh : Quad i j k l)
    (hi : cost F (q.set i) = 3) (hj : cost F (q.set j) = 3)
    (hk : cost F (q.set k) = 2) (hl : cost F (q.set l) = 2)
    (li : 0 < q.loss F i) (lj : 0 < q.loss F j) (lk : 0 < q.loss F k)
    (ll : 0 < q.loss F l) : False := by
  obtain ⟨x,hx⟩ := h.beam q hi
  obtain ⟨y,hy⟩ := h.beam q hj
  let A := F₃ ∙ x ⊔ F₃ ∙ y
  have ht : A ≤ mute F (q.set k) :=
    sup_le ((span_singleton_le_iff_mem _ _).mpr (hx.muted_on hh.ik))
      ((span_singleton_le_iff_mem _ _).mpr (hy.muted_on hh.jk))
  have hs : A ≤ mute F (q.set l) :=
    sup_le ((span_singleton_le_iff_mem _ _).mpr (hx.muted_on hh.il))
      ((span_singleton_le_iff_mem _ _).mpr (hy.muted_on hh.jl))
  have hd : Disjoint A V := by
    refine Submodule.disjoint_def.mpr ?_
    intro v hv hv'
    by_contra hn
    have hu : q.set k ∪ q.set l ⊆ band V v := Set.union_subset
      (fun _ hp => ⟨h.agree.le (q.sub k hp),fun he => he (muted (ht hv) hp)⟩)
      (fun _ hp => ⟨h.agree.le (q.sub l hp),fun he => he (muted (hs hv) hp)⟩)
    have hm := h.toTwin.swap.line (hu.trans Set.sdiff_subset)
      ((subcost V hu).trans (one_band h.two' hv' hn))
    rw [Set.ncard_union_eq (q.disjoint hh.kl)] at hm
    unfold Quartet.loss at lk ll
    omega
  have hd' : finrank F₃ (V ⊔ A : Space F₃ I) = 4 := by
    have he := finrank_sup_add_finrank_inf_eq V A
    rw [disjoint_iff.mp hd.symm,finrank_bot,h.two',
      show finrank F₃ A = 2 from (hx.apart hy hh.ij).dim] at he
    omega
  have he (m : Fin 4) (hm : 0 < q.loss F m) (ha : A ≤ mute F (q.set m)) :
      V ⊔ A = q.base V F m :=
    Submodule.eq_of_le_of_finrank_le (sup_le_sup le_rfl ha)
      (by have := q.base_dim h.right m;have := h.five';have := h.forced_one q hm
          change finrank F₃ (q.base V F m) ≤ finrank F₃ (V ⊔ A : Space F₃ I)
          omega)
  exact h.unequal_pair q hh.rot.rot lk ll li lj ((he _ lk ht).symm.trans (he _ ll hs))

theorem sorted (hh : Quad i j k l)
    (h₁ : cost F (q.set l) ≤ cost F (q.set k))
    (h₂ : cost F (q.set k) ≤ cost F (q.set j))
    (h₃ : cost F (q.set j) ≤ cost F (q.set i)) : False := by
  have he : cost F (q.set i) + cost F (q.set j) + cost F (q.set k) + cost F (q.set l) +
      (q.loss F i + q.loss F j + q.loss F k + q.loss F l) = 14 := by
    have := hh.sum (fun i => (q.set i).ncard)
    have := q.total
    have := h.fourteens
    have := cost_le F (q.set i)
    have := cost_le F (q.set j)
    have := cost_le F (q.set k)
    have := cost_le F (q.set l)
    unfold Quartet.loss
    omega
  have := h.price q i
  have := h.groups q
  have := hh.sum (q.loss F)
  have := h.loss_all q i
  have := h.loss_all q j
  have := h.loss_all q k
  have := h.loss_all q l
  by_cases hn : q.loss F i + q.loss F j + q.loss F k + q.loss F l = 3
  · exact h.no_eleven q hh (by omega) (by omega) (by omega) (by omega)
  have hl : 0 < q.loss F l := by omega
  have := h.low q hl
  exact h.no_ten q hh (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) hl

theorem impossible : False := by
  obtain ⟨q⟩ := quartet h.two
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image univ (fun j => cost F (q.set j)) univ_nonempty
  obtain ⟨j,k,l,hh,h₁,h₂⟩ := sort_around i (fun j => cost F (q.set j))
  exact h.sorted q hh h₁ h₂ (hi _ (mem_univ _))

end Primary

theorem Twin.impossible (h : Twin U V E F) : False :=
  h.primary.elim Primary.impossible Primary.impossible

theorem Frame.extra_zeros (h : Frame U V E F) (ht : (same U V).ncard = 2) :
    (gap U V).Nonempty ∨ (gap V U).Nonempty := by
  by_contra! hh
  have he : spots U = spots V := by
    ext i
    exact ⟨fun hi => by_contra fun hn => (Set.not_nonempty_iff_eq_empty.mpr hh.2) ⟨i,hn,hi⟩,
      fun hi => by_contra fun hn => (Set.not_nonempty_iff_eq_empty.mpr hh.1) ⟨i,hn,hi⟩⟩
  exact (show Twin U V E F from ⟨h,ht,he⟩).impossible

/-- Two simultaneous zeros, additional zeros of U and no private F word there. -/
structure Excess (U V E F : Space F₃ I) : Prop extends Frame U V E F where
  double : (same U V).ncard = 2
  more : (gap U V).Nonempty
  large : cost F (spots U) = 5
  broad : Broad U V E F

namespace Excess

section

variable (h : Excess U V E F)
include h

theorem exact : finrank F₃ (joint U V E F) = 7 := h.seven_eq h.double.ge

theorem free (t : Set I) : t.ncard ≤ cost (crossed E F) t := by
  have := h.lower t
  have := h.exact
  omega

theorem gap_size : 1 ≤ (gap U V).ncard ∧ (gap U V).ncard ≤ 2 := by
  have := h.more.ncard_pos
  have := gap_card U V
  have := h.double
  have := h.face.few
  omega

theorem other_gap : (gap V U).ncard ≤ 2 := by
  have := gap_card V U
  rw [same,Set.inter_comm,← same] at this
  have := h.double
  have := h.back.few
  omega

theorem length : (spots U).ncard + (gap U V).ncard = 14 := by
  have := seats_card U
  have := gap_card U V
  have := h.size
  have := h.double
  omega

theorem six : finrank F₃ (crossed U F) = 6 := by
  have := h.gain
  have := h.large
  have := h.extra h.more
  have := h.exact
  omega

theorem one : cost (joint U V E F) (gap U V) ≤ 1 := by
  have hn : cost (crossed U F) (gap U V) = 0 := cost_void _ _ Set.inter_subset_left
  have := cost_gap (show crossed U F ≤ joint U V E F from le_sup_left) (gap U V)
  have := h.six
  have := h.exact
  omega

theorem cost_e : cost E (gap U V) = 1 := by
  obtain ⟨p,hp⟩ := h.more
  exact le_antisymm ((cost_increase E (show gap U V ⊆ spots V from Set.inter_subset_right)).trans
    ((cost_mono le_sup_right _).trans h.one)) (cost_pos hp (h.face.full p))

theorem cost_v : cost V (gap U V) = 1 := by
  obtain ⟨p,hp⟩ := h.more
  refine le_antisymm ?_ (cost_pos hp hp.2)
  have he := cost_increase V (show gap U V ⊆ spots E from fun i _ => h.face.full i)
  rw [cross_comm] at he
  exact he.trans ((cost_mono le_sup_right _).trans h.one)

end

variable (h : Excess U V E F) (q : Quartet U) {i j k l : Fin 4}
include h

abbrev cut (U V E : Space F₃ I) := mute E (gap U V)

theorem cut_dim : finrank F₃ (cut U V E) = 4 := by
  have := cost_pay E (gap U V)
  have := h.cost_e
  have := h.five
  unfold cut mute
  omega

theorem neutral : U ≤ cut U V E :=
  fun _ hx => ⟨h.left hx,Splice.discard.mpr fun _ hp => abs_zero hp.1 hx⟩

theorem drop : mute (joint U V E F) (gap U V) ≤ crossed U F := by
  apply full_drop le_sup_left
  rw [h.exact,h.six,show cost (crossed U F) (gap U V) = 0 from cost_void _ _ Set.inter_subset_left]
  have := cost_increase E (show gap U V ⊆ spots V from Set.inter_subset_right)
  have := cost_mono (show crossed E V ≤ joint U V E F from le_sup_right) (gap U V)
  have := h.cost_e
  omega

theorem cut_cross : crossed (cut U V E) V ≤ crossed U F := by
  refine cross_le.mpr ?_
  intro x hx y hy
  exact h.drop ⟨mem_sup_right (crossing hx.1 hy),Splice.discard.mpr fun _ hi =>
    mul_eq_zero_of_left (muted hx hi) _⟩

theorem turn_cross (hv : v ∈ V) (ht : gap U V ⊆ zeros v) :
    action E v ≤ crossed U F := by
  rintro _ ⟨x,hx,rfl⟩
  change v*x ∈ crossed U F
  rw [mul_comm]
  exact h.drop ⟨mem_sup_right (crossing hx hv),Splice.discard.mpr fun _ hi =>
    mul_eq_zero_of_right _ (miss_zero.mp (ht hi))⟩

theorem local_size (i : Fin 4) :
    (q.set i).ncard + (gap U V).ncard ≤ 5 := by
  have := (h.group_rank (q.mem i) (q.nz i) h.large.ge).2
  have := gap_card U V
  have := h.double
  unfold Quartet.set
  omega

theorem cheap (i : Fin 4) : cost F (q.set i) ≤ 2 := by
  have := h.band_upper (q.mem i) (q.nz i)
  have := h.large
  have := h.six
  unfold Quartet.set
  omega

theorem local_joint (i : Fin 4) : cost (joint U V E F) (q.set i) ≤ 3 := by
  have := cost_gap (show crossed U F ≤ joint U V E F from le_sup_left) (q.set i)
  have := h.six
  have := h.exact
  have := cost_compressed (q.one i) F
  have := h.cheap q i
  omega

end Excess

end

omit [Fintype I] in
theorem action_le_cross (h : action A v ≤ S) : crossed A (K ∙ v) ≤ S := by
  refine cross_le.mpr ?_
  intro x hx y hy
  obtain ⟨r,rfl⟩ := mem_span_singleton.mp hy
  rw [mul_smul_comm,mul_comm]
  exact smul_mem _ _ (h (act _ hx))

theorem active_product (hu : U ≤ A) (hv : v ∈ F) (ha : action A v ≤ crossed U F)
    (ht : t ⊆ spots U) (hc : cost U t ≤ 1) (hf : cost F t ≤ 2)
    (hs : t ⊆ supp v) : cost (crossed A F) t ≤ 3 := by
  by_cases hn : t.Nonempty
  · obtain ⟨p,hp⟩ := hn
    have := cost_bound_product hu ((span_singleton_le_iff_mem _ _).mpr hv)
      (action_le_cross ha) le_rfl t
    have hm := cost_mono ha t
    rw [cost_faithful _ (fun _ hi => hs hi)] at hm
    have := cost_compressed hc F
    have := cost_pos hp (ht hp)
    have := cost_pos (A := K ∙ v) hp ⟨_,mem_span_singleton_self _,hs hp⟩
    have := Nat.mul_le_mul (show cost A t - cost U t ≤ 1 by omega)
      (show cost F t - cost (K ∙ v) t ≤ 1 by omega)
    omega
  have := cost_le (crossed A F) t
  rw [Set.not_nonempty_iff_eq_empty.mp hn] at this ⊢
  rw [Set.ncard_empty] at this
  omega

theorem inactive_product (ha : action A v ≤ crossed U F)
    (ht : t ⊆ spots U) (hc : cost U t ≤ 1) (hf : cost F t ≤ 2)
    (hh : ∀ i, Hit F i) (hs : ¬t ⊆ supp v) :
    cost A (t ∩ supp v) ≤ 1 := by
  obtain ⟨p,hp,hp'⟩ := Set.not_subset.mp hs
  have hm : cost (action A v) t < cost (crossed U F) t := by
    have he : localWords (action A v) t ≠ localWords (crossed U F) t := by
      intro he
      obtain ⟨x,hx,hx'⟩ := ht hp
      obtain ⟨y,hy,hy'⟩ := hh p
      obtain ⟨z,hz,hz'⟩ := he.ge (show retain K t (x*y) ∈ localWords (crossed U F) t from
        ⟨_,crossing hx hy,rfl⟩)
      exact hp' (hit_action ⟨_,hz,by rw [agree_iff.mp hz' _ hp];exact mul_ne_zero hx' hy'⟩).2
    exact Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (Submodule.map_mono ha) he)
  have he := subcost (action A v) (show t ∩ supp v ⊆ t from Set.inter_subset_left)
  rw [cost_faithful _ (fun _ hi => hi.2)] at he
  have := cost_compressed hc F
  omega

section

variable {U V E F A B C D S R : Space F₃ I} {x y z w u v : I → F₃}

namespace Excess

variable (h : Excess U V E F) (q : Quartet U) {i j k l : Fin 4}
include h

theorem zcount (hv : v ∈ V) (hn : v ≠ 0) (ht : t ⊆ spots U) (hz : t ⊆ zeros v) :
    t.ncard ≤ 6 := by
  have hh := pair_ncard (t := zeros v) hz
    (show same U V ⊆ zeros v from fun _ hp => miss_zero.mpr (abs_zero hp.2 hv))
    (Set.disjoint_left.mpr fun _ hp hp' => hp'.1 (ht hp))
  have := (h.back.weight v hv hn).1
  have := zeros_card v
  have := h.size
  have := h.double
  omega

theorem tight_count (hv : v ∈ V) (hn : v ≠ 0) (ht : t ⊆ spots U) (hz : t ⊆ zeros v)
    (hw : gap U V ⊆ zeros v) : t.ncard ≤ 5 := by
  have hh := pair_ncard (t := zeros v) hz
    (show absent U ⊆ zeros v from fun p hp => by
      by_cases h : p ∈ spots V
      · exact hw ⟨hp,h⟩
      exact miss_zero.mpr (abs_zero h hv))
    (Set.disjoint_left.mpr fun _ hp hp' => hp' (ht hp))
  have := (h.back.weight v hv hn).1
  have := zeros_card v
  have := h.size
  have := h.double
  have := gap_card U V
  have := h.gap_size
  omega

theorem four_cost (hi : 4 ≤ (q.set i).ncard) :
    cost V (q.set i) ≤ 1 := by
  by_contra! hh
  have he := h.free (q.set i)
  rw [cost_replaced E h.right ((h.cheap q i).trans hh)] at he
  have := cost_mono (show crossed E V ≤ joint U V E F from le_sup_right) (q.set i)
  have := h.local_joint q i
  omega

theorem four_zeros (hu : U ≤ A) (hv : v ∈ V) (ha : action A v ≤ crossed U F)
    (hi : 4 ≤ cost (crossed A F) (q.set i)) (hs : ¬q.set i ⊆ zeros v) :
    2 ≤ (q.set i ∩ absent V).ncard := by
  have hb := h.four_cost q (hi.trans (cost_le _ _))
  have hn : ¬q.set i ⊆ supp v := fun hm =>
    Nat.not_succ_le_self _ (hi.trans
      (active_product hu (h.right hv) ha (q.sub i) (q.one i) (h.cheap q i) hm))
  have he := inactive_product ha (q.sub i) (q.one i) (h.cheap q i) h.back.full hn
  have hs' : q.set i ∩ supp v ∪ q.set i ∩ absent V = q.set i := by
    refine Set.Subset.antisymm (Set.union_subset Set.inter_subset_left Set.inter_subset_left) ?_
    obtain ⟨p,hp,hp'⟩ := Set.not_subset.mp hs
    intro k hk
    by_cases hk' : k ∈ spots V
    · exact Or.inl ⟨hk,one_support hb hv hp (not_not.mp hp') hk hk'⟩
    exact Or.inr ⟨hk,hk'⟩
  have ht := cost_split (crossed A F) (q.set i ∩ supp v) (q.set i ∩ absent V)
  rw [hs'] at ht
  have := cost_compressed he F
  have := (subcost F (show q.set i ∩ supp v ⊆ q.set i from Set.inter_subset_left)).trans (h.cheap q i)
  have := cost_le (crossed A F) (q.set i ∩ absent V)
  omega

theorem zeros_only (hij : i ≠ j) (hi : 4 ≤ (q.set i).ncard)
    (hj : 4 ≤ (q.set j).ncard) (hv : v ∈ V) (hn : v ≠ 0) (ht : gap U V ⊆ zeros v) :
    ¬ q.set i ⊆ zeros v := by
  intro hi'
  have hz : ¬q.set j ⊆ zeros v := by
    intro hj'
    have hm := h.zcount hv hn (Set.union_subset (q.sub i) (q.sub j)) (Set.union_subset hi' hj')
    rw [Set.ncard_union_eq (q.disjoint hij)] at hm
    omega
  have he := h.four_zeros q h.left hv (h.turn_cross hv ht) (hj.trans (h.free _)) hz
  have hh := h.tight_count hv hn
    (Set.union_subset (q.sub i) (show q.set j ∩ absent V ⊆ spots U from
      Set.inter_subset_left.trans (q.sub j)))
    (Set.union_subset hi' (fun _ hp => miss_zero.mpr (abs_zero hp.2 hv))) ht
  rw [Set.ncard_union_eq ((q.disjoint hij).mono_right Set.inter_subset_left)] at hh
  omega

theorem single_four (hij : i ≠ j) (hi : 4 ≤ (q.set i).ncard)
    (hj : 4 ≤ (q.set j).ncard) : False := by
  obtain ⟨v,hv,hn,ht⟩ := annihilating_word h.two' h.cost_v.le
  have he (m : Fin 4) : q.set m ∩ absent V ⊆ gap V U :=
    fun _ hp => ⟨hp.2,hp.1.1⟩
  have hh := pair_ncard (he i) (he j) ((q.disjoint hij).mono Set.inter_subset_left Set.inter_subset_left)
  have := h.four_zeros q h.left hv (h.turn_cross hv ht) (hi.trans (h.free _))
    (h.zeros_only q hij hi hj hv hn ht)
  have := h.four_zeros q h.left hv (h.turn_cross hv ht) (hj.trans (h.free _))
    (h.zeros_only q hij.symm hj hi hv hn ht)
  have := h.other_gap
  omega

theorem minimum (i : Fin 4) : 3 ≤ (q.set i).ncard := by
  obtain ⟨j,k,l,hh,h₁,h₂⟩ := sort_around i (fun j => (q.set j).ncard)
  have := hh.sum (fun i => (q.set i).ncard)
  have := q.total
  have := h.length
  have := h.local_size q j
  have hk : (q.set k).ncard ≤ 3 := by
    by_contra! hsmall
    exact h.single_four q hh.jk (by omega) hsmall
  omega

theorem cost_f (i : Fin 4) : cost F (q.set i) = 2 := by
  have := h.back.small (q.set i)
  have := h.cheap q i
  have := h.minimum q i
  omega

theorem v_live (i : Fin 4) : 1 ≤ cost V (q.set i) := by
  have hn : ¬q.set i ⊆ absent V := by
    intro hm
    have := Set.ncard_mono (show q.set i ⊆ gap V U from fun _ hp => ⟨hm hp,hp.1⟩)
    have := h.minimum q i
    have := h.other_gap
    omega
  obtain ⟨p,hp,hp'⟩ := Set.not_subset.mp hn
  exact cost_pos hp (not_not.mp hp')

theorem beam (i : Fin 4) : ∃ x, Beam q F i x := by
  have ha := band_sum F (q.mem i)
  have := h.six
  have := h.five'
  change _ + cost F (q.set i) ≤ _ at ha
  have := h.cost_f q i
  obtain ⟨x,hx,hx',ht⟩ := short_word (A := F) (t := supp (q.word i)) (by omega)
  refine ⟨x,hx,ht,?_⟩
  by_contra! hh
  refine hx' (h.none_zero h.large.ge hx ?_)
  intro p hp
  by_contra hp'
  exact hp' (hh p ⟨hp,ht hp'⟩)

omit h [Fintype I] in
theorem beam_le (hx : Beam q F i x) : x ∈ q.pieces F :=
  q.piece_sub F i ⟨hx.mem,Splice.discard.mpr fun _ hp => by_contra fun hp' => hx.off hp' hp⟩

theorem private_le (i : Fin 4) : mute F (q.set i) ≤ q.pieces F := by
  obtain ⟨j,k,l,hh,-⟩ := sort_around i (fun _ => 0)
  obtain ⟨x,hx⟩ := h.beam q j
  obtain ⟨y,hy⟩ := h.beam q k
  obtain ⟨z,hz⟩ := h.beam q l
  let A := F₃ ∙ x ⊔ F₃ ∙ y ⊔ F₃ ∙ z
  have he : A = mute F (q.set i) := by
    refine Submodule.eq_of_le_of_finrank_le (sup_le (sup_le
      ((span_singleton_le_iff_mem _ _).mpr (hx.muted_on hh.ij.symm))
      ((span_singleton_le_iff_mem _ _).mpr (hy.muted_on hh.ik.symm)))
      ((span_singleton_le_iff_mem _ _).mpr (hz.muted_on hh.il.symm))) ?_
    have := hx.triple hy hz hh.jk hh.jl hh.kl
    have := h.cost_f q i
    have := h.five'
    have := cost_pay F (q.set i)
    unfold A mute
    omega
  rw [← he]
  exact sup_le (sup_le ((span_singleton_le_iff_mem _ _).mpr (beam_le q hx))
    ((span_singleton_le_iff_mem _ _).mpr (beam_le q hy)))
    ((span_singleton_le_iff_mem _ _).mpr (beam_le q hz))

theorem private_cost (i : Fin 4) : cost (q.pieces F) (q.set i) = 1 := by
  obtain ⟨x,hx⟩ := h.beam q i
  obtain ⟨p,hp,hp'⟩ := hx.on
  refine le_antisymm ?_ (cost_pos hp ⟨_,beam_le q hx,hp'⟩)
  have he : localWords (q.pieces F) (q.set i) ≤ localWords (q.piece F i) (q.set i) := by
    rw [localWords,map_le_iff_le_comap,Quartet.pieces]
    refine iSup_le ?_
    intro j y hy
    rw [Submodule.mem_comap]
    by_cases hij : i = j
    · subst j
      exact ⟨_,hy,rfl⟩
    have hh : retain F₃ (q.set i) y = 0 := LinearMap.mem_ker.mp
      (Splice.discard.mpr fun _ hp => muted hy (q.carries hij hp))
    rw [hh];exact zero_mem _
  refine (finrank_mono he).trans ((cost_bound _ _).trans ?_)
  have := cost_pay F (supp (q.word i))
  have := h.band_cost (q.mem i) (q.nz i)
  have := h.large
  have := h.five'
  unfold Quartet.piece mute
  omega

theorem private_rank : finrank F₃ (q.pieces F) = 4 := by
  have hh : mute (q.pieces F) (q.set 0) = mute F (q.set 0) :=
    le_antisymm (inf_le_inf (q.pieces_sub F) le_rfl) (le_inf (h.private_le q 0) inf_le_right)
  have hh' := cost_pay (q.pieces F) (q.set 0)
  unfold mute at hh
  rw [hh,h.private_cost] at hh'
  have := cost_pay F (q.set 0)
  have := h.five'
  have := h.cost_f q 0
  omega

theorem own : finrank F₃ (crossed U (q.pieces F)) = 4 := by
  have hl : cost (q.pieces F) (spots U) = 4 :=
    (cost_clear (A := q.pieces F) fun _ hx =>
      h.none_zero h.large.ge (q.pieces_sub F hx)).trans (h.private_rank q)
  have hh := cost_increase (q.pieces F) (Set.Subset.refl (spots U))
  rw [cross_comm,hl] at hh
  refine le_antisymm ?_ (hh.trans (cost_bound _ _))
  have hm := q.cost_sum (crossed U (q.pieces F))
  rw [cost_clear_on (show spots (crossed U (q.pieces F)) ⊆ spots U by
    rw [cross_sites];exact Set.inter_subset_left)] at hm
  have he (m : Fin 4) := (cost_compressed (q.one m) (q.pieces F)).trans (h.private_cost q m).le
  exact hm.trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (he _) (he _)) (he _)) (he _))

end Excess

abbrev wing (U V E F B : Space F₃ I) :=
  crossed E B ⊔ joint U V E F

/-- A ruling supported by three groups of three positions outside the two atoms. -/
def SparseThree (U V E F : Space F₃ I) :=
  (absent U).ncard = 4 ∧ finrank F₃ (crossed U F) = 6 ∧
  ∃ (q : Quartet U), ∃ B, V ≤ B ∧ B ≤ F ∧ finrank F₃ B = 4 ∧
    ∃ i j k l, Quad i j k l ∧
      (q.set i).ncard = 3 ∧ (q.set j).ncard = 3 ∧ (q.set k).ncard = 3 ∧
      cost (wing U V E F B) (q.set i) ≤ 2 ∧ cost (wing U V E F B) (q.set j) ≤ 2 ∧
      cost (wing U V E F B) (q.set k) ≤ 2

namespace Excess

section

variable (h : Excess U V E F) (q : Quartet U) (hp : V ≤ q.pieces F)
include h hp

theorem wing_large : 13 ≤ finrank F₃ (wing U V E F (q.pieces F)) := by
  have hh := h.toEngine.swap.lower_left hp (q.pieces_sub F)
  rw [joint_symm,h.exact,h.private_rank,cross_comm] at hh
  exact hh

theorem wing_small (i : Fin 4) : cost (wing U V E F (q.pieces F)) (q.set i) ≤ 3 := by
  refine (cost_shadow (B := joint U V E F) ?_).trans (h.local_joint q i)
  have he := slide_test hp hp le_rfl ((h.private_cost q i).le.trans (h.v_live q i))
  refine sup_le ?_ (shadow_in _ _)
  exact (cross_mono le_rfl he).trans ((cross_of_slide hp E _).trans (shadow_mono le_sup_right _))

theorem wing_better (i : Fin 4) (hv : v ∈ V) (ht : gap U V ⊆ zeros v)
    (hi : ¬q.set i ⊆ zeros v) :
    cost (wing U V E F (q.pieces F)) (q.set i) ≤ 2 := by
  obtain ⟨p,hp',hp''⟩ := Set.not_subset.mp hi
  have hl : F₃ ∙ v ≤ q.pieces F := (span_singleton_le_iff_mem _ _).mpr (hp hv)
  have he := slide_test hl hl le_rfl
    ((h.private_cost q i).le.trans (cost_pos hp' ⟨_,mem_span_singleton_self _,not_not.mp hp''⟩))
  have hs : crossed E (q.pieces F) ≤ shadow (crossed U F) (q.set i) :=
    (cross_mono le_rfl he).trans ((cross_of_slide hl E _).trans
      (shadow_mono (action_le_cross (h.turn_cross hv ht)) _))
  have hh : wing U V E F (q.pieces F) ≤ shadow (crossed U F) (q.set i) :=
    sup_le hs (sup_le (shadow_in _ _) ((cross_mono le_rfl hp).trans hs))
  exact (cost_shadow hh).trans ((cost_compressed (q.one i) F).trans (h.cheap q i))

end

variable (h : Excess U V E F) (q : Quartet U) {i j k l : Fin 4}
include h

theorem sparse (hp : V ≤ q.pieces F) : SparseThree U V E F := by
  obtain ⟨v,hv,hn,ht⟩ := annihilating_word h.two' h.cost_v.le
  let R := wing U V E F (q.pieces F)
  have he : 9 ≤ cost R (spots U) := by
    have := cost_drop R (spots U)
    have hm : 13 ≤ finrank F₃ R := h.wing_large q hp
    have := h.size
    have := h.long
    omega
  have hh : ∃ l, q.set l ⊆ zeros v := by
    by_contra! hh
    have hm (i : Fin 4) : cost R (q.set i) ≤ 2 := h.wing_better q hp i hv ht (hh i)
    have := q.cost_sum R
    have := hm 0
    have := hm 1
    have := hm 2
    have := hm 3
    omega
  obtain ⟨l,hl⟩ := hh
  have hc (i : Fin 4) (hi : i ≠ l) : cost R (q.set i) ≤ 2 := by
    refine h.wing_better q hp i hv ht ?_
    intro he
    have hh := h.tight_count hv hn (Set.union_subset (q.sub i) (q.sub l))
      (Set.union_subset he hl) ht
    rw [Set.ncard_union_eq (q.disjoint hi)] at hh
    have := h.minimum q i
    have := h.minimum q l
    omega
  obtain ⟨i,j,k,hq,-⟩ := sort_around l (fun _ => 0)
  have h₁ := hc i hq.ij.symm
  have h₂ := hc j hq.ik.symm
  have h₃ := hc k hq.il.symm
  have hz : (absent U).ncard = 4 := by
    have := q.cost_sum R
    have := hq.sum (fun i => cost R (q.set i))
    have hi : cost R (q.set l) ≤ 3 := h.wing_small q hp l
    have hm : 13 ≤ finrank F₃ R := h.wing_large q hp
    have := cost_drop R (spots U)
    have := h.size
    have := seats_card U
    have := h.face.few
    omega
  have hs (m : Fin 4) : (q.set m).ncard = 3 := by
    have := h.minimum q m
    have := h.local_size q m
    have := gap_card U V
    have := h.double
    omega
  exact ⟨hz,h.six,q,_,hp,q.pieces_sub F,h.private_rank q,i,j,k,l,hq.rot,
    hs i,hs j,hs k,h₁,h₂,h₃⟩

theorem cut_joint (t : Set I) :
    cost (crossed (cut U V E) F ⊔ joint U V E F) t ≤
      cost (crossed (cut U V E) F) t + 1 := by
  let R := crossed (cut U V E) F
  have he := finrank_mono (show crossed U F ≤ R ⊓ joint U V E F from
    le_inf (cross_mono h.neutral le_rfl) le_sup_left)
  have := finrank_sup_add_finrank_inf_eq R (joint U V E F)
  have := cost_gap (show R ≤ R ⊔ joint U V E F from le_sup_left) t
  have := h.six
  have := h.exact
  change cost (R ⊔ joint U V E F) t ≤ cost R t + 1
  omega

theorem cut_loss (t : Set I) (ht : t.ncard ≤ 8) :
    t.ncard ≤ cost (crossed (cut U V E) F) t + 3 := by
  have := h.broad (cut U V E) inf_le_left h.neutral h.cut_dim t ht
  have := h.cut_joint t
  omega

theorem cut_need : 12 ≤ finrank F₃ (crossed (cut U V E) F) := by
  have hh := h.lower_left h.neutral (show cut U V E ≤ E from inf_le_left)
  rw [h.cut_dim,h.exact] at hh
  have he := h.cut_joint Set.univ
  rw [cost_clear_on (Set.subset_univ _),cost_clear_on (Set.subset_univ _)] at he
  omega

omit h in
theorem cut_null : cost (crossed (cut U V E) F) (gap U V) = 0 := by
  refine cost_void _ _ ?_
  rintro p hp ⟨x,hx,hx'⟩
  exact hx' (muted hx hp)

theorem cut_small (hi : 2 ≤ cost V (q.set i)) :
    cost (crossed (cut U V E) F) (q.set i) ≤ 2 := by
  rw [cost_replaced _ h.right ((h.cheap q i).trans hi)]
  exact (cost_mono h.cut_cross _).trans ((cost_compressed (q.one i) _).trans (h.cheap q i))

theorem pair_two (hij : i ≠ j) (hi : 2 ≤ cost V (q.set i)) (hj : 2 ≤ cost V (q.set j)) :
    (gap U V).ncard = 1 := by
  let R := crossed (cut U V E) F
  let t := q.set i ∪ q.set j
  have ht : t.ncard = (q.set i).ncard + (q.set j).ncard := Set.ncard_union_eq (q.disjoint hij)
  have hu : Disjoint t (gap U V) := Set.disjoint_left.mpr fun _ hp hp' =>
    hp'.1 (Set.union_subset (q.sub i) (q.sub j) hp)
  have hs := Set.ncard_union_eq hu
  have := h.local_size q i
  have := h.local_size q j
  have := h.minimum q i
  have := h.minimum q j
  have := h.gap_size
  by_contra ht'
  have := h.cut_loss (t ∪ gap U V) (by omega)
  have := cost_split R t (gap U V)
  have hh : cost R t ≤ cost R (q.set i) + cost R (q.set j) := cost_split _ _ _
  have := cut_null (U := U) (E := E) (V := V) (F := F)
  have := h.cut_small q hi
  have := h.cut_small q hj
  unfold R at *
  omega

theorem private_slide (i : Fin 4) :
    slide (q.pieces F) F (q.set i) = q.pieces F :=
  sup_eq_left.mpr (h.private_le q i)

theorem private_overlap : ∃ v ∈ V, v ≠ 0 ∧ v ∈ q.pieces F := by
  have hh := finrank_sup_add_finrank_inf_eq V (q.pieces F)
  have := finrank_mono (sup_le h.right (q.pieces_sub F))
  have := h.two'
  have := h.five'
  have := h.private_rank q
  obtain ⟨v,hv,hn⟩ := nonzero_of_dim (A := V ⊓ q.pieces F) (by omega)
  exact ⟨v,hv.1,hn,hv.2⟩

theorem private_zero (hn : ¬V ≤ q.pieces F) (hv : v ∈ V)
    (hp : v ∈ q.pieces F) (hi : cost V (q.set i) ≤ 1) : q.set i ⊆ zeros v := by
  intro p h₁ h₂
  have hs : V ≤ slide (q.pieces F) F (q.set i) := by
    refine slide_sub (q.pieces_sub F) h.right ?_
    have he := Submodule.eq_of_le_of_finrank_le
      (Submodule.map_mono (f := retain F₃ (q.set i)) ((span_singleton_le_iff_mem _ _).mpr hv))
      (hi.trans (cost_pos h₁ ⟨_,mem_span_singleton_self _,h₂⟩))
    exact he.ge.trans (Submodule.map_mono ((span_singleton_le_iff_mem _ _).mpr hp))
  exact hn (hs.trans (h.private_slide q i).le)

theorem pair_low (hn : ¬V ≤ q.pieces F) (hij : i ≠ j)
    (hi : cost V (q.set i) ≤ 1) (hj : cost V (q.set j) ≤ 1) :
    (q.set i).ncard + (q.set j).ncard ≤ 6 := by
  obtain ⟨v,hv,hv',hp⟩ := h.private_overlap q
  have hh := h.zcount hv hv' (Set.union_subset (q.sub i) (q.sub j))
    (Set.union_subset (h.private_zero q hn hv hp hi) (h.private_zero q hn hv hp hj))
  rwa [Set.ncard_union_eq (q.disjoint hij)] at hh

theorem one_gap (hn : ¬V ≤ q.pieces F) : (gap U V).ncard = 1 := by
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image univ (fun j => cost V (q.set j)) univ_nonempty
  obtain ⟨j,k,l,hh,h₁,h₂⟩ := sort_around i (fun j => cost V (q.set j))
  by_cases hj : 2 ≤ cost V (q.set j)
  · exact h.pair_two q hh.ij (hj.trans (hi j (mem_univ _))) hj
  obtain ⟨v,hv,hv',hp⟩ := h.private_overlap q
  have he := h.zcount hv hv' (Set.union_subset (Set.union_subset (q.sub j) (q.sub k)) (q.sub l))
    (Set.union_subset (Set.union_subset (h.private_zero q hn hv hp (by omega))
      (h.private_zero q hn hv hp (by omega))) (h.private_zero q hn hv hp (by omega)))
  rw [Set.ncard_union_eq (Set.disjoint_union_left.mpr ⟨q.disjoint hh.jl,q.disjoint hh.kl⟩),
    Set.ncard_union_eq (q.disjoint hh.jk)] at he
  have := h.minimum q j
  have := h.minimum q k
  have := h.minimum q l
  omega

theorem singleton_four (hn : ¬V ≤ q.pieces F) : ∃ i, (q.set i).ncard = 4 := by
  by_contra! hh
  have he (m : Fin 4) : (q.set m).ncard ≤ 3 := by
    have := h.local_size q m
    have := h.gap_size
    have := hh m
    omega
  have := q.total
  have := h.length
  have := h.one_gap q hn
  have := he 0
  have := he 1
  have := he 2
  have := he 3
  omega

theorem beyond_four (hn : ¬V ≤ q.pieces F) (hi : (q.set i).ncard = 4) (hij : i ≠ j) :
    2 ≤ cost V (q.set j) := by
  by_contra! hj
  have := h.pair_low q hn hij (h.four_cost q hi.ge) (by omega)
  have := h.minimum q j
  omega

theorem only_three (hi : (q.set i).ncard = 4) (hij : i ≠ j) :
    (q.set j).ncard = 3 := by
  have := h.minimum q j
  by_contra hn
  exact h.single_four q hij hi.ge (by omega)

theorem cut_four (hn : ¬V ≤ q.pieces F) (hi : (q.set i).ncard = 4) :
    4 ≤ cost (crossed (cut U V E) F) (q.set i) := by
  obtain ⟨j,k,l,hh,-⟩ := sort_around i (fun _ => 0)
  let R := crossed (cut U V E) F
  have ht := cost_split R (spots U) (gap U V)
  have hu : Disjoint (spots U) (gap U V) := Set.disjoint_left.mpr fun _ hp hp' => hp'.1 hp
  have he := cost_drop R (spots U ∪ gap U V)
  rw [Set.ncard_union_eq hu,h.length] at he
  have := h.cut_small q (h.beyond_four q hn hi hh.ij)
  have := h.cut_small q (h.beyond_four q hn hi hh.ik)
  have := h.cut_small q (h.beyond_four q hn hi hh.il)
  have := hh.sum (fun i => cost R (q.set i))
  have := q.cost_sum R
  have := cut_null (U := U) (E := E) (V := V) (F := F)
  have := h.cut_need
  have := h.size
  unfold R at *
  omega

theorem all_zeros (hn : ¬V ≤ q.pieces F) (hi : (q.set i).ncard = 4) :
    gap V U ⊆ q.set i ∧ (q.set i ∩ absent V).ncard = 2 := by
  have hp := h.four_cost q hi.ge
  obtain ⟨p,hp'⟩ := Set.nonempty_of_ncard_ne_zero
    (show (q.set i).ncard ≠ 0 by omega)
  have hm : ¬ q.set i ⊆ absent V := by
    intro ht
    have := Set.ncard_mono (show q.set i ⊆ gap V U from fun _ hp => ⟨ht hp,hp.1⟩)
    have := h.other_gap
    omega
  obtain ⟨k,hk,hk'⟩ := Set.not_subset.mp hm
  obtain ⟨v,hv,hv'⟩ := (show Hit V k from not_not.mp hk')
  have he := h.four_zeros q h.neutral hv ((action_sub hv).trans h.cut_cross)
    (h.cut_four q hn hi) (fun hs => hv' (miss_zero.mp (hs hk)))
  have hh : q.set i ∩ absent V ⊆ gap V U := fun _ hp => ⟨hp.2,hp.1.1⟩
  have := h.other_gap
  have := Set.ncard_mono hh
  exact ⟨(Set.eq_of_subset_of_ncard_le hh (by omega)).ge.trans Set.inter_subset_left,by omega⟩

end Excess

end

theorem split_nonzero (hc : 2 ≤ cost A t) :
    ∃ x ∈ A, (t ∩ supp x).Nonempty ∧ (t ∩ zeros x).Nonempty := by
  obtain ⟨p,hp⟩ := Set.nonempty_of_ncard_ne_zero
    (show t.ncard ≠ 0 by have := cost_le A t;omega)
  have := cost_pay A t
  have := cost_pay A {p}
  have hh := cost_le A {p}
  rw [Set.ncard_singleton] at hh
  obtain ⟨x,hx,hx'⟩ := outside (A := mute A {p}) (B := mute A t) (by unfold mute;omega)
  exact ⟨x,hx.1,by
    by_contra hn
    exact hx' ⟨hx.1,Splice.discard.mpr fun _ hi => by_contra fun hp => hn ⟨_,hi,hp⟩⟩,
    p,hp,miss_zero.mpr (muted hx rfl)⟩

theorem ratio_duo (hu : U ≤ A) (hv : V ≤ F)
    (ht : t ⊆ spots U) (ht' : t ⊆ spots V) (hn : 3 ≤ t.ncard)
    (he : cost U t ≤ 1) (hf : cost F t ≤ 2) (hl : 2 ≤ cost V t)
    (ha : crossed A V ≤ crossed U F) (hc : 2 ≤ cost A t) :
    ∃ s ⊆ t, 2 ≤ s.ncard ∧ cost F s ≤ 1 := by
  obtain ⟨x,hx,hp,hq⟩ := split_nonzero hc
  let s := t ∩ supp x
  let r := t ∩ zeros x
  have hs : s ⊆ t := Set.inter_subset_left
  have hr : r ⊆ t := Set.inter_subset_left
  have hh := disjoint_cost (A := V) (Set.union_subset hs hr) hx
    (fun _ hi => hi.2) (fun _ hi => miss_zero.mp hi.2)
  rw [cross_comm V A] at hh
  have hm := cost_mono ha t
  have := cost_compressed he F
  have := cost_increase V (B := A) (s := r)
    (fun p hp => by obtain ⟨a,ha,ha'⟩ := ht (hr hp);exact ⟨_,hu ha,ha'⟩)
  rw [cross_comm V A] at this
  have := cost_earn hv hs
  have := cost_earn hv hr
  obtain ⟨p,hp⟩ := hp
  obtain ⟨q,hq⟩ := hq
  have := cost_pos (show p ∈ s from hp) (ht' hp.1)
  have := cost_pos (show q ∈ r from hq) (ht' hq.1)
  have hu' : s ∪ r = t := by unfold s r zeros;ext;simp
  have := Set.ncard_union_le s r
  rw [hu'] at this
  by_cases hh : 2 ≤ s.ncard
  · exact ⟨s,hs,hh,by omega⟩
  exact ⟨r,hr,by omega,by omega⟩

section

variable {U V E F A B C D S R : Space F₃ I} {x y z w u v : I → F₃}

namespace Excess

variable (h : Excess U V E F) (q : Quartet U) {i j k l : Fin 4}
include h

theorem triple_full (hn : ¬V ≤ q.pieces F) (hi : (q.set i).ncard = 4) (hij : i ≠ j) :
    q.set j ⊆ spots V := by
  intro p hp
  by_contra ht
  exact Set.disjoint_left.mp (q.disjoint hij) ((h.all_zeros q hn hi).1 ⟨ht,hp.1⟩) hp

theorem duo_zero (hv : v ∈ V) (ht : gap U V ⊆ zeros v)
    (hs : s ⊆ q.set i) (hs' : s ⊆ spots V) (hn : 2 ≤ s.ncard) (hl : cost F s ≤ 1) :
    s ⊆ zeros v := by
  rcases one_split ((cost_mono h.right _).trans hl) hv hs' with he|he
  · have hh := cost_mono (h.turn_cross hv ht) s
    rw [cost_faithful _ (fun _ hi => he hi)] at hh
    have hc := hh.trans ((cost_compressed ((subcost U hs).trans (q.one i)) F).trans hl)
    have := (h.free s).trans ((cost_compressed hc F).trans hl)
    omega
  exact he

theorem many_zeros (hn : ¬V ≤ q.pieces F) (hi : (q.set i).ncard = 4) (hij : i ≠ j)
    (hv : v ∈ V) (ht : gap U V ⊆ zeros v) (hc : 2 ≤ cost (cut U V E) (q.set j)) :
    2 ≤ (q.set j ∩ zeros v).ncard := by
  have he := h.triple_full q hn hi hij
  obtain ⟨s,hs,hs',hl⟩ := ratio_duo h.neutral h.right (q.sub j) he (h.minimum q j)
    (q.one j) (h.cheap q j) (h.beyond_four q hn hi hij) h.cut_cross hc
  exact hs'.trans (Set.ncard_mono (Set.subset_inter hs
    (h.duo_zero q hv ht hs (hs.trans he) hs' hl)))

theorem pair_rich (hn : ¬V ≤ q.pieces F) (hi : (q.set i).ncard = 4)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hj : 2 ≤ cost (cut U V E) (q.set j)) (hk : 2 ≤ cost (cut U V E) (q.set k)) :
    False := by
  obtain ⟨v,hv,hv',ht⟩ := annihilating_word h.two' h.cost_v.le
  have he := h.many_zeros q hn hi hij hv ht hj
  have hf := h.many_zeros q hn hi hik hv ht hk
  have h₀ : q.set i ∩ absent V ⊆ zeros v := fun _ hp => miss_zero.mpr (abs_zero hp.2 hv)
  have hh := h.tight_count hv hv'
    (Set.union_subset (Set.union_subset
      (show q.set i ∩ absent V ⊆ spots U from Set.inter_subset_left.trans (q.sub i))
      (show q.set j ∩ zeros v ⊆ spots U from Set.inter_subset_left.trans (q.sub j)))
      (show q.set k ∩ zeros v ⊆ spots U from Set.inter_subset_left.trans (q.sub k)))
    (Set.union_subset (Set.union_subset h₀ Set.inter_subset_right) Set.inter_subset_right) ht
  rw [Set.ncard_union_eq (Set.disjoint_union_left.mpr
      ⟨(q.disjoint hik).mono Set.inter_subset_left Set.inter_subset_left,
       (q.disjoint hjk).mono Set.inter_subset_left Set.inter_subset_left⟩),
    Set.ncard_union_eq ((q.disjoint hij).mono Set.inter_subset_left Set.inter_subset_left),
    (h.all_zeros q hn hi).2] at hh
  omega

theorem align (hij : i ≠ j) (hi : cost (cut U V E) (q.set i) ≤ 1)
    (hj : cost (cut U V E) (q.set j) ≤ 1) (hx : x ∈ cut U V E) :
    ∃ a ∈ U, ∀ p ∈ q.set i ∪ q.set j, x p = a p := by
  obtain ⟨r,hr⟩ := line_restrict hi (h.neutral (q.mem j)) hx (q.carries hij)
  obtain ⟨s,hs⟩ := line_restrict hj (h.neutral (q.mem i)) hx (q.carries hij.symm)
  refine ⟨_,add_mem (smul_mem _ r (q.mem j)) (smul_mem _ s (q.mem i)),?_⟩
  intro p hp
  rcases hp with hp|hp
  · rw [Pi.add_apply,Pi.smul_apply,Pi.smul_apply,not_not.mp hp.2,smul_zero,add_zero]
    exact hr _ hp
  rw [Pi.add_apply,Pi.smul_apply,Pi.smul_apply,not_not.mp hp.2,smul_zero,zero_add]
  exact hs _ hp

theorem private_prod (hij : i ≠ j) (hx : x ∈ cut U V E)
    (hz : ∀ p ∈ q.set i ∪ q.set j, x p = 0) (hv : v ∈ V) :
    x*v ∈ crossed U (q.pieces F) := by
  rw [← q.tight_pair (q.pieces_sub F) hij (by
    rw [h.six,h.private_cost,h.private_cost,h.own,h.cost_f,h.cost_f])]
  exact ⟨mem_sup_right ⟨h.cut_cross (crossing hx hv),Splice.discard.mpr fun _ hp =>
    mul_eq_zero_of_left (hz _ (Or.inl hp)) _⟩,
    mem_sup_right ⟨h.cut_cross (crossing hx hv),Splice.discard.mpr fun _ hp =>
    mul_eq_zero_of_left (hz _ (Or.inr hp)) _⟩⟩

theorem off_private (hv : v ∈ V) (hn : v ∉ q.pieces F) (hi : (q.set i).ncard = 4) :
    q.set i ∩ spots V ⊆ supp v := by
  have hh : ¬ q.set i ⊆ zeros v := fun hz =>
    hn (h.private_le q i ⟨h.right hv,Splice.discard.mpr fun _ hp => miss_zero.mp (hz hp)⟩)
  obtain ⟨p,hp,hp'⟩ := Set.not_subset.mp hh
  exact fun _ hk => one_support (h.four_cost q hi.ge) hv hp (not_not.mp hp') hk.1 hk.2

theorem match_cost (hv : v ∈ V) (hn : v ∉ q.pieces F) (hi : (q.set i).ncard = 4) :
    cost (cut U V E) (q.set i ∩ spots V) ≤ 1 := by
  have h₀ : ¬ q.set i ⊆ supp v := by
    intro ht
    have hh := (h.all_zeros q (fun he => hn (he hv)) hi).2
    obtain ⟨p,hp,hp'⟩ := Set.nonempty_of_ncard_ne_zero
      (show (q.set i ∩ absent V).ncard ≠ 0 by omega)
    exact hp' (supp_sub hv (ht hp))
  have hs : q.set i ∩ spots V ⊆ q.set i ∩ supp v :=
    Set.subset_inter Set.inter_subset_left (h.off_private q hv hn hi)
  exact (subcost _ hs).trans (inactive_product ((action_sub hv).trans h.cut_cross)
    (q.sub i) (q.one i) (h.cheap q i) h.back.full h₀)

theorem match_zero (hv : v ∈ V) (hn : v ∉ q.pieces F) (hi : (q.set i).ncard = 4)
    (hx : x ∈ cut U V E) (he : x*v ∈ crossed U (q.pieces F)) :
    ∀ p ∈ q.set i ∩ spots V, x p = 0 := by
  obtain ⟨g,hg,hg'⟩ := q.line i
  obtain ⟨r,hr⟩ := line_restrict (h.match_cost q hv hn hi) (h.neutral hg) hx
    (Set.inter_subset_left.trans hg')
  have hh : r = 0 := by
    by_contra ht
    apply hn
    rw [← h.private_slide q i]
    apply channel_cancel (q.pieces_sub F) hg hg' (q.one i) (h.right hv)
    apply (shadow_slide (cross_mono le_rfl (q.pieces_sub F))
      (crossing hg (h.right hv))).mp
    refine shadow_pull (smul_mem _ r⁻¹ he) ?_
    intro p hp
    rw [Pi.mul_apply,Pi.smul_apply,Pi.mul_apply,smul_eq_mul]
    by_cases hz : v p = 0
    · simp [hz]
    rw [hr p ⟨hp,supp_sub hv hz⟩,mul_assoc,inv_mul_cancel_left₀ ht]
  exact fun p hp => by rw [hr _ hp,hh,zero_mul]

theorem match_plane (hv : v ∈ V) (hn : v ∉ q.pieces F) (hi : (q.set i).ncard = 4)
    (hjk : j ≠ k) (hj : cost (cut U V E) (q.set j) ≤ 1) (hk : cost (cut U V E) (q.set k) ≤ 1) :
    cut U V E ≤ shadow U
      (q.set j ∪ q.set k ∪ (q.set i ∩ spots V) ∪ gap U V) := by
  intro e he
  obtain ⟨a,ha,ha'⟩ := h.align q hjk hj hk he
  have hx : e-a ∈ cut U V E := sub_mem he (h.neutral ha)
  have hz : ∀ p ∈ q.set j ∪ q.set k, (e-a) p = 0 := fun _ hp => sub_eq_zero.mpr (ha' _ hp)
  have hh := h.match_zero q hv hn hi hx (h.private_prod q hjk hx hz hv)
  refine shadow_pull ha ?_
  rintro p ((hp|hp)|hp)
  · exact ha' _ hp
  · exact sub_eq_zero.mp (hh _ hp)
  exact sub_eq_zero.mp (show (e-a) p = 0 from muted hx hp)

theorem aligned_false (hv : v ∈ V) (hn : v ∉ q.pieces F) (hi : (q.set i).ncard = 4)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hj : cost (cut U V E) (q.set j) ≤ 1)
    (hk : cost (cut U V E) (q.set k) ≤ 1) : False := by
  let t := q.set j ∪ q.set k ∪ (q.set i ∩ spots V) ∪ gap U V
  have hc : cost (cut U V E) t ≤ 2 :=
    (cost_shadow (h.match_plane q hv hn hi hjk hj hk)).trans ((cost_bound _ _).trans h.two.le)
  have he := cost_gap (show cut U V E ≤ E from inf_le_left) t
  have := h.cut_dim
  have := h.five
  have ht := h.face.big t (by omega)
  have h₀ : (q.set i ∩ spots V).ncard = 2 := by
    have := (h.all_zeros q (fun he => hn (he hv)) hi).2
    have he := Set.ncard_sdiff_add_ncard_of_subset
      (show q.set i ∩ spots V ⊆ q.set i from Set.inter_subset_left)
    rw [show q.set i \ (q.set i ∩ spots V) = q.set i ∩ absent V by ext;simp [absent]] at he
    omega
  unfold t at ht
  have hs : q.set j ∪ q.set k ∪ (q.set i ∩ spots V) ⊆ spots U :=
    Set.union_subset (Set.union_subset (q.sub j) (q.sub k)) (Set.inter_subset_left.trans (q.sub i))
  rw [Set.ncard_union_eq (Set.disjoint_left.mpr fun _ hp hp' => hp'.1 (hs hp)),
    Set.ncard_union_eq (Set.disjoint_union_left.mpr
      ⟨(q.disjoint hij.symm).mono_right Set.inter_subset_left,
       (q.disjoint hik.symm).mono_right Set.inter_subset_left⟩),
    Set.ncard_union_eq (q.disjoint hjk),h₀,h.only_three q hi hij,h.only_three q hi hik] at ht
  have := h.gap_size
  omega

theorem included : V ≤ q.pieces F := by
  by_contra hn
  obtain ⟨v,hv,hv'⟩ := Set.not_subset.mp
    (show ¬(V : Set (I → F₃)) ⊆ q.pieces F from hn)
  obtain ⟨i,hi⟩ := h.singleton_four q hn
  obtain ⟨j,k,l,hh,h₁,h₂⟩ := sort_around i (fun j => cost (cut U V E) (q.set j))
  by_cases hk : 2 ≤ cost (cut U V E) (q.set k)
  · exact h.pair_rich q hn hi hh.ij hh.ik hh.jk (by omega) hk
  exact h.aligned_false q hv hv' hi hh.ik hh.il hh.kl (by omega) (by omega)

theorem final : SparseThree U V E F := by
  obtain ⟨q⟩ := quartet h.two
  exact h.sparse q (h.included q)

end Excess

end

section

open High

theorem retained_dot (x y : I → K) (t : Set I) :
    retain K t x ⬝ᵥ y = x ⬝ᵥ retain K t y := by
  refine Finset.sum_congr rfl ?_
  intro i _
  by_cases hi : i ∈ t <;> simp [hold,hi]

theorem ann_charge (ha : A ≤ ann B) (ht : spots B ⊆ t) :
    cost A t + finrank K B ≤ t.ncard := by
  have he : localWords A t ≤ ann B := by
    rintro _ ⟨x,hx,rfl⟩
    exact mem_ann.mpr (fun y hy => by rw [retained_dot,retain_self hy ht]
                                      exact mem_ann.mp (ha hx) _ hy)
  have hh : (retain K t).ker ≤ ann B := by
    intro x hx
    apply mem_ann.mpr
    intro y hy
    rw [← retain_self hy ht,← retained_dot,LinearMap.mem_ker.mp hx,zero_dotProduct]
  have hu : Disjoint (localWords A t) (retain K t).ker := by
    apply Submodule.disjoint_def.mpr
    intro x hx hx'
    exact (retain_self hx (retain_spots A t)).symm.trans (LinearMap.mem_ker.mp hx')
  have hm := finrank_sup_add_finrank_inf_eq (localWords A t) (retain K t).ker
  rw [disjoint_iff.mp hu,finrank_bot] at hm
  have hl := (retain K t).finrank_range_add_finrank_ker
  rw [finrank_fintype_fun_eq_card] at hl
  have hc := cost_le (⊤ : Space K I) t
  rw [cost,Submodule.map_top] at hc
  have := finrank_mono (sup_le he hh)
  have := ann_dim B
  unfold cost localWords at *
  omega

theorem local_ann (A : Space K I) (t : Set I) :
    cost A t + finrank K (mute (ann A) tᶜ) = t.ncard := by
  have he := ann_charge (ann_le.mpr (show mute (ann A) tᶜ ≤ ann A from inf_le_left))
    (t := t) (by rintro i ⟨x,hx,hx'⟩;exact by_contra fun hp => hx' (muted hx hp))
  have hl : mute (ann (localWords A t)) tᶜ ≤ mute (ann A) tᶜ := by
    intro x hx
    refine ⟨mem_ann.mpr ?_,hx.2⟩
    intro y hy
    have hh := mem_ann.mp hx.1 _ (show retain K t y ∈ localWords A t from ⟨_,hy,rfl⟩)
    have hm : retain K t x = x := by
      funext i;rw [hold];split
      · rfl
      exact (muted hx ‹i ∉ t›).symm
    rwa [← retained_dot,hm] at hh
  have := ann_dim (localWords A t)
  have := cost_pay (ann (localWords A t)) tᶜ
  have := cost_le (ann (localWords A t)) tᶜ
  have := ncard_parts t
  have := finrank_mono hl
  unfold cost localWords mute at *
  omega

end

section

variable {a b c : I → M F₃} {P Q L : Lines F₃} {X Y Z : M F₃}
    {H G : Family F₃} {d e : Set I} {p q : Lemmata.MatmulRank23.Ternary.V F₃} {o o' : s}

section

open High

namespace Stage

variable (h : Stage a b c P Q s d e)
include h

theorem width_outside (T : Set s) {B : Space F₃ s}
    (hb : B ≤ crossCode a c P Q s) (ht : spots B ⊆ T) :
    width b (Subtype.val '' T) + finrank F₃ B ≤ T.ncard := by
  rw [← read_top,← cost_read,Submodule.map_top,h.lift_space]
  exact ann_charge (fun _ hx => mem_ann.mpr (fun _ hy => mem_ann.mp hx _ (hb hy))) ht

theorem width_y (hu : (absent (cRead a s (normal Q))).ncard = 4)
    (hf : finrank F₃ (crossed (cRead a s (normal Q)) (rRead c s Q)) = 6) :
    width b (Subtype.val '' spots (cRead a s (normal Q))) ≤ 6 := by
  have hh := h.width_outside (spots (cRead a s (normal Q)))
    (show crossed (cRead a s (normal Q)) (rRead c s Q) ≤ crossCode a c P Q s from le_sup_left)
    (by rw [cross_sites]; exact Set.inter_subset_left)
  have := seats_card (cRead a s (normal Q))
  have := h.frame.size
  omega

theorem hidden (hu : (absent (cRead a s (normal Q))).ncard = 4)
    (hf : finrank F₃ (crossed (cRead a s (normal Q)) (rRead c s Q)) = 6)
    (hx : X ∈ byCols (normal Q)) (hd : ∀ i ∈ d, trace (a i * X) = 0) : X = 0 := by
  by_contra hn
  have hr := pure_cols (normal_line h.other) le_rfl _ hx hn
  let T := Subtype.val '' spots (cRead a s (normal Q))
  have ht : seen a X ⊆ T := by
    intro i hi
    have hs := (h.outer ⟨_,cols_sub h.dual.align hx,hi⟩).resolve_right (fun hp => hi (hd _ hp))
    exact ⟨⟨i,hs⟩,(hit_read _ _ _).mpr ⟨_,hx,hi⟩,rfl⟩
  let R := perp (hull b T)
  have he : R ≤ byCols (normal (rPart X)) := by
    intro Y hy
    have hz := h.formula.product_disjoint (Y := Y) ht
      (fun _ hp hT => hp (mem_perp_hull.mp hy _ hT))
    refine mem_cols.mpr fun j => normal_mem.mpr ?_
    rintro _ ⟨x,rfl⟩
    change Yᵀ j ⬝ᵥ (x ᵥ* X) = 0
    rw [dotProduct_comm,← dotProduct_mulVec]
    have hm : X *ᵥ Yᵀ j = 0 := funext fun i => congrArg (fun M => M i j) hz
    rw [hm,dotProduct_zero]
  have ha : active b R ⊆ Tᶜ := by
    rintro _ ⟨Y,hy,hp⟩ hT
    exact hp (mem_perp_hull.mp hy _ hT)
  have hl : 3 ≤ finrank F₃ R := by
    have hw : width b T ≤ 6 := h.width_y hu hf
    have := perp_dim (hull b T)
    unfold width at hw
    unfold R
    omega
  have hh := (h.caps.block h.formula.cycle (plane_normal ((rPart_dim _).trans hr)) he ha).1 hl
  have hm := ncard_parts T
  unfold T at hm
  rw [Set.ncard_image_of_injective _ Subtype.val_injective] at hm
  have := h.length
  have := seats_card (cRead a s (normal Q))
  have := h.frame.size
  unfold T at hh
  omega

theorem avoid (hr : Y.rank = 1) {T : Set s} (hc : cost (cRead a s (normal Q)) T ≤ 1) :
    ∃ X ∈ byCols (normal Q), X ≠ 0 ∧ X * Y = 0 ∧ ∀ p ∈ T, trace (a p * X) = 0 := by
  let R : Family F₃ := byCols (normal Q) ⊓ byRows (normal (cPart Y))
  have hd : finrank F₃ R = 2 := pencil_dim_rows (normal_line h.other)
    (plane_normal ((cPart_dim _).trans hr))
  let t := Subtype.val '' T
  have ht := read_sum a R t
  rw [cRead,cost_read] at hc
  have hm : readWidth a R t ≤ 1 := (finrank_mono (Submodule.map_mono
    (show R ≤ byCols (normal Q) from inf_le_left))).trans hc
  obtain ⟨X,hx,hx'⟩ := nonzero_of_dim (A := R ⊓ perp (hull a t)) (by omega)
  exact ⟨X,hx.1.1,hx',normal_product (columns Y) hx.1.2,
    fun p hp => mem_perp_hull.mp hx.2 _ ⟨p,hp,rfl⟩⟩

theorem silent_group (hu : (absent (cRead a s (normal Q))).ncard = 4)
    (hf : finrank F₃ (crossed (cRead a s (normal Q)) (rRead c s Q)) = 6)
    (hr : Y.rank = 1) {T : Set s} (hc : cost (cRead a s (normal Q)) T ≤ 1)
    (hs : supp (words b s Y) ⊆ T) : ¬d ⊆ seen b Y := by
  intro hd
  obtain ⟨X,hx,hx',hz,ht⟩ := h.avoid hr hc
  have he : seen a X ∩ seen b Y ⊆ d := by
    intro i hi
    refine (h.outer ⟨X,cols_sub h.dual.align hx,hi.1⟩).resolve_left ?_
    intro hp
    exact hi.1 (ht ⟨i,hp⟩ (hs (show (⟨i,hp⟩ : s) ∈ supp (words b s Y) from hi.2)))
  have hm := mixed h.formula he
  have hh := synth_dim c d
  rw [h.d_width] at hh
  have hinj : Function.Injective (synth c d) :=
    LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (by omega))
  have hz' : words a d X * words b d Y = 0 := hinj (by rw [hm,hz,map_zero])
  refine hx' (h.hidden hu hf hx ?_)
  intro p hp
  exact (mul_eq_zero.mp (show trace (a p * X) * trace (b p * Y) = 0 from
    congrFun hz' ⟨p,hp⟩)).resolve_right (hd hp)

theorem line_ann {R : Space F₃ s} (hp : finrank F₃ L = 2)
    (hr : 13 ≤ finrank F₃ R) (he : R ≤ (byRows L).comap (synth b s)) :
    cRead b s (normal L) = ann R := by
  apply Submodule.eq_of_le_of_finrank_le
  · rintro _ ⟨Y,hy,rfl⟩
    rw [← perp_rows] at hy
    refine mem_ann.mpr ?_
    intro x hx
    rw [dotProduct_comm,← word_dot]
    exact mem_perp'.mp hy _ (he hx)
  have hh := dim_map (words b s) (byCols (normal L))
  rw [LinearMap.ker_eq_bot.mpr h.injective,inf_bot_eq,finrank_bot,cols_dim,normal_line hp] at hh
  have := ann_dim R
  have := h.frame.size
  unfold cRead
  omega

theorem wing_ann {B : Space F₃ s} (hv : rRead c s (normal P) ≤ B)
    (hb : B ≤ rRead c s Q) (hd : finrank F₃ B = 4) :
    ∃ L : Lines F₃, finrank F₃ L = 1 ∧ rRead b s L =
      ann (wing (cRead a s (normal Q)) (rRead c s (normal P))
        (cRead a s P) (rRead c s Q) B) := by
  rw [← reverse_cols] at hv hb
  obtain ⟨L,hL,hL'⟩ := h.swap.hyperplane hb hv hd
  have hl := h.swap.frame.lower_left hv hb
  rw [hd,h.swap.frame.seven_eq h.swap.at_least_two] at hl
  have he := h.swap.line_ann hL hl hL'
  rw [reverse_cols,reverse_rows,reverse_cols,reverse_rows,reverse_cols,joint_symm,cross_comm] at he
  exact ⟨_,normal_line hL,he⟩

theorem line_size (hL : finrank F₃ L = 1) : finrank F₃ (rRead b s L) = 3 := by
  have hh := dim_map (words b s) (byRows L)
  rw [LinearMap.ker_eq_bot.mpr h.injective,inf_bot_eq,finrank_bot,rows_dim,hL,add_zero] at hh
  exact hh

omit h in
theorem line_hit {R : Space F₃ s} {T : Set s} (he : rRead b s L = ann R)
    (ht : cost R T < T.ncard) : ∃ Y ∈ byRows L, Y ≠ 0 ∧ supp (words b s Y) ⊆ T := by
  have hm := local_ann R T
  rw [← he] at hm
  obtain ⟨x,hx,hx'⟩ := nonzero_of_dim (A := mute (rRead b s L) Tᶜ) (by omega)
  obtain ⟨Y,hy,rfl⟩ := hx.1
  exact ⟨Y,hy,fun hn => hx' (by rw [hn,map_zero]),
    fun p hp => by_contra fun ht => hp (muted hx ht)⟩

theorem line_cost (hL : finrank F₃ L = 1) : 15 ≤ (active b (byRows L)).ncard := by
  have he : hull (flipList b) (active b (byRows L))ᶜ ≤ byRows (normal L) := by
    refine hull_le.mpr ?_
    intro i hi
    rw [← turn_cols,turn_mem]
    change (b i)ᵀᵀ ∈ byCols (normal L)
    rw [transpose_transpose,← perp_rows,mem_perp]
    exact fun Y hy => by_contra fun hp => hi ⟨_,hy,hp⟩
  have hh := h.caps.physical h.formula.cycle.flip (plane_normal hL) he
  have := ncard_parts (active b (byRows L))
  have hm := h.partition
  have ht := Set.ncard_union_eq (Set.disjoint_union_right.mpr ⟨h.s_left,h.s_right⟩)
  rw [hm,Set.ncard_univ,Nat.card_eq_fintype_card,Set.ncard_union_eq h.turns,h.left,h.right,h.size] at ht
  omega

theorem over_set {T : Set s} (ht : supp (words b s Y) ⊆ T) :
    seen b Y ⊆ Subtype.val '' T ∪ (d ∪ e) :=
  fun i hi => (h.casing i).elim (fun hs => Or.inl ⟨⟨i,hs⟩,ht
    (show (⟨i,hs⟩ : s) ∈ supp (words b s Y) from hi),rfl⟩) Or.inr

theorem line_active {R : Space F₃ s} {T : Set s} (hL : finrank F₃ L = 1)
    (he : rRead b s L = ann R) (ht : T.ncard = 9) (hc : cost R T ≤ 6) :
    d ⊆ active b (byRows L) := by
  have hm := local_ann R T
  rw [← he] at hm
  have hh : rRead b s L ≤ mute (rRead b s L) Tᶜ :=
    (Submodule.eq_of_le_of_finrank_le inf_le_left (by
      rw [h.line_size hL]; unfold mute at hm; omega)).ge
  have hl : active b (byRows L) ⊆ Subtype.val '' T ∪ (d ∪ e) := by
    rintro i ⟨Y,hy,hi⟩
    exact h.over_set (T := T) (fun _ hp => by_contra fun hn =>
      hp (muted (hh ⟨_,hy,rfl⟩) hn)) hi
  have hk := Set.ncard_union_le (Subtype.val '' T) (d ∪ e)
  rw [Set.ncard_image_of_injective _ Subtype.val_injective,ht,
    Set.ncard_union_eq h.turns,h.left,h.right] at hk
  exact (Set.subset_union_left.trans Set.subset_union_right).trans
    (Set.eq_of_subset_of_ncard_le hl (hk.trans (h.line_cost hL))).ge

omit h [Fintype I] in
theorem same_row (hL : finrank F₃ L = 1) (hx : X.rank = 1)
    (hy : Y ∈ byRows L) (hz : Z ∈ byRows L) (hn : X * Y ≠ 0) :
    ∃ r : F₃, X * (Z-r • Y) = 0 := by
  obtain ⟨p,q,-,-,rfl⟩ := as_dy hx
  have hh : q ᵥ* Y ≠ 0 := fun he => hn (by rw [dy,vecMulVec_mul,he,vecMulVec_zero])
  have he : F₃ ∙ (q ᵥ* Y) = L := Submodule.eq_of_le_of_finrank_eq
    ((span_singleton_le_iff_mem _ _).mpr (rPart_le.mpr hy ⟨q,rfl⟩))
    ((finrank_span_singleton hh).trans hL.symm)
  obtain ⟨r,hr⟩ := mem_span_singleton.mp (he.ge (rPart_le.mpr hz ⟨q,rfl⟩))
  change r • (q ᵥ* Y) = q ᵥ* Z at hr
  exact ⟨r,by rw [dy,vecMulVec_mul,vecMul_sub,vecMul_smul,hr,sub_self,vecMulVec_zero]⟩

theorem all_d (hL : finrank F₃ L = 1) (ha : d ⊆ active b (byRows L))
    (hy : Y ∈ byRows L) (hi : i ∈ part b Y d) : d ⊆ seen b Y := by
  obtain ⟨X,-,hx,-,he,-⟩ := h.exact_atom
  have hn : X * Y ≠ 0 := fun hh =>
    h.formula.zero_on_independent he.le hh h.d_width (he.ge hi.1) hi.2
  intro j hj
  obtain ⟨Z,hz,hz'⟩ := ha hj
  obtain ⟨r,hr⟩ := same_row hL hx hy hz hn
  have hh : trace (b j * (Z-r • Y)) = 0 :=
    not_not.mp (h.formula.zero_on_independent he.le hr h.d_width (he.ge hj))
  intro hm
  rw [Matrix.mul_sub,Matrix.mul_smul,trace_sub,trace_smul,hm,smul_zero,sub_zero] at hh
  exact hz' hh

theorem ignored (hu : (absent (cRead a s (normal Q))).ncard = 4)
    (hf : finrank F₃ (crossed (cRead a s (normal Q)) (rRead c s Q)) = 6)
    (hL : finrank F₃ L = 1) (ha : d ⊆ active b (byRows L)) (hy : Y ∈ byRows L)
    (hn : Y ≠ 0) {T : Set s} (hc : cost (cRead a s (normal Q)) T ≤ 1)
    (hs : supp (words b s Y) ⊆ T) : seen b Y ⊆ Subtype.val '' T ∪ e := by
  intro i hi
  rcases h.over_set hs hi with hh|hh|hh
  · exact Or.inl hh
  · exact (h.silent_group hu hf (pure_rows hL le_rfl _ hy hn) hc hs
      (h.all_d hL ha hy ⟨hh,hi⟩)).elim
  exact Or.inr hh

theorem line_pencil (hL : finrank F₃ L = 1) (hy : Y ∈ byRows L) (hz : Z ∈ byRows L)
    (hap : Apart F₃ Y Z) : 10 ≤ (seen b Y ∪ seen b Z).ncard := by
  let R := F₃ ∙ Y ⊔ F₃ ∙ Z
  have he : R ≤ byRows L := sup_le ((span_singleton_le_iff_mem _ _).mpr hy)
    ((span_singleton_le_iff_mem _ _).mpr hz)
  have ht : turn R ≤ byCols L := by
    rw [← turn_rows]
    exact fun _ hx => turn_mem.mpr (he (turn_mem.mp hx))
  have hs : active (flipList b) (turn R) = seen b Y ∪ seen b Z := by
    rw [flip_active]
    exact (hap.seen_union hap.dim (mem_sup_left (mem_span_singleton_self _))
      (mem_sup_right (mem_span_singleton_self _)) b).symm
  exact (h.caps.pencil h.formula.cycle.flip hL ht
    ((turn_dim _).trans hap.dim).ge hs).1

theorem separate_words {T T' : Set s} (hy : Y ≠ 0) (hz : Z ≠ 0)
    (hd : Disjoint T T') (hs : supp (words b s Y) ⊆ T) (hs' : supp (words b s Z) ⊆ T') :
    Apart F₃ Y Z := by
  refine ⟨hy,fun hh => ?_⟩
  obtain ⟨r,rfl⟩ := mem_span_singleton.mp hh
  obtain ⟨p,hp⟩ := Function.ne_iff.mp (show words b s (r • Y) ≠ 0 from
    fun he => hz (h.injective (he.trans (map_zero _).symm)))
  exact Set.disjoint_left.mp hd (hs (show words b s Y p ≠ 0 from
    fun he => hp (by rw [map_smul,Pi.smul_apply,he,smul_zero];rfl))) (hs' hp)

theorem no_pair (hu : (absent (cRead a s (normal Q))).ncard = 4)
    (hf : finrank F₃ (crossed (cRead a s (normal Q)) (rRead c s Q)) = 6)
    (hL : finrank F₃ L = 1) (ha : d ⊆ active b (byRows L)) {R : Space F₃ s}
    (he : rRead b s L = ann R) {T T' : Set s} (hd : Disjoint T T')
    (hc : cost (cRead a s (normal Q)) T ≤ 1) (hc' : cost (cRead a s (normal Q)) T' ≤ 1)
    (ht : T.ncard = 3) (ht' : T'.ncard = 3) (hr : cost R T ≤ 2) (hr' : cost R T' ≤ 2) :
    False := by
  obtain ⟨Y,hy,hy',hs⟩ := line_hit he (show cost R T < T.ncard by omega)
  obtain ⟨Z,hz,hz',hs'⟩ := line_hit he (show cost R T' < T'.ncard by omega)
  have hh := h.line_pencil hL hy hz (h.separate_words hy' hz' hd hs hs')
  have hm := Set.ncard_mono (Set.union_subset_union
    (h.ignored hu hf hL ha hy hy' hc hs) (h.ignored hu hf hL ha hz hz' hc' hs'))
  rw [← Set.union_union_distrib_right,← Set.image_union] at hm
  have ht'' := Set.ncard_union_le (Subtype.val '' (T ∪ T')) e
  rw [Set.ncard_image_of_injective _ Subtype.val_injective,Set.ncard_union_eq hd,h.right] at ht''
  omega

theorem no_sparse : ¬SparseThree (cRead a s (normal Q)) (rRead c s (normal P))
    (cRead a s P) (rRead c s Q) := by
  rintro ⟨hu,hf,q,B,hv,hb,hd,i,j,k,l,hh,hi,hj,hk,ci,cj,ck⟩
  let R := wing (cRead a s (normal Q)) (rRead c s (normal P)) (cRead a s P) (rRead c s Q) B
  obtain ⟨L,hL,he⟩ := h.wing_ann hv hb hd
  have ht : (q.set i ∪ q.set j ∪ q.set k).ncard = 9 := by
    rw [Set.ncard_union_eq (Set.disjoint_union_left.mpr ⟨q.disjoint hh.ik,q.disjoint hh.jk⟩),
      Set.ncard_union_eq (q.disjoint hh.ij),hi,hj,hk]
  have hc : cost R (q.set i ∪ q.set j ∪ q.set k) ≤ 6 := by
    have := cost_split R (q.set i) (q.set j)
    have := cost_split R (q.set i ∪ q.set j) (q.set k)
    unfold R at *
    omega
  have ha := h.line_active hL he ht hc
  exact h.no_pair hu hf hL ha he (q.disjoint hh.ij) (q.one i) (q.one j) hi hj ci cj

theorem private_gap (ht : (both a c P Q s).ncard = 2)
    (hg : (gap (cRead a s (normal Q)) (rRead c s (normal P))).Nonempty) :
    cost (rRead c s Q) (spots (cRead a s (normal Q))) = 4 := by
  have h₁ := h.frame.one_private
  have h₂ := cost_bound (rRead c s Q) (spots (cRead a s (normal Q)))
  have := h.frame.five'
  by_contra hn
  exact h.no_sparse (Excess.final ⟨h.frame,ht,hg,by omega,h.broad (h.frame.seven_eq ht.ge)⟩)

end Stage

end

/-- Residual positions invisible to the first ruling. -/
def shade (a : I → M F₃) (Q : Lines F₃) (s : Set I) :=
  Subtype.val '' absent (cRead a s (normal Q))

def confinedPencil (a c : I → M F₃) (Q : Lines F₃) (s : Set I) :=
  byRows Q ⊓ ((retain F₃ (spots (cRead a s (normal Q)))).comp (words c s)).ker

omit [Fintype I] in
theorem shade_le : shade a Q s ⊆ s := Set.image_subset_range _ _ |>.trans
  (by rw [Subtype.range_val])

omit [Fintype I] in
theorem shade_mem (o : s) : o.val ∈ shade a Q s ↔ o ∈ absent (cRead a s (normal Q)) :=
  Set.ext_iff.mp (Set.preimage_image_eq _ Subtype.val_injective) o

omit [Fintype I] in
theorem shade_ncard (a : I → M F₃) (Q : Lines F₃) (s : Set I) :
    (shade a Q s).ncard = (absent (cRead a s (normal Q))).ncard :=
  Set.ncard_image_of_injective _ Subtype.val_injective

omit [Fintype I] in
theorem shade_pencil (hz : Z ∈ confinedPencil a c Q s) :
    supp (words c s Z) ⊆ absent (cRead a s (normal Q)) :=
  fun _ hi hj => hi (Splice.discard.mp hz.2 _ hj)

namespace Stage

variable (h : Stage a b c P Q s d e)
include h

theorem shade_size : (e ∪ shade a Q s).ncard ≤ 7 := by
  rw [Set.ncard_union_eq (Disjoint.mono_right shade_le h.s_right.symm),h.right,shade_ncard]
  have := h.frame.face.few
  omega

theorem confined_active : active c (confinedPencil a c Q s) ⊆ e ∪ shade a Q s := by
  rintro i ⟨Z,hz,hi⟩
  rcases h.outer' ⟨_,hz.1,hi⟩ with hs|he
  · exact Or.inr ((shade_mem ⟨i,hs⟩).mpr (shade_pencil hz hi))
  exact Or.inl he

theorem confined_dim (ht : (both a c P Q s).ncard = 2)
    (hg : (gap (cRead a s (normal Q)) (rRead c s (normal P))).Nonempty) :
    finrank F₃ (confinedPencil a c Q s) = 2 := by
  have hh := dim_map ((retain F₃ (spots (cRead a s (normal Q)))).comp (words c s)) (byRows Q)
  rw [Submodule.map_comp,rows_dim,h.other] at hh
  have hc := h.private_gap ht hg
  unfold cost rRead at hc
  unfold confinedPencil
  omega

theorem confined_atom (hx : X ∈ byRows (normal P)) (he : seen c X = e) :
    X ∈ confinedPencil a c Q s :=
  ⟨rows_sub h.align hx,Splice.discard.mpr fun i _ =>
    by_contra fun hn => Set.disjoint_left.mp h.s_right i.property (he.le hn)⟩

end Stage

/-- A support that is too small to pay for a tangent pencil forces
a second dyad independent of the selected atom. -/
theorem second_dyad (hf : Formula a b c) (hd : finrank F₃ H = 2)
    (ht : (active a H).ncard ≤ 8) (hp : finrank F₃ P = 2)
    (hl : H ≤ byRows P) (hx : X ∈ H) (hr : X.rank = 1) :
    ∃ Z ∈ H, Z.rank = 1 ∧ Apart F₃ X Z := by
  have hh := hf.computes (Set.Subset.refl (active a H))
  have := hh.left_dim
  have := width_le c (active a H)
  obtain ⟨L,hL,hL'⟩ := one_column (leftDirs H) (show finrank F₃ (leftDirs H) ≤ 2 by omega)
  have hn : X ≠ 0 := by rintro rfl;simp at hr
  by_contra! h
  have hy (Y : M F₃) (hY : Y ∈ H) (hrY : Y.rank = 1) : Y ∈ F₃ ∙ X :=
    by_contra fun hm => h _ hY hrY ⟨hn,hm⟩
  have hns : Cost I H 9 := by
    refine nonsecant_cost I hL hp (le_inf (left_min.mp hL') hl) hd ?_
    intro Y hY hrY Z hZ hrZ
    have hY0 : Y ≠ 0 := by rintro rfl;simp at hrY
    have he := Submodule.eq_of_le_of_finrank_eq
      ((span_singleton_le_iff_mem _ _).mpr (hy _ hY hrY))
      (by rw [finrank_span_singleton hY0,finrank_span_singleton hn])
    rw [he]
    exact hy _ hZ hrZ
  have := hns hh
  omega

namespace Stage

variable (h : Stage a b c P Q s d e)
include h

theorem confined_visible (hx : X ∈ byRows (normal P))
    (he : seen c X = e) (hz : Z ∈ confinedPencil a c Q s)
    (hap : Apart F₃ X Z) : words c s Z ≠ 0 := by
  intro hn
  have hl : F₃ ∙ X ⊔ F₃ ∙ Z ≤ byRows Q ⊓ (words c s).ker := by
    refine sup_le ((span_singleton_le_iff_mem _ _).mpr ⟨rows_sub h.align hx,?_⟩)
      ((span_singleton_le_iff_mem _ _).mpr ⟨hz.1,hn⟩)
    refine LinearMap.mem_ker.mpr (funext fun i => ?_)
    exact by_contra fun hi => Set.disjoint_left.mp h.s_right i.property (he.le hi)
  have := finrank_mono hl
  have hh := dim_map (words c s) (byRows Q)
  rw [rows_dim,h.other] at hh
  have hd := h.frame.five'
  unfold rRead at hd
  have := hap.dim
  omega

end Stage

structure PrivateTest (a c : I → M F₃) (Q : Lines F₃) (s : Set I) (Z : M F₃) : Prop where
  member : Z ∈ confinedPencil a c Q s
  rank : Z.rank = 1
  visible : words c s Z ≠ 0

namespace PrivateTest

variable (hz : PrivateTest a c Q s Z)
include hz

omit [Fintype I] in
theorem rows : Z ∈ byRows Q := hz.member.1

omit [Fintype I] in
theorem active : supp (words c s Z) ⊆ absent (cRead a s (normal Q)) :=
  shade_pencil hz.member

omit [Fintype I] in
theorem word : words c s Z ∈ rRead c s Q := ⟨_,hz.rows,rfl⟩

omit [Fintype I] in
theorem apart (hr : X.rank = 1) (hx : Disjoint s (seen c X)) : Apart F₃ X Z := by
  obtain ⟨o,ho⟩ := Function.ne_iff.mp hz.visible
  exact (apart_by_index (X := Z) (Y := X) (a := c) (i := o.val)
    (by rintro rfl;simp at hr) ho (fun hi => Set.disjoint_left.mp hx o.property hi)).symm

variable (h : Stage a b c P Q s d e)
include h

theorem support : seen c Z ⊆ e ∪ shade a Q s := h.confined_active.trans'
  (seen_active c hz.member)

theorem remote : words c s Z ∉ rRead c s (normal P) :=
  (h.frame.isolated hz.word hz.visible hz.active).1

theorem off : Z ∉ byRows (normal P) := fun hb => hz.remote h ⟨Z,hb,rfl⟩

theorem tax : 3 ≤ cost (cRead a s P) (supp (words c s Z)) :=
  le_trans (Nat.le_add_right _ _) (h.frame.private_cost hz.word (hz.remote h) (.refl _))

theorem length : 3 ≤ (s ∩ seen c Z).ncard := by
  rw [← supp_words,Set.ncard_image_of_injective _ Subtype.val_injective]
  exact (hz.tax h).trans (cost_le _ _)

end PrivateTest

namespace Stage

variable (h : Stage a b c P Q s d e)
include h

theorem private_test (ht : (both a c P Q s).ncard = 2)
    (hg : (gap (cRead a s (normal Q)) (rRead c s (normal P))).Nonempty) :
    ∃ Z, PrivateTest a c Q s Z := by
  obtain ⟨X,hx,hr,_,he,_⟩ := h.right_atom
  have hh := (Set.ncard_mono h.confined_active).trans h.shade_size
  obtain ⟨Z,hz,hrz,ha⟩ := second_dyad h.formula.cycle.cycle (h.confined_dim ht hg)
    (by omega) h.other inf_le_left (h.confined_atom hx he) hr
  exact ⟨Z,hz,hrz,h.confined_visible hx he hz ha⟩

end Stage

open High

namespace PrivateTest

variable (hz : PrivateTest a c Q s Z) (h : Stage a b c P Q s d e)
include hz h

theorem union_size : (e ∪ seen c Z).ncard = 3 + (s ∩ seen c Z).ncard := by
  have he : e ∪ seen c Z = e ∪ (s ∩ seen c Z) := by
    refine le_antisymm (Set.union_subset Set.subset_union_left ?_) (Set.union_subset_union_right
      _ Set.inter_subset_right)
    intro i hi
    exact (h.outer' ⟨_,hz.rows,hi⟩).elim (fun hs => Or.inr ⟨hs,hi⟩) Or.inl
  rw [he,Set.ncard_union_eq (Disjoint.mono_right Set.inter_subset_left h.s_right.symm),h.right]

theorem overlap : (s ∩ seen c Z).ncard + (e ∩ seen c Z).ncard = wt c Z := by
  have := Set.ncard_union_add_ncard_inter e (seen c Z)
  rw [hz.union_size h,h.right] at this
  unfold wt
  omega

theorem limit : s ∩ seen c Z ⊆ shade a Q s :=
  fun _ hi => (hz.support h hi.2).resolve_left (Set.disjoint_left.mp h.s_right hi.1)

theorem union_bound : (e ∪ seen c Z).ncard ≤ 7 :=
  (Set.ncard_mono (Set.union_subset Set.subset_union_left (hz.support h))).trans h.shade_size

theorem budget : 15 + wt c Z ≤ 3 * (e ∪ seen c Z).ncard := by
  obtain ⟨X,hx,hr,hw,he,hd⟩ := h.right_atom
  have hf := h.formula.cycle.cycle
  have ha := hz.apart hr (he.symm ▸ hd)
  let B := F₃ ∙ X ⊔ F₃ ∙ Z
  have h₁ : X ∈ B := mem_sup_left (mem_span_singleton_self _)
  have h₂ : Z ∈ B := mem_sup_right (mem_span_singleton_self _)
  have hh := hz.union_bound h
  have ht := h.caps.no_pure hf ha.dim (by rw [← ha.seen_union ha.dim h₁ h₂ c,he];omega) ha h₁ h₂
  obtain ⟨hp,hm⟩ := split_ranks ht h₁ h₂ ha.dim ha hr hz.rank
  have := hf.weight (X + Z)
  have := hf.weight (X - Z)
  have hu := four_weights c X Z
  rw [he] at hu
  omega

theorem options : (wt c Z = 3 ∧ seen c Z ⊆ shade a Q s) ∨
    (wt c Z = 5 ∧ shade a Q s ⊆ seen c Z ∧ (e ∩ seen c Z).ncard = 1) := by
  have hd := h.caps.dyad h.formula.cycle.cycle h.length hz.rank
  have := hz.budget h
  have := hz.union_bound h
  have := hz.union_size h
  have := hz.overlap h
  have := hz.length h
  by_cases hw : wt c Z = 3
  · have hs : seen c Z = s ∩ seen c Z := (Set.eq_of_subset_of_ncard_le Set.inter_subset_right
      (by unfold wt at hw;omega)).symm
    exact Or.inl ⟨hw,hs.symm ▸ hz.limit h⟩
  have he := h.frame.face.few
  have hs : s ∩ seen c Z = shade a Q s :=
    Set.eq_of_subset_of_ncard_le (hz.limit h) (by rw [shade_ncard];omega)
  exact Or.inr ⟨by omega,hs.ge.trans Set.inter_subset_right,by omega⟩

end PrivateTest

end

/-- If a private word omits a common zero, its three independent evaluations
force at least two conditions in the joint space. -/
theorem Frame.miss_cost (h : Frame U V E F) (ht : (same U V).ncard = 2)
    (hx : x ∈ F) (hn : x ≠ 0) (hs : supp x ⊆ absent U) (hi : i ∈ same U V)
    (hm : i ∉ supp x) : 2 ≤ cost (joint U V E F) (absent U) := by
  have hh : (supp x ∩ absent V).ncard < 2 := by
    refine lt_of_lt_of_eq (Set.ncard_lt_ncard ?_) ht
    exact ⟨Set.inter_subset_inter_left _ hs,fun he => hm (he hi).1⟩
  have hl := h.private_cost hx (h.isolated hx hn hs).1 (.refl _)
  have he : supp x ⊆ (supp x ∩ absent V) ∪ gap U V := by
    intro j hj
    by_cases hv : j ∈ spots V
    · exact Or.inr ⟨hs hj,hv⟩
    exact Or.inl ⟨hj,hv⟩
  have hm := (subcost E he).trans (cost_split _ _ _)
  have := cost_le E (supp x ∩ absent V)
  have hf := cost_increase E (show gap U V ⊆ spots V from Set.inter_subset_right)
  have := (cost_mono (show crossed E V ≤ joint U V E F from le_sup_right)
    (gap U V)).trans (subcost _ Set.inter_subset_left)
  omega

section

variable {a b c : I → M F₃} {P Q L : Lines F₃} {X Y Z : M F₃}
    {H G : Family F₃} {d e : Set I} {p q : Lemmata.MatmulRank23.Ternary.V F₃} {o o' : s}

section

open High

def region (a b : I → M F₃) (Q : Lines F₃) (s : Set I) :=
  perp (hull b (s ∩ active a (byCols (normal Q))))

omit [Fintype I] in
theorem region_mem : Y ∈ region a b Q s ↔ Confined a b Q s Y := by
  refine ⟨fun hy i hi he hf => he (mem_perp_hull.mp hy _ ⟨hi,hf⟩),
    fun hy => mem_perp_hull.mpr ?_⟩
  intro i hi
  exact by_contra fun he => hy i hi.1 he hi.2

namespace Stage

variable (h : Stage a b c P Q s d e)
include h

theorem region_bound :
    cost (crossCode a c P Q s) (absent (cRead a s (normal Q))) +
      finrank F₃ (region a b Q s) ≤ (absent (cRead a s (normal Q))).ncard := by
  let T := absent (cRead a s (normal Q))
  let C := crossCode a c P Q s
  have he : (region a b Q s).map (words b s) ≤ mute (ann C) Tᶜ := by
    rintro _ ⟨Y,hy,rfl⟩
    refine ⟨h.lift_space.le ⟨_,rfl⟩,Splice.discard.mpr ?_⟩
    intro o ho
    exact by_contra fun hn => ho (region_mem.mp hy o.val o.property hn ∘
      (hit_read _ _ o).mp)
  have hh := dim_map (words b s) (region a b Q s)
  rw [LinearMap.ker_eq_bot.mpr h.injective,inf_bot_eq,finrank_bot,add_zero] at hh
  rw [← hh]
  exact (Nat.add_le_add_left (finrank_mono he) _).trans (local_ann C T).le

theorem region_miss (hz : PrivateTest a c Q s Z)
    (ht : (both a c P Q s).ncard = 2)
    (ho : o ∈ both a c P Q s) (hn : o.val ∉ seen c Z) :
    finrank F₃ (region a b Q s) ≤ 2 := by
  have hh : 2 ≤ cost (crossCode a c P Q s) (absent (cRead a s (normal Q))) :=
    h.frame.miss_cost ht hz.word hz.visible hz.active ho hn
  have := h.frame.face.few
  have := h.region_bound
  omega

theorem region_support (hl : finrank F₃ (region a b Q s) ≤ 2) :
    (s ∩ active b (region a b Q s)).ncard ≤ 2 := by
  obtain ⟨i,hi,j,hj,hij⟩ := (Set.one_lt_ncard (by toFinite_tac)).mp h.at_least_two
  obtain ⟨Y,hy⟩ := h.spot hi
  obtain ⟨Z,hz⟩ := h.spot hj
  have ha := hy.apart hz hij
  have hm := region_mem.mpr hy.confined
  have hn := region_mem.mpr hz.confined
  have hh := finrank_mono (sup_le ((span_singleton_le_iff_mem _ _).mpr hm)
    ((span_singleton_le_iff_mem _ _).mpr hn))
  have he : finrank F₃ (region a b Q s) = 2 := le_antisymm hl (ha.dim.ge.trans hh)
  have hc : s ∩ active b (region a b Q s) ⊆ {i.val,j.val} := by
    rw [← ha.seen_union he hm hn b]
    rintro k ⟨hk,hy'|hz'⟩
    · exact Or.inl (hy.active.2 _ hk hy')
    exact Or.inr (hz.active.2 _ hk hz')
  exact (Set.ncard_mono hc).trans (Set.ncard_pair (fun hh => hij (Subtype.ext hh))).le

theorem region_fix :
    region a b Q s = perp (hull b (dᶜ ∩ active a (byCols (normal Q)))) := by
  have he : s ∩ active a (byCols (normal Q)) = dᶜ ∩ active a (byCols (normal Q)) := by
    refine le_antisymm (Set.inter_subset_inter_left _ (fun i hi =>
      Set.disjoint_left.mp h.s_left hi)) ?_
    rintro i ⟨hi,X,hx,hX⟩
    exact ⟨(h.outer ⟨X,cols_sub h.dual.align hx,hX⟩).resolve_right hi,_,hx,hX⟩
  rw [region,he]

theorem region_outer : 2 ≤ (e ∩ active b (region a b Q s)).ncard := by
  obtain ⟨i,hi,j,hj,hij⟩ := (Set.one_lt_ncard (by toFinite_tac)).mp h.at_least_two
  obtain ⟨Y,hy⟩ := h.spot hi
  obtain ⟨Z,hz⟩ := h.spot hj
  obtain ⟨u,hu⟩ := (h.hits hy).2
  obtain ⟨v,hv⟩ := (h.hits hz).2
  refine (Set.one_lt_ncard (by toFinite_tac)).mpr ⟨u,⟨hu.1,_,region_mem.mpr hy.confined,hu.2⟩,
    v,⟨hv.1,_,region_mem.mpr hz.confined,hv.2⟩,?_⟩
  have hd := h.swap.distinct_spots hy.swap hz.swap hij
  rw [part_symm,part_symm] at hd
  exact fun he => Set.disjoint_left.mp hd hu (he.symm ▸ hv)

theorem change (hz : Z.rank = 1) (hw : wt c Z = 3) (hd : Disjoint d (seen c Z)) :
    Stage a b c (normal (rPart Z)) Q (d ∪ seen c Z)ᶜ d (seen c Z) := by
  obtain ⟨X,hx,hr,hv,he,_⟩ := h.exact_atom
  have hq : cPart X = normal Q := Submodule.eq_of_le_of_finrank_eq
    (cPart_le.mpr hx) ((cPart_dim _).trans (hr.trans (normal_line h.other).symm))
  have hh := stage h.caps h.length h.formula hr hv hz hw (by rwa [he])
  rwa [hq,normal_normal,he] at hh

end Stage

namespace PrivateTest

variable (hz : PrivateTest a c Q s Z) (h : Stage a b c P Q s d e)
include hz h

theorem meets_both (ht : (both a c P Q s).ncard = 2)
    (ho : o ∈ both a c P Q s) : o.val ∈ seen c Z := by
  rcases hz.options h with ⟨hw,hs⟩|⟨_,hs,_⟩
  · by_contra hn
    obtain ⟨Y,hy⟩ := h.spot ho
    have hl := h.region_miss hz ht ho hn
    have he := hs.trans shade_le
    have g := h.change hz.rank hw (Disjoint.mono_right he h.s_left.symm)
    have hq := g.region_fix.trans h.region_fix.symm
    have hh := g.region_support (by rw [hq];exact hl)
    rw [hq] at hh
    have hm : insert o.val (e ∩ Lemmata.MatmulRank23.Ternary.active b (region a b Q s)) ⊆
        (d ∪ seen c Z)ᶜ ∩ Lemmata.MatmulRank23.Ternary.active b (region a b Q s) := by
      rintro i (rfl | hi)
      · exact ⟨fun ha => ha.elim (Set.disjoint_left.mp h.s_left o.property) hn,
          _,region_mem.mpr hy.confined,hy.active.1⟩
      exact ⟨fun ha => ha.elim (Set.disjoint_left.mp h.turns.symm hi.1)
          (fun ht => Set.disjoint_left.mp h.s_right (he ht) hi.1),hi.2⟩
    have hh' := (Set.ncard_mono hm).trans hh
    rw [Set.ncard_insert_of_notMem (fun hi => Set.disjoint_left.mp h.s_right o.property hi.1)] at hh'
    have := h.region_outer
    omega
  exact hs ((shade_mem o).mpr ho.1)

end PrivateTest

end

theorem row_summand (ha : Disjoint P Q) (hx : X ∈ byCols P)
    (hy : Y ∈ byCols Q) (hh : X + Y ∈ byRows L) : Y ∈ byRows L := by
  refine mem_rows.mpr fun i => ?_
  rw [← normal_normal L]
  refine normal_mem.mpr fun p hp => ?_
  have he : (X + Y) *ᵥ p = 0 := funext fun j =>
    (dotProduct_comm _ _).trans (normal_mem.mp hp _ (mem_rows.mp hh j))
  rw [add_mulVec,add_eq_zero_iff_neg_eq] at he
  have hx' : X *ᵥ p ∈ P := cPart_le.mpr hx ⟨_,rfl⟩
  have hy' : Y *ᵥ p ∈ Q := cPart_le.mpr hy ⟨_,rfl⟩
  exact congrFun (Submodule.disjoint_def.mp ha _ (he ▸ neg_mem hx') hy') i

theorem two_lines (hp : finrank F₃ P = 1) (hq : finrank F₃ Q = 1)
    (hx : X ∈ Lemmata.MatmulRank23.Ternary.rectangle P Q)
    (hy : Y ∈ Lemmata.MatmulRank23.Ternary.rectangle P Q) (ha : Apart F₃ X Y) : False := by
  have hX := pure_cols hp le_rfl _ hx.1 ha.1
  have hY := pure_cols hp le_rfl _ hy.1 ha.ne
  obtain ⟨u,v,hu,hv,rfl⟩ := as_dy hX
  obtain ⟨w,z,hw,hz,rfl⟩ := as_dy hY
  obtain ⟨r,rfl⟩ := direction_multiple hp ((dy_cols_iff hv).mp hx.1) hu ((dy_cols_iff hz).mp hy.1)
  obtain ⟨t,rfl⟩ := direction_multiple hq ((dy_rows_iff hu).mp hx.2) hv ((dy_rows_iff hw).mp hy.2)
  apply ha.2
  exact mem_span_singleton.mpr ⟨r*t,by
    ext i j
    simp [dy]
    ring⟩

section

open High

namespace PrivateTest

variable (hz : PrivateTest a c Q s Z) (h : Stage a b c P Q s d e)
include hz h

theorem atom_columns (hr : X.rank = 1) (he : seen c X = e) :
    Disjoint (cPart Z) (cPart X) := by
  refine apart_lines ((cPart_dim _).trans hz.rank) ((cPart_dim _).trans hr) ?_
  intro hh
  have ha := hz.apart hr (he.symm ▸ h.s_right)
  have hl : F₃ ∙ X ⊔ F₃ ∙ Z ≤ byCols (cPart X) :=
    sup_le ((span_singleton_le_iff_mem _ _).mpr (columns _))
      ((span_singleton_le_iff_mem _ _).mpr (hh ▸ columns Z))
  have hm := (h.caps.pencil h.formula.cycle.cycle ((cPart_dim _).trans hr) hl ha.dim.ge
    (ha.seen_union ha.dim (mem_sup_left (mem_span_singleton_self _))
      (mem_sup_right (mem_span_singleton_self _)) c).symm).1
  rw [he] at hm
  have := hz.union_bound h
  omega

omit hz in
theorem atom_label (hr : X.rank = 1) (he : seen c X = e) (hi : i ∈ e) :
    b i ∈ byCols (cPart X) := by
  have hw : wt c X = 3 * X.rank := by rw [wt,he,h.right,hr]
  rw [← h.formula.cycle.cycle.left_at_min hw,he]
  exact mem_hull _ hi

theorem five_span (hw : wt c Z = 5) (hi : i ∈ e ∩ seen c Z) :
    hull b (seen c Z) = byCols (cPart Z) ⊔ F₃ ∙ b i := by
  obtain ⟨X,_,hr,_,he,_⟩ := h.right_atom
  have hn : b i ∉ byCols (cPart Z) := by
    intro hy
    exact h.formula.cycle.live22 h.length i
      (Submodule.disjoint_def.mp (apart_columns (hz.atom_columns h hr he)) _
        hy (atom_label h hr he hi.1))
  have hh := h.formula.cycle.cycle.five_width h.length hz.rank hw
  refine (Submodule.eq_of_le_of_finrank_eq (sup_le
    (h.formula.cycle.cycle.gives (Set.Subset.refl _)).left_space
    ((span_singleton_le_iff_mem _ _).mpr (mem_hull _ hi.2))) ?_).symm
  rw [dim_extend hn,cols_dim,cPart_dim,hz.rank]
  exact hh.2.symm

theorem exclude_first : Disjoint d (seen c Z) := by
  refine Disjoint.mono_right (hz.support h) (Set.disjoint_union_right.mpr ⟨h.turns,?_⟩)
  exact Disjoint.mono_right shade_le h.s_left.symm

theorem full : ∃ L, hull b (seen c Z) ≤ byCols L ∧ ∀ i ∈ d, b i ∉ byCols L := by
  rcases hz.options h with ⟨hw,_⟩|⟨hw,_,hs⟩
  · have hh := h.formula.cycle.cycle.left_at_min (X := Z) (by rw [hw,hz.rank])
    refine ⟨cPart Z,hh.le,fun i hi hY => ?_⟩
    have hl : hull b (insert i (seen c Z)) ≤ byCols (cPart Z) := by
      refine hull_le.mpr ?_
      rintro j (rfl|hj)
      · exact hY
      exact hh.le (mem_hull _ hj)
    have ht := Residual.col_cap h.formula.cycle h.length
      ((cPart_dim _).trans hz.rank) hl
    rw [Set.ncard_insert_of_notMem (Set.disjoint_left.mp (hz.exclude_first h) hi)] at ht
    unfold wt at hw
    omega
  obtain ⟨X,_,hr,_,he,_⟩ := h.right_atom
  have hp : finrank F₃ (cPart Z ⊔ cPart X : Lines F₃) = 2 := by
    have := finrank_sup_add_finrank_inf_eq (cPart Z) (cPart X)
    rwa [disjoint_iff.mp (hz.atom_columns h hr he),finrank_bot,add_zero,cPart_dim,
      cPart_dim,hz.rank,hr] at this
  obtain ⟨i,hi⟩ := Set.nonempty_of_ncard_ne_zero (show (e ∩ seen c Z).ncard ≠ 0 by omega)
  let L : Lines F₃ := cPart Z ⊔ cPart X
  have hb : ∀ j ∈ e, b j ∈ byCols L := fun j hj =>
    cols_sub le_sup_right (atom_label h hr he hj)
  have hl : hull b (seen c Z) ≤ byCols L := by
    rw [hz.five_span h hw hi]
    exact sup_le (cols_sub le_sup_left) ((span_singleton_le_iff_mem _ _).mpr (hb _ hi.1))
  refine ⟨L,hl,fun j hj hY => ?_⟩
  have hh : hull b (insert j (e ∪ seen c Z)) ≤ byCols L := by
    refine hull_le.mpr ?_
    rintro k (rfl|he|hk)
    · exact hY
    · exact hb _ he
    exact hl (mem_hull _ hk)
  have ht := h.caps.physical' h.formula.cycle hp hh
  have hd := Set.disjoint_union_right.mpr ⟨h.turns,hz.exclude_first h⟩
  rw [Set.ncard_insert_of_notMem (Set.disjoint_left.mp hd hj)] at ht
  have := h.right
  have := Set.ncard_union_add_ncard_inter e (seen c Z)
  unfold wt at hw
  omega

theorem projected (hi : i ∈ seen c Z) (hl : b i ∈ byRows L)
    (hd : ∀ j ∈ e, b j ∉ byRows L) : b i ∈ byCols (cPart Z) := by
  have hh := mem_hull b hi
  rcases hz.options h with ⟨hw,_⟩|⟨hw,_,hs⟩
  · rw [← h.formula.cycle.cycle.left_at_min (X := Z) (by rw [hw,hz.rank])]
    exact hh
  obtain ⟨X,_,hr,_,he,_⟩ := h.right_atom
  obtain ⟨j,hj⟩ := Set.nonempty_of_ncard_ne_zero (show (e ∩ seen c Z).ncard ≠ 0 by omega)
  rw [hz.five_span h hw hj] at hh
  obtain ⟨Y,hy,T,hT,ht⟩ := mem_sup.mp hh
  obtain ⟨r,rfl⟩ := mem_span_singleton.mp hT
  have h₁ := row_summand (hz.atom_columns h hr he) hy
    (smul_mem _ r (atom_label h hr he hj.1)) (ht.symm ▸ hl)
  have he : r = 0 := by_contra fun hn => hd j hj.1 ((Submodule.smul_mem_iff _ hn).mp h₁)
  rw [he,zero_smul,add_zero] at ht
  exact ht ▸ hy

theorem shared (hX : PrivateTest (flipList c) (flipList a) P s X)
    (ht : (both a c P Q s).ncard = 2)
    (ho : o ∈ both a c P Q s) : b o ∈ byCols (cPart Z) := by
  obtain ⟨L,hL,hL'⟩ := hX.full h.swap
  have ht' : (both (flipList c) (flipList a) Q P s).ncard = 2 := by rw [turn_both,ht]
  have hi := hX.meets_both h.swap ht' (o := o) (by rw [turn_both];exact ho)
  refine hz.projected h (L := L) (hz.meets_both h ht ho) ?_ ?_
  · rw [← turn_cols,turn_mem]
    exact hL (mem_hull _ hi)
  intro j hj
  rw [← turn_cols,turn_mem]
  exact hL' j hj

end PrivateTest

namespace Stage

variable (h : Stage a b c P Q s d e)
include h

theorem different_labels (_ho : o ∈ both a c P Q s) (ho' : o' ∈ both a c P Q s)
    (hne : o ≠ o') : Apart F₃ (b o) (b o') := by
  obtain ⟨Y,hy⟩ := h.spot ho'
  refine ⟨h.formula.cycle.live22 h.length _,?_⟩
  intro hh
  obtain ⟨r,hr⟩ := mem_span_singleton.mp hh
  have hn : trace (b o * Y) = 0 := by
    exact by_contra fun hm => hne (Subtype.ext (hy.active.2 _ o.property hm))
  exact hy.active.1 (by rw [← hr,smul_mul_assoc,trace_smul,hn,smul_zero])

theorem one_side (ht : (both a c P Q s).ncard = 2)
    (hg : (gap (cRead a s (normal Q)) (rRead c s (normal P))).Nonempty) :
    ¬ (gap (rRead c s (normal P)) (cRead a s (normal Q))).Nonempty := by
  intro hg'
  obtain ⟨Z,hz⟩ := h.private_test ht hg
  have ht' : (both (flipList c) (flipList a) Q P s).ncard = 2 := by rw [turn_both,ht]
  obtain ⟨X,hx⟩ := h.swap.private_test ht' (by rwa [reverse_cols,reverse_rows])
  have he (o : s) (ho : o ∈ both a c P Q s) :
      b o ∈ Lemmata.MatmulRank23.Ternary.rectangle (cPart Z) (cPart X) := by
    refine ⟨hz.shared h hx ht ho,?_⟩
    change b o ∈ byRows (cPart X)
    rw [← turn_cols,turn_mem]
    exact hx.shared h.swap hz ht' (o := o) (by rwa [turn_both])
  obtain ⟨i,hi,j,hj,hij⟩ := (Set.one_lt_ncard (by toFinite_tac)).mp h.at_least_two
  exact two_lines ((cPart_dim _).trans hz.rank) ((cPart_dim _).trans hx.rank)
    (he _ hi) (he _ hj) (h.different_labels hi hj hij)

end Stage

end

/-- The active positions of the neutral plane, independent of the second atom. -/
def commonCore (a : I → M F₃) (Q : Lines F₃) (d : Set I) :=
  dᶜ ∩ active a (byCols (normal Q))

abbrev holes (a c : I → M F₃) (P Q : Lines F₃) (s : Set I) :=
  gap (cRead a s (normal Q)) (rRead c s (normal P))

abbrev halfCode (a c : I → M F₃) (Q : Lines F₃) (s : Set I) :=
  crossed (cRead a s (normal Q)) (rRead c s Q)

structure OneExtra (a b c : I → M F₃) (P Q : Lines F₃) (s d e : Set I) : Prop
    extends Stage a b c P Q s d e where
  two : (both a c P Q s).ncard = 2
  three : (absent (cRead a s (normal Q))).ncard = 3

namespace Stage

variable (h : Stage a b c P Q s d e)
include h

theorem core_eq : commonCore a Q d = Subtype.val '' spots (cRead a s (normal Q)) := by
  rw [cRead,spots_read]
  refine le_antisymm ?_ (Set.inter_subset_inter_left _ (fun i hi =>
    Set.disjoint_left.mp h.s_left hi))
  rintro i ⟨hi,X,hx,hX⟩
  exact ⟨(h.outer ⟨X,cols_sub h.dual.align hx,hX⟩).resolve_right hi,_,hx,hX⟩

theorem core_subset : commonCore a Q d ⊆ s := by
  rw [h.core_eq,cRead,spots_read]
  exact Set.inter_subset_left

theorem core_mem (o : s) : o.val ∈ commonCore a Q d ↔ o ∈ spots (cRead a s (normal Q)) := by
  rw [h.core_eq]
  exact Set.ext_iff.mp (Set.preimage_image_eq _ Subtype.val_injective) o

theorem core_union : commonCore a Q d ∪ shade a Q s = s := by
  rw [h.core_eq,shade,absent,← Set.image_union,Set.union_compl_self,Set.image_univ,
    Subtype.range_val]

theorem core_disjoint : Disjoint (commonCore a Q d) (shade a Q s) := by
  refine Set.disjoint_left.mpr ?_
  rintro i hi ⟨o,ho,rfl⟩
  exact ho ((h.core_mem _).mp hi)

theorem region_lower : 2 ≤ finrank F₃ (region a b Q s) := by
  obtain ⟨i,hi,j,hj,hij⟩ := (Set.one_lt_ncard (by toFinite_tac)).mp h.at_least_two
  obtain ⟨Y,hy⟩ := h.spot hi
  obtain ⟨Z,hz⟩ := h.spot hj
  rw [← (hy.apart hz hij).dim]
  exact finrank_mono (sup_le ((span_singleton_le_iff_mem _ _).mpr (region_mem.mpr hy.confined))
    ((span_singleton_le_iff_mem _ _).mpr (region_mem.mpr hz.confined)))

theorem both_le_two (hl : finrank F₃ (region a b Q s) ≤ 2) : (both a c P Q s).ncard = 2 := by
  refine le_antisymm (le_trans ?_ (h.region_support hl)) h.at_least_two
  rw [← Set.ncard_image_of_injective (both a c P Q s) Subtype.val_injective]
  refine Set.ncard_mono ?_
  rintro _ ⟨o,ho,rfl⟩
  obtain ⟨Y,hy⟩ := h.spot ho
  exact ⟨o.property,_,region_mem.mpr hy.confined,hy.active.1⟩

end Stage

open High

namespace OneExtra

variable (h : OneExtra a b c P Q s d e)
include h

theorem gap_size : (holes a c P Q s).ncard = 1 := by
  have hh : (holes a c P Q s).ncard + (both a c P Q s).ncard = 3 :=
    (gap_card _ _).trans h.three
  rw [h.two] at hh
  omega

theorem has : (holes a c P Q s).Nonempty :=
  Set.nonempty_of_ncard_ne_zero (by rw [h.gap_size];decide)

theorem live : spots (cRead a s (normal Q)) ⊆ spots (rRead c s (normal P)) :=
  fun i hi => by_contra fun hp => h.one_side h.two h.has ⟨i,hp,hi⟩

theorem region_dim : finrank F₃ (region a b Q s) = 2 := by
  obtain ⟨i,hi⟩ := h.has
  have hp := cost_pos (show i ∈ absent (cRead a s (normal Q)) from hi.1)
    (show Hit (crossCode a c P Q s) i by
      obtain ⟨x,hx,hx'⟩ := h.frame.face.full i
      obtain ⟨y,hy,hy'⟩ := hi.2
      exact ⟨_,mem_sup_right (crossing hx hy),mul_ne_zero hx' hy'⟩)
  have := h.region_bound
  have := h.three
  have := h.region_lower
  omega

theorem span_size : (commonCore a Q d).ncard = 13 := by
  have ht := Set.ncard_union_eq h.core_disjoint
  rw [h.core_union,h.size,shade_ncard,h.three] at ht
  omega

theorem priv : cost (rRead c s Q) (spots (cRead a s (normal Q))) = 4 :=
  h.private_gap h.two h.has

theorem six : finrank F₃ (halfCode a c Q s) = 6 := by
  have h₁ : 5 ≤ finrank F₃ (halfCode a c Q s) := h.frame.five_left
  have h₂ : finrank F₃ (halfCode a c Q s) + 1 ≤ 7 := (h.frame.extra h.has).trans h.frame.seven
  by_contra hn
  have hl : Locked (cRead a s (normal Q)) (rRead c s (normal P))
      (cRead a s P) (rRead c s Q) := ⟨h.frame,h.priv,by change finrank F₃ (halfCode a c Q s) = 5;omega⟩
  have hh := hl.four h.two.le
  rw [h.three] at hh
  contradiction

theorem cost_three :
    cost (cRead a s P) (absent (cRead a s (normal Q))) = 3 :=
  le_antisymm ((cost_le _ _).trans h.three.le) (h.frame.alt_private h.priv.le).1

theorem new_atom (hz : PrivateTest a c Q s Z) :
    wt c Z = 3 ∧ seen c Z = shade a Q s := by
  have ht := hz.union_size h.toStage
  have hm := hz.length h.toStage
  have hk := Set.ncard_mono (hz.limit h.toStage)
  rw [shade_ncard,h.three] at hk
  have hb := hz.budget h.toStage
  have hw : wt c Z = 3 := by
    rcases hz.options h.toStage with ⟨hw,_⟩|⟨hw,_⟩ <;> omega
  have hl := (hz.options h.toStage).resolve_right (by rintro ⟨he,_⟩;omega)
  exact ⟨hw,Set.eq_of_subset_of_ncard_le hl.2 (by rw [shade_ncard,h.three];exact hw.ge)⟩

theorem exchange : ∃ (L : Lines F₃) (t : Set I),
    OneExtra a b c L Q t d (shade a Q s) ∧ normal P ⊔ normal L = Q := by
  obtain ⟨Z,hz⟩ := h.private_test h.two h.has
  obtain ⟨hw,he⟩ := h.new_atom hz
  have g := h.change hz.rank hw (hz.exclude_first h.toStage)
  rw [he] at g
  have ht := g.both_le_two (by rw [g.region_fix,← h.region_fix,h.region_dim])
  have hm := Set.ncard_union_eq g.core_disjoint
  rw [g.core_union,g.size,h.span_size,shade_ncard] at hm
  refine ⟨_,_,⟨g,ht,by omega⟩,?_⟩
  rw [normal_normal]
  have hr := rPart_le.mpr hz.rows
  have hn : normal P ≠ rPart Z := fun he => hz.off h.toStage (rPart_le.mp he.ge)
  have he' := finrank_sup_add_finrank_inf_eq (normal P) (rPart Z)
  have hd := apart_lines (normal_line h.plane) ((rPart_dim _).trans hz.rank) hn
  rw [disjoint_iff.mp hd,finrank_bot,add_zero,normal_line h.plane,rPart_dim,hz.rank] at he'
  exact Submodule.eq_of_le_of_finrank_eq (sup_le h.align hr) (he'.trans h.other.symm)

theorem exchange_shade (g : OneExtra a b c L Q t d (shade a Q s)) : shade a Q t = e := by
  refine Set.eq_of_subset_of_ncard_le ?_ (by rw [h.right,shade_ncard,g.three])
  intro i hi
  have hi' := shade_le hi
  rcases h.casing i with hs | hd | he
  · rcases (h.core_union.ge hs) with hx|hx
    · exact (Set.disjoint_left.mp g.core_disjoint hx hi).elim
    exact (Set.disjoint_left.mp g.s_right hi' hx).elim
  · exact (Set.disjoint_left.mp g.s_left hi' hd).elim
  exact he

end OneExtra

end

/-- The pullback of a position set from the full list. -/
def patch (s t : Set I) := (Subtype.val : s → I) ⁻¹' t

omit [Fintype I] in
theorem patch_image (ht : t ⊆ s) : Subtype.val '' patch s t = t :=
  Set.image_preimage_eq_of_subset (by rw [Subtype.range_val];exact ht)

omit [Fintype I] in
theorem patch_ncard (ht : t ⊆ s) : (patch s t).ncard = t.ncard := by
  rw [← Set.ncard_image_of_injective (patch s t) Subtype.val_injective,patch_image ht]

def clip (K : Type) [Field K] (ht : t ⊆ s) : (s → K) →ₗ[K] (t → K) where
  toFun x i := x ⟨i.val,ht i.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem clip_cost (ht : t ⊆ s) (A : Space K s) :
    cost A (patch s t) = finrank K (A.map (clip K ht)) := by
  have he : (clip K ht).ker = (retain K (patch s t)).ker := by
    ext x
    refine ⟨fun hx => Splice.discard.mpr ?_,fun hx => LinearMap.mem_ker.mpr ?_⟩
    · exact fun i hi => congrFun (LinearMap.mem_ker.mp hx) ⟨i.val,hi⟩
    exact funext fun i => Splice.discard.mp hx _ i.property
  have hh := dim_map (clip K ht) A
  rw [he] at hh
  have := cost_pay A (patch s t)
  omega

omit [Fintype I] in
theorem clip_cross (ht : t ⊆ s) (A B : Space K s) :
    (crossed A B).map (clip K ht) = crossed (A.map (clip K ht)) (B.map (clip K ht)) := by
  refine le_antisymm (Submodule.map_le_iff_le_comap.mpr (cross_le.mpr ?_)) (cross_le.mpr ?_)
  · intro x hx y hy
    exact crossing (show clip K ht x ∈ A.map (clip K ht) from ⟨_,hx,rfl⟩)
      (show clip K ht y ∈ B.map (clip K ht) from ⟨_,hy,rfl⟩)
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  exact ⟨_,crossing hx hy,rfl⟩

omit [Fintype I] in
theorem clip_read (ht : t ⊆ s) (a : I → M K) (H : Family K) :
    (H.map (words a s)).map (clip K ht) = H.map (words a t) := by
  rw [← Submodule.map_comp]
  rfl

omit [Fintype I] in
theorem clip_cols (ht : t ⊆ s) (a : I → M K) (P : Lines K) :
    (cRead a s P).map (clip K ht) = cRead a t P := clip_read _ _ _

omit [Fintype I] in
theorem clip_rows (ht : t ⊆ s) (a : I → M K) (P : Lines K) :
    (rRead a s P).map (clip K ht) = rRead a t P := clip_read _ _ _

section

variable {U V E F A B C D S R : Space F₃ I} {x y z w u v : I → F₃}

/-- The neutral product on the first side reaches rank six. -/
structure SixBand (U V E F : Space F₃ I) : Prop extends Frame U V E F where
  double : (same U V).ncard = 2
  fee : cost F (spots U) = 4
  six : finrank F₃ (crossed U F) = 6
  live : spots U ⊆ spots V

abbrev blade (U V E : Space F₃ I) := mute E (gap U V)

abbrev shield (U V E F : Space F₃ I) :=
  crossed (blade U V E) F ⊔ joint U V E F

namespace SixBand

section

variable (h : SixBand U V E F)
include h

theorem exact : finrank F₃ (joint U V E F) = 7 := h.seven_eq h.double.ge

theorem free (t : Set I) : t.ncard ≤ cost (crossed E F) t := by
  have := h.lower t
  have := h.exact
  omega

theorem gap_size : 1 ≤ (gap U V).ncard ∧ (gap U V).ncard ≤ 2 := by
  have := (h.alt_private h.fee.le).2
  have := gap_card U V
  have := h.double
  have := h.face.few
  omega

theorem more : (gap U V).Nonempty := Set.nonempty_of_ncard_ne_zero
  (by have := h.gap_size.1;omega)

theorem one : cost (joint U V E F) (gap U V) ≤ 1 := by
  have hn : cost (crossed U F) (gap U V) = 0 := cost_void _ _ Set.inter_subset_left
  have := cost_gap (show crossed U F ≤ joint U V E F from le_sup_left) (gap U V)
  have := h.six
  have := h.exact
  omega

theorem cost_e : cost E (gap U V) = 1 := by
  obtain ⟨p,hp⟩ := h.more
  exact le_antisymm ((cost_increase E (show gap U V ⊆ spots V from Set.inter_subset_right)).trans
    ((cost_mono le_sup_right _).trans h.one)) (cost_pos hp (h.face.full p))

theorem cost_v : cost V (gap U V) = 1 := by
  obtain ⟨p,hp⟩ := h.more
  refine le_antisymm ?_ (cost_pos hp hp.2)
  have he := cost_increase V (show gap U V ⊆ spots E from fun i _ => h.face.full i)
  rw [cross_comm] at he
  exact he.trans ((cost_mono le_sup_right _).trans h.one)

theorem low : U ≤ blade U V E :=
  fun _ hx => ⟨h.left hx,Splice.discard.mpr fun _ hp => abs_zero hp.1 hx⟩

theorem high : finrank F₃ (blade U V E) = 4 := by
  have := cost_pay E (gap U V)
  have := h.cost_e
  have := h.five
  unfold blade mute
  omega

end

variable (h : SixBand U V E F) (q : Quartet U) {i j k l : Fin 4}
include h

theorem deposit : mute (joint U V E F) (gap U V) ≤ crossed U F := by
  apply full_drop le_sup_left
  rw [h.exact,h.six,show cost (crossed U F) (gap U V) = 0 from cost_void _ _ Set.inter_subset_left]
  have := cost_increase E (show gap U V ⊆ spots V from Set.inter_subset_right)
  have := cost_mono (show crossed E V ≤ joint U V E F from le_sup_right) (gap U V)
  have := h.cost_e
  omega

theorem cross : crossed (blade U V E) V ≤ crossed U F := by
  refine cross_le.mpr ?_
  intro x hx y hy
  exact h.deposit ⟨mem_sup_right (crossing hx.1 hy),Splice.discard.mpr fun _ hi =>
    mul_eq_zero_of_left (muted hx hi) _⟩

theorem shield_dim : 13 ≤ finrank F₃ (shield U V E F) := by
  have hh := h.lower_left h.low (show blade U V E ≤ E from inf_le_left)
  rw [h.high,h.exact] at hh
  exact hh

theorem shield_cost (t : Set I) :
    cost (shield U V E F) t ≤ cost (crossed (blade U V E) F) t + 1 := by
  let R := crossed (blade U V E) F
  have he := finrank_mono (show crossed U F ≤ R ⊓ joint U V E F from
    le_inf (cross_mono h.low le_rfl) le_sup_left)
  have := finrank_sup_add_finrank_inf_eq R (joint U V E F)
  have := cost_gap (show R ≤ R ⊔ joint U V E F from le_sup_left) t
  have := h.six
  have := h.exact
  change cost (R ⊔ joint U V E F) t ≤ cost R t + 1
  omega

theorem shield_gap (t : Set I) :
    cost (shield U V E F) (t ∪ gap U V) ≤ cost (crossed (blade U V E) F) t + 1 := by
  have hn : cost (crossed (blade U V E) F) (gap U V) = 0 := by
    refine cost_void _ _ ?_
    rintro p hp ⟨x,hx,hx'⟩
    exact hx' (muted hx hp)
  have := cost_split (crossed (blade U V E) F) t (gap U V)
  have := h.shield_cost (t ∪ gap U V)
  omega

theorem joint_cost (hu : cost U t ≤ 1) : cost (joint U V E F) t ≤ cost F t + 1 := by
  have := cost_gap (show crossed U F ≤ joint U V E F from le_sup_left) t
  have := h.six
  have := h.exact
  have := cost_compressed hu F
  omega

theorem cheap (hu : cost U t ≤ 1) (ht : t ⊆ spots U) : cost F t ≤ 3 := by
  have := h.price_limit ht hu
  have := h.six
  have := h.fee
  omega

theorem expensive (hx : x ∈ U) (hn : x ≠ 0) (hg : 3 ≤ cost F (band U x)) :
    cost F (supp x) = 3 ∧ (supp x).ncard = 8 ∧
      (band U x).ncard + (absent U).ncard = 8 := by
  have := band_sum F hx
  have := h.band_cost hx hn
  have := h.fee
  have := h.six
  have := h.back.big (supp x) (by omega)
  have := (h.face.weight x hx hn).1
  have := zeros_card x
  have := h.size
  rw [band_card hx]
  omega

theorem private_rank (hx : x ∈ U) (hx0 : x ≠ 0) (hg : 3 ≤ cost F (band U x)) :
    7 ≤ cost E (band U x) + (absent U).ncard :=
  h.band_private hx hx0 h.fee ((h.expensive hx hx0 hg).1)

theorem large_cost (h₃ : (absent U).ncard = 3) (hu : cost U t ≤ 1) (ht : t ⊆ spots U)
    (h₅ : t.ncard = 5) (hg : 3 ≤ cost F t) : 4 ≤ cost E t := by
  obtain ⟨x,hx,hx0,hx'⟩ := annihilating_word h.two hu
  have hh : t ⊆ band U x := fun _ hi => ⟨ht hi,hx' hi⟩
  have he := h.line_size (show band U x ⊆ spots U from Set.sdiff_subset) (one_band h.two hx hx0)
  rw [Set.eq_of_subset_of_ncard_le hh (by omega)]
  have := h.private_rank hx hx0 (hg.trans (subcost _ hh))
  omega

end SixBand

end

section

variable {a b c : I → M F₃} {P Q L : Lines F₃} {X Y Z : M F₃}
    {H G : Family F₃} {d e : Set I} {p q : Lemmata.MatmulRank23.Ternary.V F₃} {o o' : s}

open High

namespace OneExtra

variable (h : OneExtra a b c P Q s d e)
include h

theorem bands : SixBand (cRead a s (normal Q)) (rRead c s (normal P))
    (cRead a s P) (rRead c s Q) := ⟨h.frame,h.two,h.priv,h.six,h.live⟩

theorem on_patch (hr : r ⊆ commonCore a Q d) :
    patch s r ⊆ spots (cRead a s (normal Q)) :=
  fun i hi => (h.core_mem i).mp (hr hi)

theorem live_local (hr : r ⊆ commonCore a Q d) (i : r) :
    Hit (rRead c r (normal P)) i :=
  (hit_read _ _ _).mpr ((hit_read _ _ (⟨i.val,h.core_subset (hr i.property)⟩ : s)).mp (h.live
    (h.on_patch hr (show (⟨i.val,h.core_subset (hr i.property)⟩ : s) ∈ patch s r from i.property))))

omit h [Fintype I] in
theorem live_first (hr : r ⊆ commonCore a Q d) (i : r) :
    Hit (cRead a r (normal Q)) i := (hit_read _ _ _).mpr (hr i.property).2

theorem choose_group : ∃ r ⊆ commonCore a Q d, 4 ≤ r.ncard ∧
    finrank F₃ (cRead a r (normal Q)) ≤ 1 ∧
    finrank F₃ (rRead c r Q) ≤ 3 ∧ (3 ≤ finrank F₃ (rRead c r Q) → r.ncard = 5) ∧ r.ncard ≤ 5 := by
  let U := cRead a s (normal Q)
  let F := rRead c s Q
  obtain ⟨q⟩ := quartet h.frame.two
  have ho : (spots U).ncard = 13 := by
    have := h.span_size
    rw [h.core_eq,Set.ncard_image_of_injective _ Subtype.val_injective] at this
    exact this
  obtain ⟨i,hi⟩ : ∃ i : Fin 4, 4 ≤ (q.set i).ncard := by
    by_contra! hh
    have := q.total.trans ho
    have := hh 0;have := hh 1;have := hh 2;have := hh 3;omega
  let r := Subtype.val '' q.set i
  have hc : r ⊆ commonCore a Q d := by rw [h.core_eq];exact Set.image_mono (q.sub i)
  have he : patch s r = q.set i := Set.preimage_image_eq _ Subtype.val_injective
  have hn : r.ncard = (q.set i).ncard := Set.ncard_image_of_injective _ Subtype.val_injective
  have hu : finrank F₃ (cRead a r (normal Q)) = cost U (q.set i) := by
    rw [← he,clip_cost (hc.trans h.core_subset),clip_cols]
  have hf : finrank F₃ (rRead c r Q) = cost F (q.set i) := by
    rw [← he,clip_cost (hc.trans h.core_subset),clip_rows]
  have hbig := h.frame.line_size (q.sub i) (q.one i)
  rw [h.three] at hbig
  refine ⟨r,hc,hn.ge.trans' hi,hu.le.trans (q.one _),hf.le.trans (h.bands.cheap (q.one _) (q.sub _)),
    fun h₃ => ?_,by omega⟩
  have he' := (h.bands.expensive (q.mem i) (q.nz i) (h₃.trans hf.le)).2.2
  rw [h.three] at he'
  unfold Quartet.set at *
  omega

end OneExtra

end

section

variable {U V E F A B C D S R : Space F₃ I} {x y z w u v : I → F₃}

theorem full_line (ha : cost A t ≤ 1) (ht : t ⊆ spots A) : ∃ x ∈ A, t ⊆ supp x := by
  rcases t.eq_empty_or_nonempty with h|⟨i,hi⟩
  · exact ⟨0,zero_mem _,h ▸ Set.empty_subset _⟩
  obtain ⟨x,hx,hx'⟩ := ht hi
  exact ⟨x,hx,fun _ hj => one_support ha hx hi hx' hj (ht hj)⟩

theorem signs (hc : C = A ⊔ B) (ha : cost A t ≤ 1) (hb : cost B t ≤ 1)
    (ht : t ⊆ spots A) (ht' : t ⊆ spots B) :
    ∃ x ∈ C, ∃ y ∈ C,
      t ∩ supp x ∪ t ∩ supp y = t ∧ Disjoint (t ∩ supp x) (t ∩ supp y) ∧
      cost C (t ∩ supp x) ≤ 1 ∧ cost C (t ∩ supp y) ≤ 1 := by
  obtain ⟨u,hu,hu'⟩ := full_line ha ht
  obtain ⟨v,hv,hv'⟩ := full_line hb ht'
  have hf (i) (hi : i ∈ t) :
      u i + v i ≠ 0 ∧ v i = u i ∨ u i - v i ≠ 0 ∧ v i = -u i := by
    exact (show ∀ x y : F₃, x ≠ 0 → y ≠ 0 →
      x + y ≠ 0 ∧ y = x ∨ x - y ≠ 0 ∧ y = -x by decide) _ _ (hu' hi) (hv' hi)
  have he (r : Set I) (hr : r ⊆ t) (k : F₃) (hk : ∀ i ∈ r, v i = k*u i) :
      cost C r ≤ 1 := by
    refine cost_by (x := u) fun w hw => ?_
    obtain ⟨a,ha',b,hb',rfl⟩ := mem_sup.mp (hc.le hw)
    obtain ⟨c,hc'⟩ := line_restrict ha hu ha' hu'
    obtain ⟨d,hd'⟩ := line_restrict hb hv hb' hv'
    refine ⟨c+d*k,fun i hi => ?_⟩
    rw [Pi.add_apply,hc' i (hr hi),hd' i (hr hi),hk i hi,add_mul,mul_assoc]
  refine ⟨u+v,hc.ge (add_mem (mem_sup_left hu) (mem_sup_right hv)),
    u-v,hc.ge (sub_mem (mem_sup_left hu) (mem_sup_right hv)),?_,?_,?_,?_⟩
  · refine le_antisymm (Set.union_subset Set.inter_subset_left Set.inter_subset_left)
      fun i hi => ?_
    exact (hf _ hi).elim (fun h => Or.inl ⟨hi,h.1⟩) (fun h => Or.inr ⟨hi,h.1⟩)
  · refine Set.disjoint_left.mpr fun i hi hj => ?_
    exact (hf _ hi.1).elim (fun h => hj.2 (by rw [Pi.sub_apply,h.2,sub_self]))
      (fun h => hi.2 (by rw [Pi.add_apply,h.2,add_neg_cancel]))
  · refine he _ Set.inter_subset_left 1 fun i hi => ?_
    rw [one_mul]
    exact (hf _ hi.1).elim And.right
      (fun h => (hi.2 (by rw [Pi.add_apply,h.2,add_neg_cancel])).elim)
  refine he _ Set.inter_subset_left (-1) fun i hi => ?_
  rw [neg_one_mul]
  exact (hf _ hi.1).elim (fun h => (hi.2 (by rw [Pi.sub_apply,h.2,sub_self])).elim) And.right

end

section

open High

theorem paired_words (hx : x ∈ ann (crossed A B)) (hy : y ∈ B) :
    x*y ∈ ann A := by
  refine mem_ann.mpr fun z hz => ?_
  rw [← mem_ann.mp hx _ (crossing hz hy)]
  exact Finset.sum_congr rfl fun i _ => by simp only [Pi.mul_apply];ring

theorem charged_product (hx : x ∈ ann (crossed A B)) :
    cost A (supp x) + cost B (supp x) ≤ (supp x).ncard := by
  rw [← act_cost B x]
  refine ann_charge (ann_le.mpr ?_) (act_cover _ (Set.Subset.refl _))
  rintro _ ⟨y,hy,rfl⟩
  exact paired_words hx hy

theorem paired_subset (hx : x ∈ ann (crossed A B)) (hy : y ∈ B)
    (ha : ∀ i, Hit A i) (hs : (supp x ∩ supp y).Nonempty) :
    2 ≤ (supp x ∩ supp y).ncard := by
  have he : supp (x*y) = supp x ∩ supp y := by
    ext i
    exact mul_ne_zero_iff
  obtain ⟨i,hi⟩ := hs
  have hm := paired_words hx hy
  have hn : x*y ≠ 0 := by
    intro hn
    have := he.ge hi
    exact this (congrFun hn i)
  have hc := ann_charge (A := A) (B := K ∙ (x*y))
    (ann_le.mpr ((span_singleton_le_iff_mem _ _).mpr hm)) (t := supp x ∩ supp y)
    (by
      rintro j ⟨z,hz,hz'⟩
      obtain ⟨r,rfl⟩ := mem_span_singleton.mp hz
      exact he.le (right_ne_zero_of_mul hz'))
  rw [finrank_span_singleton hn] at hc
  have := cost_pos hi (ha i)
  omega

theorem unique_ann (hr : Fintype.card I ≤ finrank K A + 1)
    (hh : cost A t < t.ncard) : spots (ann A) ⊆ t := by
  have := ann_dim A
  have := local_ann A t
  have he := Submodule.eq_of_le_of_finrank_le
    (show mute (ann A) tᶜ ≤ ann A from inf_le_left) (by omega)
  rintro i ⟨x,hx,hx'⟩
  exact by_contra fun hn => hx' (muted (he.ge hx) hn)

end

variable {U V E F A B C D S R : Space F₃ I} {x y z w u v : I → F₃}

open High

/-- Product data on a group of five active positions. -/
structure FivePlace (U V E F : Space F₃ I) : Prop where
  size : Fintype.card I = 5
  input : ∀ i, Hit U i
  output : ∀ i, Hit V i
  left : 4 ≤ finrank F₃ E
  right : finrank F₃ F = 3
  joined : finrank F₃ (joint U V E F) ≤ 4
  free : ∀ t, t.ncard ≤ cost (crossed E F) t
  slice : ∃ A ≤ E, finrank F₃ E ≤ finrank F₃ A + 1 ∧ crossed A V ≤ crossed U F

namespace FivePlace

variable (h : FivePlace U V E F)
include h

theorem relation : ∃ x ∈ ann (joint U V E F), x ≠ 0 :=
  nonzero_of_dim (by
    have := ann_dim (joint U V E F)
    have := h.joined
    have := h.size
    omega)

theorem one (hx : x ∈ ann (joint U V E F)) :
    cost V (supp x) ≤ 1 := by
  have he := charged_product (show x ∈ ann (crossed E V) from
    mem_ann.mpr (fun _ hy => mem_ann.mp hx _ (mem_sup_right hy)))
  have := cost_drop E (supp x)
  have := h.left
  have := h.size
  omega

theorem deficient (hx : x ∈ ann (joint U V E F)) (hx0 : x ≠ 0) :
    cost E (supp x) < (supp x).ncard ∧ 2 ≤ cost F (supp x) := by
  have he := charged_product (show x ∈ ann (crossed E V) from
    mem_ann.mpr (fun _ hy => mem_ann.mp hx _ (mem_sup_right hy)))
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx0
  have := cost_pos (show i ∈ supp x from hi) (h.output i)
  refine ⟨by omega,?_⟩
  by_contra! hh
  have hm := h.free (supp x)
  rw [cross_comm] at hm
  have := cost_compressed (show cost F (supp x) ≤ 1 by omega) E
  omega

theorem support_sub (hx : x ∈ ann (joint U V E F))
    (hy : y ∈ ann (crossed U F)) (hr : 2 ≤ cost V (supp y)) :
    supp x ⊆ supp y := by
  obtain ⟨A,ha,hd,hc⟩ := h.slice
  have hu := charged_product (show y ∈ ann (crossed A V) from
    mem_ann.mpr (fun _ hv => mem_ann.mp hy _ (hc hv)))
  have := cost_gap ha (supp y)
  have he : cost E (supp y) < (supp y).ncard := by omega
  have hh : spots (ann E) ⊆ supp y := unique_ann (by have := h.size;have := h.left;omega) he
  intro i hi
  obtain ⟨v,hv,hv'⟩ := h.output i
  have hx' : x ∈ ann (crossed E V) :=
    mem_ann.mpr (fun _ hy => mem_ann.mp hx _ (mem_sup_right hy))
  exact hh ⟨_,paired_words hx' hv,mul_ne_zero hi hv'⟩

end FivePlace

def Packed (V D F : Space F₃ I) : Prop :=
  ∃ t : Set I, t.ncard ≤ 4 ∧ cost V t ≤ 1 ∧ cost D t ≤ 1 ∧ cost F t + 2 ≤ t.ncard

namespace FivePlace

variable (h : FivePlace U V E F) (g : FivePlace U D C F)
include h g

theorem packed_at (hf : F = V ⊔ D) (hx : x ∈ ann (joint U V E F)) (hx0 : x ≠ 0)
    (hd : cost D (supp x) ≤ 1) : Packed V D F := by
  obtain ⟨y,hy,z,hz,he,hdis,hy',hz'⟩ :=
    signs hf (h.one hx) hd (fun i _ => h.output i) (fun i _ => g.output i)
  have hc := (h.deficient hx hx0).2
  have hm := cost_split F (supp x ∩ supp y) (supp x ∩ supp z)
  rw [he] at hm
  have hxy : x ∈ ann (crossed U F) :=
    mem_ann.mpr (fun _ hv => mem_ann.mp hx _ (mem_sup_left hv))
  have hl := paired_subset hxy hy h.input (Set.nonempty_of_ncard_ne_zero
    (by have := cost_le F (supp x ∩ supp y);omega))
  have hr := paired_subset hxy hz h.input (Set.nonempty_of_ncard_ne_zero
    (by have := cost_le F (supp x ∩ supp z);omega))
  have ht := Set.ncard_union_eq hdis
  rw [he] at ht
  have hs : supp x ⊂ Set.univ := by
    refine ⟨Set.subset_univ _,fun ha => ?_⟩
    have := subcost F ha
    rw [cost_clear_on (Set.subset_univ _),h.right] at this
    omega
  have := Set.ncard_lt_ncard hs
  rw [Set.ncard_univ,Nat.card_eq_fintype_card,h.size] at this
  exact ⟨_,by omega,h.one hx,hd,by omega⟩

theorem packed (hf : F = V ⊔ D) : Packed V D F := by
  obtain ⟨x,hx,hx0⟩ := h.relation
  obtain ⟨y,hy,hy0⟩ := g.relation
  by_cases hd : cost D (supp x) ≤ 1
  · exact h.packed_at g hf hx hx0 hd
  by_cases hv : cost V (supp y) ≤ 1
  · obtain ⟨t,ht,hd,hv,hf'⟩ := g.packed_at h (hf.trans (sup_comm _ _)) hy hy0 hv
    exact ⟨t,ht,hv,hd,hf'⟩
  have hs := h.support_sub hx (y := y) (mem_ann.mpr fun _ hm => mem_ann.mp hy _ (mem_sup_left hm))
    (by omega)
  exact (hd ((subcost D hs).trans (g.one hy))).elim

end FivePlace

end

end Lemmata.MatmulRank23.Ternary.Ds
