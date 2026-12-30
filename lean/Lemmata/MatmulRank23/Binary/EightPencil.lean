module

public import Lemmata.MatmulRank23.Binary.FourReduction

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I : Type} [Fintype I] [DecidableEq I] {q z : Axis → I → F₂}
    {D : Code F₂ I} {n : Axis × Axis → I → F₂}

theorem support_union_weight (w v : I → F₂) :
    2 * (support w ∪ support v).card =
      (support w).card + (support v).card + (support (w+v)).card := by
  classical
  have he : support w ∪ support v = univ.filter (fun i => w i ≠ 0 ∨ v i ≠ 0) := by
    ext; simp
  rw [he]
  simp only [support,card_filter,mul_sum,← sum_add_distrib,Pi.add_apply]
  apply sum_congr rfl
  exact fun i _ => (show ∀ a b : F₂, 2 * (if a ≠ 0 ∨ b ≠ 0 then 1 else 0 : ℕ) =
    (if a ≠ 0 then 1 else 0) + (if b ≠ 0 then 1 else 0) +
      (if a + b ≠ 0 then 1 else 0) from by decide) (w i) (v i)

theorem Stable.four_capacity (h : Stable q D)
    (ho : D ≤ perp (rows n)) (hc : Covers n)
    (he : ∀ x, DistinctOn n (group q x)) (hs : ∀ x, (group q x).card ≤ 4) :
    3 * finrank F₂ D ≤ Fintype.card I := by
  let t := (occupied D).image (point q)
  have hh (x : t) : ∃ i, point q i = x.val ∧ ∃ w ∈ D, w i ≠ 0 := by
    obtain ⟨i,hi,he⟩ := mem_image.mp x.property
    exact ⟨i,he,mem_occupied.mp hi⟩
  choose f hf w hw hn using hh
  let u := univ.image f
  have hu : u.card ≤ t.card := card_image_le.trans (card_univ.trans (Fintype.card_coe _)).le
  have hb (x : t) := h.mask_big ho hc he (hw x) (hn x)
  have hm (x : t) : 3 ≤ (group q x.val).card := by
    rw [← hf]
    exact (hb x).trans (card_le_card (by rw [mask_support];exact inter_subset_right))
  have hd : width D u = finrank F₂ D := by
    apply width_exact
    intro v hv hz
    funext j
    by_contra hj
    let x : t := ⟨point q j,mem_image_of_mem _ (mem_occupied.mpr ⟨_,hv,hj⟩)⟩
    have hi := hz (f x) (mem_image_of_mem _ (mem_univ x))
    have hg : point q (f x) = point q j := hf x
    have hn' : (v + w x) (f x) ≠ 0 := by simp [hi,hn]
    have h1 := h.mask_big ho hc he hv hj
    have h2 := hb x
    have h3 := h.mask_big ho hc he (D.add_mem hv (hw x)) hn'
    rw [hg] at h2 h3
    let g := group q (point q j)
    have ht : mask g (v + w x) = mask g v + mask g (w x) := by
      funext i; by_cases h : i ∈ g <;> simp [mask,h]
    change 3 ≤ (support (mask g (v + w x))).card at h3
    rw [ht] at h3
    have ha := support_union_weight (mask g v) (mask g (w x))
    have hl : (support (mask g v) ∪ support (mask g (w x))).card ≤ 4 :=
      (card_le_card (by rw [mask_support,mask_support];exact union_subset inter_subset_right inter_subset_right)).trans (hs _)
    unfold g at *
    omega
  have hl := (hd.ge.trans (width_le_card _ _)).trans hu
  have hdis : Set.PairwiseDisjoint ↑t (group q) := fun x _ y _ hxy =>
    disjoint_left.mpr fun _ hi hj => hxy ((mem_group.mp hi).symm.trans (mem_group.mp hj))
  apply (Nat.mul_le_mul_left 3 hl).trans
  apply le_trans _ (card_le_univ (t.biUnion (group q)))
  rw [card_biUnion hdis,mul_comm,← smul_eq_mul,← sum_const]
  exact sum_le_sum (fun x hx => hm ⟨x,hx⟩)

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {s : Positions}

theorem rank_two_axis (d : Bool) {z : Test} (hz : rk z = 2) :
    ∃ u ≠ 0, block (!d) z = rulingSpace d u := by
  have hr := rank_two_ruling (!d) hz
  obtain ⟨x,hx,hx'⟩ := nonzero_of_dim (S := block (!d) z) (by rw [hr.dimension]; decide)
  obtain ⟨u,v,p,hp,hv,he⟩ := block_line d (hr.one hx hx')
  have hu : u ≠ 0 := fun h => one_ne_zero (hp.symm.trans (congrFun h p))
  have hl := (block_swap (!d) _ _).mp hx
  rw [Bool.not_not,he] at hl
  refine ⟨u,hu,?_⟩
  have hs : Ruling (rulingSpace d u) := ⟨d,u,hu,rfl⟩
  symm
  apply Submodule.eq_of_le_of_finrank_eq _ (hs.dimension.trans hr.dimension.symm)
  rintro _ ⟨w,rfl⟩
  by_cases hw : w = 0
  · simp [hw]
  rw [block_swap,Bool.not_not,line_block hw]
  exact (line_block hv).mp hl

theorem Oriented.interior_pencil (h : Oriented d a b c) (hu : u ≠ 0)
    (hm : Globally Middle) (he : (silent b (rulingSpace d u)).card = 8) :
    2 ≤ dim (K a (silent b (rulingSpace d u))ᶜ) := by
  let o := (silent b (rulingSpace d u))ᶜ
  have ho : o.card = 14 := by unfold o; rw [card_compl,Fintype.card_fin,he]
  have e : Exterior (lost d b u) o := ruling_exterior _ _ _
  obtain ⟨p,hp⟩ := Function.ne_iff.mp hu
  have hp := (bits _).resolve_left hp
  let D := puncture (plane (projected d a u p)) o
  have hd : finrank F₂ D ≤ 4 := by
    by_contra! hlt
    have hh := e.tight (h.slice hp) (h.pivot hp) (by change o.card ≤ finrank F₂ D + 9;omega)
    have hw : Globally (fun a => PhysicalBound a (22-o.card)) := by
      rw [ho];exact middle_physical hm
    have hh' : D ≤ perp (rows (onSet (table d c) o)) := hh.2.1.le
    have hu' := h.exterior_unique hu hw (moving_eq _ _ _).symm
    have hn : PencilBound b 10 := h.cycle.cycle.global
      (fun h => (h.middle_local (hm h.rotate) (hm h.rotate.rotate)).2)
    have hc := hh.1.four_capacity hh' (h.table_cover o) hu' (fun x => by
      have := hn.group_size hu e x;omega)
    rw [Fintype.card_coe,ho] at hc
    unfold D at hlt
    omega
  have ht := testing_dim a o (block d (lineMap d u u))
  rw [h.plane_testing hp hu] at ht
  have hb := block_dim d (lineMap d u u)
  rw [line_rank _ hu hu] at hb
  have hle : dim (block d (lineMap d u u) ⊓ K a o) ≤ dim (K a o) :=
    Submodule.finrank_mono inf_le_right
  change 2 ≤ dim (K a o)
  unfold D at hd
  omega

end Lemmata.MatmulRank23.Binary

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {s : Positions}

theorem positions_rank (a : Labels) (s t : Positions) :
    (rowsOn a (s ∪ t)).rank ≤ (rowsOn a s).rank + (rowsOn a t).rank := by
  have hh := K_dim a (s ∪ t)
  rw [K_union] at hh
  have hl := K_dim a s
  have hr := K_dim a t
  have hsup : dim (K a s ⊔ K a t) ≤ 9 :=
    (K a s ⊔ K a t : Space).finrank_le.trans (by rw [finrank_pi,Fintype.card_prod,Fintype.card_fin])
  have he : dim (K a s ⊔ K a t) + dim (K a s ⊓ K a t) = dim (K a s) + dim (K a t) :=
    Submodule.finrank_sup_add_finrank_inf_eq _ _
  omega

theorem Decomposes.eight_split (h : Decomposes 3 22 a b c) (hm : Globally Middle)
    {x : Test} (hw : weight a x = 8) (hs : 2 ≤ dim (K a (active a x)ᶜ)) :
    (rowsOn b (active a x)).rank ≤ 7 ∧ (rowsOn c (active a x)).rank ≤ 7 := by
  obtain ⟨y,hy,hny,hnz⟩ := third_point hs x
  have hu : active a y ∪ active a (x+y) = active a x := by
    have hh := active_compl hy
    rw [compl_compl] at hh
    ext i
    by_cases hi : eval (a i) y = 0
    · simp [active,eval_add,hi]
    have hi' := hh (mem_filter.mpr ⟨mem_univ i,hi⟩)
    exact iff_of_true (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hi⟩)) hi'
  have he := union_weight (encode a y) (encode a (x+y))
  rw [← map_add,show y+(x+y)=x by rw [← add_assoc,add_comm y x,add_assoc,
    ZModModule.add_self,add_zero]] at he
  change 2 * (active a y ∪ active a (x+y)).card = weight a y + weight a (x+y) + weight a x at he
  rw [hu] at he
  change 2 * weight a x = _ at he
  have h1 : rk y * 3 ≤ weight a y := h.weight_ge y
  have h2 : rk (x+y) * 3 ≤ weight a (x+y) := h.weight_ge _
  have := rk_pos hny
  have := rk_pos hnz
  have hb := hm h.rotate
  have hc := hm h.rotate.rotate
  have hl := h.seven_table hb hc (x := y) (by omega) (by omega)
  have hr := h.seven_table hb hc (x := x+y) (by omega) (by omega)
  have hi := positions_rank b (active a y) (active a (x+y))
  have hj := positions_rank c (active a y) (active a (x+y))
  rw [hu] at hi hj
  omega

end Lemmata.MatmulRank23.Binary

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {s : Positions}
variable {x : Test}

theorem Oriented.link (h : Oriented d a b c) : Adjacent (!d) a b := by
  cases d
  · exact h.reverse.forward
  · exact h.direct.rotate.rotate.forward.reverse

theorem Oriented.eight_excess (h : Oriented d a b c) (hm : Globally Middle)
    (hx : rk x = 2) (hw : weight a x = 8) :
    (rowsOn b (active a x)).rank ≤ 7 := by
  by_contra! hh
  have hc : (rowsOn c (active a x)).rank ≤ 6 := by
    have hu : (rowsOn b (active a x)).rank + (rowsOn c (active a x)).rank ≤
        rk x * 3 + weight a x := by
      cases d
      · exact h.reverse.selected_rank x
      · rw [add_comm]; exact h.direct.selected_rank x
    omega
  have H := h.cycle.exchange
  obtain ⟨v,hv,he⟩ := rank_two_axis (!d) hx
  have hs := H.link.six_capacity hx hc
  rw [he] at hs
  have ht := H.cycle.cycle.global (middle_physical hm) (rulingSpace (!d) v) ⟨_,_,hv,rfl⟩
  have heq := eq_of_subset_of_card_le hs (ht.trans hw.ge)
  have he' : (silent c (rulingSpace (!d) v)).card = 8 := (congrArg card heq).symm.trans hw
  have hd := H.interior_pencil hv hm he'
  rw [← heq] at hd
  cases d
  · exact hh.not_ge (h.reverse.eight_split hm hw hd).1
  · exact hh.not_ge (h.direct.eight_split hm hw hd).2

theorem Oriented.block_line_eq (h : Oriented d a b c) (hu : u ≠ 0)
    (hx : rk x = 2) (hs : x ∈ block d (lineMap d u u)) :
    width (rows (lost d b u)) (active a x) + 6 = (rowsOn b (active a x)).rank := by
  have hr : Ruling (rulingSpace d u) := ⟨d,u,hu,rfl⟩
  have he : block (!d) x = rulingSpace d u := by
    symm
    apply Submodule.eq_of_le_of_finrank_eq _ (hr.dimension.trans (rank_two_ruling _ hx).dimension.symm)
    rintro _ ⟨v,rfl⟩
    by_cases hv : v = 0
    · simp [hv]
    rw [block_swap,Bool.not_not,line_block hv]
    exact (line_block hu).mp hs
  have hh := line_width d b hu (active a x)
  have hk := (h.link x).trans he.le
  unfold rulingSpace at hk
  rw [inf_eq_right.mpr hk] at hh
  have := K_dim b (active a x)
  omega

end Lemmata.MatmulRank23.Binary
