module

public import Lemmata.MatmulRank23.Binary.TriangleLift

@[expose] public section

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {s : Positions}
variable {x y z : Test}
variable {T : Space} {v W : Positions}

theorem parity_one {a : Labels} {x : Test} (h : ¬2 ∣ weight a x) : parity a x = 1 :=
  (bits _).resolve_left (mt (parity_weight _ _).mp h)

theorem eval_off {i : Fin 22} (hs : active a x ⊆ v) (hi : i ∈ s \ v) : eval (a i) x = 0 :=
  not_not.mp fun hn => (mem_sdiff.mp hi).2 (hs (mem_filter.mpr ⟨mem_univ _,hn⟩))


namespace FirstTriangle
variable (h : FirstTriangle d a b c u p T s v x z)
include h

variable {i : Fin 22} (hm : 4 ≤ (v ∩ movingSet d b u).card) (hi : i ∈ s \ v)
include hm hi


omit hm in
theorem even_lift (hy : y ∈ T) (hs : active a y ⊆ v) (hw : weight a y = 3) :
    ∃ t ∈ T, eval (a i) t = 1 ∧ parity a t = 0 := by
  have he := (mem_sdiff.mp hi).1
  rw [h.exactBlock.used,mem_compl,mem_silent] at he
  push Not at he
  obtain ⟨t,ht,ht'⟩ := he
  have he := (bits _).resolve_left ht'
  rcases bits (parity a t) with hh|hh
  · exact ⟨t,ht,he,hh⟩
  exact ⟨t+y,T.add_mem ht hy,by rw [eval_add,he,eval_off hs hi,add_zero],
    by rw [map_add,hh,parity_one (x := y) (by omega),CharTwo.add_self_eq_zero]⟩

theorem plus_atom (hy : y ∈ T) (hs : active a y ⊆ v) (hw : weight a y = 3)
    (hr : rk y = 1) {t : Test} (ht : t ∈ T) (he : eval (a i) t = 1) (hc : weight a t = 8) :
    9 ≤ weight a (t+y) := by
  have ha := h.small_test hm hi ht (he ▸ one_ne_zero)
  have he' : eval (a i) (t+y) ≠ 0 := by rw [eval_add,he,eval_off hs hi,add_zero];exact one_ne_zero
  have hp : PencilBound a 10 := h.exactBlock.scheme.global fun H =>
    (H.middle_local (h.exactBlock.middle rfl H.rotate) (h.exactBlock.middle rfl H.rotate.rotate)).2
  by_contra! hh
  have h1 := (h.small_test hm hi (T.add_mem ht hy) he').2 (by omega)
  have h2 := hp.pair (ha.2 hc.le) hr h1 (s := active a t ∪ active a y) subset_union_left subset_union_right
  have := active_weight a t y
  omega

theorem outer_test {t : Test} (ht : t ∈ T) (he : eval (a i) t = 1) (hp : parity a t = 0) :
    8 ≤ weight a t ∧ (weight a t = 8 → rk t = 1) ∧ (weight a t = 8 ∨ 10 ≤ weight a t) := by
  have := (parity_weight a t).mp hp
  have := h.small_test hm hi ht (he ▸ one_ne_zero)
  omega

end FirstTriangle

end Lemmata.MatmulRank23.Binary

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {s : Positions}
variable {x y z : Test}
variable {T : Space} {v W : Positions}

namespace FirstTriangle
variable (h : FirstTriangle d a b c u p T s v x z)
include h

variable {i : Fin 22} (hm : 4 ≤ (v ∩ movingSet d b u).card) (hi : i ∈ s \ v)
include hm hi


omit hm in
theorem shifts {t : Test} (ht : t ∈ T) (he : eval (a i) t = 1) (hp : parity a t = 0)
    {w : Test} (hw : w ∈ T) (hs : active a w ⊆ v) (hv : 2 ∣ weight a w) :
    t+w ∈ T ∧ eval (a i) (t+w) = 1 ∧ parity a (t+w) = 0 :=
  ⟨T.add_mem ht hw,by rw [eval_add,he,eval_off hs hi,add_zero],
    by rw [map_add,hp,(parity_weight _ _).mpr hv,zero_add]⟩

theorem odd_lift (hy : y ∈ T) (hs : active a y ⊆ v) (hw : weight a y = 3) :
    ∃ t ∈ T, eval (a i) t = 1 ∧ parity a t = 0 ∧ weight a (t+y) = 7 ∧ rk (t+y) = 1 := by
  obtain ⟨t,ht,he,hp⟩ := h.even_lift hi hy hs hw
  have hx : active a x ⊆ v := by rw [h.used];exact subset_union_left
  have hz : active a z ⊆ v := by rw [h.used];exact subset_union_right
  have hxz : active a (x+z) ⊆ v := by rw [h.used,active_union_add];exact subset_union_right
  obtain ⟨h1,h1',h1''⟩ := h.shifts hi ht he hp h.first hx (by rw [h.weightX];decide)
  obtain ⟨h2,h2',h2''⟩ := h.shifts hi ht he hp h.second hz (by rw [h.weightZ];decide)
  obtain ⟨h3,h3',h3''⟩ := h.shifts hi ht he hp (T.add_mem h.first h.second) hxz (by rw [h.sum];decide)
  by_contra hn
  have h9 (w) (hm' : w ∈ T) (he' : eval (a i) w = 1) (hp' : parity a w = 0) :
      9 ≤ weight a (w+y) := by
    have hu := h.small_test hm hi (T.add_mem hm' hy)
      (by rw [eval_add,he',eval_off hs hi,add_zero];exact one_ne_zero)
    have hv : ¬2 ∣ weight a (w+y) := by
      rw [← parity_weight,map_add,hp',zero_add,parity_one (x := y) (by omega)]
      exact one_ne_zero
    by_contra! hh
    exact hn ⟨w,hm',he',hp',by omega,hu.2 (by omega)⟩
  have hu := four_words (h.exactBlock.on_subset h.first) (h.exactBlock.on_subset h.second)
    (h.exactBlock.on_subset (T.add_mem ht hy))
  rw [← h.used,h.size,h.exactBlock.size,add_right_comm t y x,add_right_comm t y z,
    add_right_comm t y (x+z)] at hu
  have := h9 t ht he hp
  have := h9 _ h1 h1' h1''
  have := h9 _ h2 h2' h2''
  have := h9 _ h3 h3' h3''
  omega

end FirstTriangle

end Lemmata.MatmulRank23.Binary

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {s : Positions}
variable {x y z : Test}
variable {T : Space} {v W : Positions}

namespace FirstTriangle
variable (h : FirstTriangle d a b c u p T s v x z)
include h

variable {i : Fin 22} (hm : 4 ≤ (v ∩ movingSet d b u).card) (hi : i ∈ s \ v)
include hm hi


theorem frame7 (hy : y ∈ T) (hs : active a y ⊆ v) (hw : weight a y = 3)
    (hr : rk y = 1) :
    ∃ t ∈ T, eval (a i) t = 1 ∧ parity a t = 0 ∧ rk (t+y) = 1 ∧ weight a (t+y) = 7 ∧ weight a (t+z) = 8 ∧
      rk (t+z) = 1 ∧ rk (t+x) = 1 ∧ rk (t+(x+z)) = 1 := by
  obtain ⟨t,ht,he,hp,h7,h7'⟩ := h.odd_lift hm hi hy hs hw
  have hx : active a x ⊆ v := by rw [h.used];exact subset_union_left
  have hz : active a z ⊆ v := by rw [h.used];exact subset_union_right
  have hxz : active a (x+z) ⊆ v := by rw [h.used,active_union_add];exact subset_union_right
  obtain ⟨h1,h1',h1''⟩ := h.shifts hi ht he hp h.first hx (by rw [h.weightX];decide)
  obtain ⟨h2,h2',h2''⟩ := h.shifts hi ht he hp h.second hz (by rw [h.weightZ];decide)
  obtain ⟨h3,h3',h3''⟩ := h.shifts hi ht he hp (T.add_mem h.first h.second) hxz (by rw [h.sum];decide)
  have ht' := (h.outer_test hm hi ht he hp).2.2.resolve_left
    (fun h8 => by have := h.plus_atom hm hi hy hs hw hr ht he h8;omega)
  have hu := four_words (h.exactBlock.on_subset h.first) (h.exactBlock.on_subset h.second)
    (h.exactBlock.on_subset ht)
  rw [← h.used,h.size,h.exactBlock.size] at hu
  obtain ⟨a1,a2,_⟩ := h.outer_test hm hi h1 h1' h1''
  obtain ⟨b1,b2,_⟩ := h.outer_test hm hi h2 h2' h2''
  obtain ⟨c1,c2,_⟩ := h.outer_test hm hi h3 h3' h3''
  exact ⟨t,ht,he,hp,h7',h7,by omega,b2 (by omega),a2 (by omega),c2 (by omega)⟩

end FirstTriangle

end Lemmata.MatmulRank23.Binary

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {s : Positions}
variable {x y z : Test}
variable {T : Space} {v W : Positions}

variable {l : Vec} {R : Space}

theorem line_in_long (hl : l ≠ 0) (hx : x ∈ rulingSpace d u) (hn : x ≠ 0) :
    x ∈ block (!d) (lineMap (!d) l l) ↔ l ⬝ᵥ u = 0 := by
  obtain ⟨v,rfl⟩ := hx
  have hv : v ≠ 0 := fun h => hn (by rw [h,map_zero])
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
  rw [line_block hl,line_swap d u v]
  simp only [view_lineMap,Matrix.vecMulVec_apply,← mul_assoc,← sum_mul]
  exact ⟨fun h => (mul_eq_zero.mp (h i)).resolve_right hi,fun h k => mul_eq_zero_of_left h _⟩

theorem long_add (hl : l ≠ 0) (hx : rk x = 1) (hy : rk y = 1) (hz : rk (x+y) = 2)
    (ht : x+y ∈ block (!d) (lineMap (!d) l l)) : x ∈ block (!d) (lineMap (!d) l l) := by
  obtain ⟨u,v,hu,hv,rfl⟩ := dyad_factors d hx
  obtain ⟨w,t,hw,ht',rfl⟩ := dyad_factors d hy
  rw [line_in_long (u := u) hl (LinearMap.mem_range_self _ _) (rank_one_ne hx)]
  by_contra hn
  rw [line_block hl,line_swap d u v,line_swap d w t] at ht
  have he (k) : (l ⬝ᵥ u) * v k + (l ⬝ᵥ w) * t k = 0 := by
    have hh := ht k
    change (∑ j, l j * (view (!d) (lineMap (!d) v u) j k + view (!d) (lineMap (!d) t w) j k)) = 0 at hh
    simpa [view_lineMap,Matrix.vecMulVec_apply,mul_add,sum_add_distrib,← mul_assoc,← sum_mul,dotProduct] using hh
  have h : v = (l ⬝ᵥ w) • t := by
    funext k
    have hh := CharTwo.add_eq_zero.mp (he k)
    rwa [(bits _).resolve_left hn,one_mul] at hh
  rcases bits (l ⬝ᵥ w) with hc|hc
  · rw [hc,zero_smul] at h;exact hv h
  rw [hc,one_smul] at h
  rw [h,line_swap d u,line_swap d w,← map_add] at hz
  have := (show Ruling (rulingSpace (!d) t) from ⟨_,_,ht',rfl⟩).rank_le
    (LinearMap.mem_range_self (lineMap (!d) t) (u+w))
  omega

theorem cross_short (hl : l ≠ 0) (hx : rk x = 1) (hy : rk y = 1)
    (hz : rk (x+y) = 1) (ha : x ∉ block (!d) (lineMap (!d) l l))
    (hb : y ∈ block (!d) (lineMap (!d) l l)) :
    ∃ v ≠ 0, x ∈ rulingSpace (!d) v ∧ y ∈ rulingSpace (!d) v := by
  obtain ⟨u,v,hu,hv,rfl⟩ := dyad_factors d hx
  obtain ⟨w,t,hw,ht,rfl⟩ := dyad_factors d hy
  rcases line_sum_same hu hv hw ht hz with rfl|rfl
  · exact (ha ((line_in_long (u := u) hl (LinearMap.mem_range_self _ _) (rank_one_ne hx)).mpr
      ((line_in_long (u := u) hl (LinearMap.mem_range_self _ _) (rank_one_ne hy)).mp hb))).elim
  rw [line_swap d u v,line_swap d w v]
  exact ⟨v,hv,LinearMap.mem_range_self _ _,LinearMap.mem_range_self _ _⟩

end Lemmata.MatmulRank23.Binary

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {s : Positions}
variable {x y z : Test}
variable {T : Space} {v W : Positions}

variable {l : Vec} {R B : Space}

theorem three_dim (hx : x ∈ T) (hy : y ∈ T) (hz : z ∈ T)
    (hx' : x ≠ 0) (hy' : y ≠ 0) (hne : x ≠ y)
    (ha : x ∈ B) (hb : y ∈ B) (hc : z ∉ B) : 3 ≤ dim T := by
  have hh : T ⊓ B < T := lt_of_le_not_ge inf_le_left (fun h => hc (h hz).2)
  have he : dim (T ⊓ B) < dim T := Submodule.finrank_lt_finrank_of_lt hh
  exact Nat.succ_le_of_lt (lt_of_le_of_lt (two_vectors (J := T ⊓ B) (x := x) (y := y) ⟨hx,ha⟩ ⟨hy,hb⟩ hx' hy' hne) he)

theorem ExactBlock.no_third (h : ExactBlock d a b c u p T s 14)
    (hx : x ∈ T) (hy : y ∈ T) (hz : z ∈ T) (rx : rk x = 1) (ry : rk y = 1)
    (hne : x ≠ y) (ha : x ∈ B) (hb : y ∈ B) (hc : z ∉ B)
    (hr : Ruling R) (h1 : x ∈ R) (h2 : y ∈ R) (h3 : z ∈ R) : False := by
  have hh : 3 ≤ dim (T ⊓ R) := three_dim ⟨hx,h1⟩ ⟨hy,h2⟩ ⟨hz,h3⟩
    (rank_one_ne rx) (rank_one_ne ry) hne ha hb hc
  have he : T ⊓ R = R := Submodule.eq_of_le_of_finrank_le inf_le_right (hr.dimension.le.trans hh)
  exact h.not_ruling (inf_eq_right.mp he) hr

end Lemmata.MatmulRank23.Binary

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {s : Positions}
variable {x y z : Test}
variable {T : Space} {v W : Positions}

variable {l : Vec} {R B : Space}

theorem ExactBlock.out_vector (h : ExactBlock d a b c u p T s 14)
    (hx : x ∈ T) (hy : y ∈ T) (hz : z ∈ T) (rx : x ≠ 0) (ry : y ≠ 0)
    (hne : x ≠ y) (ha : x ∈ B) (hb : y ∈ B) (hc : z ∉ B)
    (px : parity a x = 0) (py : parity a y = 0) (pz : parity a z = 0)
    (hl : l ≠ 0) (h1 : x ∈ block (!d) (lineMap (!d) l l))
    (h2 : y ∈ block (!d) (lineMap (!d) l l)) : z ∉ block (!d) (lineMap (!d) l l) := by
  intro h3
  let J := (T ⊓ LinearMap.ker (parity a)) ⊓ block (!d) (lineMap (!d) l l)
  have hd : 3 ≤ dim J := three_dim (x := x) (y := y) (z := z)
    ⟨⟨hx,px⟩,h1⟩ ⟨⟨hy,py⟩,h2⟩ ⟨⟨hz,pz⟩,h3⟩
    rx ry hne ha hb hc
  have hj : J ≤ T := inf_le_left.trans inf_le_left
  have hm : Globally Middle := h.middle rfl
  have hh : EvenDyads a 8 := h.scheme.global fun H => (H.middle_local (hm H.rotate) (hm H.rotate.rotate)).1
  have he := h.scheme.sparse h.unit (hj.trans h.inside) hh
    (h.scheme.cycle.cycle.global (middle_physical hm)) (fun w hw => (parity_weight _ _).mp hw.1.2)
  exact h.no_even_square hj hd he hl inf_le_right

end Lemmata.MatmulRank23.Binary

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {s : Positions}
variable {x y z : Test}
variable {T : Space} {v W : Positions}

variable {l : Vec} {t : Test}

theorem plus_cancel_pair {V : Type} [AddCommGroup V] [Module F₂ V] (w x y : V) :
    w+x+(w+y) = x+y := by rw [add_add_add_comm,ZModModule.add_self,zero_add]

theorem ExactBlock.cross_rank (h : ExactBlock d a b c u p T s 14)
    (hx : x ∈ T) (hy : y ∈ T) (ht : t ∈ T)
    (rx : rk x = 1) (ry : rk y = 1) (rt : rk t = 1) (rz : rk (t+y) = 1)
    (hne : x ≠ y) (hl : l ≠ 0)
    (ha : x ∈ block (!d) (lineMap (!d) l l)) (hb : y ∈ block (!d) (lineMap (!d) l l))
    (hc : t ∉ block (!d) (lineMap (!d) l l)) : rk (t+y+x) = 2 := by
  let B := block (!d) (lineMap (!d) l l)
  have hz : t+y ∉ B := fun h' => hc (by simpa using B.sub_mem h' hb)
  have hh : t+y+x ≠ 0 := by
    intro he
    have hu : t+y = x := add_right_cancel (he.trans (ZModModule.add_self x).symm)
    exact hz (hu.symm ▸ ha)
  have := rk_pos hh
  have := block_two (line_rank d h.unit h.unit) (h.inside (T.add_mem (T.add_mem ht hy) hx))
  by_contra! hne'
  obtain ⟨v,hv,ht',hy'⟩ := cross_short hl rt ry rz hc hb
  obtain ⟨w,hw,hz',hx'⟩ := cross_short hl rz rx (by omega) hz ha
  have hu : v = w := ruling_intersection hv hw ((rulingSpace (!d) v).add_mem ht' hy') hz' (rank_one_ne rz)
  subst w
  exact h.no_third hx hy ht rx ry hne ha hb hc (show Ruling (rulingSpace (!d) v) from
    ⟨_,_,hv,rfl⟩) hx' hy' ht'

theorem FirstTriangle.long_pair (h : FirstTriangle d a b c u p T s v x z)
    (hy : y ∈ T) (hs : active a y ⊆ v) (hr : rk y = 1) (ry : rk (y+z) = 1)
    {i : Fin 22} (hi : i ∈ s \ v) (ht : t ∈ T) (he : eval (a i) t = 1) (hp : parity a t = 0)
    (hdy : rk (t+y) = 1) (hwa : rk (t+z) = 1) (hwb : rk (t+x) = 1)
    (hwc : rk (t+(x+z)) = 1) : rk (x+y) = 2 ∧ rk (x+y+z) = 2 := by
  obtain ⟨r,w,_,_,hb⟩ := dyad_factors d hwb
  obtain ⟨q,k,_,_,hc⟩ := dyad_factors d hwc
  obtain ⟨l,hl,hlb,hlc⟩ := line_square r q d
  let B := block (!d) (lineMap (!d) l l)
  have h1 : t+x ∈ B := hlb ⟨w,hb.symm⟩
  have h2 : t+(x+z) ∈ B := hlc ⟨k,hc.symm⟩
  have h3 := B.add_mem h1 h2
  rw [plus_cancel_pair,← add_assoc,ZModModule.add_self,zero_add] at h3
  have h4 : y+z ∈ B := long_add hl ry hr
    (by rw [add_comm _ y,← add_assoc,ZModModule.add_self,zero_add];exact h.six)
    (by rw [add_comm _ y,← add_assoc,ZModModule.add_self,zero_add];exact h3)
  have hx : active a x ⊆ v := by rw [h.used];exact subset_union_left
  have hz : active a z ⊆ v := by rw [h.used];exact subset_union_right
  have ha : t+z ∉ B := by
    intro ha
    have hu := B.add_mem ha h3
    rw [add_assoc,ZModModule.add_self,add_zero] at hu
    have hv := B.add_mem hu h1
    rw [← add_assoc,ZModModule.add_self,zero_add] at hv
    have px := (parity_weight a x).mpr (by rw [h.weightX];decide)
    have pz := (parity_weight a z).mpr (by rw [h.weightZ];decide)
    exact h.exactBlock.out_vector h.first h.second ht (two_ne_zero h.double) (two_ne_zero h.six)
      (by intro h';have := h.weightX;rw [h',h.weightZ] at this;omega)
      (show x ∈ K a {i} from mem_K.mpr (by simpa using eval_off hx hi))
      (mem_K.mpr (by simpa using eval_off hz hi)) (fun h => one_ne_zero (he.symm.trans (mem_K.mp h _ (mem_singleton_self _))))
      px pz hp hl hv h3 hu
  have hb' : t+z+(y+z) = t+y := by rw [add_add_add_comm,ZModModule.add_self,add_zero]
  have hh {r} (hm : r ∈ T) (hw : rk r = 1) (hv : r ∈ B) (ho : eval (a i) r = 1) :
      rk (t+y+r) = 2 := by
    have hne : r ≠ y+z := by
      intro eq
      rw [eq,eval_add,eval_off hs hi,eval_off hz hi,add_zero] at ho
      exact zero_ne_one ho
    have hh := h.exactBlock.cross_rank hm (T.add_mem hy h.second) (T.add_mem ht h.second)
      hw ry hwa (hb'.symm ▸ hdy) hne hl hv h4 ha
    rwa [hb'] at hh
  constructor
  · have := hh (T.add_mem ht h.first) hwb h1 (by rw [eval_add,he,eval_off hx hi,add_zero])
    rwa [plus_cancel_pair,add_comm y] at this
  have := hh (T.add_mem ht (T.add_mem h.first h.second)) hwc h2 (by
    rw [eval_add,eval_add,he,eval_off hx hi,eval_off hz hi,add_zero,add_zero])
  rwa [plus_cancel_pair,← add_assoc,add_comm y] at this

end Lemmata.MatmulRank23.Binary

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {s : Positions}
variable {x y z : Test}
variable {T : Space} {v W : Positions}

variable {r t : Vec}

theorem independent_rulings (hr : r ≠ 0) (ht : t ≠ 0) (hne : r ≠ t) :
    ∃ l ≠ 0, rulingSpace d r ⊔ rulingSpace d t = block (!d) (lineMap (!d) l l) := by
  obtain ⟨l,hl,h1,h2⟩ := line_square r t d
  refine ⟨l,hl,Submodule.eq_of_le_of_finrank_le (sup_le h1 h2) ?_⟩
  have hh : rulingSpace d r ⊓ rulingSpace d t = ⊥ := by
    rw [← disjoint_iff,Submodule.disjoint_def]
    intro x hx hy
    exact not_not.mp fun hn => hne (ruling_intersection hr ht hx hy hn)
  have he := Submodule.finrank_sup_add_finrank_inf_eq (rulingSpace d r) (rulingSpace d t)
  rw [hh,finrank_bot] at he
  have hd : dim (rulingSpace d r) = 3 := Ruling.dimension ⟨_,_,hr,rfl⟩
  have hd' : dim (rulingSpace d t) = 3 := Ruling.dimension ⟨_,_,ht,rfl⟩
  have hk := block_dim (!d) (lineMap (!d) l l)
  rw [line_rank _ hl hl] at hk
  unfold dim at *
  omega

theorem Oriented.meet_three (h : Oriented d a b c) (hs : Stage 2)
    (hr : r ≠ 0) (ht : t ≠ 0) (hne : r ≠ t) :
    (silent c (rulingSpace (!d) r) ∩ silent c (rulingSpace (!d) t)).card ≤ 3 := by
  obtain ⟨l,hl,he⟩ := independent_rulings (d := !d) hr ht hne
  rw [Bool.not_not] at he
  refine le_trans (card_le_card ?_) (h.cycle.ruling_three hs (line_rank d hl hl))
  intro i hi
  rw [← he,mem_silent]
  intro y hy
  obtain ⟨x,hx,z,hz,rfl⟩ := Submodule.mem_sup.mp hy
  rw [eval_add,mem_silent.mp (mem_inter.mp hi).1 x hx,mem_silent.mp (mem_inter.mp hi).2 z hz,add_zero]

theorem ExactBlock.double_seven (h : ExactBlock d a b c u p T s 14)
    (hx : x ∈ T) (hy : y ∈ T) (rx : rk x = 2) (ry : rk y = 2)
    (wx : weight a x = 7) (wy : weight a y = 7) (wh : weight a (x+y) = 6)
    (hm : W ⊆ movingSet d b u) (hs : W ⊆ active a x ∩ active a y) (hc : 4 ≤ W.card) :
    False := by
  let H := h.scheme.exchange.cycle.cycle
  have he {z} (hz : z ∈ T) (rz : rk z = 2) (wz : weight a z = 7) (hw : W ⊆ active a z) :
      ∃ r ≠ 0, active a z ⊆ silent c (rulingSpace (!d) r) := by
    have hl := h.scheme.block_line_eq h.unit rz (h.inside hz)
    have ht : 0 < width (rows (lost d b u)) (active a z) := by
      obtain ⟨i,hi⟩ := card_pos.mp (show 0 < W.card by omega)
      obtain ⟨k,hk⟩ := Function.ne_iff.mp (mem_movingSet.mp (hm hi))
      by_contra! hle
      have hh := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hle)
      have hm' : Code.restrict F₂ (active a z) (lost d b u k) ∈ puncture (rows (lost d b u)) (active a z) :=
        ⟨_,row_mem _ _,rfl⟩
      rw [hh,Submodule.mem_bot] at hm'
      exact hk (congrFun hm' ⟨i,hw hi⟩)
    have hu : (rowsOn b (active a z)).rank + (rowsOn c (active a z)).rank ≤ rk z * 3 + weight a z := by
      have H' := h.scheme
      cases d
      · exact H'.reverse.selected_rank z
      rw [add_comm];exact H'.direct.selected_rank z
    obtain ⟨r,hr,he⟩ := rank_two_axis (!d) rz
    refine ⟨r,hr,?_⟩
    rw [← he]
    exact H.link.six_capacity rz (by omega)
  obtain ⟨r,hr,h1⟩ := he hx rx wx (hs.trans inter_subset_left)
  obtain ⟨t,ht,h2⟩ := he hy ry wy (hs.trans inter_subset_right)
  by_cases hn : r = t
  · subst t
    have hu := (card_le_card (union_subset h1 h2)).trans
      (h.scheme.cycle.global (middle_physical (h.middle rfl)) _ (show Ruling (rulingSpace (!d) r) from
        ⟨_,_,hr,rfl⟩))
    have := active_weight a x y
    omega
  have := (card_le_card (hs.trans (inter_subset_inter h1 h2))).trans
    (h.scheme.meet_three (stage_two h.bound) hr ht hn)
  omega

end Lemmata.MatmulRank23.Binary

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {s : Positions}
variable {x y z : Test}
variable {T : Space} {v W : Positions}

namespace FirstTriangle
variable (h : FirstTriangle d a b c u p T s v x z)
include h


theorem three : (v ∩ movingSet d b u).card = 3 := by
  by_contra hn
  have hm : 4 ≤ (v ∩ movingSet d b u).card := by have := h.range;omega
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (s \ v).card by rw [card_sdiff_of_subset h.sub,h.exactBlock.size,h.size];decide)
  obtain ⟨y,hy,hs,hw,hr,ry,hyz⟩ := h.atom hm hi
  obtain ⟨t,ht,he,hp,hdy,h7,h8,hwa,hwb,hwc⟩ := h.frame7 hm hi hy hs hw hr
  obtain ⟨r1,r2⟩ := h.long_pair hy hs hr ry hi ht he hp hdy hwa hwb hwc
  have hz : active a z ⊆ v := by rw [h.used];exact subset_union_right
  have hx : active a x ⊆ v := by rw [h.used];exact subset_union_left
  have hz' := h.weightZ
  have hx' := h.weightX
  have hsum := h.sum
  have hw5 : 5 ≤ weight a (y+z) := by
    by_contra! hlt
    have h7' := active_weight a (t+z) (y+z)
    rw [add_add_add_comm t z y z,ZModModule.add_self,add_zero] at h7'
    have hpe : PencilBound a 10 := h.exactBlock.scheme.global fun H =>
      (H.middle_local (h.exactBlock.middle rfl H.rotate) (h.exactBlock.middle rfl H.rotate.rotate)).2
    have hL := hpe.pair hwa ry (by rw [add_add_add_comm,ZModModule.add_self,add_zero];exact hdy)
      (s := active a (t+z) ∪ active a (y+z)) subset_union_left subset_union_right
    omega
  have h1 : 7 ≤ weight a (x+y) := by
    have hh : rk (x+y) * 3 ≤ weight a (x+y) := by
      have H := h.exactBlock.scheme
      cases d
      · exact H.reverse.weight_ge _
      exact H.direct.weight_ge _
    have ht := active_weight a x y
    omega
  have h2 : 7 ≤ weight a (x+y+z) := by
    have hh : rk (x+y+z) * 3 ≤ weight a (x+y+z) := by
      have H := h.exactBlock.scheme
      cases d
      · exact H.reverse.weight_ge _
      exact H.direct.weight_ge _
    have ht := active_weight a (x+y) z
    have := active_weight a x y
    omega
  have hu := four_words hx hz hs
  rw [← h.used,h.size,add_comm y x,← add_assoc y x z,add_comm y x] at hu
  have ht : v ∩ movingSet d b u ⊆ active a (x+y) ∩ active a (x+y+z) := by
    intro k hk
    have hk' := h.sees hk
    have he : eval (a k) y = 0 := by
      by_contra hn
      have hs' : v ∩ movingSet d b u ⊆ active a y := by
        intro l hl
        exact mem_filter.mpr ⟨mem_univ _,fun e => hn ((h.uniform hy hs hk hl).trans e)⟩
      have := card_le_card hs'
      unfold weight at hw;omega
    have hz : eval (a k) z = 0 := by
      have hi := (mem_inter.mp hk).2
      rw [moving_eq] at hi
      exact not_not.mp fun hn => mem_compl.mp hi (h.zero (mem_filter.mpr ⟨mem_univ _,hn⟩))
    simp [active,eval_add,he,hz,(mem_filter.mp hk').2]
  exact h.exactBlock.double_seven (T.add_mem h.first hy) (T.add_mem (T.add_mem h.first hy) h.second)
    r1 r2 (by omega) (by omega) (by rw [← add_assoc,ZModModule.add_self,zero_add];exact hz')
    inter_subset_right ht hm

end FirstTriangle

end Lemmata.MatmulRank23.Binary
