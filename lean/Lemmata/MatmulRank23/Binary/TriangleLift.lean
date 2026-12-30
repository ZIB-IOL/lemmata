module

public import Lemmata.MatmulRank23.Binary.RequiredPair

@[expose] public section

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {s : Positions}
variable {x y z : Test}
variable {T : Space} {v W : Positions}


theorem preserve_test {i j : Fin 22} (hi : i ∈ s) (y : Test) (he : active b y = sᶜ) :
    active (addAt b j i) y = sᶜ := by
  have h0 : eval (b i) y = 0 := not_not.mp fun hn =>
    mem_compl.mp (he ▸ (mem_filter.mpr ⟨mem_univ _,hn⟩ : i ∈ active b y)) hi
  rw [← he]
  ext k
  by_cases hk : k = j
  · subst k
    have hh : eval (b j + b i) y = eval (b j) y := by
      rw [show eval (b j + b i) y = eval (b j) y + eval (b i) y by
        simp [eval,add_mul,sum_add_distrib],h0,add_zero]
    simp [active,hh]
  simp [active,addAt_other hk]

structure FirstTriangle (d : Bool) (a b c : Labels) (u : Vec) (p : Axis) (T : Space)
    (s v : Positions) (x z : Test) : Prop where
  exactBlock : ExactBlock d a b c u p T s 14
  first : x ∈ T
  second : z ∈ T
  double : rk x = 2
  six : rk z = 2
  weightX : weight a x = 8
  weightZ : weight a z = 6
  sum : weight a (x+z) = 8
  used : v = active a x ∪ active a z
  optimal : ∀ a' b', ExactBlock d a' b' c u p T s 14 →
    (∀ y, active b y = sᶜ → active b' y = sᶜ) → (movingSet d b u).card ≤ (movingSet d b' u).card

theorem ExactBlock.first_fixed (h : ExactBlock d a b c u p T s 14) :
    ∃ a' b' v x z, FirstTriangle d a' b' c u p T s v x z ∧ ∀ y, active b y = sᶜ → active b' y = sᶜ := by
  classical
  let P (m : ℕ) := ∃ a' b', ExactBlock d a' b' c u p T s 14 ∧ (∀ y, active b y = sᶜ → active b' y = sᶜ) ∧ (movingSet d b' u).card = m
  have he : ∃ m, P m := ⟨_,a,b,h,fun _ h => h,rfl⟩
  obtain ⟨a',b',hh,hf,hw⟩ := Nat.find_spec he
  obtain ⟨z,hz,x,hx,rz,wz,rx,wx,hs,_⟩ := hh.has_pair
  exact ⟨a',b',_,x,z,⟨hh,hx,hz,rx,rz,wx,wz,hs,rfl,fun A B h hg =>
    hw.le.trans (Nat.find_min' he ⟨A,B,h,fun i hi => hg i (hf i hi),rfl⟩)⟩,hf⟩

theorem ExactBlock.first (h : ExactBlock d a b c u p T s 14) :
    ∃ a' b' v x z, FirstTriangle d a' b' c u p T s v x z := by
  obtain ⟨_,_,_,_,_,hh,_⟩ := h.first_fixed
  exact ⟨_,_,_,_,_,hh⟩

namespace FirstTriangle
variable (h : FirstTriangle d a b c u p T s v x z)
include h

theorem size : v.card = 11 := by
  have := active_weight a x z
  rw [h.used];have := h.weightX;have := h.weightZ;have := h.sum;omega

theorem sub : v ⊆ s := by
  rw [h.used];exact union_subset (h.exactBlock.on_subset h.first) (h.exactBlock.on_subset h.second)

theorem one : width (rows (lost d b u)) v ≤ 1 := by
  rw [h.used]
  exact (h.exactBlock.mixed h.first h.second h.double h.six h.weightX h.weightZ h.sum.ge).2.1

theorem same {i j : Fin 22} (hi : i ∈ s \ v) (hj : j ∈ s \ v)
    (hy : y ∈ T) : eval (a i) y = eval (a j) y := by
  obtain ⟨_,w,hw,hc,he⟩ := h.exactBlock.small h.sub (by rw [h.size])
    (h.one.trans_lt (by rw [(h.exactBlock.fourteen rfl).1];decide))
  exact (h.exactBlock.triple hw hc).1 ⟨i,(mem_sdiff.mp hi).1⟩ ((he _).mpr (mem_sdiff.mp hi).2)
    ⟨j,(mem_sdiff.mp hj).1⟩ ((he _).mpr (mem_sdiff.mp hj).2) ⟨y,hy⟩

theorem zero : active a z ⊆ silent b (rulingSpace d u) :=
  h.exactBlock.scheme.six_support h.exactBlock.unit (h.exactBlock.inside h.second) h.six h.weightZ

theorem range : 3 ≤ (v ∩ movingSet d b u).card ∧ (v ∩ movingSet d b u).card ≤ 5 := by
  rw [moving_eq,← sdiff_eq_inter_compl]
  have hl := h.exactBlock.inside_size
  have hu : active a z ⊆ v ∩ silent b (rulingSpace d u) :=
    subset_inter (by rw [h.used];exact subset_union_right) h.zero
  have he : 6 ≤ (v ∩ silent b (rulingSpace d u)).card := h.weightZ.ge.trans (card_le_card hu)
  have := card_le_card (inter_subset_right (s₁ := v) (s₂ := silent b (rulingSpace d u)))
  have := card_sdiff_add_card_inter v (silent b (rulingSpace d u))
  have := h.size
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


theorem point_equal {i j : Fin 22} (hi : i ∈ v ∩ movingSet d b u)
    (hj : j ∈ v ∩ movingSet d b u) :
    Code.point (lost d b u) i = Code.point (lost d b u) j := by
  let D := puncture (rows (lost d b u)) v
  have hc (i) (hi : i ∈ v ∩ movingSet d b u) :
      ∃ w ∈ D, w ⟨i,(mem_inter.mp hi).1⟩ ≠ 0 := by
    obtain ⟨k,hk⟩ := Function.ne_iff.mp (mem_movingSet.mp (mem_inter.mp hi).2)
    exact ⟨_,⟨_,row_mem _ k,rfl⟩,hk⟩
  funext k
  exact constant_entry h.one (hc _ hi) (hc _ hj) ⟨_,row_mem _ k,rfl⟩

theorem distinct : DistinctOn (table d c) (v ∩ movingSet d b u) := by
  intro i hi j hj he
  by_contra hn
  have hl := moving_drop (h.point_equal hj hi) (mem_movingSet.mp (mem_inter.mp hj).2)
  let i' : s := ⟨i,h.sub (mem_inter.mp hi).1⟩
  let j' : s := ⟨j,h.sub (mem_inter.mp hj).1⟩
  exact hl.not_ge (h.optimal _ _ (h.exactBlock.flip (i := i') (j := j')
    (mt (congrArg Subtype.val) hn) (table_eq d he)) (preserve_test i'.property))

theorem sees : v ∩ movingSet d b u ⊆ active a x := by
  intro i hi
  obtain ⟨hi,hj⟩ := mem_inter.mp hi
  rw [h.used] at hi
  rw [moving_eq] at hj
  exact (mem_union.mp hi).resolve_right (fun hz => mem_compl.mp hj (h.zero hz))

theorem all_or_none (hy : y ∈ T) (hs : active a y ⊆ v)
    (hc : (active a y ∩ movingSet d b u).card ≤ 2) :
    Disjoint (active a y) (movingSet d b u) := by
  apply disjoint_left.mpr
  intro i hi hj
  obtain ⟨l,hl⟩ := Function.ne_iff.mp (mem_movingSet.mp hj)
  have he : encode a y * lost d b u l ∈ perp (rows (table d c)) := by
    apply (h.exactBlock.scheme.slice h.exactBlock.pivot).orthogonal
    apply Submodule.mul_mem_mul _ (row_mem _ _)
    rw [← h.exactBlock.scheme.plane_code h.exactBlock.pivot h.exactBlock.unit]
    exact ⟨y,h.exactBlock.inside hy,rfl⟩
  have hu : support (encode a y * lost d b u l) ⊆ active a y ∩ movingSet d b u := by
    intro j hj
    have hu := mem_support.mp hj
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,left_ne_zero_of_mul hu⟩,
      mem_movingSet.mpr (fun e => right_ne_zero_of_mul hu (congrFun e l))⟩
  have hn : Covers (table d c) := fun j => h.exactBlock.scheme.table_cover univ ⟨j,mem_univ _⟩
  have hz := no_tiny hn h.distinct he (hu.trans (inter_subset_inter_right hs)) ((card_le_card hu).trans hc)
  exact mul_ne_zero (show encode a y i ≠ 0 from (mem_filter.mp hi).2) (show lost d b u l i ≠ 0 from hl)
    (congrFun hz i)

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


theorem uniform (hy : y ∈ T) (hs : active a y ⊆ v)
    {i j : Fin 22} (hi : i ∈ v ∩ movingSet d b u) (hj : j ∈ v ∩ movingSet d b u) :
    eval (a i) y = eval (a j) y := by
  let M := movingSet d b u
  have hx : active a x ⊆ v := by rw [h.used];exact subset_union_left
  have ht : active a (x+y) ⊆ v := by
    refine subset_trans (subset_union_right (s₁ := active a x)) ?_
    rw [← active_union_add];exact union_subset hx hs
  have he : Disjoint (active a y ∩ M) (active a (x+y) ∩ M) := by
    apply disjoint_left.mpr
    intro k hk hk'
    obtain ⟨hl,hm⟩ := mem_inter.mp hk
    have hu := mem_filter.mp (h.sees (mem_inter.mpr ⟨hs hl,hm⟩))
    exact (mem_filter.mp (mem_inter.mp hk').1).2 (by
      rw [eval_add,(bits _).resolve_left hu.2,(bits _).resolve_left (mem_filter.mp hl).2,CharTwo.add_self_eq_zero])
  have hl := (card_le_card (union_subset (inter_subset_inter_right hs)
    (inter_subset_inter_right ht))).trans h.range.2
  rw [card_union_of_disjoint he] at hl
  have hn {w : Test} (hw : w ∈ T) (ht : active a w ⊆ v) (hc : (active a w ∩ M).card ≤ 2)
      (k) (hk : k ∈ v ∩ M) : eval (a k) w = 0 :=
    not_not.mp fun he => disjoint_left.mp (h.all_or_none hw ht hc)
      (mem_filter.mpr ⟨mem_univ _,he⟩) (mem_inter.mp hk).2
  by_cases hh : (active a y ∩ M).card ≤ 2
  · rw [hn hy hs hh i hi,hn hy hs hh j hj]
  have hw (k) (hk : k ∈ v ∩ M) : eval (a k) y = 1 := by
    have hv := hn (T.add_mem h.first hy) ht (by omega) k hk
    rw [eval_add] at hv
    exact (CharTwo.add_eq_zero.mp hv).symm.trans ((bits _).resolve_left (mem_filter.mp (h.sees hk)).2)
  rw [hw _ hi,hw _ hj]

end FirstTriangle

end Lemmata.MatmulRank23.Binary

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {s : Positions}
variable {x y z : Test}
variable {T : Space} {v W : Positions}


theorem test_cut (a : Labels) (T : Space) (i : Fin 22) :
    dim T ≤ dim (T ⊓ K a {i}) + 1 := by
  have hh := testing_dim a {i} T
  have he := (T.map (testing a {i})).finrank_le
  rw [finrank_pi,Fintype.card_coe,card_singleton] at he
  omega

theorem ExactBlock.max_form (h : ExactBlock d a b c u p T s 14)
    (ht : W ⊆ s) (he : ∀ i ∈ W, ∀ j ∈ W, ∀ y ∈ T, eval (a i) y = eval (a j) y) :
    W.card ≤ 3 := by
  by_contra! hh
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < W.card by omega)
  let J := T ⊓ K a {i}
  have hd : 3 ≤ dim J := by have := test_cut a T i;have := h.many;unfold J;omega
  have hf := h.scheme.global (middle_eleven (h.middle rfl)) d _ (line_rank d h.unit h.unit) J
    (inf_le_left.trans h.inside) hd
  have hs : (silent a J)ᶜ ⊆ s \ W := by
    intro k hk
    have hu := mem_compl.mp hk
    rw [mem_silent] at hu
    push Not at hu
    obtain ⟨y,hy,hy'⟩ := hu
    exact mem_sdiff.mpr ⟨h.on_subset hy.1 (mem_filter.mpr ⟨mem_univ _,hy'⟩),fun h' =>
      hy' ((he k h' i hi y hy.1).trans (mem_K.mp hy.2 i (mem_singleton_self _)))⟩
  have := card_le_card hs
  rw [card_sdiff_of_subset ht,h.size] at this
  have := card_compl_add_card (silent a J)
  rw [Fintype.card_fin] at this
  omega


namespace FirstTriangle
variable (h : FirstTriangle d a b c u p T s v x z)
include h


theorem small_cut {i : Fin 22} (hi : i ∈ s \ v) (hy : y ∈ T) (hz : eval (a i) y = 0) :
    active a y ⊆ v := by
  intro j hj
  by_contra hn
  exact (mem_filter.mp hj).2 ((h.same (mem_sdiff.mpr ⟨h.exactBlock.on_subset hy hj,hn⟩) hi hy).trans hz)

theorem split_cut (hw : 4 ≤ (v ∩ movingSet d b u).card)
    {i : Fin 22} (hi : i ∈ s \ v) (hy : y ∈ T) (hz : eval (a i) y ≠ 0) :
    2 ≤ width (rows (lost d b u)) (active a y) := by
  by_contra! hl
  have hu (j) (hj : j ∈ v ∩ movingSet d b u) : eval (a j) y = 0 := by
    by_contra hn
    have ht := h.exactBlock.line_share (h.exactBlock.on_subset hy) h.sub
      (Nat.le_of_lt_succ hl) h.one (by
        have he : insert i v ⊆ active a y ∪ v :=
          insert_subset (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hz⟩)) subset_union_right
        have := card_le_card he
        rw [card_insert_of_notMem (mem_sdiff.mp hi).2,h.size] at this;omega)
    have he := (mem_inter.mp hj).2
    rw [moving_eq] at he
    exact mem_compl.mp he (ht (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hn⟩,(mem_inter.mp hj).1⟩))
  have hc := h.exactBlock.max_form (inter_subset_left.trans h.sub : v ∩ movingSet d b u ⊆ s) (by
    intro j hj k hk t ht
    by_cases hn : eval (a i) t = 0
    · exact h.uniform ht (h.small_cut hi ht hn) hj hk
    have he : eval (a i) (t+y) = 0 := by
      rw [eval_add,(bits _).resolve_left hn,(bits _).resolve_left hz,CharTwo.add_self_eq_zero]
    have ht' := T.add_mem ht hy
    have hh := h.uniform ht' (h.small_cut hi ht' he) hj hk
    simpa [eval_add,hu j hj,hu k hk] using hh)
  omega

end FirstTriangle

end Lemmata.MatmulRank23.Binary

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {s : Positions}
variable {x y z : Test}
variable {T : Space} {v W : Positions}


theorem Oriented.lost_excess (h : Oriented d a b c) (hu : u ≠ 0)
    (hx : x ∈ block d (lineMap d u u)) (hr : rk x = 1) :
    width (rows (lost d b u)) (active a x) + 3 ≤ (rowsOn b (active a x)).rank := by
  let R := rulingSpace d u
  have hh : R ≤ block (!d) x := by
    rintro _ ⟨v,rfl⟩
    by_cases hz : v = 0
    · simp [hz]
    rw [block_swap,Bool.not_not,line_block hz]
    exact (line_block hu).mp hx
  let D := K b (active a x)
  have hl : dim (R ⊔ D) ≤ dim (block (!d) x) := Submodule.finrank_mono (sup_le hh (h.link x))
  have hd : dim (R ⊔ D) + dim (R ⊓ D) = dim R + dim D := Submodule.finrank_sup_add_finrank_inf_eq _ _
  have he : dim R = 3 := Ruling.dimension ⟨d,u,hu,rfl⟩
  have ht := line_width d b hu (active a x)
  have := block_dim (!d) x
  have := K_dim b (active a x)
  unfold R D rulingSpace at *
  omega


namespace FirstTriangle
variable (h : FirstTriangle d a b c u p T s v x z)
include h


theorem small_test (hw : 4 ≤ (v ∩ movingSet d b u).card) {i : Fin 22}
    (hi : i ∈ s \ v) (hy : y ∈ T) (hz : eval (a i) y ≠ 0) :
    7 ≤ weight a y ∧ (weight a y ≤ 8 → rk y = 1) := by
  have hl := h.split_cut hw hi hy hz
  have hm : Globally Middle := h.exactBlock.middle rfl
  have H := h.exactBlock.scheme
  have he : EvenDyads a 8 := H.global fun h => (h.middle_local (hm h.rotate) (hm h.rotate.rotate)).1
  have hn : y ≠ 0 := by intro h; simp [h,eval] at hz
  have hr := rk_pos hn
  by_cases hh : rk y = 1
  · have hb := H.lost_excess h.exactBlock.unit (h.exactBlock.inside hy) hh
    have h5 : 6 ≤ weight a y := by
      by_contra! hlt
      have ht : 2 * (rowsOn b (active a y)).rank ≤ weight a y + 3 := by
        cases d
        · exact (H.reverse.seven_table (hm H.reverse.rotate) (hm H.reverse.rotate.rotate) hh (by omega)).1
        exact (H.direct.seven_table (hm H.direct.rotate) (hm H.direct.rotate.rotate) hh (by omega)).2
      omega
    exact ⟨by have := he _ hh;omega,fun _ => hh⟩
  have hr' : rk y = 2 := by
    have := block_two (line_rank d h.exactBlock.unit h.exactBlock.unit) (h.exactBlock.inside hy)
    omega
  have hb := H.block_line_eq h.exactBlock.unit hr' (h.exactBlock.inside hy)
  have hc := (rowsOn b (active a y)).rank_le_card_height
  rw [Fintype.card_coe] at hc
  change _ ≤ weight a y at hc
  have ht : weight a y ≠ 8 := by
    intro hy
    have := H.eight_excess hm hr' hy
    omega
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


theorem atom (hw : 4 ≤ (v ∩ movingSet d b u).card) {i : Fin 22} (hi : i ∈ s \ v) :
    ∃ y ∈ T, active a y ⊆ v ∧ weight a y = 3 ∧ rk y = 1 ∧ rk (y+z) = 1 ∧
      weight a (y+z) ≤ 5 := by
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (v ∩ movingSet d b u).card by omega)
  let L := T ⊓ K a {i}
  let D := L ⊓ K a {j}
  have hd : 2 ≤ dim D := by
    have := h.exactBlock.many
    have := test_cut a T i
    have := test_cut a L j
    unfold D L at *;omega
  obtain ⟨w,hw',hn,hn'⟩ := third_point hd z
  have ht := hw'.1.1
  have hs := h.small_cut hi ht (mem_K.mp hw'.1.2 i (mem_singleton_self _))
  have hz : active a z ⊆ v := by rw [h.used];exact subset_union_right
  have hc : active a w ∪ active a z ⊆ v \ (v ∩ movingSet d b u) := by
    intro k hk
    refine mem_sdiff.mpr ⟨union_subset hs hz hk,fun hl => ?_⟩
    rcases mem_union.mp hk with hk|hk
    · exact (mem_filter.mp hk).2 ((h.uniform ht hs hl hj).trans (mem_K.mp hw'.2 _ (mem_singleton_self _)))
    have hh := (mem_inter.mp hl).2
    rw [moving_eq] at hh
    exact mem_compl.mp hh (h.zero hk)
  have he := card_le_card hc
  rw [card_sdiff_of_subset inter_subset_left,h.size] at he
  have hu := active_weight a w z
  have hz' := h.weightZ
  have H := h.exactBlock.scheme
  have hm : Globally Middle := h.exactBlock.middle rfl
  have hv : EvenDyads a 8 := H.global fun h => (h.middle_local (hm h.rotate) (hm h.rotate.rotate)).1
  have hh (t) (hn : t ≠ 0) : 0 < rk t ∧ rk t * 3 ≤ weight a t ∧ (rk t = 1 → 2 ∣ weight a t → 8 ≤ weight a t) := by
    refine ⟨rk_pos hn,?_,hv _⟩
    cases d
    · exact H.reverse.weight_ge _
    exact H.direct.weight_ge _
  rw [add_comm z] at hn'
  have := hh _ hn
  have := hh _ hn'
  by_cases h3 : weight a w = 3
  · exact ⟨w,ht,hs,h3,by omega,by omega,by omega⟩
  have hv' : active a (w+z) ⊆ v := by
    refine subset_trans (subset_union_right (s₁ := active a w)) ?_
    rw [← active_union_add];exact union_subset hs hz
  refine ⟨w+z,T.add_mem ht h.second,hv',by omega,by omega,?_⟩
  rw [add_assoc,ZModModule.add_self,add_zero]
  omega

end FirstTriangle

end Lemmata.MatmulRank23.Binary
