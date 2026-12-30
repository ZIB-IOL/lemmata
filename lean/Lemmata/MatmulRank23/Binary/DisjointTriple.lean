module

public import Lemmata.MatmulRank23.Binary.Obstructions

@[expose] public section

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {s : Positions}
variable {x y z : Test}
variable {T : Space} {v W : Positions}

namespace FirstTriangle
variable (h : FirstTriangle d a b c u p T s v x z)
include h


theorem bit : ∃ t ∈ rulingSpace d u, active b t ∩ s = s \ v := by
  obtain ⟨_,w,hw,hc,he⟩ := h.exactBlock.small h.sub (by rw [h.size])
    (h.one.trans_lt (by rw [(h.exactBlock.fourteen rfl).1];decide))
  rw [rows_onSet,← line_code] at hw
  obtain ⟨_,⟨t,ht,rfl⟩,rfl⟩ := hw
  refine ⟨t,ht,?_⟩
  ext i
  by_cases hi : i ∈ s
  · have hh := he ⟨i,hi⟩
    rw [mem_support] at hh
    simp [active,hi,show eval (b i) t ≠ 0 ↔ i ∉ v from hh]
  simp [hi]

theorem other (t : Test) (ht : t ∈ rulingSpace d u) (he : active b t ∩ s = s \ v) :
    ∃ r ∈ rulingSpace d u, active b r ∩ v = v ∩ movingSet d b u ∧
      (active b r ∩ (s \ v)).card ≤ 1 := by
  have hh := h.three
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (v ∩ movingSet d b u).card by omega)
  obtain ⟨k,hk⟩ := Function.ne_iff.mp (mem_movingSet.mp (mem_inter.mp hi).2)
  have hl := row_mem (lost d b u) k
  rw [← line_code] at hl
  obtain ⟨r,hr,hr'⟩ := hl
  have hu : active b r ∩ v = v ∩ movingSet d b u := by
    ext j
    constructor
    · rintro hj
      obtain ⟨hj,hv⟩ := mem_inter.mp hj
      refine mem_inter.mpr ⟨hv,?_⟩
      rw [moving_eq]
      exact mem_compl.mpr (fun hn => (mem_filter.mp hj).2 (mem_silent.mp hn r hr))
    intro hj
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,fun h0 => hk
      (((congrFun (h.point_equal hi hj) k).trans (congrFun hr' j).symm).trans h0)⟩,(mem_inter.mp hj).1⟩
  by_cases hn : (active b r ∩ (s \ v)).card ≤ 1
  · exact ⟨r,hr,hu,hn⟩
  have hh (j) (hj : j ∈ s) : eval (b j) t ≠ 0 ↔ j ∉ v := by
    simpa [active,hj] using (show j ∈ active b t ∩ s ↔ j ∈ s \ v by rw [he])
  refine ⟨r+t,(rulingSpace d u).add_mem hr ht,?_,?_⟩
  · rw [← hu]
    ext j
    by_cases hj : j ∈ v
    · have h0 := not_not.mp (mt (hh j (h.sub hj)).mp (not_not.mpr hj))
      simp [active,eval_add,h0]
    simp [hj]
  have hs : active b (r+t) ∩ (s \ v) ⊆ (s \ v) \ (active b r ∩ (s \ v)) := by
    intro j hj
    obtain ⟨ha,hv⟩ := mem_inter.mp hj
    obtain ⟨hs,hj⟩ := mem_sdiff.mp hv
    refine mem_sdiff.mpr ⟨hv,fun he => (mem_filter.mp ha).2 ?_⟩
    rw [eval_add,(bits _).resolve_left (mem_filter.mp (mem_inter.mp he).1).2,
      (bits _).resolve_left ((hh j hs).mpr hj),CharTwo.add_self_eq_zero]
  have := card_le_card hs
  rw [card_sdiff_of_subset inter_subset_right,card_sdiff_of_subset h.sub,h.exactBlock.size,h.size] at this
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


theorem rel {r : Test} (hr : r ∈ rulingSpace d u) (hy : y ∈ T) :
    encode a y * encode b r ∈ perp (rows (table d c)) := by
  apply (h.exactBlock.scheme.slice h.exactBlock.pivot).orthogonal
  apply Submodule.mul_mem_mul
  · rw [← h.exactBlock.scheme.plane_code h.exactBlock.pivot h.exactBlock.unit]
    exact ⟨_,h.exactBlock.inside hy,rfl⟩
  rw [← line_code]
  exact ⟨_,hr,rfl⟩

theorem repeated {r : Test} (hr : r ∈ rulingSpace d u)
    (hu : active b r ∩ v = v ∩ movingSet d b u) {j : Fin 22}
    (hj : active b r ∩ (s \ v) = {j}) :
    ∃ i ∈ v ∩ movingSet d b u, c i = c j := by
  have hj' := mem_inter.mp (hj.symm ▸ mem_singleton_self j : j ∈ active b r ∩ (s \ v))
  obtain ⟨hj1,hj2⟩ := mem_sdiff.mp hj'.2
  obtain ⟨y,hy⟩ := h.exactBlock.cover ⟨j,hj1⟩
  let W := v ∩ movingSet d b u
  let U := insert j W
  have hj0 : j ∉ W := fun he => hj2 (mem_inter.mp he).1
  have hc : U.card = 4 := by rw [show U = _ from rfl,card_insert_of_notMem hj0,h.three]
  have hxy : eval (a j) x = 0 := by
    by_contra hn
    rw [h.used] at hj2
    exact hj2 (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hn⟩))
  by_contra! hne
  have hd : DistinctOn (table d c) U := by
    intro k hk l hl e
    rcases mem_insert.mp hk with hkk|hkk <;> rcases mem_insert.mp hl with hll|hll
    · exact hkk.trans hll.symm
    · subst k; exact False.elim (hne l hll (table_eq d e).symm)
    · subst l; exact False.elim (hne k hkk (table_eq d e))
    exact h.distinct k hkk l hll e
  have hh (t) (ht : t ∈ T) (he : eval (a j) t ≠ 0) : 3 ≤ (active a t ∩ active b r).card := by
    have hs : support (encode a t * encode b r) = active a t ∩ active b r := by
      ext k; simp [active,encode]
    have hu' : support (encode a t * encode b r) ⊆ U := by
      rw [hs]
      intro k hk
      obtain ⟨ha,hb⟩ := mem_inter.mp hk
      by_cases hv : k ∈ v
      · exact mem_insert_of_mem (show k ∈ v ∩ movingSet d b u by rw [← hu];exact mem_inter.mpr ⟨hb,hv⟩)
      have hh : k ∈ active b r ∩ (s \ v) :=
        mem_inter.mpr ⟨hb,mem_sdiff.mpr ⟨h.exactBlock.on_subset ht ha,hv⟩⟩
      rw [hj,mem_singleton] at hh
      exact mem_insert.mpr (.inl hh)
    by_contra! hl
    have hn : Covers (table d c) := fun i => h.exactBlock.scheme.table_cover univ ⟨i,mem_univ _⟩
    have hz := no_tiny hn hd (h.rel hr ht) hu' (by rw [hs];omega)
    exact mul_ne_zero he (mem_filter.mp hj'.1).2 (congrFun hz j)
  have he : eval (a j) y.val ≠ 0 := hy
  have h1 := hh y y.property he
  have h2 := hh (y+x) (T.add_mem y.property h.first) (by rwa [eval_add,hxy,add_zero])
  have hs : active a y ∩ active b r ∪ active a (y+x) ∩ active b r ⊆ U := by
    intro k hk
    have hz (t) (ht : t ∈ T) (hk : k ∈ active a t ∩ active b r) : k ∈ U := by
      obtain ⟨ha,hb⟩ := mem_inter.mp hk
      by_cases hv : k ∈ v
      · exact mem_insert_of_mem (show k ∈ v ∩ movingSet d b u by rw [← hu];exact mem_inter.mpr ⟨hb,hv⟩)
      have hh : k ∈ active b r ∩ (s \ v) :=
        mem_inter.mpr ⟨hb,mem_sdiff.mpr ⟨h.exactBlock.on_subset ht ha,hv⟩⟩
      rw [hj,mem_singleton] at hh
      exact mem_insert.mpr (.inl hh)
    exact (mem_union.mp hk).elim (hz _ y.property) (hz _ (T.add_mem y.property h.first))
  have hi : active a y ∩ active b r ∩ (active a (y+x) ∩ active b r) ⊆ {j} := by
    intro k hk
    obtain ⟨hk,hl⟩ := mem_inter.mp hk
    rcases mem_insert.mp (hs (mem_union_left _ hk)) with h|h'
    · exact mem_singleton.mpr h
    exact False.elim ((mem_filter.mp (mem_inter.mp hl).1).2 (by
      rw [eval_add,(bits _).resolve_left (mem_filter.mp (mem_inter.mp hk).1).2,
        (bits _).resolve_left (mem_filter.mp (h.sees h')).2,CharTwo.add_self_eq_zero]))
  have h3 := card_le_card hi
  rw [card_singleton] at h3
  have := card_le_card hs
  have := card_union_add_card_inter (active a y ∩ active b r) (active a (y+x) ∩ active b r)
  omega

end FirstTriangle

end Lemmata.MatmulRank23.Binary

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {s : Positions}
variable {x y z : Test}
variable {T : Space} {v W : Positions}


structure CleanPair (d : Bool) (a b c : Labels) (u : Vec) (p : Axis) (T : Space)
    (s : Positions) (r t : Test) : Prop where
  basic : ExactBlock d a b c u p T s 14
  first : r ∈ rulingSpace d u
  second : t ∈ rulingSpace d u
  left : (active b r ∩ s).card = 3
  right : (active b t ∩ s).card = 3
  apart : Disjoint (active b r ∩ s) (active b t ∩ s)

theorem FirstTriangle.clean (h : FirstTriangle d a b c u p T s v x z) :
    ∃ a' b' r t, CleanPair d a' b' c u p T s r t ∧ ∀ y, active b y = sᶜ → active b' y = sᶜ := by
  obtain ⟨t,ht,he⟩ := h.bit
  obtain ⟨r,hr,hu,hc⟩ := h.other t ht he
  have H {a' b'} (hh : ExactBlock d a' b' c u p T s 14)
      (h1 : active b' r ∩ s = v ∩ movingSet d b u) (h2 : active b' t ∩ s = s \ v) :
      CleanPair d a' b' c u p T s r t := by
    refine ⟨hh,hr,ht,by rw [h1,h.three],by rw [h2,card_sdiff_of_subset h.sub,h.exactBlock.size,h.size],?_⟩
    rw [h1,h2]
    exact disjoint_left.mpr fun i hi hj => (mem_sdiff.mp hj).2 (mem_inter.mp hi).1
  by_cases hn : (active b r ∩ (s \ v)).card = 0
  · refine ⟨_,_,_,_,H h.exactBlock ?_ he,fun _ h => h⟩
    rw [← hu]
    refine Subset.antisymm (fun i hi => ?_) (inter_subset_inter_left h.sub)
    obtain ⟨ha,hb⟩ := mem_inter.mp hi
    refine mem_inter.mpr ⟨ha,not_not.mp fun hi => ?_⟩
    exact (card_pos.mpr ⟨i,mem_inter.mpr ⟨ha,mem_sdiff.mpr ⟨hb,hi⟩⟩⟩).ne' hn
  obtain ⟨j,hj⟩ := card_eq_one.mp (show (active b r ∩ (s \ v)).card = 1 by omega)
  obtain ⟨i,hi,hij⟩ := h.repeated hr hu hj
  have hj' := mem_inter.mp (hj.symm ▸ mem_singleton_self j : j ∈ active b r ∩ (s \ v))
  obtain ⟨hj1,hj2⟩ := mem_sdiff.mp hj'.2
  have hi1 := (mem_inter.mp hi).1
  have hi2 := h.sub hi1
  have hh := h.exactBlock.flip (i := ⟨i,hi2⟩) (j := ⟨j,hj1⟩)
    (fun e => hj2 (by rw [← show i = j from congrArg Subtype.val e];exact hi1)) hij
  refine ⟨_,_,_,_,H hh ?_ ?_,preserve_test hi2⟩
  · rw [← hu]
    ext k
    by_cases hk : k = j
    · subst k
      have ha := (mem_filter.mp (mem_inter.mp (hu.symm ▸ hi : i ∈ active b r ∩ v)).1).2
      have hb := (mem_filter.mp hj'.1).2
      have h0 : eval (b j + b i) r = 0 := by
        rw [show eval (b j + b i) r = eval (b j) r + eval (b i) r by
          simp [eval,add_mul,sum_add_distrib],(bits _).resolve_left ha,(bits _).resolve_left hb,
          CharTwo.add_self_eq_zero]
      simp [active,h0,hj2]
    rw [mem_inter,mem_inter]
    have hh : k ∈ active (addAt b j i) r ↔ k ∈ active b r := by simp [active,addAt_other hk]
    rw [hh]
    exact ⟨fun h => ⟨h.1,not_not.mp fun hv => hk (mem_singleton.mp (hj ▸
      (mem_inter.mpr ⟨h.1,mem_sdiff.mpr ⟨h.2,hv⟩⟩ : k ∈ active b r ∩ (s \ v))))⟩,
      fun hk => ⟨hk.1,h.sub hk.2⟩⟩
  rw [← he]
  have h0 : eval (b i) t = 0 := not_not.mp fun hn =>
    (mem_sdiff.mp (he ▸ (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hn⟩,hi2⟩ : i ∈ active b t ∩ s))).2 hi1
  have ha : eval (b j + b i) t = eval (b j) t := by
    have := show eval (b j + b i) t = eval (b j) t + eval (b i) t by simp [eval,add_mul,sum_add_distrib]
    rwa [h0,add_zero] at this
  ext k
  by_cases hk : k = j
  · subst k; simp [active,ha]
  simp [active,addAt_other hk]

end Lemmata.MatmulRank23.Binary
