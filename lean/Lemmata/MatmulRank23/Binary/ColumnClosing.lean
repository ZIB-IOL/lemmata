module

public import Lemmata.MatmulRank23.Binary.ColumnProjection

@[expose] public section

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

def selectedSpace (b : Labels) (s : Positions) := rows (fun i : s => b i)

theorem part_mem (d : Bool) (b c : Labels) (l : Vec) (s : Positions) (v : Vec) :
    readPart d b c l s v ∈ selectedSpace b s :=
  Submodule.sum_mem _ (fun i hi => Submodule.smul_mem _ _
    (row_mem (fun j : s => b j) ⟨i,hi⟩))

theorem dim_selected (b : Labels) (s : Positions) : dim (selectedSpace b s) ≤ s.card :=
  (rows_card _).trans_eq (Fintype.card_coe _)

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {s : Positions}
variable {x y z : Test}
variable {T : Space} {v W : Positions}

variable {g : Fin 4 → Positions} {l : Vec} {i j : Fin 4}
namespace Four
variable (h : Four d a b c u p z g)
include h
variable {f : Fin 4 → Test} (hf : ∀ i, LiftAt d a b u z (g i) (f i))
    (hl : l ≠ 0) (hs : active a z ⊆ silent c (rulingSpace (!d) l))
include hf hl hs

omit hl in
theorem read_spares (hy : y ∈ coreAt d a b u) {v : Vec}
    (hv : lineMap (!d) l v ∈ K c (g i)) :
    readPart d b c l (spare d a b u z \ active a y) v =
      lineMap d (vecAt d l (f i + y)) v := by
  rw [← h.scheme.column_eval]
  unfold readPart
  apply sum_subset
  · intro j hj
    obtain ⟨hj,hj'⟩ := mem_sdiff.mp hj
    have hz : eval (a j) y = 0 := not_not.mp fun hn => hj' (mem_filter.mpr ⟨mem_univ _,hn⟩)
    exact mem_filter.mpr ⟨mem_univ _,by rw [eval_add,hz,add_zero]; exact (mem_filter.mp ((hf i).spares hj)).2⟩
  intro j hj hj'
  have ha := (mem_filter.mp hj).2
  have hn : eval (c j) (lineMap (!d) l v) = 0 := by
    by_cases hz : j ∈ active a z
    · exact mem_silent.mp (hs hz) _ (LinearMap.mem_range_self _ v)
    by_cases hm : j ∈ movingSet d b u
    · apply mem_K.mp hv
      rw [← (hf i).used]
      rw [eval_add,mem_K.mp hy.2 _ hm,add_zero] at ha
      exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,ha⟩,hm⟩
    have hh : j ∈ spare d a b u z := mem_sdiff.mpr ⟨mem_compl.mpr hm,hz⟩
    have hl : j ∈ active a y := not_not.mp fun hn => hj' (mem_sdiff.mpr ⟨hh,hn⟩)
    exact False.elim (ha (by rw [eval_add,(bits _).resolve_left (mem_filter.mp hl).2,
      (bits _).resolve_left (mem_filter.mp ((hf i).spares hh)).2,CharTwo.add_self_eq_zero]))
  rw [hn,zero_smul]

theorem spare_formula (hy : y ∈ coreAt d a b u) {v : Vec}
    (hv : lineMap (!d) l v ∈ K c (g i)) :
    readPart d b c l (spare d a b u z \ active a y) v =
      lineMap d (vecAt d l (f i)) v := by
  rw [h.read_spares hf hs hy hv,map_add,h.kill_core hl hs hy,add_zero]

end Four

end Lemmata.MatmulRank23.Binary

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {s : Positions}
variable {x y z : Test}
variable {T : Space} {v W : Positions}

variable {g : Fin 4 → Positions} {l : Vec} {i j : Fin 4}
namespace Four
variable (h : Four d a b c u p z g)
include h
variable {f : Fin 4 → Test} (hf : ∀ i, LiftAt d a b u z (g i) (f i))
    (hl : l ≠ 0) (hs : active a z ⊆ silent c (rulingSpace (!d) l))
include hf hl hs

theorem point_mem (hy : y ∈ coreAt d a b u) {v : Vec}
    (hv : lineMap (!d) l v ∈ K c (g i)) :
    lineMap d (vecAt d l (f i)) v ∈ selectedSpace b (spare d a b u z \ active a y) := by
  rw [← h.spare_formula hf hl hs hy hv]
  exact part_mem _ _ _ _ _ _

theorem point_ne {v : Vec} (hv : v ≠ 0) (hi : vecAt d l (f i) ≠ 0) :
    lineMap d (vecAt d l (f i)) v ≠ 0 :=
  fun e => hv (lineMap_injective d hi (e.trans (map_zero _).symm))

theorem apart_point {v : Vec} (hv : v ≠ 0) (hi : vecAt d l (f i) ≠ 0)
    (hj : vecAt d l (f j) ≠ 0) (hne : vecAt d l (f i) ≠ vecAt d l (f j)) :
    lineMap d (vecAt d l (f i)) v ∉ rulingSpace d (vecAt d l (f j)) :=
  fun he => hne (ruling_intersection hi hj (LinearMap.mem_range_self _ _) he (h.point_ne hf hl hs hv hi))

theorem no_spare (hy : y ∈ coreAt d a b u) : active a y ⊆ active a z := by
  obtain ⟨i,hi,_⟩ := h.distinct_column hf hl hs 0
  obtain ⟨j,hj,hij⟩ := h.distinct_column hf hl hs (vecAt d l (f i))
  obtain ⟨v,hv,hv'⟩ := h.witness hl i
  obtain ⟨w,hw,hw'⟩ := h.witness hl j
  have ht := two_vectors (h.point_mem hf hl hs hy hv') (h.point_mem hf hl hs hy hw')
    (h.point_ne hf hl hs hv hi) (h.point_ne hf hl hs hw hj)
    (fun e => h.apart_point hf hl hs hw hj hi hij (e ▸ LinearMap.mem_range_self _ _))
  have he : spare d a b u z \ active a y = spare d a b u z :=
    eq_of_subset_of_card_le sdiff_subset (h.two_spare.le.trans (ht.trans (dim_selected _ _)))
  intro k hk
  by_contra hn
  have hh : k ∈ spare d a b u z := mem_sdiff.mpr ⟨active_compl hy.2 hk,hn⟩
  rw [← he] at hh
  exact (mem_sdiff.mp hh).2 hk

theorem spare_eq {v : Vec} (hv : lineMap (!d) l v ∈ K c (g i)) :
    readPart d b c l (spare d a b u z) v = lineMap d (vecAt d l (f i)) v := by
  have he := h.spare_formula hf hl hs (Submodule.zero_mem _) hv
  have hh : active a 0 = ∅ := by ext; simp [active,eval]
  rwa [hh,sdiff_empty] at he

theorem spare_mem {v : Vec} (hv : lineMap (!d) l v ∈ K c (g i)) :
    lineMap d (vecAt d l (f i)) v ∈ selectedSpace b (spare d a b u z) := by
  rw [← h.spare_eq hf hl hs hv]
  exact part_mem _ _ _ _ _ _

end Four

end Lemmata.MatmulRank23.Binary

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {s : Positions}
variable {x y z : Test}
variable {T : Space} {v W : Positions}

variable {g : Fin 4 → Positions} {l : Vec} {i j : Fin 4}
namespace Four
variable (h : Four d a b c u p z g)
include h
variable {f : Fin 4 → Test} (hf : ∀ i, LiftAt d a b u z (g i) (f i))
    (hl : l ≠ 0) (hs : active a z ⊆ silent c (rulingSpace (!d) l))
include hf hl hs

theorem col_full (hi : vecAt d l (f i) ≠ 0) : 2 ≤ width (rows (lost (!d) c l)) (g i) := by
  obtain ⟨j,hj,hij⟩ := h.distinct_column hf hl hs (vecAt d l (f i))
  obtain ⟨w,hw,hw'⟩ := h.witness hl j
  by_contra! hlt
  have hh := line_width (!d) c hl (g i)
  let L := rulingSpace (!d) l ⊓ K c (g i)
  have hd : 2 ≤ dim L := by unfold L rulingSpace;omega
  obtain ⟨v,hv,hv'⟩ := h.witness hl i
  obtain ⟨y,hy,hy',hne⟩ := third_point hd (lineMap (!d) l v)
  obtain ⟨t,ht⟩ := hy.1
  have ht' : t ≠ 0 := by intro e;exact hy' (ht.symm.trans (by rw [e,map_zero]))
  have hne' : v ≠ t := fun e => hne (by rw [e,ht,ZModModule.add_self])
  have hw'' : lineMap (!d) l t ∈ K c (g i) := by rw [ht];exact hy.2
  have hl' := three_dim (B := rulingSpace d (vecAt d l (f i)))
    (h.spare_mem hf hl hs hv') (h.spare_mem hf hl hs hw'') (h.spare_mem hf hl hs hw')
    (h.point_ne hf hl hs hv hi) (h.point_ne hf hl hs ht' hi)
    (fun e => hne' (lineMap_injective _ hi e))
    (LinearMap.mem_range_self _ _) (LinearMap.mem_range_self _ _)
    (h.apart_point hf hl hs hw hj hi hij)
  exact (by decide : ¬3 ≤ 2) (hl'.trans ((dim_selected _ _).trans h.two_spare.le))

theorem two_only {k : Fin 4} (hi : vecAt d l (f i) ≠ 0) (hj : vecAt d l (f j) ≠ 0)
    (hk : vecAt d l (f k) ≠ 0) (hij : vecAt d l (f i) ≠ vecAt d l (f j)) :
    vecAt d l (f k) = vecAt d l (f i) ∨ vecAt d l (f k) = vecAt d l (f j) := by
  obtain ⟨v,hv,hv'⟩ := h.witness hl i
  obtain ⟨w,hw,hw'⟩ := h.witness hl j
  obtain ⟨t,ht,ht'⟩ := h.witness hl k
  let D := selectedSpace b (spare d a b u z)
  have hn := h.apart_point hf hl hs hv hi hj hij
  have hd : Duo D (lineMap d (vecAt d l (f i)) v) (lineMap d (vecAt d l (f j)) w) :=
    ⟨h.spare_mem hf hl hs hv',h.spare_mem hf hl hs hw',h.point_ne hf hl hs hv hi,
      h.point_ne hf hl hs hw hj,fun e => hn (by rw [e];exact LinearMap.mem_range_self _ _)⟩
  have he : finrank F₂ D = 2 := le_antisymm ((dim_selected _ _).trans h.two_spare.le)
    (two_vectors hd.left hd.right hd.one hd.other hd.diff)
  by_contra! hlt
  have hk1 := h.apart_point hf hl hs ht hk hi hlt.1
  have hk2 := h.apart_point hf hl hs ht hk hj hlt.2
  rcases hd.all he (h.spare_mem hf hl hs ht') with e|e|e|e
  · exact h.point_ne hf hl hs ht hk e
  · exact hk1 (by rw [e];exact LinearMap.mem_range_self _ _)
  · exact hk2 (by rw [e];exact LinearMap.mem_range_self _ _)
  have heq : v = w := (line_sum_same hi hv hj hw (by rw [← e];exact line_rank d hk ht)).resolve_left hij
  subst w
  exact hd.diff ((h.spare_eq hf hl hs hv').symm.trans (h.spare_eq hf hl hs hw'))

end Four

end Lemmata.MatmulRank23.Binary

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

def onPositions (d : Bool) (a : Labels) (u : Vec) (s : Positions) : Space :=
  block d (lineMap d u u) ⊓ K a sᶜ

theorem mem_onPositions {d : Bool} {a : Labels} {u : Vec} {s : Positions} {y : Test} :
    y ∈ onPositions d a u s ↔ y ∈ block d (lineMap d u u) ∧ active a y ⊆ s := by
  refine ⟨fun hy => ⟨hy.1,by simpa using active_compl hy.2⟩,fun h => ⟨h.1,mem_K.mpr ?_⟩⟩
  exact fun k hk => not_not.mp fun hn => mem_compl.mp hk (h.2 (mem_filter.mpr ⟨mem_univ _,hn⟩))

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {s : Positions}
variable {x y z : Test}
variable {T : Space} {v W : Positions}

variable {g : Fin 4 → Positions} {l : Vec} {i j : Fin 4}
namespace Four
variable (h : Four d a b c u p z g)
include h
variable {f : Fin 4 → Test} (hf : ∀ i, LiftAt d a b u z (g i) (f i))
    (hl : l ≠ 0) (hs : active a z ⊆ silent c (rulingSpace (!d) l))
include hf hl hs

omit hl hs in
theorem pair (hne : i ≠ j) :
    let s := (movingSet d b u)ᶜ ∪ (g i ∪ g j)
    ∃ T, ExactBlock d a b c u p T s 14 := by
  intro s
  let L := onPositions d a u s
  have hc : s.card = 14 := by
    have hh := union_subset (h.clusters i).sub (h.clusters j).sub
    rw [show s = _ from rfl,card_union_of_disjoint (disjoint_left.mpr fun k hk hl => mem_compl.mp hk (hh hl)),
      card_union_of_disjoint (h.apart i j hne),h.capacity,(h.clusters i).size,(h.clusters j).size]
  have hu : coreAt d a b u ≤ L := fun x hx =>
    mem_onPositions.mpr ⟨hx.1,(active_compl hx.2).trans subset_union_left⟩
  have hd : 4 ≤ dim L := by
    have ht (k) (hk : k ∈ ({i,j} : Finset (Fin 4))) : f k ∈ L := by
      refine mem_onPositions.mpr ⟨(hf k).inside,?_⟩
      intro m hm
      by_cases hl : m ∈ movingSet d b u
      · have hv : m ∈ g k := by rw [← (hf k).used];exact mem_inter.mpr ⟨hm,hl⟩
        refine mem_union_right _ ?_
        simp at hk
        rcases hk with rfl|rfl
        · exact mem_union_left _ hv
        exact mem_union_right _ hv
      exact mem_union_left _ (mem_compl.mpr hl)
    have := h.grow hf hu _ ht
    simpa [hne] using this
  have he := h.scheme.global h.bound d _ (line_rank d h.unit h.unit) L inf_le_left hd
  refine ⟨L,h.scheme,h.pivot,h.bound,inf_le_left,hd,?_,hc⟩
  symm
  apply eq_of_subset_of_card_le
  · intro k hk
    by_contra ht
    exact mem_compl.mp hk (mem_silent.mpr fun x hx => not_not.mp fun hn =>
      ht ((mem_onPositions.mp hx).2 (mem_filter.mpr ⟨mem_univ _,hn⟩)))
  rw [card_compl,Fintype.card_fin];omega

theorem one_zero (hne : i ≠ j) (hi : vecAt d l (f i) = 0) (hj : vecAt d l (f j) = 0) : False := by
  let s := (movingSet d b u)ᶜ ∪ (g i ∪ g j)
  obtain ⟨T,H⟩ := h.pair hf hne
  let J := onPositions d a u s ⊓ LinearMap.ker (vecAt d l)
  have hc : coreAt d a b u ≤ J := fun x hx =>
    ⟨mem_onPositions.mpr ⟨hx.1,(active_compl hx.2).trans subset_union_left⟩,h.kill_core hl hs hx⟩
  have hh (k) (hk : k ∈ ({i,j} : Finset (Fin 4))) : f k ∈ J := by
    have he : g k ⊆ g i ∪ g j := by simp at hk;rcases hk with rfl|rfl;exact subset_union_left;exact subset_union_right
    refine ⟨mem_onPositions.mpr ⟨(hf k).inside,?_⟩,?_⟩
    · intro m hm
      by_cases hl : m ∈ movingSet d b u
      · exact mem_union_right _ (he (by rw [← (hf k).used];exact mem_inter.mpr ⟨hm,hl⟩))
      exact mem_union_left _ (mem_compl.mpr hl)
    simp at hk;rcases hk with rfl|rfl;exact hi;exact hj
  obtain ⟨r,hr⟩ := Function.ne_iff.mp hl
  have hr := (bits _).resolve_left hr
  let G := tiles (projected d a u p) l r
  have ht : J.map (encode a) ≤ shorten G sᶜ := by
    refine le_inf (h.scheme.in_grid h.pivot hr (inf_le_left.trans inf_le_left)
      (fun x hx => (vecAt_zero hl).mp hx.2)) ?_
    rintro _ ⟨x,hx,rfl⟩
    exact LinearMap.mem_ker.mpr (funext fun k => mem_K.mp hx.1.2 k k.property)
  have hd := h.grow hf hc _ hh
  simp [hne] at hd
  have h1 := Submodule.finrank_mono ht
  rw [h.scheme.enc_dim] at h1
  have h2 : width G sᶜ + finrank F₂ (shorten G sᶜ) = finrank F₂ G := map_dim G _
  have h3 : finrank F₂ G ≤ 4 := rows_card _
  change dim J ≤ finrank F₂ (shorten G sᶜ) at h1
  have h4 : 0 < width G sᶜ := H.grid_positive hr
  omega

end Four

end Lemmata.MatmulRank23.Binary

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {s : Positions}
variable {x y z : Test}
variable {T : Space} {v W : Positions}

variable {l : Vec} {r : Axis}

theorem Oriented.square_jet_cost (h : Oriented d a b c) (hp : u p = 1) (hr : l r = 1)
    (J : Space) (hd : 3 ≤ dim J) (hu : J ≤ onPositions d a u s)
    (hl : J ≤ block (!d) (lineMap (!d) l l)) :
    ∃ v ⊆ s, 9 + width (rows (lost (!d) c l)) v + width (rows (lost d b u)) v ≤ v.card := by
  let G := tiles (projected d a u p) l r
  have ht : J.map (encode a) ≤ shorten G sᶜ := by
    refine le_inf (h.in_grid hp hr (hu.trans inf_le_left) hl) ?_
    rintro _ ⟨x,hx,rfl⟩
    exact LinearMap.mem_ker.mpr (funext fun k => mem_K.mp (hu hx).2 k k.property)
  have h1 := Submodule.finrank_mono ht
  rw [h.enc_dim] at h1
  change dim J ≤ finrank F₂ (shorten G sᶜ) at h1
  have h2 : width G sᶜ + finrank F₂ (shorten G sᶜ) = finrank F₂ G := map_dim G _
  have h3 : finrank F₂ G ≤ 4 := rows_card _
  have hw : width G sᶜ ≤ 1 := by omega
  let m := projected d a u p
  let g := grid m l r
  obtain ⟨x,hx,hg⟩ := grid_one (g := g) hw
  obtain ⟨i,j,hij⟩ := through_some x hx
  obtain ⟨_,h1,h2⟩ := in_through.mp hij
  let v := univ.filter (fun k => test g (strike i j) k ≠ 0 ∨ test g (tangentAt i j) k ≠ 0)
  have hv (k) : k ∈ v ↔ test g (strike i j) k ≠ 0 ∨ test g (tangentAt i j) k ≠ 0 :=
    mem_filter.trans (and_iff_right (mem_univ _))
  have hs' : v ⊆ s := by
    intro k hk
    by_contra ht
    have hu := (hv k).mp hk
    rw [test_apply,test_apply] at hu
    rcases hg k (mem_compl.mpr ht) with hh|hh
    · simp [hh,pairCell] at hu
    · simp [hh,h1,h2] at hu
  have hx' (k) (hk : k ∉ v) : test g (strike i j) k = 0 :=
    not_not.mp fun ht => hk ((hv _).mpr (.inl ht))
  have hy' (k) (hk : k ∉ v) : test g (tangentAt i j) k = 0 :=
    not_not.mp fun ht => hk ((hv _).mpr (.inr ht))
  have H := h.slice hp
  have hb := (H.grid_all l r).jet (jet_at i j) (s := v) hy' hx' (fun k => (hv k).mp)
  refine ⟨v,hs',?_⟩
  have hm := Submodule.finrank_mono (Submodule.map_mono (f := Code.restrict F₂ v) (H.base_all hr))
  rw [show column (table d c) l = lost (!d) c l from funext (column_lost d c l)] at hm
  exact (Nat.add_le_add_right (Nat.add_le_add_left hm _) _).trans hb



end Lemmata.MatmulRank23.Binary

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {s : Positions}
variable {x y z : Test}
variable {T : Space} {v W : Positions}

variable {g : Fin 4 → Positions} {l : Vec} {i j : Fin 4}
namespace Four
variable (h : Four d a b c u p z g)
include h
variable {f : Fin 4 → Test} (hf : ∀ i, LiftAt d a b u z (g i) (f i))
    (hl : l ≠ 0) (hs : active a z ⊆ silent c (rulingSpace (!d) l))
include hf hl hs

theorem smallJet (hne : i ≠ j) (he : vecAt d l (f i) = vecAt d l (f j)) :
    ∃ v ⊆ active a z ∪ (g i ∪ g j),
      9 + width (rows (lost (!d) c l)) v + width (rows (lost d b u)) v ≤ v.card := by
  let s := active a z ∪ (g i ∪ g j)
  let J := onPositions d a u s ⊓ LinearMap.ker (vecAt d l)
  have hc : coreAt d a b u ≤ J := fun x hx =>
    ⟨mem_onPositions.mpr ⟨hx.1,(h.no_spare hf hl hs hx).trans subset_union_left⟩,
      h.kill_core hl hs hx⟩
  have hh : f i + f j ∈ J := by
    refine ⟨mem_onPositions.mpr ⟨Submodule.add_mem _ (hf i).inside (hf j).inside,?_⟩,
      LinearMap.mem_ker.mpr (by rw [map_add,he,ZModModule.add_self])⟩
    intro k hk
    have ha := (mem_filter.mp hk).2
    rw [eval_add] at ha
    by_cases hz : k ∈ active a z
    · exact mem_union_left _ hz
    by_cases hm : k ∈ movingSet d b u
    · refine mem_union_right _ ?_
      rw [← (hf i).used,← (hf j).used]
      by_cases h0 : eval (a k) (f i) = 0
      · rw [h0,zero_add] at ha
        exact mem_union_right _ (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,ha⟩,hm⟩)
      exact mem_union_left _ (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,h0⟩,hm⟩)
    have h' : k ∈ spare d a b u z := mem_sdiff.mpr ⟨mem_compl.mpr hm,hz⟩
    exact False.elim (ha (by rw [(bits _).resolve_left (mem_filter.mp ((hf i).spares h')).2,
        (bits _).resolve_left (mem_filter.mp ((hf j).spares h')).2,CharTwo.add_self_eq_zero]))
  have hlt : coreAt d a b u < J := by
    refine lt_of_le_not_ge hc (fun ht => ?_)
    obtain ⟨k,hk⟩ := h.nonzero_at i
    have h0 := mem_K.mp (ht hh).2 k ((h.clusters i).sub hk)
    rw [eval_add,h.misses (hf j) hk hne.symm,add_zero] at h0
    exact h.detected (hf i) hk h0
  have hd : dim (coreAt d a b u) < dim J := Submodule.finrank_lt_finrank_of_lt hlt
  obtain ⟨r,hr⟩ := Function.ne_iff.mp hl
  exact h.scheme.square_jet_cost h.pivot ((bits _).resolve_left hr) J
    (by have := h.kernel;omega) inf_le_left (fun _ hx => (vecAt_zero hl).mp hx.2)

omit hf hl hs in
theorem width_both (hne : i ≠ j) {v : Positions} (hv : v ⊆ active a z ∪ (g i ∪ g j))
    (hv' : 11 ≤ v.card) : 2 ≤ width (rows (lost d b u)) v := by
  have hx : ∀ i, ∃ y, LiftAt d a b u z (g i) y := h.lift
  choose f hf using hx
  obtain ⟨T,H⟩ := h.pair hf hne
  have nonempty (i : Fin 4) (j : Fin 4) (hv : v ⊆ active a z ∪ (g i ∪ g j)) :
      ∃ k ∈ g i, k ∈ v := by
    by_contra! hh
    have hu : v ⊆ active a z ∪ g j := by
      intro k hk
      rcases mem_union.mp (hv hk) with ha|hb
      · exact mem_union_left _ ha
      exact mem_union_right _ ((mem_union.mp hb).resolve_left fun hi => hh _ hi hk)
    have := (card_le_card hu).trans (card_union_le _ _)
    rw [(h.clusters j).size,show (active a z).card = 6 from h.six] at this;omega
  obtain ⟨k,hk,hk'⟩ := nonempty i j hv
  obtain ⟨m,hm,hm'⟩ := nonempty j i (by rwa [union_comm (g j)])
  apply (H.fourteen rfl).1.ge.trans
  apply width_contract
  intro w hw hz
  rw [← line_code] at hw
  obtain ⟨y,hy,rfl⟩ := hw
  intro n hn
  rcases mem_union.mp hn with ha|hb
  · rw [moving_eq,compl_compl] at ha
    exact mem_silent.mp ha _ hy
  rcases mem_union.mp hb with hi|hj
  · exact (ruling_constant hy ((h.clusters i).same _ hi _ hk)).trans (hz _ hk')
  exact (ruling_constant hy ((h.clusters j).same _ hj _ hm)).trans (hz _ hm')

end Four

end Lemmata.MatmulRank23.Binary

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {s : Positions}
variable {x y z : Test}
variable {T : Space} {v W : Positions}

variable {g : Fin 4 → Positions} {l : Vec} {i j : Fin 4}
namespace Four
variable (h : Four d a b c u p z g)
include h
variable {f : Fin 4 → Test} (hf : ∀ i, LiftAt d a b u z (g i) (f i))
    (hl : l ≠ 0) (hs : active a z ⊆ silent c (rulingSpace (!d) l))
include hf hl hs

theorem injective : Function.Injective (fun i => vecAt d l (f i)) := by
  intro i j he
  change vecAt d l (f i) = vecAt d l (f j) at he
  by_contra hne
  have hi : vecAt d l (f i) ≠ 0 := fun h0 => h.one_zero hf hl hs hne h0 (he.symm.trans h0)
  obtain ⟨v,hv,hc⟩ := h.smallJet hf hl hs hne he
  have hs0 : (active a z ∪ (g i ∪ g j)).card ≤ 12 := by
    have := card_union_le (active a z) (g i ∪ g j)
    have := card_union_le (g i) (g j)
    have := (h.clusters i).size
    have := (h.clusters j).size
    have := h.six
    unfold weight at *;omega
  have hm := h.scheme.cycle.global h.physical
  have ht := h.scheme.cycle.cycle.global h.physical
  have h1 := hm.lost_positive (s := v) (!d) hl (by omega)
  have h2 := ht.lost_positive (s := v) d h.unit (by omega)
  have h3 := h.width_both hne hv (by omega)
  have := card_le_card hv
  have hh := eq_of_subset_of_card_le hv (by omega)
  have h4 := width_mono (rows (lost (!d) c l)) (s := g i) (t := v)
    (by rw [hh];exact subset_union_left.trans subset_union_right)
  have := h.col_full hf hl hs hi
  omega

omit hf hl hs in
theorem impossible : False := by
  choose f hf using h.lift
  obtain ⟨l,hl,hs⟩ := h.axis
  obtain ⟨i,hi,_⟩ := h.distinct_column hf hl hs 0
  obtain ⟨j,hj,hij⟩ := h.distinct_column hf hl hs (vecAt d l (f i))
  let v := fun i => vecAt d l (f i)
  have he : univ.image v ⊆ ({0,v j,v i} : Finset Vec) := by
    intro w hw
    obtain ⟨k,_,rfl⟩ := mem_image.mp hw
    by_cases hk : v k = 0
    · exact mem_insert.mpr (.inl hk)
    exact mem_insert_of_mem (by simpa [v] using h.two_only hf hl hs hj hi hk hij)
  have ht := (card_le_card he).trans (card_insert_le _ _)
  rw [card_image_of_injective _ (h.injective hf hl hs),card_univ,Fintype.card_fin] at ht
  have := card_insert_le (v j) {v i}
  rw [card_singleton] at this
  omega

end Four

end Lemmata.MatmulRank23.Binary

namespace Lemmata.MatmulRank23.Binary

open TensorRank

theorem rank_iff_fourteen :
    23 ≤ Tensor.rank (matmulTensor 3) ↔ Globally (fun a => BlockFloor a 4 14) := by
  rw [rank_iff_four]
  exact ⟨And.left,fun h => ⟨h,by rintro ⟨_,_,_,_,_,_,_,_,H⟩;exact H.impossible⟩⟩

theorem rank_iff_pencil :
    23 ≤ Tensor.rank (matmulTensor 3) ↔ Globally (fun a => PencilBound a 10) :=
  rank_iff_fourteen.trans pencil_iff_fourteen.symm

theorem rank_iff_thirteen :
    Tensor.rank (matmulTensor 3) ≤ 22 ↔
      ∃ d a b c u p T s, ExactBlock d a b c u p T s 13 := by
  refine ⟨fun h => exact_of_failure (m := 13) (fun H => H.block_thirteen) ?_,
    fun h => rank_iff_cases.mpr (.inl h)⟩
  intro hf
  have := rank_iff_fourteen.mpr hf
  omega

end Lemmata.MatmulRank23.Binary
