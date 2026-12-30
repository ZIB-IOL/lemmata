module

public import Lemmata.MatmulRank23.Binary.FourCases

@[expose] public section

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {s : Positions}
variable {x y z : Test}
variable {l v : Vec}

def vecAt (d : Bool) (l : Vec) : Test →ₗ[F₂] Vec where
  toFun x i := ∑ j, view d x i j * l j
  map_add' x y := by ext; simp [view,add_mul,sum_add_distrib]
  map_smul' t x := by ext; simp [view,mul_assoc,mul_sum]

theorem vecAt_zero (hl : l ≠ 0) : vecAt d l x = 0 ↔
    x ∈ block (!d) (lineMap (!d) l l) := by
  rw [line_block hl]
  change (fun i => ∑ j, view d x i j * l j) = 0 ↔ _
  rw [funext_iff]
  cases d <;> simp [view,axes,mul_comm]

def readPart (d : Bool) (b c : Labels) (l : Vec) (s : Positions) (v : Vec) : Test :=
  ∑ i ∈ s, eval (c i) (lineMap (!d) l v) • b i

theorem Oriented.column_eval (h : Oriented d a b c) (x : Test) (l v : Vec) :
    readPart d b c l (active a x) v = lineMap d (vecAt d l x) v := by
  funext k
  obtain ⟨⟨j,r⟩,rfl⟩ := (axes d).surjective k
  have hh : readPart d b c l (active a x) v (axes d (j,r)) =
      ∑ i, eval (a i) x * eval (c i) (lineMap (!d) l v) * b i (axes d (j,r)) := by
    unfold readPart
    rw [Finset.sum_apply,← sum_subset (subset_univ (active a x)) (by
      intro i _ hi
      have hh : eval (a i) x = 0 := not_not.mp fun hn => hi (mem_filter.mpr ⟨mem_univ _,hn⟩)
      simp [hh])]
    apply sum_congr rfl
    intro i hi
    rw [(bits _).resolve_left (mem_filter.mp hi).2,one_mul,Pi.smul_apply,smul_eq_mul]
  rw [hh]
  change _ = view d (lineMap d (vecAt d l x) v) j r
  rw [view_lineMap,Matrix.vecMulVec_apply]
  cases d
  · have hh := h.reverse.rotate.rotate.contract_two (lineMap true l v) x (r,j)
    simp only [mul_comm (eval (c _) _ ) (eval (a _) _)] at hh
    change (∑ i, eval (a i) x * eval (c i) (lineMap true l v) * b i (r,j)) = _
    rw [hh]
    simp [vecAt,view,axes,lineMap,mul_sum,mul_comm,mul_left_comm,mul_assoc]
  change (∑ i, eval (a i) x * eval (c i) (lineMap false l v) * b i (j,r)) = _
  rw [h.direct.contract_two]
  simp [vecAt,view,axes,lineMap,mul_sum,mul_comm,mul_left_comm,mul_assoc]

end Lemmata.MatmulRank23.Binary

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

def coreAt (d : Bool) (a b : Labels) (u : Vec) : Space :=
  block d (lineMap d u u) ⊓ K a (movingSet d b u)

noncomputable def spare (d : Bool) (a b : Labels) (u : Vec) (z : Test) : Positions :=
  (movingSet d b u)ᶜ \ active a z

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {s : Positions}
variable {x y z : Test}
variable {T : Space} {v W : Positions}

variable {g : Fin 4 → Positions} {l : Vec} {i j : Fin 4}
namespace Four
variable (h : Four d a b c u p z g)
include h

theorem unit : u ≠ 0 := fun e => one_ne_zero (h.pivot.symm.trans (congrFun e p))

theorem middle : Globally Middle := middle_of_fourteen h.bound

theorem physical : Globally (fun a => PhysicalBound a 8) := middle_physical h.middle

theorem capacity : (movingSet d b u)ᶜ.card = 8 := by rw [card_compl,Fintype.card_fin,h.size]

theorem zero : active a z ⊆ (movingSet d b u)ᶜ := by
  rw [moving_eq,compl_compl]
  exact h.scheme.six_support h.unit h.inside h.double h.six

theorem two_spare : (spare d a b u z).card = 2 := by
  rw [spare,card_sdiff_of_subset h.zero,h.capacity,show (active a z).card = 6 from h.six]

theorem kernel : 2 ≤ dim (coreAt d a b u) := by
  let R := rulingSpace d u
  let F := silent b R
  have he : F.card = 8 := by simpa [moving_eq,F,R] using h.capacity
  have hd := h.scheme.interior_pencil h.unit h.middle he
  have hh : K a Fᶜ ≤ block d (lineMap d u u) := by
    have hl : Adjacent d b a := by simpa using h.scheme.link.reverse
    refine le_trans ?_ (hl (lineMap d u u))
    intro y hy
    refine mem_K.mpr fun i hi => mem_K.mp hy _ (mem_compl.mpr ?_)
    exact fun hn => (mem_filter.mp hi).2 (mem_silent.mp hn _ (LinearMap.mem_range_self _ u))
  rw [coreAt,moving_eq,inf_eq_right.mpr hh]
  exact hd

theorem odd : ∃ y ∈ coreAt d a b u, parity a y = 1 := by
  obtain ⟨y,hy,hn,hs⟩ := third_point h.kernel z
  have he : EvenDyads a 8 := h.scheme.global fun H =>
    (H.middle_local (h.middle H.rotate) (h.middle H.rotate.rotate)).1
  have ha := active_compl hy.2
  have hu := (card_le_card (union_subset h.zero ha)).trans h.capacity.le
  have hl := active_weight a z y
  have hz := h.six
  have hf {t} (ht : t ≠ 0) (hw : parity a t = 0) : 6 ≤ weight a t := by
    have hw := (parity_weight _ _).mp hw
    have H := h.scheme
    cases d
    · have := H.reverse.even_floor he ht hw;omega
    have := H.direct.even_floor he ht hw;omega
  refine ⟨y,hy,(bits _).resolve_left fun h0 => ?_⟩
  have := hf hn h0
  have := hf hs (by rw [map_add,h0,add_zero,parity_weight,h.six];decide)
  omega

end Four

end Lemmata.MatmulRank23.Binary

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

structure LiftAt (d : Bool) (a b : Labels) (u : Vec) (z : Test) (W : Positions) (y : Test) : Prop where
  inside : y ∈ block d (lineMap d u u)
  used : active a y ∩ movingSet d b u = W
  spares : spare d a b u z ⊆ active a y

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {s : Positions}
variable {x y z : Test}
variable {T : Space} {v W : Positions}

variable {g : Fin 4 → Positions} {l : Vec} {i j : Fin 4}
namespace Four
variable (h : Four d a b c u p z g)
include h

theorem even_lift (i : Fin 4) :
    ∃ y ∈ block d (lineMap d u u), active a y ∩ movingSet d b u = g i ∧ parity a y = 0 := by
  obtain ⟨y,hy,he⟩ := (h.clusters i).visible
  rcases bits (parity a y) with hh|hh
  · exact ⟨y,hy,he,hh⟩
  obtain ⟨v,hv,hv'⟩ := h.odd
  refine ⟨y+v,Submodule.add_mem _ hy hv.1,?_,by rw [map_add,hh,hv',CharTwo.add_self_eq_zero]⟩
  rw [← he]
  ext k
  by_cases hk : k ∈ movingSet d b u
  · simp [active,eval_add,mem_K.mp hv.2 k hk]
  simp [hk]

theorem lift (i : Fin 4) : ∃ y, LiftAt d a b u z (g i) y := by
  obtain ⟨y,hy,he,hh⟩ := h.even_lift i
  have hd : active a (z+y) ∩ movingSet d b u = g i := by
    rw [← he];ext k
    by_cases hk : k ∈ movingSet d b u
    · have h0 : eval (a k) z = 0 := not_not.mp fun ht =>
        mem_compl.mp (h.zero (mem_filter.mpr ⟨mem_univ _,ht⟩)) hk
      simp [active,eval_add,h0]
    simp [hk]
  have hv : EvenDyads a 8 := h.scheme.global fun H =>
    (H.middle_local (h.middle H.rotate) (h.middle H.rotate.rotate)).1
  have hf {t} (ht : t ∈ block d (lineMap d u u)) (hw : parity a t = 0)
      (hs : active a t ∩ movingSet d b u = g i) : 8 ≤ weight a t := by
    obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (g i).card by rw [(h.clusters i).size];decide)
    obtain ⟨ha,hb⟩ := mem_inter.mp (show j ∈ active a t ∩ movingSet d b u by rwa [hs])
    have hn : t ≠ 0 := by intro e; simp [e,active,eval] at ha
    have H := h.scheme
    have hw := (parity_weight _ _).mp hw
    have hh : rk t = 2 ∧ weight a t = 6 ∨ 8 ≤ weight a t := by
      cases d
      · exact H.reverse.even_floor hv hn hw
      exact H.direct.even_floor hv hn hw
    exact hh.resolve_left fun hh =>
      mem_compl.mp ((moving_eq d b u) ▸ hb : j ∈ (silent b (rulingSpace d u))ᶜ)
        (H.six_support h.unit ht hh.1 hh.2 ha)
  have := hf hy hh he
  have := hf (Submodule.add_mem _ h.inside hy)
    (by rw [map_add,hh,add_zero,parity_weight,h.six];decide) hd
  have := active_weight a z y
  have := h.six
  have hs : (movingSet d b u)ᶜ ∪ g i = active a z ∪ active a y := by
    symm
    apply eq_of_subset_of_card_le
    · refine union_subset (h.zero.trans subset_union_left) ?_
      intro k hk
      by_cases hl : k ∈ movingSet d b u
      · exact mem_union_right _ (he ▸ (mem_inter.mpr ⟨hk,hl⟩ : k ∈ active a y ∩ movingSet d b u))
      exact mem_union_left _ (mem_compl.mpr hl)
    have := card_union_le (movingSet d b u)ᶜ (g i)
    have := h.capacity; have := (h.clusters i).size;omega
  refine ⟨y,hy,he,?_⟩
  intro k hk
  obtain ⟨ha,hb⟩ := mem_sdiff.mp hk
  exact (mem_union.mp (show k ∈ active a z ∪ active a y by rw [← hs];exact mem_union_left _ ha)).resolve_left hb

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

theorem axis : ∃ l ≠ 0, active a z ⊆ silent c (rulingSpace (!d) l) := by
  obtain ⟨l,hl,he⟩ := rank_two_axis (!d) h.double
  have H := h.scheme.exchange.cycle.cycle.link
  have hh := (rowsOn c (active a z)).rank_le_card_height
  rw [Fintype.card_coe] at hh
  change _ ≤ weight a z at hh
  exact ⟨_,hl,by rw [← he]; exact H.six_capacity h.double (hh.trans h.six.le)⟩

variable (hl : l ≠ 0) (hs : active a z ⊆ silent c (rulingSpace (!d) l))
include hl hs

theorem on_zero : width (rows (lost (!d) c l)) (active a z) = 0 := by
  have hh := line_width (!d) c hl (active a z)
  have he : rulingSpace (!d) l ≤ K c (active a z) :=
    fun y hy => mem_K.mpr fun k hk => mem_silent.mp (hs hk) y hy
  have hd : dim (rulingSpace (!d) l) = 3 := Ruling.dimension ⟨_,_,hl,rfl⟩
  unfold rulingSpace at *
  rw [inf_eq_left.mpr he] at hh;omega

omit hs in
theorem kill_column {y : Test} (hw : width (rows (lost (!d) c l)) (active a y) ≤ 2) :
    vecAt d l y = 0 := by
  have hh := line_width (!d) c hl (active a y)
  obtain ⟨t,ht,hn⟩ := nonzero_of_dim (S := rulingSpace (!d) l ⊓ K c (active a y)) (by
    unfold rulingSpace;omega)
  obtain ⟨v,hv⟩ := ht.1
  have hv' : v ≠ 0 := by intro e; exact hn (hv.symm.trans (by rw [e,map_zero]))
  have he := h.scheme.exchange.cycle.cycle.link y ht.2
  rw [← hv,block_swap,Bool.not_not,line_block hv'] at he
  exact (vecAt_zero hl).mpr ((line_block hl).mpr he)

theorem kill_core (hy : y ∈ coreAt d a b u) : vecAt d l y = 0 := by
  apply h.kill_column hl
  have ha := active_compl hy.2
  have he : active a y ⊆ active a z ∪ spare d a b u z := by
    intro k hk
    by_cases hz : k ∈ active a z
    · exact mem_union_left _ hz
    exact mem_union_right _ (mem_sdiff.mpr ⟨ha hk,hz⟩)
  exact (width_mono _ he).trans ((width_union _ _ _).trans (by
    rw [h.on_zero hl hs,zero_add]; exact (width_le_card _ _).trans h.two_spare.le))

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

theorem nonzero_at (i : Fin 4) : (g i).Nonempty :=
  card_pos.mp (by rw [(h.clusters i).size];decide)

theorem detected (hi : LiftAt d a b u z (g i) y) {k : Fin 22} (hk : k ∈ g i) :
    eval (a k) y ≠ 0 :=
  (mem_filter.mp (mem_inter.mp (show k ∈ active a y ∩ movingSet d b u by rwa [hi.used])).1).2

theorem misses (hi : LiftAt d a b u z (g i) y) {k : Fin 22} (hk : k ∈ g j) (hne : i ≠ j) :
    eval (a k) y = 0 := not_not.mp fun hn => disjoint_left.mp (h.apart i j hne)
  (by rw [← hi.used];exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hn⟩,(h.clusters j).sub hk⟩) hk

variable {f : Fin 4 → Test} (hf : ∀ i, LiftAt d a b u z (g i) (f i))
include hf

theorem grow {B : Space} (hb : coreAt d a b u ≤ B) (t : Finset (Fin 4))
    (ht : ∀ i ∈ t, f i ∈ B) : 2 + t.card ≤ dim B := by
  induction t using Finset.induction_on generalizing B with
  | empty => simpa using h.kernel.trans (Submodule.finrank_mono hb)
  | @insert i t hi ih =>
    obtain ⟨k,hk⟩ := h.nonzero_at i
    have hl : B ⊓ K a {k} < B := lt_of_le_not_ge inf_le_left (fun hn =>
      h.detected (hf i) hk (mem_K.mp (hn (ht i (mem_insert_self _ _))).2 _ (mem_singleton_self _)))
    have hh := ih (B := B ⊓ K a {k}) (fun x hx => ⟨hb hx,
      mem_K.mpr (by simpa using mem_K.mp hx.2 k ((h.clusters i).sub hk))⟩)
      (fun j hj => ⟨ht j (mem_insert_of_mem hj),mem_K.mpr (by
        simpa using h.misses (hf j) hk (show j ≠ i by rintro rfl; contradiction))⟩)
    have hd : dim (B ⊓ K a {k}) < dim B := Submodule.finrank_lt_finrank_of_lt hl
    rw [card_insert_of_notMem hi];omega

theorem span_all {B : Space} (hb : coreAt d a b u ≤ B) (ht : ∀ i, f i ∈ B) :
    block d (lineMap d u u) ≤ B := by
  let L := block d (lineMap d u u)
  have hl := h.grow hf (B := L ⊓ B) (le_inf inf_le_left hb) univ
    (fun i _ => ⟨(hf i).inside,ht i⟩)
  rw [card_univ,Fintype.card_fin] at hl
  have hh := block_dim d (lineMap d u u)
  rw [line_rank d h.unit h.unit] at hh
  have he : L ⊓ B = L := Submodule.eq_of_le_of_finrank_le inf_le_left (by
    change dim L ≤ dim _;unfold L at *;omega)
  exact inf_eq_left.mp he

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

theorem distinct_column (v : Vec) : ∃ i, vecAt d l (f i) ≠ 0 ∧ vecAt d l (f i) ≠ v := by
  by_contra! hh
  let L := block d (lineMap d u u)
  let V := Submodule.span F₂ {v}
  have ht : L ≤ V.comap (vecAt d l) := by
    apply h.span_all hf
    · intro x hx
      rw [Submodule.mem_comap,h.kill_core hl hs hx];exact V.zero_mem
    intro i
    rw [Submodule.mem_comap]
    by_cases hz : vecAt d l (f i) = 0
    · rw [hz]; exact V.zero_mem
    rw [hh i hz];exact Submodule.subset_span (by simp)
  have he : finrank F₂ (L.map (vecAt d l)) ≤ 1 :=
    (Submodule.finrank_mono (Submodule.map_le_iff_le_comap.mpr ht)).trans
      (by by_cases hv : v = 0
          · unfold V; rw [hv,Submodule.span_zero_singleton,finrank_bot]; decide
          exact (finrank_span_singleton hv).le)
  let J := L ⊓ LinearMap.ker (vecAt d l)
  have hd : finrank F₂ (L.map (vecAt d l)) + dim J = dim L := map_dim L _
  obtain ⟨r,hr⟩ := Function.ne_iff.mp hl
  have hh := h.scheme.in_grid h.pivot ((bits _).resolve_left hr) (J := J)
    inf_le_left (fun _ hx => (vecAt_zero hl).mp hx.2)
  have hw := (Submodule.finrank_mono hh).trans (rows_card _)
  rw [h.scheme.enc_dim,Fintype.card_prod,Fintype.card_fin] at hw
  have ht := block_dim d (lineMap d u u)
  rw [line_rank d h.unit h.unit] at ht
  unfold L at hd he
  omega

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

theorem relation (i : Fin 4) :
    ∃ w ∈ perp (rows (table d c)), support w = g i := by
  obtain ⟨j,hj⟩ := h.nonzero_at i
  obtain ⟨k,hk⟩ := Function.ne_iff.mp (mem_movingSet.mp ((h.clusters i).sub hj))
  obtain ⟨y,hy,he⟩ := (h.clusters i).visible
  refine ⟨encode a y * lost d b u k, (h.scheme.slice h.pivot).orthogonal
    (Submodule.mul_mem_mul ?_ (row_mem _ _)),?_⟩
  · rw [← h.scheme.plane_code h.pivot h.unit]; exact ⟨_,hy,rfl⟩
  ext m
  rw [mem_support,Pi.mul_apply,mul_ne_zero_iff]
  constructor
  · rintro ⟨h1,h2⟩
    rw [← he]
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,h1⟩,mem_movingSet.mpr (fun e => h2 (congrFun e k))⟩
  intro hm
  have hh : m ∈ active a y ∩ movingSet d b u := by rwa [he]
  exact ⟨(mem_filter.mp (mem_inter.mp hh).1).2,(congrFun ((h.clusters i).same _ hm _ hj) k).trans_ne hk⟩

theorem col_two (l : Vec) (i : Fin 4) : width (rows (lost (!d) c l)) (g i) ≤ 2 := by
  obtain ⟨w,hw,he⟩ := h.relation i
  rw [← he]
  have hl : rows (lost (!d) c l) ≤ rows (table d c) := by
    rw [← rows_table d]
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact Submodule.sum_mem _ (fun k _ => Submodule.smul_mem _ _ (row_mem (table (!d) c) (j,k)))
  have hh := width_le_card (rows (lost (!d) c l)) (support w)
  have hc : (support w).card = 3 := he ▸ (h.clusters i).size
  by_contra! hlt
  have heq := Code.full_detect (C := rows (lost (!d) c l)) (s := support w) (by omega)
    (w := w) (fun y hy => hw _ (hl hy)) (by simp)
  simp [heq,support] at hc

theorem witness (hl : l ≠ 0) (i : Fin 4) :
    ∃ v ≠ 0, lineMap (!d) l v ∈ K c (g i) := by
  have ht := line_width (!d) c hl (g i)
  have := h.col_two l i
  obtain ⟨y,hy,hn⟩ := nonzero_of_dim (S := rulingSpace (!d) l ⊓ K c (g i)) (by
    unfold rulingSpace;omega)
  obtain ⟨v,hv⟩ := hy.1
  exact ⟨_,fun e => hn (hv.symm.trans (by rw [e,map_zero])),hv.symm ▸ hy.2⟩

end Four

end Lemmata.MatmulRank23.Binary
