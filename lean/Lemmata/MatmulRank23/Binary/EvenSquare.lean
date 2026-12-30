module

public import Lemmata.MatmulRank23.Binary.TriplePairing

@[expose] public section

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {s : Positions}
variable {l : Vec}

theorem table_width (d : Bool) (a : Labels) (s : Positions) :
    width (rows (table d a)) s = (rowsOn a s).rank := by
  rw [width,puncture_rows]
  have he : rows (fun i j => table d a i (j : s).val) = rows (rowsOn a s).col := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact row_mem _ (axes d i)
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    obtain ⟨j,rfl⟩ := (axes d).surjective i
    exact row_mem _ j
  rw [he,Matrix.rank_eq_finrank_span_cols];rfl

theorem full_lost (d : Bool) (hl : l ≠ 0) (hc : (rowsOn c s).rank = 9) :
    width (rows (lost d c l)) s = 3 := by
  have hh := line_width d c hl s
  have hd : dim (LinearMap.range (lineMap d l) ⊓ K c s) ≤ dim (K c s) :=
    Submodule.finrank_mono inf_le_right
  have := K_dim c s
  omega

theorem Code.width_remainder {I A : Type} [Fintype I] [DecidableEq I] [Fintype A]
    {s t : Finset I} (hs : s ⊆ t) {m : A → I → F₂}
    (hm : ∀ i j, j ∉ t → m i j = 0) (hc : ∀ j ∈ t, ∃ i, m i j ≠ 0)
    {N Q : Code F₂ I} (ho : ∀ i, ∀ x ∈ N, m i * x ∈ perp Q) :
    width N t + width Q (t \ s) ≤ width N s + (t \ s).card := by
  have he : Covers (onSet m (t \ s)) := fun j => hc j.val (mem_sdiff.mp j.property).1
  have hl := (he.product (puncture (shorten N s) (t \ s))).trans
    (Submodule.finrank_mono (local_product hm ho))
  have hd := perp_dim (puncture Q (t \ s))
  rw [Fintype.card_coe] at hd
  rw [width_gain N hs]
  unfold width at *
  omega

end Lemmata.MatmulRank23.Binary

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {s : Positions}
variable {x y z : Test}
variable {T : Space}
namespace ExactBlock
variable (h : ExactBlock d a b c u p T s 14)
include h


theorem distinct_b {i j : s} (hg : ∀ x, forms a T s x i = forms a T s x j)
    (he : b i = b j) : i = j := by
  by_contra hij
  have H := (h.scheme.cycle.flip (mt Subtype.ext (Ne.symm hij)) he.symm).cycle.cycle
  have hc := H.global h.bound d _ (line_rank d h.unit h.unit) T h.inside h.many
  have hs : insert i.val (silent a T) ⊆ silent (addAt a i.val j.val) T := by
    intro k hk
    apply mem_silent.mpr
    intro x hx
    by_cases hi : k = i.val
    · subst k
      have hh : eval (a i.val) x = eval (a j.val) x := hg ⟨x,hx⟩
      rw [addAt_self]
      simp only [eval,Pi.add_apply,add_mul,sum_add_distrib] at *
      rw [hh,ZModModule.add_self]
    rw [addAt_other hi]
    exact mem_silent.mp ((mem_insert.mp hk).resolve_left hi) x hx
  have hi : i.val ∉ silent a T := mem_compl.mp (h.used ▸ i.property)
  have hl := card_le_card hs
  rw [card_insert_of_notMem hi] at hl
  have he := h.size
  rw [h.used] at he
  have := card_compl_add_card (silent a T)
  rw [Fintype.card_fin] at this
  omega

theorem remainder {v : Positions} (hv : v ⊆ s) (hv' : v.card < 14) (ha : 11 ≤ v.card) :
    3 ≤ width (rows (lost d b u)) v + width (rows (table (!d) b)) (s \ v) := by
  have hd : (s \ v).card = 14-v.card := by rw [card_sdiff_of_subset hv,h.size]
  have hb : Covers (table (!d) b) := fun i =>
    h.scheme.exchange.cycle.cycle.table_cover univ ⟨i,mem_univ i⟩
  have h1 : 0 < width (rows (table (!d) b)) (s \ v) := by
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (s \ v).card by omega)
    rw [width,← rows_onSet]
    obtain ⟨k,hk⟩ := hb i
    by_contra! hle
    have hh := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hle)
    have hm := row_mem (onSet (table (!d) b) (s \ v)) k
    rw [hh,Submodule.mem_bot] at hm
    exact hk (congrFun hm ⟨i,hi⟩)
  have h2 := (h.scheme.cycle.cycle.global (middle_physical (h.middle rfl))).lost_positive
    (s := v) d h.unit (by omega)
  by_contra! hn
  obtain ⟨h3,w,hw,hc,he⟩ := h.small hv (by omega) (by rw [(h.fourteen rfl).1];omega)
  have h4 : (support w).card ≤ 1 := by
    refine card_le_one.mpr (fun i hi j hj => h.distinct_b ((h.triple hw hc).1 _ hi _ hj) ?_)
    exact table_eq (!d) (narrow_constant hb (s := s \ v) (by omega)
      (mem_sdiff.mpr ⟨i.property,(he i).mp hi⟩) (mem_sdiff.mpr ⟨j.property,(he j).mp hj⟩))
  omega

end ExactBlock

end Lemmata.MatmulRank23.Binary

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {s : Positions}
variable {x y z : Test}
variable {T : Space}
namespace ExactBlock
variable (h : ExactBlock d a b c u p T s 14)
include h


theorem no_short_jet {v : Positions} (hv : v ⊆ s) (hv' : v.card < 14)
    {l : Vec} (hl : l ≠ 0) {J : Space} (hj : J ≤ block (!d) (lineMap (!d) l l))
    (hs : s = (silent a J)ᶜ)
    (hc : 9 + width (rows (lost (!d) c l)) v + width (rows (lost d b u)) v ≤ v.card) : False := by
  classical
  have hh : Globally (fun a => PhysicalBound a 8) := middle_physical (h.middle rfl)
  have hu := (h.scheme.cycle.cycle.global hh).lost_positive (s := v) d h.unit (by omega)
  have hw := (h.scheme.cycle.global hh).lost_positive (s := v) (!d) hl (by omega)
  have he := h.remainder hv hv' (by omega)
  have H := h.scheme.exchange.cycle.cycle
  obtain ⟨r,hr⟩ := Function.ne_iff.mp hl
  have hr := (bits _).resolve_left hr
  let f := fun x : J => encode a x
  have hz (x : J) (j) (hj : j ∉ s) : f x j = 0 := by
    rw [hs,notMem_compl] at hj
    exact mem_silent.mp hj _ x.property
  have hcov (j) (hj : j ∈ s) : ∃ x, f x j ≠ 0 := by
    rw [hs,mem_compl,mem_silent] at hj
    push Not at hj
    obtain ⟨x,hx,hx'⟩ := hj
    exact ⟨⟨x,hx⟩,hx'⟩
  have ho (x) (w) (hm : w ∈ rows (lost (!d) c l)) : f x * w ∈ perp (rows (table (!d) b)) := by
    apply (H.slice hr).orthogonal
    apply Submodule.mul_mem_mul _ hm
    rw [← H.plane_code hr hl]
    exact ⟨_,hj x.property,rfl⟩
  have hd := Code.width_remainder hv hz hcov ho
  have hn := (h.fourteen rfl).2
  rw [table_width] at hn
  rw [card_sdiff_of_subset hv,h.size,full_lost _ hl hn] at hd
  omega

end ExactBlock

end Lemmata.MatmulRank23.Binary

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I : Type} [Fintype I] [DecidableEq I] {q z : Axis → I → F₂}
    {D : Code F₂ I} {n : Axis × Axis → I → F₂}
variable {a b : PlaneRows F₂ I} {l : Vec} {p : Axis}

abbrev tiles (a : PlaneRows F₂ I) (l : Vec) (p : Axis) :=
  rows (Function.uncurry (grid a l p))

omit [Fintype I] [DecidableEq I] in
theorem tiles_le : tiles a l p ≤ plane a := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨r,i⟩,rfl⟩
  exact Submodule.add_mem _ (row_mem (flat a) (r,p.succAbove i))
    (Submodule.smul_mem _ _ (row_mem (flat a) (r,p)))

omit [Fintype I] [DecidableEq I] in
theorem plane_join : plane a ≤ tiles a l p ⊔ rows (fun r => a r p) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨r,i⟩,rfl⟩
  by_cases hh : i = p
  · subst i; exact Submodule.mem_sup_right (row_mem (fun r => a r p) r)
  obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hh
  refine Submodule.mem_sup.mpr ⟨_,row_mem (Function.uncurry (grid a l p)) (r,j),_,
    Submodule.smul_mem _ (l (p.succAbove j)) (row_mem (fun r => a r p) r),?_⟩
  simp [grid,crossRow,flat,add_assoc,ZModModule.add_self]

omit [DecidableEq I] in
theorem Slice.tiles_mem (h : Slice a b n q) (hl : l p = 1) {w} (hw : w ∈ plane a)
    (hz : ∀ r, (w * b r 0) ⬝ᵥ column n l 0 = 0) : w ∈ tiles a l p := by
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp (plane_join (l := l) (p := p) hw)
  have he (r) : (b r 0 * column n l 0) ⬝ᵥ x = 0 := by
    refine dot_zero_rows (m := Function.uncurry (grid a l p)) ?_ hx
    rintro ⟨t,i⟩
    have hh := (h.grid_all l p).bottom (h.base_all hl (row_mem _ 0)) t r i 0
    simpa [dotProduct,mul_comm,mul_left_comm,mul_assoc] using hh
  have hd (r t) : (b r 0 * column n l 0) ⬝ᵥ a t p = if r = t then 1 else 0 := by
    simpa [dotProduct,mul_comm,mul_left_comm,mul_assoc,hl,eq_comm] using h.column_pair t r p 0 l 0
  have hy' : y = 0 := by
    apply dual_zero (n := fun t => a t p) hd hy
    intro r
    have hu : (b r 0 * column n l 0) ⬝ᵥ (x+y) = 0 := by
      simpa [dotProduct,mul_comm,mul_left_comm,mul_assoc] using hz r
    simpa [dotProduct_add,he] using hu
  rwa [hy',add_zero]

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {s : Positions}
variable {l : Vec} {r : Axis} {J : Space}

theorem Oriented.in_grid (h : Oriented d a b c) (hp : u p = 1) (hr : l r = 1)
    (hu : J ≤ block d (lineMap d u u)) (hl : J ≤ block (!d) (lineMap (!d) l l)) :
    J.map (encode a) ≤ tiles (projected d a u p) l r := by
  rintro _ ⟨x,hx,rfl⟩
  have hn : u ≠ 0 := fun e => one_ne_zero (hp.symm.trans (congrFun e p))
  have hm : l ≠ 0 := fun e => one_ne_zero (hr.symm.trans (congrFun e r))
  have hx' : encode a x ∈ plane (projected d a u p) := by
    rw [← h.plane_code hp hn]
    exact ⟨_,hu hx,rfl⟩
  apply (h.slice hp).tiles_mem hr hx'
  intro t
  have H := h.exchange.cycle.cycle
  have hv : encode a x ∈ plane (projected (!d) a l r) := by
    rw [← H.plane_code hr hm]
    exact ⟨_,hl hx,rfl⟩
  have hb : shortSide d b p t 0 ∈ rows (table (!d) b) := by
    rw [rows_table];exact row_mem (table d b) (0,p.succAbove t)
  have he := mem_perp.mp ((H.slice hr).orthogonal (Submodule.mul_mem_mul hv (row_mem _ 0))) _ hb
  rw [column_lost]
  simpa [dotProduct,mul_comm,mul_left_comm,mul_assoc] using he

theorem Oriented.enc_dim (h : Oriented d a b c) (J : Space) :
    finrank F₂ (J.map (encode a)) = dim J := by
  have he : Function.Injective (encode a) := by
    cases d
    · exact h.reverse.eval_injective
    exact h.direct.eval_injective
  have := map_dim J (encode a)
  rw [LinearMap.ker_eq_bot.mpr he,inf_bot_eq,finrank_bot,add_zero] at this
  exact this


theorem Oriented.grid_short (h : Oriented d a b c) (hp : u p = 1) (hr : l r = 1)
    (hu : J ≤ block d (lineMap d u u)) (hl : J ≤ block (!d) (lineMap (!d) l l))
    (hs : s = (silent a J)ᶜ) : J.map (encode a) ≤ shorten (tiles (projected d a u p) l r) sᶜ := by
  rw [hs,compl_compl]
  refine le_inf (h.in_grid hp hr hu hl) ?_
  rintro _ ⟨x,hx,rfl⟩
  exact LinearMap.mem_ker.mpr (funext fun j => mem_silent.mp j.property x hx)

end Lemmata.MatmulRank23.Binary

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {s : Positions}
variable {x y z : Test}
variable {T : Space}
namespace ExactBlock
variable (h : ExactBlock d a b c u p T s 14)
include h


theorem grid_positive {l : Vec} {r : Axis} (hr : l r = 1) :
    0 < width (tiles (projected d a u p) l r) sᶜ := by
  let m := projected d a u p
  let g := grid m l r
  by_contra! hz
  have he := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hz)
  have hn : Narrow m s l r := by
    refine ⟨hr,fun t i j hj => ?_⟩
    by_cases hi : i = r
    · simp [hi,hr]
    obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hi
    have hu : Code.restrict F₂ sᶜ (g t k) ∈ puncture (tiles m l r) sᶜ :=
      ⟨_,row_mem (Function.uncurry g) (t,k),rfl⟩
    rw [he,Submodule.mem_bot] at hu
    exact CharTwo.add_eq_zero.mp (congrFun hu ⟨j,mem_compl.mpr hj⟩)
  have H := h.scheme.slice h.pivot
  have := H.local_cost h.plane.2 (H.square_find hn)
  have := h.fourteen rfl
  have := h.size
  omega

theorem grid_eq {l : Vec} {r : Axis} (hr : l r = 1) {J : Space}
    (hu : J ≤ T) (hl : J ≤ block (!d) (lineMap (!d) l l))
    (hs : s = (silent a J)ᶜ) (hd : 3 ≤ dim J) :
    let G := tiles (projected d a u p) l r
    width G sᶜ ≤ 1 ∧ shorten G sᶜ = J.map (encode a) := by
  intro G
  have hh : J.map (encode a) ≤ shorten G sᶜ :=
    h.scheme.grid_short h.pivot hr (hu.trans h.inside) hl hs
  have h1 := Submodule.finrank_mono hh
  rw [h.scheme.enc_dim] at h1
  change dim J ≤ finrank F₂ (shorten G sᶜ) at h1
  have h2 : width G sᶜ + finrank F₂ (shorten G sᶜ) = finrank F₂ G := map_dim _ _
  have h3 : finrank F₂ G ≤ 4 := rows_card _
  have h4 : 0 < width G sᶜ := h.grid_positive hr
  refine ⟨by omega,(Submodule.eq_of_le_of_finrank_le hh ?_).symm⟩
  rw [h.scheme.enc_dim]
  change finrank F₂ (shorten G sᶜ) ≤ dim J
  omega

end ExactBlock

end Lemmata.MatmulRank23.Binary

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {s : Positions}
variable {x y z : Test}
variable {J : Space}

theorem four_words (hx : active a x ⊆ s) (hy : active a y ⊆ s) (hz : active a z ⊆ s) :
    weight a z + weight a (z+x) + weight a (z+y) + weight a (z+(x+y)) +
      2 * (active a x ∪ active a y).card ≤ 4 * s.card := by
  let f (z : Test) (i : Fin 22) : ℕ := if eval (a i) z = 0 then 0 else 1
  have he (v : Test) : weight a v = ∑ i, f v i := by simp [weight,active,card_filter,f]
  have hu : active a x ∪ active a y =
      univ.filter (fun i => eval (a i) x ≠ 0 ∨ eval (a i) y ≠ 0) := by ext; simp [active]
  rw [he,he,he,he,hu,card_filter]
  have hv : s.card = ∑ i, if i ∈ s then 1 else 0 := by rw [← card_filter];simp
  rw [hv,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  by_cases hi : i ∈ s
  · simp only [f,eval_add,hi,↓reduceIte]
    exact (show ∀ x y z : F₂, (if z = 0 then 0 else 1 : ℕ) + (if z+x = 0 then 0 else 1) +
      (if z+y = 0 then 0 else 1) + (if z+(x+y) = 0 then 0 else 1) +
      2 * (if x ≠ 0 ∨ y ≠ 0 then 1 else 0) ≤ 4 * 1 by decide)
      (eval (a i) x) (eval (a i) y) (eval (a i) z)
  have he {t} (ht : active a t ⊆ s) : eval (a i) t = 0 :=
    not_not.mp fun hn => hi (ht (mem_filter.mpr ⟨mem_univ _,hn⟩))
  simp [f,eval_add,he hx,he hy,he hz]

theorem SparseSix.short_distinct (h : SparseSix a J) (hd : 3 ≤ dim J)
    (hs : ∀ t ∈ J, active a t ⊆ s) (hc : s.card ≤ 14)
    (hx : x ∈ J) (hy : y ∈ J) (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hxy : x ≠ y) : (active a x ∪ active a y).card < 14 := by
  classical
  let t := univ.image (fun z : J => z.val)
  have hl : 8 ≤ t.card := by
    rw [show t = _ from rfl,card_image_of_injective _ Subtype.val_injective,card_univ,binary_size]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) hd
  have ht : ({0,x,y,x+y} : Finset Test).card ≤ 4 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans
      (Nat.add_le_add_right ((card_insert_le _ _).trans (by simp)) _)) _)
  obtain ⟨z,hz,hz'⟩ := exists_mem_notMem_of_card_lt_card (ht.trans_lt ((by decide : 4 < 8).trans_le hl))
  obtain ⟨v,_,rfl⟩ := mem_image.mp hz
  simp at hz'
  have hv := v.property
  have ha : x+y ≠ 0 := fun e => hxy (add_left_cancel ((ZModModule.add_self x).trans e.symm))
  have ho : v.val ≠ 0 := fun he => hz'.1 (Subtype.ext he)
  have hu {a b : Test} (h : a ≠ b) : a+b ≠ 0 := fun he => h (add_left_cancel ((ZModModule.add_self a).trans he.symm))
  have hw := four_words (hs _ hx) (hs _ hy) (hs _ hv)
  have h1 := h.lower _ hv ho
  have h2 := h.lower _ (J.add_mem hv hx) (hu hz'.2.1)
  have h3 := h.lower _ (J.add_mem hv hy) (hu hz'.2.2.1)
  have h4 := h.lower _ (J.add_mem hv (J.add_mem hx hy)) (hu hz'.2.2.2)
  have hf {w z} (hw : w ∈ J) (hz : z ∈ J) (he : w ≠ z)
      : ¬(weight a w = 6 ∧ weight a z = 6) := fun h6 => he (h.unique _ hw h6.1 _ hz h6.2)
  have hu1 := J.add_mem hv hx
  have hu2 := J.add_mem hv hy
  have hu3 := J.add_mem hv (J.add_mem hx hy)
  have := hf hv hu1 (by simpa using hx0)
  have := hf hv hu2 (by simpa using hy0)
  have := hf hv hu3 (by simpa using ha)
  have := hf hu1 hu2 (by simpa using hxy)
  have := hf hu1 hu3 (by simpa using hy0)
  have := hf hu2 hu3 (by simpa using hx0)
  omega

theorem SparseSix.short_pair (h : SparseSix a J) (hd : 3 ≤ dim J)
    (hs : ∀ t ∈ J, active a t ⊆ s) (hc : s.card ≤ 14)
    (hx : x ∈ J) (hy : y ∈ J) : (active a x ∪ active a y).card < 14 := by
  classical
  by_cases hn : x = 0 ∨ y = 0 ∨ x = y
  · obtain ⟨S,hS,hS'⟩ : ∃ t ∈ J, active a x ∪ active a y = active a t := by
      have hh : active a 0 = ∅ := by simp [active,eval]
      rcases hn with rfl|rfl|rfl
      · exact ⟨_,hy,by rw [hh,empty_union]⟩
      · exact ⟨_,hx,by rw [hh,union_empty]⟩
      exact ⟨_,hx,union_idempotent _⟩
    rw [hS']
    obtain ⟨v,hv,hv',hsv⟩ := third_point (by omega : 2 ≤ dim J) S
    by_cases hz : S = 0
    · simp [hz,active,eval]
    have hn' : S ≠ v := fun e => hsv (e ▸ ZModModule.add_self v)
    exact lt_of_le_of_lt (card_le_card subset_union_left) (h.short_distinct hd hs hc hS hv hz hv' hn')
  push Not at hn
  exact h.short_distinct hd hs hc hx hy hn.1 hn.2.1 hn.2.2

end Lemmata.MatmulRank23.Binary

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {s : Positions}
variable {x y z : Test}
variable {T : Space}
namespace ExactBlock
variable (h : ExactBlock d a b c u p T s 14)
include h


theorem no_even_square {J : Space} (hj : J ≤ T) (hd : 3 ≤ dim J)
    (he : SparseSix a J) {l : Vec} (hl : l ≠ 0) (hn : J ≤ block (!d) (lineMap (!d) l l)) : False := by
  obtain ⟨r,hr⟩ := Function.ne_iff.mp hl
  have hr := (bits _).resolve_left hr
  have hs : s = (silent a J)ᶜ := by
    symm
    apply eq_of_subset_of_card_le
    · rw [h.used];exact compl_le_compl (silent_anti hj)
    have := he.floor (fun _ hx => active_silent hx) hd
    norm_num at this
    rw [h.size];omega
  let m := projected d a u p
  let g := grid m l r
  obtain ⟨hw,hh⟩ := h.grid_eq hr hj hn hs hd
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
  have ht (X) (hX : ∀ k ∉ v, test g X k = 0) : test g X ∈ J.map (encode a) := by
    rw [← hh]
    refine mem_shorten.mpr ⟨?_,fun k hk => hX k (fun ht => mem_compl.mp hk (hs' ht))⟩
    exact Submodule.sum_mem _ (fun t _ => Submodule.sum_mem _ (fun z _ =>
      Submodule.smul_mem _ _ (row_mem (Function.uncurry g) (t,z))))
  obtain ⟨y,hy,hy1⟩ := ht _ hx'
  obtain ⟨z,hz,hz1⟩ := ht _ hy'
  have hu : v = active a y ∪ active a z := by
    ext k
    rw [hv,← hy1,← hz1]
    simp [active,encode]
  have hc : v.card < 14 := by
    rw [hu]
    exact he.short_pair hd (fun _ hx => h.on_subset (hj hx)) h.size.le hy hz
  have H := h.scheme.slice h.pivot
  have hb := (H.grid_all l r).jet (jet_at i j) (s := v) hy' hx' (fun k => (hv k).mp)
  apply h.no_short_jet hs' hc hl hn hs
  have hm := Submodule.finrank_mono (Submodule.map_mono (f := Code.restrict F₂ v) (H.base_all hr))
  rw [show column (table d c) l = lost (!d) c l from funext (column_lost d c l)] at hm
  exact (Nat.add_le_add_right (Nat.add_le_add_left hm _) _).trans hb

end ExactBlock

end Lemmata.MatmulRank23.Binary
