module

public import Lemmata.MatmulRank23.Binary.EvenSquare

@[expose] public section

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {s : Positions}
variable {x y z : Test}
variable {v w t : Vec}

theorem line_swap (d : Bool) (u v : Vec) : lineMap d u v = lineMap (!d) v u := by
  funext i
  cases d <;> exact mul_comm _ _

theorem dyad_factors (d : Bool) (hx : rk x = 1) : ∃ u v : Vec, u ≠ 0 ∧ v ≠ 0 ∧ x = lineMap d u v := by
  let A := view d x
  have hh : finrank F₂ (rows A.col) = 1 := by rw [rows,← Matrix.rank_eq_finrank_span_cols];exact (view_rank d _).trans hx
  obtain ⟨i,hi⟩ : ∃ i, A.col i ≠ 0 := by
    by_contra! h
    have hz : A = 0 := Matrix.ext (fun j k => congrFun (h k) j)
    rw [rows,← Matrix.rank_eq_finrank_span_cols,hz,Matrix.rank_zero] at hh
    omega
  let u : Vec := fun j => if A.col j = 0 then (0 : F₂) else 1
  have hu : u ≠ 0 := by intro h; have := congrFun h i; simp [u,hi] at this
  refine ⟨u,A.col i,hu,hi,?_⟩
  funext k
  obtain ⟨⟨j,l⟩,rfl⟩ := (axes d).surjective k
  change A.col l j = view d (lineMap d u (A.col i)) j l
  rw [view_lineMap,Matrix.vecMulVec_apply]
  by_cases hn : A.col l = 0
  · rw [show u l = 0 from ite_eq_left hn,mul_zero,hn];rfl
  rw [show u l = 1 from ite_eq_right hn,mul_one,unique_word hh.le (row_mem A.col l) (row_mem A.col i) hn hi]

theorem line_sum_same (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) (ht : t ≠ 0)
    (hx : rk (lineMap d u v + lineMap d w t) = 1) : u = w ∨ v = t := by
  by_contra! hn
  let A := view d (lineMap d u v + lineMap d w t)
  have he (i) : A.col i = u i • v + w i • t := by
    funext j
    change view d (lineMap d u v) j i + view d (lineMap d w t) j i = _
    simp [view_lineMap,Matrix.vecMulVec_apply,mul_comm]
  have hh : finrank F₂ (rows A.col) = 1 := by
    rw [rows,← Matrix.rank_eq_finrank_span_cols];exact (view_rank d _).trans hx
  have hz (v t : Vec) (hv : v ≠ 0) (ht : t ≠ 0) (hvt : v ≠ t)
      (hm : v ∈ rows A.col) (α : F₂) (hi : α • v + t ∈ rows A.col) : False := by
    have hm' := Submodule.sub_mem _ hi (Submodule.smul_mem _ α hm)
    rw [add_sub_cancel_left] at hm'
    exact hvt (unique_word hh.le hm hm' hv ht)
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn.1
  have h1 := row_mem A.col i
  rw [he] at h1
  rcases bits (u i) with h2 | h2
  · have h3 := (bits (w i)).resolve_left (fun h => hi (h2.trans h.symm))
    rw [h2,h3,zero_smul,one_smul,zero_add] at h1
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hu
    have hh := row_mem A.col j
    rw [he,(bits _).resolve_left hj,one_smul,add_comm] at hh
    exact hz t v ht hv hn.2.symm h1 _ hh
  have h3 := (bits (w i)).resolve_right (fun h => hi (h2.trans h.symm))
  rw [h2,h3,zero_smul,one_smul,add_zero] at h1
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hw
  have hh := row_mem A.col j
  rw [he,(bits _).resolve_left hj,one_smul] at hh
  exact hz v t hv ht hn.2 h1 _ hh

end Lemmata.MatmulRank23.Binary

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {s : Positions}
variable {x y z : Test}
variable {T R : Space}

theorem ruling_pair (hx : rk x = 1) (hy : rk y = 1) (hz : rk (x+y) = 1) :
    ∃ R, Ruling R ∧ x ∈ R ∧ y ∈ R := by
  obtain ⟨u,v,hu,hv,rfl⟩ := dyad_factors true hx
  obtain ⟨w,t,hw,ht,rfl⟩ := dyad_factors true hy
  rcases line_sum_same hu hv hw ht hz with rfl|rfl
  · exact ⟨_,⟨true,u,hu,rfl⟩,LinearMap.mem_range_self _ _,LinearMap.mem_range_self _ _⟩
  rw [line_swap true u,line_swap true w]
  exact ⟨_,⟨false,v,hv,rfl⟩,LinearMap.mem_range_self _ _,LinearMap.mem_range_self _ _⟩

theorem PencilBound.pair {k : ℕ} (h : PencilBound a k)
    (hx : rk x = 1) (hy : rk y = 1) (hz : rk (x+y) = 1)
    (hs : active a x ⊆ s) (ht : active a y ⊆ s) : k ≤ s.card := by
  obtain ⟨R,hr,hx',hy'⟩ := ruling_pair hx hy hz
  let T := R ⊓ K a sᶜ
  have hm {x} (hx : x ∈ R) (hs : active a x ⊆ s) : x ∈ T := by
    refine ⟨hx,mem_K.mpr fun i hi => not_not.mp fun hn => ?_⟩
    exact mem_compl.mp hi (hs (mem_filter.mpr ⟨mem_univ _,hn⟩))
  have hd : 2 ≤ dim T := by
    by_contra! hlt
    have hh {x : Test} (hx : rk x = 1) : x ≠ 0 := by
      intro he;rw [he] at hx
      have h0 : testMatrix (0 : Test) = 0 := rfl
      simp [rk,h0] at hx
    have he := unique_word (C := T) (Nat.le_of_lt_succ hlt) (hm hx' hs) (hm hy' ht) (hh hx) (hh hy)
    exact hh hz (he ▸ ZModModule.add_self y)
  have he := h R hr T inf_le_left hd
  have hh := card_le_card ((subset_silent a sᶜ).trans (silent_anti (show T ≤ K a sᶜ from inf_le_right)))
  have := card_compl_add_card s
  rw [Fintype.card_fin] at this
  omega

theorem Oriented.inside_full (h : Oriented d a b c) (hm : Globally Middle)
    (hu : u ≠ 0) (he : (silent b (rulingSpace d u)).card = 8) :
    dim (K b (silent b (rulingSpace d u))) ≤ 3 := by
  by_contra! hn
  let F := silent b (rulingSpace d u)
  have hd := h.interior_pencil hu hm he
  let J := K a Fᶜ
  have hs (x) (hx : x ∈ J) : active a x ⊆ F := by
    have hh := active_compl hx
    rwa [compl_compl] at hh
  have hr (x) (hx : x ∈ J) (hne : x ≠ 0) : rk x = 1 := by
    have hl : K b F ≤ block (!d) x := by
      intro v hv
      exact h.link x (mem_K.mpr fun i hi => mem_K.mp hv i (hs _ hx hi))
    have hh : dim (K b F) ≤ dim (block (!d) x) := Submodule.finrank_mono hl
    have := block_dim (!d) x
    have := rk_pos hne
    unfold F at hh;omega
  obtain ⟨x,hx,hx'⟩ := nonzero_of_dim (S := J) (by exact le_trans (by decide : 1 ≤ 2) hd)
  obtain ⟨y,hy,hy',hz⟩ := third_point (T := J) hd x
  have hp : PencilBound a 10 := h.global fun h => (h.middle_local (hm h.rotate) (hm h.rotate.rotate)).2
  have := hp.pair (hr _ hx hx') (hr _ hy hy') (hr _ (J.add_mem hx hy) hz) (hs _ hx) (hs _ hy)
  unfold F at this;omega

end Lemmata.MatmulRank23.Binary

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {s : Positions}
variable {x y z : Test}
variable {R S J : Space} {v : Vec}

theorem rank_one_ne (hx : rk x = 1) : x ≠ 0 := by
  intro he;rw [he] at hx
  have h0 : testMatrix (0 : Test) = 0 := rfl
  simp [rk,h0] at hx

theorem two_vectors (hx : x ∈ J) (hy : y ∈ J) (hx' : x ≠ 0) (hy' : y ≠ 0)
    (hxy : x ≠ y) : 2 ≤ dim J := by
  by_contra! h
  exact hxy (unique_word (C := J) (Nat.le_of_lt_succ h) hx hy hx' hy')

theorem ruling_intersection (hu : u ≠ 0) (_hv : v ≠ 0)
    (hx : x ∈ rulingSpace d u) (hy : x ∈ rulingSpace d v) (hne : x ≠ 0) : u = v := by
  obtain ⟨w,rfl⟩ := hx
  obtain ⟨z,hz⟩ := hy
  have hw : w ≠ 0 := fun h => hne (by rw [h,map_zero])
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hw
  have he (j) := congrArg (fun x => view d x i j) hz
  simp only [view_lineMap,Matrix.vecMulVec_apply,(bits _).resolve_left hi,one_mul] at he
  rcases bits (z i) with h|h
  · exact absurd (funext fun j => (he j).symm.trans (by simp [h])) hu
  exact funext fun j => (he j).symm.trans (by simp [h])

theorem common_axis (hu : u ≠ 0) (hv : v ≠ 0) (hd : dim J = 3)
    (h1 : 2 ≤ dim (J ⊓ rulingSpace d u)) (h2 : 2 ≤ dim (J ⊓ rulingSpace d v)) : u = v := by
  let R := J ⊓ rulingSpace d u
  let S := J ⊓ rulingSpace d v
  have hl : dim (R ⊔ S) ≤ dim J := Submodule.finrank_mono (sup_le inf_le_left inf_le_left)
  have he : dim (R ⊔ S) + dim (R ⊓ S) = dim R + dim S := Submodule.finrank_sup_add_finrank_inf_eq _ _
  obtain ⟨x,hx,hx'⟩ := nonzero_of_dim (S := R ⊓ S) (by unfold R S at *;omega)
  exact ruling_intersection hu hv hx.1.2 hx.2.2 hx'

theorem line_square (u v : Vec) (d : Bool) :
    ∃ l ≠ 0, rulingSpace d u ≤ block (!d) (lineMap (!d) l l) ∧
      rulingSpace d v ≤ block (!d) (lineMap (!d) l l) := by
  let C := rows (![u,v] : Fin 2 → Vec)
  have hh : finrank F₂ C ≤ 2 := rows_card _
  have ht := perp_dim C
  rw [Fintype.card_fin] at ht
  have hn := Submodule.finrank_eq_zero.not.mp (show finrank F₂ (perp C) ≠ 0 by omega)
  obtain ⟨l,hl,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  have he (w) (hw : w ∈ C) : rulingSpace d w ≤ block (!d) (lineMap (!d) l l) := by
    rintro _ ⟨y,rfl⟩
    rw [line_block hne,line_swap d w y]
    intro k
    have hu := mem_perp.mp hl _ hw
    rw [dotProduct_comm] at hu
    simp [view_lineMap,Matrix.vecMulVec_apply,← mul_assoc,← sum_mul ]
    exact Or.inl hu
  exact ⟨l,hne,he _ (row_mem (![u,v] : Fin 2 → Vec) 0),he _ (row_mem (![u,v] : Fin 2 → Vec) 1)⟩

end Lemmata.MatmulRank23.Binary

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {s : Positions}
variable {x y z : Test}
variable {R S J : Space} {v : Vec} {D : Finset Test}

theorem large_subset (hd : dim J = 3) (hm : ∀ x ∈ D, x ∈ J) (hc : 5 ≤ D.card)
    (hx : x ∈ J) : ∃ y ∈ D, x+y ∈ D := by
  classical
  let E := D.image (x+·)
  have he : E.card = D.card := card_image_of_injective _ (fun _ _ h => add_left_cancel h)
  let A := univ.image (fun z : J => z.val)
  have ha : A.card = 8 := by
    rw [show A = _ from rfl,card_image_of_injective _ Subtype.val_injective,card_univ,binary_size,
      show finrank F₂ J = 3 from hd];rfl
  have hh : D ∪ E ⊆ A := by
    intro z hz
    suffices z ∈ J from mem_image.mpr ⟨⟨z,this⟩,mem_univ _,rfl⟩
    rcases mem_union.mp hz with h|h
    · exact hm z h
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    exact J.add_mem hx (hm _ hy)
  have := card_le_card hh
  have := card_union_add_card_inter D E
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (D ∩ E).card by omega)
  obtain ⟨hz,he⟩ := mem_inter.mp hz
  obtain ⟨y,hy,rfl⟩ := mem_image.mp he
  exact ⟨y,hy,hz⟩

theorem large_le (hd : dim J = 3) (hm : ∀ x ∈ D, x ∈ J) (hc : 5 ≤ D.card)
    (hr : ∀ x ∈ D, x ∈ R) : J ≤ R := by
  intro x hx
  obtain ⟨y,hy,hz⟩ := large_subset hd hm hc hx
  exact (add_sub_cancel_right x y) ▸ R.sub_mem (hr _ hz) (hr _ hy)

theorem large_classify (hd : dim J = 3) (hm : ∀ x ∈ D, x ∈ J) (hc : 5 ≤ D.card)
    (hr : ∀ x ∈ D, rk x = 1)
    (hs : ∀ l ≠ 0, ¬J ≤ block (!d) (lineMap (!d) l l)) : Ruling J := by
  have hno (u : Vec) : ¬2 ≤ dim (J ⊓ rulingSpace d u) := by
    intro h2
    have hh : ∃ z ∈ D, z ∉ rulingSpace d u := by
      by_contra! h
      obtain ⟨l,hl,hk,_⟩ := line_square u u d
      exact hs _ hl ((large_le hd hm hc h).trans hk)
    obtain ⟨z,hz,hz'⟩ := hh
    obtain ⟨v,w,_,_,he⟩ := dyad_factors d (hr z hz)
    obtain ⟨l,hl,hk,hk'⟩ := line_square u v d
    let B := block (!d) (lineMap (!d) l l)
    have hlt : J ⊓ rulingSpace d u < J ⊓ B := by
      refine lt_of_le_not_ge (le_inf inf_le_left (inf_le_right.trans hk)) ?_
      exact fun he' => hz' (he' (show z ∈ J ⊓ B from ⟨hm z hz,hk' ⟨w,he.symm⟩⟩)).2
    have hv : dim (J ⊓ rulingSpace d u) < dim (J ⊓ B) := Submodule.finrank_lt_finrank_of_lt hlt
    have heq : J ⊓ B = J := Submodule.eq_of_le_of_finrank_le inf_le_left (by change dim J ≤ dim (J ⊓ B);omega)
    exact hs l hl (inf_eq_left.mp heq)
  have ha (x) (hx : x ∈ D) : ∃ u ≠ 0, 2 ≤ dim (J ⊓ rulingSpace (!d) u) ∧ x ∈ rulingSpace (!d) u := by
    obtain ⟨y,hy,hxy⟩ := large_subset hd hm hc (hm x hx)
    have hrx := hr x hx
    have hry := hr y hy
    have hrz := hr _ hxy
    have hne : x ≠ y := fun he => rank_one_ne hrz (he ▸ ZModModule.add_self y)
    obtain ⟨u,v,hu,hv,he⟩ := dyad_factors d hrx
    obtain ⟨w,t,hw,ht,hf⟩ := dyad_factors d hry
    have hk (R : Space) (h1 : x ∈ R) (h2 : y ∈ R) : 2 ≤ dim (J ⊓ R) :=
      two_vectors ⟨hm _ hx,h1⟩ ⟨hm _ hy,h2⟩ (rank_one_ne hrx) (rank_one_ne hry) hne
    rw [he,hf] at hrz
    rcases line_sum_same hu hv hw ht hrz with rfl|rfl
    · exact (hno _ (hk (rulingSpace d u) ⟨v,he.symm⟩ ⟨t,hf.symm⟩)).elim
    rw [line_swap] at he hf
    exact ⟨v,hv,hk _ ⟨u,he.symm⟩ ⟨w,hf.symm⟩,u,he.symm⟩
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < D.card by omega)
  obtain ⟨v,hv,hv',_⟩ := ha _ hx
  have hj : J ≤ rulingSpace (!d) v := by
    apply large_le hd hm hc
    intro y hy
    obtain ⟨w,hw,hw',he⟩ := ha _ hy
    rwa [common_axis hv hw hd hv' hw']
  have hu : Ruling (rulingSpace (!d) v) := ⟨_,_,hv,rfl⟩
  rwa [Submodule.eq_of_le_of_finrank_eq hj (hd.trans hu.dimension.symm)]

end Lemmata.MatmulRank23.Binary

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {s : Positions}
variable {x y z : Test}
variable {T : Space}
namespace ExactBlock
variable (h : ExactBlock d a b c u p T s 14)
include h


theorem not_ruling {J : Space} (hj : J ≤ T) (hr : Ruling J) : False := by
  obtain ⟨d',v,hv,rfl⟩ := hr
  have hh : (silent a (rulingSpace d' v)).card = 8 := by
    have := h.scheme.global (middle_physical (h.middle rfl)) _
      (show Ruling (rulingSpace d' v) from ⟨_,_,hv,rfl⟩)
    have hc := h.size
    rw [h.used] at hc
    have ht := card_compl_add_card (silent a T)
    rw [Fintype.card_fin] at ht
    have hl := card_le_card (silent_anti (a := a) hj)
    unfold rulingSpace at *
    omega
  have he : dim (K a (silent a (rulingSpace d' v))) ≤ 3 := by
    by_cases hd : d = d'
    · subst d';exact h.scheme.cycle.inside_full (h.middle rfl) hv hh
    have hd' : d' = !d := by cases d <;> cases d' <;> first | rfl | exact absurd rfl hd
    subst d'; exact h.scheme.exchange.inside_full (h.middle rfl) hv hh
  have hl : T ≤ K a (silent a (rulingSpace d' v)) := by
    have ht := h.size
    rw [h.used] at ht
    have hc := card_compl_add_card (silent a T)
    rw [Fintype.card_fin] at hc
    have hu : silent a T = silent a (rulingSpace d' v) := eq_of_subset_of_card_le (silent_anti hj) (by omega)
    rw [← hu]; exact silent_le_K _ _
  have := h.many
  exact absurd ((Submodule.finrank_mono hl).trans he) (by change ¬dim T ≤ 3;omega)

theorem few_dyads {J : Space} (hj : J ≤ T) (hd : dim J = 3)
    (he : SparseSix a J) {D : Finset Test} (hm : ∀ x ∈ D, x ∈ J)
    (hr : ∀ x ∈ D, rk x = 1) : D.card ≤ 4 := by
  by_contra! hh
  exact h.not_ruling hj (large_classify hd hm hh hr (fun _ hl hx => h.no_even_square hj hd.ge he hl hx))

end ExactBlock

end Lemmata.MatmulRank23.Binary

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {s : Positions}
variable {x y z : Test}

theorem three_members {D : Finset Test} (hh : 3 ≤ D.card) :
    ∃ x ∈ D, ∃ y ∈ D, ∃ z ∈ D, x ≠ y ∧ y ≠ z ∧ x ≠ z := by
  classical
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < D.card by omega)
  have he := card_erase_of_mem hx
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (D.erase x).card by omega)
  have he' := card_erase_of_mem hy
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < ((D.erase x).erase y).card by omega)
  obtain ⟨hy,h1⟩ := mem_erase.mp hy
  obtain ⟨hz,h2⟩ := mem_erase.mp hz
  obtain ⟨ht,h3⟩ := mem_erase.mp h2
  exact ⟨x,hx,y,h1,z,h3,hy.symm,hz.symm,ht.symm⟩

theorem block_two {x y : Test} (hx : rk x = 1) (hy : y ∈ block d x) : rk y ≤ 2 := by
  have hh : x ≠ 0 := rank_one_ne hx
  have he := (block_swap d _ _).mp hy
  have hn : block (!d) y ≠ ⊥ := fun h => hh (show x ∈ (⊥ : Space) from h ▸ he)
  have hl : dim (block (!d) y) ≠ 0 := Submodule.finrank_eq_zero.not.mpr hn
  have := block_dim (!d) y
  omega

theorem ExactBlock.three_double {T J : Space} (h : ExactBlock d a b c u p T s 14)
    (hj : J ≤ T) (hd : dim J = 3) (he : SparseSix a J) :
    ∃ x ∈ J, ∃ y ∈ J, ∃ z ∈ J, x ≠ y ∧ y ≠ z ∧ x ≠ z ∧
      rk x = 2 ∧ rk y = 2 ∧ rk z = 2 := by
  classical
  let L := univ.image (fun z : J => z.val)
  have hl : L.card = 8 := by
    rw [show L = _ from rfl,card_image_of_injective _ Subtype.val_injective,card_univ,binary_size,
      show finrank F₂ J = 3 from hd];rfl
  have hm (x) (hx : x ∈ L) : x ∈ J := by
    obtain ⟨x,_,rfl⟩ := mem_image.mp hx
    exact x.property
  let A := L.filter (fun x => rk x = 1)
  let B := L.filter (fun x => rk x = 2)
  have ha : A.card ≤ 4 := h.few_dyads hj hd he (fun x hx => hm x (mem_filter.mp hx).1)
    (fun _ hx => (mem_filter.mp hx).2)
  have hs : L ⊆ insert 0 (A ∪ B) := by
    intro x hx
    apply mem_insert.mpr
    by_cases hz : x = 0
    · exact .inl hz
    have := rk_pos hz
    have := block_two (line_rank d h.unit h.unit) (h.inside (hj (hm x hx)))
    simp only [A,B,mem_union,mem_filter,hx,true_and]
    omega
  have := (card_le_card hs).trans (card_insert_le _ _)
  have := card_union_le A B
  obtain ⟨x,hx,y,hy,z,hz,hxy,hyz,hxz⟩ := three_members (D := B) (by omega)
  obtain ⟨hx,h1⟩ := mem_filter.mp hx
  obtain ⟨hy,h2⟩ := mem_filter.mp hy
  obtain ⟨hz,h3⟩ := mem_filter.mp hz
  exact ⟨x,hm x hx,y,hm y hy,z,hm z hz,hxy,hyz,hxz,h1,h2,h3⟩

end Lemmata.MatmulRank23.Binary

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {s : Positions}
variable {x y z : Test}
variable {T J : Space}

theorem six_ne_zero (a : Labels) (x : Test) (hw : weight a x = 6) : x ≠ 0 := by
  intro hz; rw [hz] at hw
  change wt (encode a 0) = 6 at hw
  rw [map_zero,wt_zero] at hw
  omega

theorem two_ne_zero (hx : rk x = 2) : x ≠ 0 := by
  intro he;rw [he] at hx
  have h0 : testMatrix (0 : Test) = 0 := rfl
  simp [rk,h0] at hx

theorem sum_ne_of_ne (h : x ≠ y) : x+y ≠ 0 :=
  fun he => h (add_left_cancel ((ZModModule.add_self x).trans he.symm))

theorem ExactBlock.even_data (h : ExactBlock d a b c u p T s 14) :
    ∃ J ≤ T, dim J = 3 ∧ SparseSix a J ∧ ∀ x ∈ J, 2 ∣ weight a x := by
  classical
  obtain ⟨J,hj,hd,he,hp⟩ := h.scheme.even_inside (h.middle rfl) h.unit h.unit h.inside
  have hl : 3 ≤ dim J := by have := h.many;omega
  exact ⟨J,hj,(he.at_fourteen hl (fun _ hx => h.on_subset (hj hx)) h.size.le).1,he,hp⟩

theorem ExactBlock.has_six (h : ExactBlock d a b c u p T s 14) (hj : J ≤ T) (hd : dim J = 3)
    (he : SparseSix a J) (hp : ∀ x ∈ J, 2 ∣ weight a x) :
    ∃ z ∈ J, weight a z = 6 := by
  classical
  by_contra! hz
  have hc := (he.at_fourteen hd.ge (fun _ hx => h.on_subset (hj hx)) h.size.le).2.2
  have h6 : (univ.filter (fun z : J => weight a z.val = 6)) = ∅ :=
    eq_empty_of_forall_notMem fun z hh => hz _ z.property (mem_filter.mp hh).2
  rw [h6,card_empty,Nat.le_zero,card_eq_zero] at hc
  have hw (x) (hx : x ∈ J) (hn : x ≠ 0) : weight a x = 8 := by
    have hu : weight a x < 10 := by
      by_contra! hh
      have ha : (⟨x,hx⟩ : J) ∈ univ.filter (fun z : J => 10 ≤ weight a z.val) := mem_filter.mpr ⟨mem_univ _,hh⟩
      rw [hc] at ha
      exact notMem_empty _ ha
    have := he.lower _ hx hn
    have := hz _ hx
    have := hp _ hx
    omega
  obtain ⟨x,hx,y,hy,z,hz',hxy,hyz,hxz,rx,ry,rz⟩ := h.three_double hj hd he
  exact h.no_three (hj hx) (hj hy) (hj hz') rx ry rz
    (hw _ hx (two_ne_zero rx)) (hw _ hy (two_ne_zero ry)) (hw _ hz' (two_ne_zero rz))
    (hw _ (J.add_mem hx hy) (sum_ne_of_ne hxy)).ge (hw _ (J.add_mem hy hz') (sum_ne_of_ne hyz)).ge
    (hw _ (J.add_mem hx hz') (sum_ne_of_ne hxz)).ge

end Lemmata.MatmulRank23.Binary

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {s : Positions}
variable {x y z : Test}
variable {T J : Space}

theorem SparseSix.other (he : SparseSix a J) (hz : z ∈ J) (wz : weight a z = 6)
    (hx : x ∈ J) (wx : weight a x = 8) : 8 ≤ weight a (x+z) := by
  refine (he.lower _ (J.add_mem hx hz) (sum_ne_of_ne (by intro h;rw [h] at wx;omega))).resolve_left ?_
  intro h6
  have hh := he.unique _ (J.add_mem hx hz) h6 _ hz wz
  have hh' : x = 0 := add_right_cancel (hh.trans (zero_add z).symm)
  rw [hh'] at wx
  change wt (encode a 0) = 8 at wx
  rw [map_zero,wt_zero] at wx
  omega

theorem ExactBlock.has_eight (h : ExactBlock d a b c u p T s 14) (hj : J ≤ T) (hd : dim J = 3)
    (he : SparseSix a J) (hp : ∀ x ∈ J, 2 ∣ weight a x) :
    ∃ x ∈ J, rk x = 2 ∧ weight a x = 8 := by
  classical
  by_contra! hh
  have hc := (he.at_fourteen hd.ge (fun _ hx => h.on_subset (hj hx)) h.size.le).2.2
  have hl := (he.count (fun _ hx => h.on_subset (hj hx))).1
  let L := univ.filter (fun x : J => weight a x.val = 6)
  let H := univ.filter (fun x : J => 10 ≤ weight a x.val)
  have hc' : (L ∪ H).card ≤ 2 := (card_union_le _ _).trans (Nat.add_le_add hl (hc.trans hl))
  have hm (x) (hx : x ∈ J) (hr : rk x = 2) : (⟨x,hx⟩ : J) ∈ L ∪ H := by
    have := he.lower _ hx (two_ne_zero hr)
    have := hh x hx hr
    have := hp _ hx
    simp only [L,H,mem_union,mem_filter,mem_univ,true_and]
    omega
  obtain ⟨x,hx,y,hy,z,hz,hxy,hyz,hxz,rx,ry,rz⟩ := h.three_double hj hd he
  let X : J := ⟨x,hx⟩
  let Y : J := ⟨y,hy⟩
  let Z : J := ⟨z,hz⟩
  have ht : ({X,Y,Z} : Finset J) ⊆ L ∪ H :=
    insert_subset (hm _ hx rx) (insert_subset (hm _ hy ry) (singleton_subset_iff.mpr (hm _ hz rz)))
  have hb := (card_le_card ht).trans hc'
  simp [X,Y,Z,hxy,hyz,hxz] at hb

theorem ExactBlock.has_pair (h : ExactBlock d a b c u p T s 14) :
    ∃ z ∈ T, ∃ x ∈ T, rk z = 2 ∧ weight a z = 6 ∧ rk x = 2 ∧ weight a x = 8 ∧
      weight a (x+z) = 8 ∧ (active a x ∪ active a z).card = 11 ∧
      ∃ w ∈ rows (onSet (lost d b u) s), (support w).card = 3 ∧
        ∀ j : s, j ∈ support w ↔ j.val ∉ active a x ∪ active a z := by
  obtain ⟨J,hj,hd,he,hp⟩ := h.even_data
  obtain ⟨z,hz,wz⟩ := h.has_six hj hd he hp
  obtain ⟨x,hx,rx,wx⟩ := h.has_eight hj hd he hp
  have hv : EvenDyads a 8 := h.scheme.global fun H =>
    (H.middle_local (h.middle rfl H.rotate) (h.middle rfl H.rotate.rotate)).1
  have rz : rk z = 2 := by
    have := hv z
    have := rk_pos (six_ne_zero a z wz)
    have := block_two (line_rank d h.unit h.unit) (h.inside (hj hz))
    have := hp z hz
    omega
  obtain ⟨ht,_,hh⟩ := h.mixed (hj hx) (hj hz) rx rz wx wz (he.other hz wz hx wx)
  exact ⟨z,hj hz,x,hj hx,rz,wz,rx,wx,by have := active_weight a x z;omega,ht,hh⟩

end Lemmata.MatmulRank23.Binary
