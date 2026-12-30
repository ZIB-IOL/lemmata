module

public import Lemmata.MatmulRank23.Ternary.Fourteen3
public import Lemmata.MatmulRank23.Ternary.RulingCells1

/-!
# Cells in a ruling section (2 of 2)
-/

@[expose] public section

namespace Lemmata.MatmulRank23.Ternary.Cq

open Matrix Module Submodule Finset
open scoped Classical

noncomputable section

namespace Slice

open Hyper Five Panel

variable {I : Type} [Fintype I] {a b c : I → M F₃} {u s : Set I} {P Q : Lines F₃}
    (H : Slice a b c u s P Q) {i j k l : I}
    {X Y Z D E : M F₃} {x y z p q : V F₃} {t v w : Set I} {L R : Lines F₃}
include H

section

omit H

namespace Rows

variable (h : Rows a b c u s P Q i)
include h

theorem body_dim (t : Set I) (hx : x ∈ Q) (hy : y ∈ Q) (ha : Apart F₃ x y) :
    2 * meter b s Q t ≤ finrank F₃ (paired a c P x y t) := by
  obtain ⟨p,hp,hp'⟩ := nonzero_of_dim (A := P) (by rw [h.left];decide)
  obtain ⟨q,hq,he⟩ := pair_inside h.left.ge hp hp'
  let N := body b s t
  have hh : (N.prod N).map (splitMap p q x y) ≤ (paired a c P x y t) := by
    rintro _ ⟨⟨Y,Z⟩,h',rfl⟩
    have hu : paired a c P x y (s \ (s \ t)) ≤ (paired a c P x y t) := by
      refine inf_le_inf ?_ le_rfl
      refine span_le.mpr ?_
      rintro _ ⟨i,hi,p,hp,rfl⟩
      exact pair_in (by_contra fun hn => hi.2 ⟨hi.1,hn⟩) hp _ _
    exact hu (add_mem (h.toSlice.split_off hp hx hy h'.1) (h.toSlice.split_off hq hx hy h'.2))
  have hl := finrank_mono hh
  have hb := h.toSlice.split_bound (s \ t) hx hy ha he
  have := h.toSlice.meter_count t
  unfold N body at hl
  omega

theorem dy_rows_off (L : Dir Q) (hx : x ∈ L.val) (hy : y ∈ Q)
    (hp : p ∈ P) (hY : Y ∈ (body b s (row a s P L))) : (0,dy p (y ᵥ* Y)) ∈ (flat a c P x y (row a s P L)) := by
  have hh := (h.toSlice.split_off hp (L.property.1 hx) hy hY).1
  rw [Set.sdiff_sdiff_cancel_left (show (row a s P L) ⊆ s from Set.sdiff_subset)] at hh
  have hu : x ᵥ* Y = 0 := Cp.Board.panel_iff.mp
    (show Y ∈ Cp.Board.panel x from by
      unfold Cp.Board.panel;rw [← perp_rows];exact perp_anti
        (rows_sub ((span_singleton_le_iff_mem _ _).mpr hx)) (h.toSlice.body_rows L hY))
  change (dy p x * Y, dy p y * Y) ∈ (flat a c P x y (row a s P L)) at hh
  rwa [dy,dy,vecMulVec_mul,vecMulVec_mul,hu,vecMulVec_zero] at hh

theorem contradiction_row (L : Dir Q) (hx : x ∈ L.val) (hy : y ∈ Q) (ha : Apart F₃ x y)
    (hp : p ∈ P) (hp' : p ≠ 0) (hk : 2 ≤ (meter b s Q (row a s P L)))
    (hY : Y ∈ perp (hull b (row a s P L))) (hZ : Z ∈ perp (hull b (row a s P L)))
    (h₁ : x ᵥ* Y = 0) (h₂ : x ᵥ* Z = 0) (he : Apart F₃ (y ᵥ* Y) (y ᵥ* Z)) : False := by
  let G := foot b s (row a s P L) y
  let B := (F₃ ∙ (y ᵥ* Y)) ⊔ (F₃ ∙ (y ᵥ* Z))
  have hd : Disjoint G B := by
    refine Submodule.disjoint_def.mpr ?_
    rintro _ ⟨D,hD,rfl⟩ hB
    change y ᵥ* D ∈ B at hB
    obtain ⟨_,he,_,he',hz⟩ := mem_sup.mp hB
    obtain ⟨r,rfl⟩ := mem_span_singleton.mp he
    obtain ⟨d,rfl⟩ := mem_span_singleton.mp he'
    by_contra hn
    have hh := (h.toSlice.split_off hp (L.property.1 hx) hy (add_mem (smul_mem _ r hY)
      (smul_mem _ d hZ))).1
    change (dy p x * (r • Y + d • Z),dy p y * (r • Y + d • Z)) ∈ (flat a c P x y (s \ row a s P L)) at hh
    rw [dy,dy,vecMulVec_mul,vecMulVec_mul,vecMul_add,vecMul_add,vecMul_smul,vecMul_smul,
      h₁,h₂,smul_zero,smul_zero,add_zero,vecMulVec_zero,vecMul_smul,vecMul_smul,hz] at hh
    have hu := Submodule.disjoint_def.mp (h.row_direct L (L.property.1 hx) hy ha) _
      (h.dy_rows_off L hx hy hp hD) hh
    exact dy_ne hp' hn (congrArg Prod.snd hu)
  have ht := finrank_sup_add_finrank_inf_eq G B
  rw [hd.eq_bot,finrank_bot,add_zero] at ht
  have hl := ht.ge.trans (Submodule.finrank_le (G ⊔ B))
  have hv : finrank F₃ (V F₃) = 3 := by simp [V]
  rw [hv,show finrank F₃ G = (meter b s Q (row a s P L)) from h.toSlice.meter_foot L hx hy ha,
     show finrank F₃ B = 2 from he.dim] at hl
  omega

theorem row_rank (L : Dir Q) (hk : 2 ≤ (meter b s Q (row a s P L))) : 3 + (readWidth b (byCols (normal Q)) (row a s P L)) ≤ width b (row a s P L) := by
  by_contra! hno
  obtain ⟨x,hx,hx'⟩ := nonzero_of_dim (A := L.val) (by rw [L.property.2];decide)
  obtain ⟨y,hy,ha⟩ := pair_inside h.right.ge (L.property.1 hx) hx'
  obtain ⟨p,hp,hp'⟩ := nonzero_of_dim (A := P) (by rw [h.left];decide)
  obtain ⟨q,hq,he⟩ := pair_inside h.left.ge hp hp'
  have hu : (0,c i) ∈ (paired a c P x y (s \ row a s P L)) := by
    obtain ⟨r,hr,hx',hy'⟩ := h.toSlice.regular_pair h.index (L.property.1 hx) hy ha
    exact ⟨second_in (inv_away L h.index) hr hx' hy',zero_mem _,h.plain⟩
  have := paired_bound h.left (h.row_direct L (L.property.1 hx) hy ha)
  have := h.body_dim (row a s P L) (L.property.1 hx) hy ha
  rw [h.toSlice.split_onto hp hq he (L.property.1 hx) hy ha (by omega)] at hu
  obtain ⟨⟨Y,Z⟩,hv,hv'⟩ := hu
  change (dy p x * Y + dy q x * Z,dy p y * Y + dy q y * Z) = (0,c i) at hv'
  have h₁ : dy p x * Y + dy q x * Z = 0 := congrArg Prod.fst hv'
  have h₂ : dy p y * Y + dy q y * Z = c i := congrArg Prod.snd hv'
  rw [dy,dy,vecMulVec_mul,vecMulVec_mul] at h₂
  refine h.contradiction_row L hx hy ha hp hp' hk hv.1 hv.2
    (sum_dy he h₁) (sum_dy he.symm ((add_comm _ _).trans h₁)) ⟨?_,?_⟩
  · intro hn
    rw [hn,vecMulVec_zero,zero_add] at h₂
    exact h.outside_dy q _ h₂.symm
  intro hn
  obtain ⟨d,hd⟩ := mem_span_singleton.mp hn
  apply h.outside_dy (p + d • q) (y ᵥ* Y)
  rw [dy,add_vecMulVec,smul_vecMulVec,← h₂,← hd,vecMulVec_smul]

end Rows

end

theorem full_cell_sub (hi : i ∈ s) : cell a (perp (hull a u)) i ⊆ (group a P Q i) := by
  intro j hj
  have ha := H.scope.ge hi
  obtain ⟨X,hX,hx⟩ := ha
  exact ⟨⟨_,hX,cell_seen (H.incl hX) hx hj⟩,fun ⟨Y,hY,hy⟩ =>
    hj.2 ⟨_,⟨H.incl hY.1,hY.2⟩,hy⟩⟩

omit H in
theorem lit_class (i : I) (ht : t ⊆ s) (he : Ray.extras c P t = 2) :
    ∃ j ∈ t, j ∈ (lit c s P) ∧ j ∉ (cell c (perp (byCols P)) i) := by
  by_contra! hno
  have hl : (perp (byCols P)) ⊓ perp (hull c {i}) ≤ (perp (byCols P)) ⊓ perp (hull c t) := by
    intro Z hZ
    refine ⟨hZ.1,mem_perp_hull.mpr fun j hj => not_ne_iff.mp ?_⟩
    exact fun h => (hno j hj ⟨ht hj,_,hZ.1,h⟩).2
      ⟨_,⟨hZ.1,mem_perp_hull.mp hZ.2 _ (Set.mem_singleton _)⟩,h⟩
  have := finrank_mono hl
  have := read_sum c (perp (byCols P)) t
  have := read_sum c (perp (byCols P)) {i}
  have hh := read_le c (perp (byCols P)) {i}
  rw [Set.ncard_singleton] at hh
  unfold Ray.extras at he
  omega

theorem leaves_clean (hc : (Clean a c s P Q)) (hZ : Z ∈ (perp (byCols P)))
    (he : (s ∩ seen c Z).Nonempty) (hi : i ∈ s) :
    ∃ j ∈ s \ (group a P Q i), j ∈ seen c Z := by
  by_contra! hno
  obtain ⟨j,hj,hj'⟩ := he
  have hh : Ray.extras c P (s \ (group a P Q i)) < Ray.extras c P s :=
    read_strict Set.sdiff_subset hZ hj hj' (fun k hk => not_ne_iff.mp (hno k hk))
  rw [hc _ hi,H.extra_total] at hh
  omega

theorem clean_word (hc : (Clean a c s P Q)) (ht : (lit c s P) ⊆ t) (hZ : Z ∈ (perp (byCols P)))
    (he : (s ∩ seen c Z).Nonempty) : 2 ≤ readWidth a (perp (hull a u)) (t ∩ seen c Z) := by
  obtain ⟨i,hi,hi'⟩ := he
  obtain ⟨j,hj,hj'⟩ := H.leaves_clean hc hZ ⟨_,hi,hi'⟩ hi
  exact H.read_two hi hj.1 (fun h => hj.2 (H.full_cell_sub hi h))
    ⟨ht ⟨hi,_,hZ,hi'⟩,hi'⟩ ⟨ht ⟨hj.1,_,hZ,hj'⟩,hj'⟩

theorem four_relations (hc : (Clean a c s P Q)) (ht : (lit c s P) ⊆ t) (hi : i ∈ s)
    (hw : 1 ≤ (weight a b P Q i)) (hg : (group a P Q i) ⊆ (lit c s P)) : width b t + 4 ≤ t.ncard := by
  obtain ⟨k,hk,hk'⟩ := lit_pick (s := s) Set.sdiff_subset ((by decide : 1 ≤ 2).trans (hc _ hi).ge)
  obtain ⟨l,hl,hl',hn⟩ := lit_class k (Set.Subset.refl s) H.extra_total
  obtain ⟨Z,hZ,hz,hlz⟩ := different_form hk' hl' hn
  obtain ⟨Y,hY,hy⟩ := hk'.2
  let w := (lit c s P) ∩ (cell c (perp (byCols P)) k)
  have hw' : w ⊆ t ∩ seen c Y := fun _ h => ⟨ht h.1,cell_seen hY hy h.2⟩
  have hh := H.two_relations ht hZ hY hw' (fun _ h =>
    not_ne_iff.mp fun he => h.2.2 ⟨_,⟨hZ,hz⟩,he⟩)
  have he : (s ∩ seen c Z).Nonempty := ⟨l,hl,hlz⟩
  have hwk : k ∈ w := ⟨hk',in_cell hk'.2⟩
  have hu : 1 ≤ readWidth a (perp (hull a u)) w :=
    Nat.one_le_iff_ne_zero.mpr fun h => (read_zero _ _ _).mp h hwk (H.full_active hk.1)
  by_cases h : (group a P Q i) ⊆ seen c Z
  · obtain ⟨j,hj,hj'⟩ := H.leaves_clean hc hZ he hi
    have := H.read_three hi hw hj.1 hj.2
      (Set.subset_inter (hg.trans ht) h) ⟨ht ⟨hj.1,_,hZ,hj'⟩,hj'⟩
    omega
  obtain ⟨j,hj,hj'⟩ := Set.not_subset.mp h
  have hjw : j ∈ w := ⟨hg hj,H.same_zero hk' (hg hj) hZ hz (not_ne_iff.mp hj') he⟩
  have := H.read_two (H.sub _ hj) hk.1
    (fun h => hk.2 ((cell_eq hj).ge (H.full_cell_sub (H.sub _ hj) h))) hjw hwk
  have := H.clean_word hc ht hZ he
  omega

section

omit H

namespace Rows

variable (h : Rows a b c u s P Q i)
include h

theorem not_one (L : Dir Q) (ht : (lit c s P) ⊆ (row a s P L)) : False := by
  have hs := h.row_size L
  have hk := (h.toSlice.row_limits L).2.2
  have he : (Ray.extras c P (row a s P L)) ≤ 2 := h.toSlice.extra_le Set.sdiff_subset
  have hl : 7 ≤ (lit c s P).ncard := h.toSlice.many
  obtain ⟨j,hj,hw,hg⟩ := h.toSlice.marked (t := (row a s P L)) h.minimal_size h.exterior Set.sdiff_subset
    (fun _ => h.toSlice.row_closed L) ht (by omega)
  have := h.toSlice.four_relations h.exterior ht hj.1 hw hg
  by_cases hm : 2 ≤ (meter b s Q (row a s P L))
  · have := h.row_rank L hm
    omega
  obtain ⟨hn,hw'⟩ := (h.toSlice.sizes h.minimal_size hj.1 hw).resolve_right fun he =>
    (h.toSlice.clean_small h.minimal_size h.exterior hj.1).not_gt he.1
  have := h.toSlice.clean_free h.minimal_size hj.1 hw hn
  have hu := read_extra b (byRows Q) (group a P Q j)
  have hv := read_extra b (byRows Q) (row a s P L)
  rw [perp_rows] at hu hv
  have := finrank_mono (inf_le_inf (hull_mono b (h.toSlice.row_closed L hj)) (le_refl (byRows Q)))
  change readWidth b (byCols (normal Q)) (group a P Q j) = 1 at hw'
  omega

theorem on_row (hj : j ∈ (lit c s P)) : ∃ L : Dir Q, j ∈ (row a s P L) := by
  refine (which (a := a) (P := P) (Q := Q) hj.1).resolve_left ?_
  intro hn
  obtain rfl : j = i := h.only.le hn
  have he := h.plain
  rw [← perp_perp (byCols P)] at he
  exact inactive.mpr he hj.2

theorem row_pair : ∃ L R : Dir Q, L ≠ R ∧ 1 ≤ (Ray.extras c P (row a s P L)) ∧ 1 ≤ Ray.extras c P (row a s P R) := by
  obtain ⟨j,hj⟩ := Set.nonempty_of_ncard_ne_zero
    (show (lit c s P).ncard ≠ 0 from Nat.ne_of_gt ((by decide : 0 < 7).trans_le h.toSlice.many))
  obtain ⟨L,hL⟩ := h.on_row hj
  obtain ⟨k,hk,hk'⟩ := Set.not_subset.mp (h.not_one L)
  obtain ⟨R,hR⟩ := h.on_row hk
  exact ⟨L,R,by rintro rfl;exact hk' hR,lit_pos hj hL,lit_pos hk hR⟩

theorem both {L R : Dir Q} (hn : L ≠ R) (he : 1 ≤ (Ray.extras c P (row a s P L))) (he' : 1 ≤ Ray.extras c P (row a s P R)) :
    (Ray.extras c P (row a s P L)) = 1 ∧ Ray.extras c P (row a s P R) = 1 ∧ (lit c s P) ⊆ (row a s P L) ∪ (row a s P R) := by
  have hh : (∑ L ∈ ({L,R} : Finset _), (Ray.extras c P (row a s P L))) ≤ (∑ L : Dir Q, (Ray.extras c P (row a s P L))) := sum_le_sum_of_subset (subset_univ _)
  rw [sum_pair hn,h.extra_rows] at hh
  refine ⟨by omega,by omega,fun j hj => ?_⟩
  obtain ⟨S,hS⟩ := h.on_row hj
  by_contra hno
  have := sum_three hn (show L ≠ S by rintro rfl;exact hno (.inl hS))
    (show R ≠ S by rintro rfl;exact hno (.inr hS)) he he' (lit_pos hj hS)
  rw [h.extra_rows] at this
  omega

end Rows

end

/-- Among formulas attaining the same square support, minimize the support
of the exterior output readings as well. -/
def Sparse (I : Type) [Fintype I] (s w : Set I) :=
  ∀ ⦃a b c : I → M F₃⦄ ⦃u : Set I⦄ ⦃P Q : Lines F₃⦄,
    Slice a b c u s P Q → w.ncard ≤ (lit c s P).ncard

theorem sparse (hm : Optimal I s) :
    ∃ (a b c : I → M F₃) (u : Set I) (P Q : Lines F₃),
      Slice a b c u s P Q ∧ Optimal I s ∧ (Sparse I s (lit c s P)) := by
  let T : Set (Set I) := {w | ∃ a b c u P Q, Slice a b c u s P Q ∧ w = (lit c s P)}
  obtain ⟨_,⟨a',b',c',u',P',Q',H',rfl⟩,ht⟩ := T.exists_min_image Set.ncard
    (by toFinite_tac) ⟨_,a,b,c,u,P,Q,H,rfl⟩
  exact ⟨a',b',c',u',P',Q',H',hm,fun _ _ _ _ _ _ h' => ht _ ⟨_,_,_,_,_,_,h',rfl⟩⟩

theorem replace (hm : Optimal I s) {a' b' c' : I → M F₃}
    (h : Formula a' b' c') (he : Set.EqOn a' a sᶜ) : Slice a' b' c' u s P Q := by
  have hd := H.change_outside h (he.mono (show u ⊆ sᶜ from fun _ hi hj => H.subset hj hi))
  suffices active a' (rectangle P Q) = s by rwa [this] at hd
  refine Set.eq_of_subset_of_ncard_le ?_ (hm hd)
  rintro i ⟨X,hX,hx⟩
  by_contra hn
  exact hn (H.scope.le ⟨X,hX,by change trace (a i * X) ≠ 0;rwa [← he hn]⟩)

theorem sparse_apart (hm : Optimal I s) (hs : (Sparse I s (lit c s P)))
    (hi : i ∈ (lit c s P)) (hj : j ∈ (lit c s P)) (hc : j ∈ (cell c (perp (byCols P)) i)) (hne : i ≠ j) :
    Apart F₃ (b j) (b i) := by
  refine ⟨H.b_ne hm hj.1,?_⟩
  intro hn
  obtain ⟨d,hd⟩ := mem_span_singleton.mp hn
  have hd' : d ≠ 0 := by
    rintro rfl
    exact H.b_ne hm hi.1 (hd.symm.trans (zero_smul _ _))
  obtain ⟨e,he⟩ := cell_ratio hj.2 ((cell_eq hc).le (in_cell hi.2))
  let t := -e / d
  let c' : I → M F₃ := fun k => if k = j then c j + (t*d) • c i else c k
  have hu : j ∉ active c' (perp (byCols P)) := by
    rintro ⟨Z,hZ,hz⟩
    apply hz
    dsimp only [c',t]
    rw [ite_eq_left rfl,div_mul_cancel₀ _ hd',neg_smul,← sub_eq_add_neg]
    exact he _ hZ
  have hk : lit c' s P ⊆ (lit c s P) \ {j} := by
    intro k hk
    have hkj : k ≠ j := by rintro rfl;exact hu hk.2
    obtain ⟨Z,hZ,hz⟩ := hk.2
    exact ⟨⟨hk.1,_,hZ,by simpa only [seen,Set.mem_ofPred_eq,c',ite_eq_right hkj] using hz⟩,hkj⟩
  have hh := H.replace hm (H.formula.pair_move hne hd.symm t)
    (fun {k} hkn => ite_eq_right (by rintro rfl;exact hkn hi.1))
  have := (hs hh).trans (Set.ncard_mono hk)
  have := delete_size hj
  omega

theorem three_lit (hm : Optimal I s) (hs : (Sparse I s (lit c s P)))
    (ht : t ⊆ (lit c s P)) (he : Ray.extras c P t ≤ 1) (hw : width b t < t.ncard) : 3 ≤ t.ncard := by
  obtain ⟨i,hi⟩ := Set.nonempty_of_ncard_ne_zero (show t.ncard ≠ 0 from by omega)
  have hc := finrank_mono ((span_singleton_le_iff_mem _ _).mpr (mem_hull b hi))
  rw [finrank_span_singleton (H.b_ne hm (ht hi).1),← width] at hc
  obtain ⟨j,hj,hij⟩ := Set.exists_ne_of_one_lt_ncard (hc.trans_lt hw) i
  have hj' : j ∈ (cell c (perp (byCols P)) i) := by_contra fun hn =>
    (by have := lit_two (ht hi) (ht hj) hn hi hj;omega)
  have hh := finrank_mono (sup_le ((span_singleton_le_iff_mem _ _).mpr (mem_hull b hj))
    ((span_singleton_le_iff_mem _ _).mpr (mem_hull b hi)))
  rw [(H.sparse_apart hm hs (ht hi) (ht hj) hj' hij.symm).dim,← width] at hh
  omega

theorem one_relation (hZ : Z ∈ (perp (byCols P))) :
    width b (s ∩ seen c Z) + readWidth a (perp (hull a u)) (s ∩ seen c Z) ≤ (s ∩ seen c Z).ncard := by
  let t := s ∩ seen c Z
  have hf : ∀ i : t, words c t Z i ≠ 0 := fun i => i.property.2
  change width b t + readWidth a (perp (hull a u)) t ≤ t.ncard
  rw [← read_top,readWidth,readWidth,← dim_inj ((perp (hull a u)).map (words a t)) _ (scale_inj hf),
      ← Set.fintypeCard_eq_ncard]
  apply code_orth
  rintro _ ⟨Y,_,rfl⟩ _ ⟨_,⟨X,hX,rfl⟩,rfl⟩
  change words b t Y ⬝ᵥ (words c t Z * words a t X) = 0
  rw [mul_comm (words c t Z)]
  have he := H.formula X Y Z
  rw [mem_perp'.mp hZ _ (cols_sends H.block hX Y)] at he
  rw [he,dotProduct]
  let g := fun i => trace (b i * Y) * (trace (a i * X) * trace (c i * Z))
  have hg (i : I) (hi : i ∉ t) : g i = 0 := by
    by_cases hz : trace (a i * X) = 0
    · simp [g,hz]
    have hz' : trace (c i * Z) = 0 := by_contra fun hh => hi
      ⟨(H.cutSquare.extras_active ⟨_,hZ,hh⟩).resolve_right (H.full.le ⟨_,hX,hz⟩),hh⟩
    simp [g,hz']
  change (∑ i : t, g i.val) = _
  rw [← sum_subtype (F := inferInstanceAs (Fintype t)) (p := (· ∈ t)) t.toFinset
    (fun j => Set.mem_toFinset) g,Fintype.sum_subset (fun j hj =>
      Set.mem_toFinset.mpr (by_contra fun hn => hj (hg j hn)))]
  apply sum_congr rfl
  intro j _
  dsimp only [g]
  ring

section

omit H

namespace Rows

variable (h : Rows a b c u s P Q i)
include h

theorem left_rank (L : Dir Q) (hL : 1 ≤ (Ray.extras c P (row a s P L))) : (Ray.extras c P (row a s P L)) = 1 := by
  obtain ⟨j,hj,hj'⟩ := Set.not_subset.mp (h.not_one L)
  obtain ⟨R,hr⟩ := h.on_row hj
  exact (h.both (show L ≠ R by rintro rfl;exact hj' hr) hL (lit_pos hj hr)).1

theorem lit_word (L : Dir Q) (hL : 1 ≤ (Ray.extras c P (row a s P L))) :
    ∃ Z ∈ (perp (byCols P)), s ∩ seen c Z = ((row a s P L) ∩ (lit c s P)) ∧ (s ∩ seen c Z).Nonempty := by
  have hh := h.toSlice.flat_gain L
  have hb : (nonrow a b s P Q) = 1 := by unfold nonrow;rw [h.only,h.no_tangent,Set.ncard_singleton]
  have hv : (Ray.extras c P (row a s P L)) ≤ (Ray.extras c P (row a s P L ∪ invert a s P Q)) := read_mono c _ Set.subset_union_left
  have he : (Ray.extras c P (s \ row a s P L)) < Ray.extras c P s := by rw [h.toSlice.extra_total];omega
  have hd : finrank F₃ ((perp (byCols P)) ⊓ perp (hull c s) : Family F₃) <
      finrank F₃ ((perp (byCols P)) ⊓ perp (hull c (s \ row a s P L)) : Family F₃) := by
    have := read_sum c (perp (byCols P)) s
    have := read_sum c (perp (byCols P)) (s \ row a s P L)
    unfold Ray.extras at he
    omega
  obtain ⟨Z,hZ,hz⟩ := outside hd
  have ha : (s ∩ seen c Z).Nonempty := by
    by_contra hn
    exact hz ⟨hZ.1,mem_perp_hull.mpr fun _ hj => not_ne_iff.mp fun he => hn ⟨_,hj,he⟩⟩
  have ht : s ∩ seen c Z ⊆ ((row a s P L) ∩ (lit c s P)) := by
    intro j hj
    exact ⟨by_contra fun hn => hj.2 (mem_perp_hull.mp hZ.2 _ ⟨hj.1,hn⟩),hj.1,_,hZ.1,hj.2⟩
  obtain ⟨j,hj⟩ := ha
  have hj' := ht hj
  refine ⟨Z,hZ.1,Set.Subset.antisymm ht ?_,_,hj⟩
  intro k hk
  have he : k ∈ (cell c (perp (byCols P)) j) := by_contra fun hn => (by
    have := lit_two hj'.2 hk.2 hn hj'.1 hk.1
    have := h.left_rank L hL
    omega)
  exact ⟨hk.2.1,cell_seen hZ.1 hj.2 he⟩

theorem three_after (hs : (Sparse I s (lit c s P))) (L : Dir Q) (hL : 1 ≤ (Ray.extras c P (row a s P L))) (hj : j ∈ s) :
    3 ≤ (((row a s P L) ∩ (lit c s P)) \ (group a P Q j)).ncard := by
  obtain ⟨Z,hZ,hz,he⟩ := h.lit_word L hL
  obtain ⟨k,hk,hk'⟩ := h.toSlice.leaves_clean h.exterior hZ he hj
  obtain ⟨X,hX,hx⟩ := show k ∈ active a (cut a (rectangle P Q) j) from
    by_contra fun hn => hk.2 ⟨h.scope.ge hk.1,hn⟩
  have ht : seen c Z ∩ seen a X ⊆ ((row a s P L) ∩ (lit c s P)) \ (group a P Q j) := fun l hl =>
    ⟨hz.le ⟨h.scope.le ⟨_,hX.1,hl.2⟩,hl.1⟩,fun h' => h'.2 ⟨X,hX,hl.2⟩⟩
  refine h.toSlice.three_lit h.minimal_size hs (fun _ hl => hl.1.2) ?_
    (h.formula.cycle.cycle.inter_relation ht ⟨hk',hx⟩ (perp_cols_mul hZ hX.1.1))
  exact (read_mono c (perp (byCols P)) (fun _ hl => hl.1.1)).trans (h.left_rank L hL).le

theorem charge (L : Dir Q) (hL : 1 ≤ (Ray.extras c P (row a s P L))) :
    width b (row a s P L) + readWidth a (perp (hull a u)) ((row a s P L) ∩ (lit c s P)) ≤ (row a s P L).ncard ∧ 2 ≤ readWidth a (perp (hull a u)) ((row a s P L) ∩ (lit c s P)) := by
  obtain ⟨Z,hZ,hz,he⟩ := h.lit_word L hL
  have hh := h.toSlice.one_relation hZ
  rw [hz] at hh
  have hd := width_drop b (Set.inter_subset_left : ((row a s P L) ∩ (lit c s P)) ⊆ (row a s P L))
  obtain ⟨j,hj⟩ := he
  obtain ⟨k,hk,hk'⟩ := h.toSlice.leaves_clean h.exterior hZ ⟨_,hj⟩ hj.1
  exact ⟨by omega,h.toSlice.read_two hj.1 hk.1 (fun h' =>
    hk.2 (h.toSlice.full_cell_sub hj.1 h')) (hz.le hj) (hz.le ⟨hk.1,hk'⟩)⟩

theorem clean_mark (hj : j ∈ s) (hw : 1 ≤ (weight a b P Q j)) :
    (group a P Q j).ncard = 3 ∧ (weight a b P Q j) = 1 :=
  (h.toSlice.sizes h.minimal_size hj hw).resolve_right (fun h' =>
    (h.toSlice.clean_small h.minimal_size h.exterior hj).not_gt h'.1)

theorem marked_in (L : Dir Q) (hw : 1 ≤ (readWidth b (byCols (normal Q)) (row a s P L))) : ∃ j ∈ (row a s P L), 1 ≤ (weight a b P Q j) := by
  obtain ⟨j,hj,hj',_⟩ := h.toSlice.marked (t := (row a s P L)) h.minimal_size h.exterior
    Set.sdiff_subset (fun _ => h.toSlice.row_closed L) (Set.Subset.refl _) (by omega)
  exact ⟨_,hj,hj'⟩

theorem lit_body (hs : (Sparse I s (lit c s P))) (L : Dir Q) (hL : 1 ≤ (Ray.extras c P (row a s P L))) : (meter b s Q (row a s P L)) = 2 := by
  have hb : 2 + (readWidth b (byCols (normal Q)) (row a s P L)) ≤ width b (row a s P L) := by
    by_cases hw : 1 ≤ (readWidth b (byCols (normal Q)) (row a s P L))
    · obtain ⟨j,hj,hw'⟩ := h.marked_in L hw
      obtain ⟨hn,hw''⟩ := h.clean_mark hj.1 hw'
      have := h.toSlice.clean_free h.minimal_size hj.1 hw' hn
      have hu := read_extra b (byRows Q) (group a P Q j)
      have hv := read_extra b (byRows Q) (row a s P L)
      rw [perp_rows] at hu hv
      have := finrank_mono (inf_le_inf (hull_mono b (h.toSlice.row_closed L hj)) (le_refl (byRows Q)))
      change readWidth b (byCols (normal Q)) (group a P Q j) = 1 at hw''
      omega
    obtain ⟨j,hj,hj'⟩ := lit_pick (t := (row a s P L)) Set.sdiff_subset hL
    obtain ⟨k,⟨hk,hk'⟩,hne⟩ := Set.nonempty_of_ncard_ne_zero
      (show (((row a s P L) ∩ (lit c s P)) \ (group a P Q j)).ncard ≠ 0 from Nat.ne_of_gt ((by decide : 0 < 3).trans_le (h.three_after hs L hL hj.1)))
    have hne' : j ≠ k := by rintro rfl;exact hne (in_cell (h.scope.ge hj.1))
    have hc : k ∈ (cell c (perp (byCols P)) j) := by_contra fun hn => by
      have := lit_two hj' hk' hn hj hk
      have := h.left_rank L hL
      omega
    have hh := finrank_mono (sup_le ((span_singleton_le_iff_mem _ _).mpr (mem_hull b hk))
      ((span_singleton_le_iff_mem _ _).mpr (mem_hull b hj)))
    rw [(h.toSlice.sparse_apart h.minimal_size hs hj' hk' hc hne').dim,← width] at hh
    omega
  have := h.row_size L
  have := h.left_rank L hL
  have := h.charge L hL
  have := h.toSlice.row_limits L
  omega

theorem two_reads (hs : (Sparse I s (lit c s P))) (L : Dir Q) (hL : 1 ≤ (Ray.extras c P (row a s P L))) :
    readWidth a (perp (hull a u)) ((row a s P L) ∩ (lit c s P)) = 2 := by
  have := h.row_size L
  have := h.left_rank L hL
  have := h.charge L hL
  have := h.lit_body hs L hL
  have := h.row_rank L (by omega)
  omega

theorem atom_width (hj : j ∈ s) (hw : 1 ≤ (weight a b P Q j)) : width c (group a P Q j) = 2 := by
  obtain ⟨hn,hw'⟩ := h.clean_mark hj hw
  obtain ⟨k,hk,hkj⟩ := Set.exists_ne_of_one_lt_ncard (by omega : 1 < (group a P Q j).ncard) j
  have hh := finrank_mono (sup_le ((span_singleton_le_iff_mem _ _).mpr (mem_hull c hk))
    ((span_singleton_le_iff_mem _ _).mpr (mem_hull c (in_cell (h.scope.ge hj)))))
  rw [(h.toSlice.c_apart h.minimal_size hj hk hkj.symm).dim,← width] at hh
  have : (weight a b P Q j) + width c (group a P Q j) ≤ (group a P Q j).ncard := h.toSlice.cutSquare.cell_cost hj
  change 2 ≤ width c (group a P Q j) at hh
  omega

theorem atom_vector {E : Lines F₃} (hE : Special a u Q E) (_hj : j ∈ s) (hw : 1 ≤ (weight a b P Q j)) :
    ∃ z ∈ E, ∃ f : V F₃, z ≠ 0 ∧ f ≠ 0 ∧ dy z f ∈ hull c (group a P Q j) := by
  have he := h.toSlice.cutSquare.savings (t := (group a P Q j)) hE (fun _ hY => h.toSlice.cutSquare.full_piece hY j)
  have := inside_count c E (group a P Q j)
  change 1 ≤ readWidth b (byCols (normal Q)) (group a P Q j) at hw
  unfold Ray.extras at this
  obtain ⟨X,hX,hx⟩ := nonzero_of_dim (A := byCols E ⊓ hull c (group a P Q j)) (by omega)
  have hx' := finrank_mono (cPart_le.mpr hX.1)
  rw [cPart_dim,hE.1] at hx'
  obtain ⟨z,f,hz,hf,rfl⟩ := as_dy (show X.rank = 1 by have := rank_nonzero hx;omega)
  exact ⟨z,(dy_cols_iff hf).mp hX.1,f,hz,hf,hX.2⟩

theorem cell_direct (L : Dir Q) (hj : j ∈ (row a s P L)) :
    Disjoint (hull c (group a P Q j)) (hull c (row a s P L \ group a P Q j)) := by
  have hs := h.toSlice.row_closed L hj
  have hc : ∀ k ∈ (row a s P L \ group a P Q j), group a P Q k ⊆ (row a s P L \ group a P Q j) := by
    intro k hk l hl
    refine ⟨h.toSlice.row_closed L hk.1 hl,fun h' => hk.2 ?_⟩
    change k ∈ cell a (rectangle P Q) j
    rw [cell_eq h',← cell_eq hl]
    exact in_cell (h.scope.ge hk.1.1)
  have hh := h.toSlice.union_cost (t := (row a s P L \ group a P Q j)) (Set.sdiff_subset.trans Set.sdiff_subset) hc
  have he : readWidth b (byCols (normal Q)) (group a P Q j) + width c (group a P Q j) ≤ (group a P Q j).ncard := h.toSlice.cutSquare.cell_cost hj.1
  have hd := read_union b (byCols (normal Q)) (row a s P L \ group a P Q j) (group a P Q j)
  rw [Set.sdiff_union_of_subset hs] at hd
  have hf : hull c (row a s P L) ≤ hull c (group a P Q j) ⊔ hull c (row a s P L \ group a P Q j) :=
    hull_le.mpr fun k hk => by
      by_cases hg : k ∈ (group a P Q j)
      · exact mem_sup_left (mem_hull c hg)
      exact mem_sup_right (mem_hull c ⟨hk,hg⟩)
  have ht := finrank_mono hf
  rw [← width] at ht
  have hu := finrank_sup_add_finrank_inf_eq (hull c (group a P Q j)) (hull c (row a s P L \ group a P Q j))
  rw [← width,← width] at hu
  have := Set.ncard_sdiff_add_ncard_of_subset hs
  have := h.row_size L
  have := h.row_exact L
  exact disjoint_iff.mpr (Submodule.finrank_eq_zero.mp (by omega))

theorem inside_row (L : Dir Q) (hx : x ∈ L.val) (hy : y ∈ Q) (ha : Apart F₃ x y) :
    (byCols P) ⊓ hull c (row a s P L) = rectangle P (foot b s (row a s P L) y) := by
  symm
  refine Submodule.eq_of_le_of_finrank_le
    (le_inf inf_le_left (h.toSlice.foot_in (row a s P L) hy)) ?_
  rw [rect_dim h.left,h.toSlice.meter_foot L hx hy ha]
  have := inside_count c P (row a s P L)
  have := h.row_exact L
  omega

theorem shorten (L : Dir Q) (ht : t ⊆ (row a s P L)) (hD : D ∈ hull c t)
    (hd : ∀ j ∈ (row a s P L) ∩ v, D ∈ hull c (row a s P L \ group a P Q j)) : D ∈ hull c (t \ v) := by
  induction hn : t.ncard using Nat.strong_induction_on generalizing t with
  | h n ih =>
    by_cases he : t ⊆ t \ v
    · exact hull_mono c he hD
    obtain ⟨j,hj,hj'⟩ := Set.not_subset.mp he
    have hjv : j ∈ v := by_contra fun h => hj' ⟨hj,h⟩
    have hh : hull c t ≤ hull c (group a P Q j) ⊔ hull c (t \ (group a P Q j)) := by
      refine hull_le.mpr fun k hk => ?_
      by_cases h : k ∈ (group a P Q j)
      · exact mem_sup_left (mem_hull c h)
      exact mem_sup_right (mem_hull c ⟨hk,h⟩)
    obtain ⟨X,hX,Y,hY,hXY⟩ := mem_sup.mp (hh hD)
    have hX' : X ∈ hull c (row a s P L \ group a P Q j) := by
      rw [eq_sub_of_add_eq hXY]
      exact sub_mem (hd j ⟨ht hj,hjv⟩) (hull_mono c (Set.sdiff_subset_sdiff_left ht) hY)
    have hzero := Submodule.disjoint_def.mp (h.cell_direct L (ht hj)) X hX hX'
    rw [hzero,zero_add] at hXY
    have hlt : (t \ (group a P Q j)).ncard < n := by
      rw [← hn]
      exact Set.ncard_lt_ncard ((Set.ssubset_iff_of_subset Set.sdiff_subset).mpr
        ⟨j,hj,fun hj' => hj'.2 (in_cell (h.scope.ge (ht hj).1))⟩)
    exact hull_mono c (Set.sdiff_subset_sdiff_left Set.sdiff_subset)
      (ih _ hlt (Set.sdiff_subset.trans ht) (hXY ▸ hY) rfl)

theorem no_group (L : Dir Q) (_hj : j ∈ (row a s P L)) (hp : p ∈ P) (hy : y ∈ Q)
    (hY : Y ∈ (body b s (row a s P L))) (hz : trace (a j * dy p y) = 0) : dy p (y ᵥ* Y) ∈ hull c (row a s P L \ group a P Q j) := by
  have hh := h.formula.inter_product (Set.Subset.refl (seen a (dy p y)))
    (Set.Subset.refl (seen b Y))
  rw [dy,vecMulVec_mul] at hh
  refine hull_mono c ?_ hh
  intro k hk
  have hs := h.scope.le (seen_active a (dy_rect hp hy) hk.1)
  exact ⟨by_contra fun hn => hk.2 (mem_perp_hull.mp hY _ ⟨hs,hn⟩),
    fun he => he.2 ⟨_,⟨dy_rect hp hy,hz⟩,hk.1⟩⟩

theorem atom_input (L : Dir Q) (hx : x ∈ L.val) (hy : y ∈ Q) (ha : Apart F₃ x y)
    (hj : j ∈ (row a s P L)) (hz : z ∈ P) (hz' : z ≠ 0) {f : V F₃}
    (hd : dy z f ∈ hull c (group a P Q j)) : ∃ Y ∈ (body b s (row a s P L)), y ᵥ* Y = f := by
  have he : dy z f ∈ (byCols P) ⊓ hull c (row a s P L) :=
    ⟨dy_cols hz _,hull_mono c (h.toSlice.row_closed L hj) hd⟩
  rw [h.inside_row L hx hy ha] at he
  exact (dy_rows_iff hz').mp he.2

theorem at_mark (L : Dir Q) (hx : x ∈ L.val) (hy : y ∈ Q) (ha : Apart F₃ x y)
    (hj : j ∈ (row a s P L)) (hz : z ∈ P) (hz' : z ≠ 0) {f : V F₃}
    (hf : f ≠ 0) (hd : dy z f ∈ hull c (group a P Q j)) : j ∈ seen a (dy z y) := by
  obtain ⟨Y,hY,rfl⟩ := h.atom_input L hx hy ha hj hz hz' hd
  exact fun hn => dy_ne hz' hf (Submodule.disjoint_def.mp (h.cell_direct L hj) _ hd
    (h.no_group L hj hz hy hY hn))

/-- If a group provides a pure vector on the special axis, the positions
missing that axis must provide the other component with the same row. -/
theorem transfer (L : Dir Q) (hx : x ∈ L.val) (hy : y ∈ Q) (ha : Apart F₃ x y)
    (hj : j ∈ (row a s P L)) (hz : z ∈ P) (hz' : z ≠ 0) {f : V F₃}
    (hf : f ≠ 0) (hd : dy z f ∈ hull c (group a P Q j)) :
    ∃ p ∈ P, Apart F₃ z p ∧ dy p f ∈ hull c (row a s P L \ seen a (dy z y)) := by
  obtain ⟨Y,hY,rfl⟩ := h.atom_input L hx hy ha hj hz hz' hd
  have hh (k : I) (hk : k ∈ seen a (dy z y)) (q : V F₃) :
      ∃ d : F₃, trace (a k * dy (q - d • z) y) = 0 := by
    refine ⟨trace (a k * dy q y) / trace (a k * dy z y),?_⟩
    rw [dy,sub_vecMulVec,smul_vecMulVec,Matrix.mul_sub,Matrix.mul_smul,trace_sub,
      trace_smul,smul_eq_mul,div_mul_cancel₀ _ hk,sub_self]
  obtain ⟨q,hq,hq'⟩ := pair_inside h.left.ge hz hz'
  obtain ⟨d,hzj⟩ := hh _ (h.at_mark L hx hy ha hj hz hz' hf hd) q
  let p := q - d • z
  have hp : p ∈ P := sub_mem hq (smul_mem _ _ hz)
  have he := h.no_group L hj hp hy hY hzj
  refine ⟨p,hp,⟨hz',fun h' => hq'.2 ?_⟩,
    h.shorten L (Set.Subset.refl _) (hull_mono c Set.sdiff_subset he) ?_⟩
  · have := add_mem h' (smul_mem (F₃ ∙ z) d (mem_span_singleton_self _))
    simpa only [p,sub_add_cancel] using this
  intro k hk
  by_cases hk' : k ∈ (group a P Q j)
  · rw [show group a P Q k = (group a P Q j) from (cell_eq hk').symm];exact he
  have ht : (group a P Q j) ⊆ (row a s P L) \ group a P Q k := fun l hl =>
    ⟨h.toSlice.row_closed L hj hl,Set.disjoint_left.mp (distinct_cells hk') hl⟩
  obtain ⟨e,he'⟩ := hh k hk.2 p
  have hu := h.no_group L hk.1 (sub_mem hp (smul_mem _ e hz)) hy hY he'
  rw [dy,sub_vecMulVec,smul_vecMulVec] at hu
  exact (sub_mem_iff_left _ (smul_mem _ _ (hull_mono c ht hd))).mp hu

theorem step_width (L : Dir Q) (ht : t ⊆ (row a s P L)) (hj : j ∈ t) (hg : (group a P Q j) ⊆ t) (hw : 1 ≤ (weight a b P Q j)) :
    2 + width c (t \ (group a P Q j)) ≤ width c t := by
  have hd : Disjoint (hull c (group a P Q j)) (hull c (t \ (group a P Q j))) :=
    (h.cell_direct L (ht hj)).mono le_rfl (hull_mono c (Set.sdiff_subset_sdiff_left ht))
  have hh := finrank_sup_add_finrank_inf_eq (hull c (group a P Q j)) (hull c (t \ (group a P Q j)))
  rw [hd.eq_bot,finrank_bot,add_zero,← width,← width,h.atom_width (ht hj).1 hw] at hh
  exact hh.ge.trans (finrank_mono (sup_le (hull_mono c hg) (hull_mono c Set.sdiff_subset)))

theorem hits_axis {E : Lines F₃} (hE : Special a u Q E) (hz : z ∈ P) (he : E = F₃ ∙ z)
    (L : Dir Q) (hx : x ∈ L.val) (hy : y ∈ Q) (ha : Apart F₃ x y)
    (hj : j ∈ (row a s P L)) (hw : 1 ≤ (weight a b P Q j)) :
    (group a P Q j) ⊆ seen a (dy z y) := by
  apply cell_seen (dy_rect hz hy)
  obtain ⟨r,hr,f,hr',hf,hd⟩ := h.atom_vector hE hj.1 hw
  obtain ⟨d,rfl⟩ := mem_span_singleton.mp (he.le hr)
  have hh := h.at_mark L hx hy ha hj (smul_mem _ _ hz) hr' hf hd
  intro hn
  exact hh (by rw [dy,smul_vecMulVec,Matrix.mul_smul,trace_smul,hn,smul_zero])

theorem other_axis {E : Lines F₃} (hE : Special a u Q E) (hz : z ∈ P) (he : E = F₃ ∙ z)
    (L : Dir Q) (hx : x ∈ L.val) (hy : y ∈ Q) (ha : Apart F₃ x y)
    (hj : j ∈ (row a s P L)) (hw : 1 ≤ (weight a b P Q j)) :
    ∃ D ∈ (byCols P), D ≠ 0 ∧ D ∈ hull c (row a s P L \ seen a (dy z y)) := by
  obtain ⟨r,hr,f,hr',hf,hd⟩ := h.atom_vector hE hj.1 hw
  obtain ⟨d,rfl⟩ := mem_span_singleton.mp (he.le hr)
  obtain ⟨p,hp,hp',hh⟩ := h.transfer L hx hy ha hj (smul_mem _ _ hz) hr' hf hd
  refine ⟨_,dy_cols hp f,dy_ne hp'.ne hf,hull_mono c ?_ hh⟩
  intro k hk
  refine ⟨hk.1,fun h => hk.2 ?_⟩
  intro hh
  rw [dy,smul_vecMulVec,Matrix.mul_smul,trace_smul,smul_eq_mul] at hh
  exact h ((mul_eq_zero.mp hh).resolve_left (by rintro rfl;exact hr' (zero_smul _ _)))

theorem marked_wide (L : Dir Q) (hj : j ∈ (row a s P L)) (hw : 1 ≤ (weight a b P Q j)) : 3 ≤ (width c (row a s P L)) := by
  obtain ⟨E,hE,hE'⟩ := h.toSlice.cutSquare.special
  obtain ⟨z,hz,he⟩ := line_shape hE'.1
  have hz' : z ∈ P := hE (he.ge (mem_span_singleton_self _))
  obtain ⟨x,hx,hx'⟩ := nonzero_of_dim (A := L.val) (by rw [L.property.2];decide)
  obtain ⟨y,hy,ha⟩ := pair_inside h.right.ge (L.property.1 hx) hx'
  obtain ⟨D,_,hn,hD⟩ := h.other_axis hE' hz' he L hx hy ha hj hw
  have ht : (row a s P L \ seen a (dy z y)) ⊆ (row a s P L \ group a P Q j) := fun k hk =>
    ⟨hk.1,fun hh => hk.2 (h.hits_axis hE' hz' he L hx hy ha hj hw hh)⟩
  have hh := finrank_mono ((span_singleton_le_iff_mem _ _).mpr (hull_mono c ht hD))
  rw [finrank_span_singleton hn,← width] at hh
  have := h.step_width L (Set.Subset.refl (row a s P L)) hj (h.toSlice.row_closed L hj) hw
  omega

theorem unique_mark (L : Dir Q) (hj : j ∈ (row a s P L)) (hw : 1 ≤ (weight a b P Q j))
    (hk : k ∈ (row a s P L)) (hw' : 1 ≤ (weight a b P Q k)) : k ∈ (group a P Q j) := by
  by_contra hn
  obtain ⟨E,hE,hE'⟩ := h.toSlice.cutSquare.special
  obtain ⟨z,_,he⟩ := line_shape hE'.1
  have hz : z ∈ P := hE (he.ge (mem_span_singleton_self _))
  obtain ⟨x,hx,hx'⟩ := nonzero_of_dim (A := L.val) (by rw [L.property.2];decide)
  obtain ⟨y,hy,ha⟩ := pair_inside h.right.ge (L.property.1 hx) hx'
  obtain ⟨D,hP,hne,hD⟩ := h.other_axis hE' hz he L hx hy ha hj hw
  let t := (row a s P L \ group a P Q j) \ (group a P Q k)
  have hh : D ∈ hull c t := hull_mono c (t := t) (s := (row a s P L \ seen a (dy z y))) (fun _ hl =>
    ⟨⟨hl.1,fun h' => hl.2 (h.hits_axis hE' hz he L hx hy ha hj hw h')⟩,
      fun h' => hl.2 (h.hits_axis hE' hz he L hx hy ha hk hw' h')⟩) hD
  have hu := finrank_mono ((span_singleton_le_iff_mem _ _).mpr
    (show D ∈ (byCols P) ⊓ hull c t from ⟨hP,hh⟩))
  rw [finrank_span_singleton hne] at hu
  have hl := h.step_width L (Set.Subset.refl (row a s P L)) hj (h.toSlice.row_closed L hj) hw
  have hk' : (group a P Q k) ⊆ (row a s P L \ group a P Q j) := fun l hl =>
    ⟨h.toSlice.row_closed L hk hl,Set.disjoint_left.mp (distinct_cells hn).symm hl⟩
  have hv : 2 + width c t ≤ width c (row a s P L \ group a P Q j) := h.step_width L Set.sdiff_subset ⟨hk,hn⟩ hk' hw'
  have := inside_count c P t
  have := h.row_exact L
  have := h.toSlice.row_limits L
  have he' : Ray.extras c P t < (Ray.extras c P (row a s P L)) := by omega
  have hz' := h.left_rank L (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) he'))
  have hz₀ : Ray.extras c P t = 0 := by omega
  have hc := h.toSlice.after_pair h.minimal_size hj.1 hw (h.clean_mark hj.1 hw).1
    hk.1 hw' (h.clean_mark hk.1 hw').1 hn
  obtain ⟨Z,hZ,hz,hl⟩ := h.lit_word L hz'.ge
  obtain ⟨l,hls,hl'⟩ := hl
  have hs : s \ ((group a P Q j) ∪ (group a P Q k)) ⊆ s := Set.sdiff_subset
  have hm := read_strict hs hZ hls hl' (fun m hm => not_ne_iff.mp fun hm' =>
    (read_zero _ _ _).mp hz₀
      (show m ∈ t from ⟨⟨(hz.le ⟨hm.1,hm'⟩).1,fun h => hm.2 (.inl h)⟩,fun h => hm.2 (.inr h)⟩)
      ⟨Z,hZ,hm'⟩)
  have he : readWidth c (perp (byCols P)) s = 2 := h.toSlice.extra_total
  omega

theorem at_most_one (L : Dir Q) : (readWidth b (byCols (normal Q)) (row a s P L)) ≤ 1 := by
  by_contra! hno
  obtain ⟨j,hj,hw⟩ := h.marked_in L (by omega)
  have hh := read_union b (byCols (normal Q)) (row a s P L \ group a P Q j) (group a P Q j)
  rw [Set.sdiff_union_of_subset (h.toSlice.row_closed L hj)] at hh
  have hw' : readWidth b (byCols (normal Q)) (group a P Q j) = 1 := (h.clean_mark hj.1 hw).2
  have hc : ∀ k ∈ (row a s P L \ group a P Q j), (group a P Q k) ⊆ (row a s P L \ group a P Q j) := by
    intro k hk l hl
    refine ⟨h.toSlice.row_closed L hk.1 hl,fun h' => hk.2 ?_⟩
    change k ∈ cell a (rectangle P Q) j
    rw [cell_eq h',← cell_eq hl]
    exact in_cell (h.scope.ge hk.1.1)
  obtain ⟨k,hk,hk',_⟩ := h.toSlice.marked (t := (row a s P L \ group a P Q j)) h.minimal_size h.exterior
    (Set.sdiff_subset.trans Set.sdiff_subset) hc (Set.Subset.refl _) (by omega)
  exact hk.2 (h.unique_mark L hj hw hk.1 hk')

theorem touched (hs : (Sparse I s (lit c s P))) {L : Dir Q} (hj : j ∈ (row a s P L)) (hw : 1 ≤ (weight a b P Q j)) : 1 ≤ (Ray.extras c P (row a s P L)) := by
  by_contra! hno
  obtain ⟨R,S,hrs,hr,hS⟩ := h.row_pair
  have hlr : L ≠ R := by rintro rfl;omega
  have hls : L ≠ S := by rintro rfl;omega
  have hh : (∑ L ∈ ({L,R,S} : Finset _), (meter b s Q (row a s P L))) ≤ (∑ L : Dir Q, (meter b s Q (row a s P L))) := sum_le_sum_of_subset (subset_univ _)
  rw [sum_insert (by simp [hlr,hls]),sum_pair hrs,h.meters,h.lit_body hs R hr,
    h.lit_body hs S hS] at hh
  have := h.marked_wide L hj hw
  have := h.row_exact L
  omega

theorem on_dyad (hj : j ∈ s) (hw : 1 ≤ (weight a b P Q j)) : ∃ L : Dir Q, j ∈ (row a s P L) := by
  refine (which (a := a) (P := P) (Q := Q) hj).resolve_left ?_
  intro hn
  have hh := Set.ncard_mono (h.toSlice.inv_closed hn)
  rw [h.only,Set.ncard_singleton,(h.clean_mark hj hw).1] at hh
  omega

theorem both_marks :
    ∃ L R : Dir Q, L ≠ R ∧ (∃ j ∈ (row a s P L), 1 ≤ (weight a b P Q j)) ∧ (∃ k ∈ (row a s P R), 1 ≤ (weight a b P Q k)) := by
  have he := h.toSlice.fifteen
  have hr := h.toSlice.reads
  obtain ⟨j,hj,hw,_⟩ := h.toSlice.marked h.minimal_size h.exterior
    (Set.Subset.refl s) (fun _ _ => h.toSlice.sub _) (Set.Subset.refl _) (by omega)
  have hc : ∀ k ∈ s \ (group a P Q j), (group a P Q k) ⊆ s \ (group a P Q j) := by
    intro k hk l hl
    exact ⟨h.toSlice.sub _ hl,Set.disjoint_left.mp (distinct_cells hk.2).symm hl⟩
  have hh := read_union b (byCols (normal Q)) (s \ (group a P Q j)) (group a P Q j)
  rw [Set.sdiff_union_of_subset (h.toSlice.sub j)] at hh
  have hw' : readWidth b (byCols (normal Q)) (group a P Q j) = 1 := (h.clean_mark hj hw).2
  obtain ⟨k,hk,hk',_⟩ := h.toSlice.marked (t := s \ (group a P Q j)) h.minimal_size h.exterior
    Set.sdiff_subset hc (Set.Subset.refl _) (by omega)
  obtain ⟨L,hL⟩ := h.on_dyad hj hw
  obtain ⟨R,hR⟩ := h.on_dyad hk.1 hk'
  exact ⟨L,R,by rintro rfl;exact hk.2 (h.unique_mark L hL hw hR hk'),
    ⟨j,hL,hw⟩,k,hR,hk'⟩

theorem off_mark (hs : (Sparse I s (lit c s P))) {L : Dir Q} (hj : j ∈ (row a s P L)) (hw : 1 ≤ (weight a b P Q j)) : (row a s P L \ group a P Q j) ⊆ (lit c s P) := by
  have ht := h.touched hs hj hw
  have hn := Set.ncard_sdiff_add_ncard_of_subset (h.toSlice.row_closed L hj)
  have := h.three_after hs L ht hj.1
  have := h.row_size L
  have := h.toSlice.row_limits L
  have := h.left_rank L ht
  have := (h.clean_mark hj.1 hw).1
  have := h.at_most_one L
  have hh : ((row a s P L) ∩ (lit c s P)) \ (group a P Q j) = (row a s P L \ group a P Q j) :=
    Set.eq_of_subset_of_ncard_le (fun _ hk => ⟨hk.1.1,hk.2⟩) (by omega)
  exact hh.ge.trans (fun _ hk => hk.1.2)

theorem twice (hs : (Sparse I s (lit c s P))) {E : Lines F₃} (hE : Special a u Q E) (hz : z ∈ P)
    (he : E = F₃ ∙ z) (L : Dir Q) (hx : x ∈ L.val) (hy : y ∈ Q) (ha : Apart F₃ x y)
    (hj : j ∈ (row a s P L)) (hw : 1 ≤ (weight a b P Q j)) : 2 ≤ (row a s P L \ seen a (dy z y)).ncard ∧ (row a s P L \ seen a (dy z y)) ⊆ (lit c s P) := by
  obtain ⟨D,hP,hne,hD⟩ := h.other_axis hE hz he L hx hy ha hj hw
  have ht : (row a s P L \ seen a (dy z y)) ⊆ (lit c s P) := fun k hk =>
    h.off_mark hs hj hw ⟨hk.1,fun hh => hk.2 (h.hits_axis hE hz he L hx hy ha hj hw hh)⟩
  have hu := finrank_mono ((span_singleton_le_iff_mem _ _).mpr
    (show D ∈ (byCols P) ⊓ hull c (row a s P L \ seen a (dy z y)) from ⟨hP,hD⟩))
  rw [finrank_span_singleton hne] at hu
  have := inside_count c P (row a s P L \ seen a (dy z y))
  have := width_le c (row a s P L \ seen a (dy z y))
  obtain ⟨l,hl⟩ := Set.nonempty_of_ncard_ne_zero (show (row a s P L \ seen a (dy z y)).ncard ≠ 0 from by omega)
  have := lit_pos (ht hl) hl
  exact ⟨by omega,ht⟩

theorem on_mark (hs : (Sparse I s (lit c s P))) {L : Dir Q} (hj : j ∈ (row a s P L)) (hw : 1 ≤ (weight a b P Q j)) :
    ( (group a P Q j) ∩ (lit c s P) ).Nonempty := by
  have ht := h.touched hs hj hw
  obtain ⟨l,hl,hl'⟩ := lit_pick (t := (row a s P L)) Set.sdiff_subset ht
  have he : 4 ≤ ((row a s P L) ∩ (lit c s P)).ncard := by
    have hu := h.three_after hs L ht hl.1
    have hv : ((row a s P L) ∩ (lit c s P)) \ group a P Q l ⊂ ((row a s P L) ∩ (lit c s P)) := (Set.ssubset_iff_of_subset Set.sdiff_subset).mpr
      ⟨l,⟨hl,hl'⟩,fun hk => hk.2 (in_cell (h.scope.ge hl.1))⟩
    exact hu.trans_lt (Set.ncard_lt_ncard hv)
  by_contra hn
  have hv := Set.ncard_mono (show ((row a s P L) ∩ (lit c s P)) ⊆ (row a s P L \ group a P Q j) from fun _ hk =>
    ⟨hk.1,fun h => hn ⟨_,h,hk.2⟩⟩)
  have := Set.ncard_sdiff_add_ncard_of_subset (h.toSlice.row_closed L hj)
  have := h.row_size L
  have := h.toSlice.row_limits L
  have := h.left_rank L ht
  have := (h.clean_mark hj.1 hw).1
  have := h.at_most_one L
  omega

theorem other_special (hs : (Sparse I s (lit c s P))) {E : Lines F₃} (hE : Special a u Q E)
    (hEP : E ≤ P) {L : Dir Q} (hj : j ∈ (row a s P L)) (hw : 1 ≤ (weight a b P Q j)) :
    hull c ((row a s P L) \ (lit c s P)) ≤ byCols E := by
  obtain ⟨l,hl,hl'⟩ := h.on_mark hs hj hw
  have hh := h.toSlice.cutSquare.savings (t := (group a P Q j)) hE (fun _ hY => h.toSlice.cutSquare.full_piece hY j)
  have he := inside_count c E (group a P Q j)
  change 1 ≤ readWidth b (byCols (normal Q)) (group a P Q j) at hw
  unfold Ray.extras at he
  have hu := inside_count c P (group a P Q j)
  have hv := lit_pos hl' hl
  have hc : width c (group a P Q j) = 2 := h.atom_width hj.1 hw
  have eq := Submodule.eq_of_le_of_finrank_le
    (inf_le_inf (cols_sub hEP) (le_refl (hull c (group a P Q j)))) (by omega)
  refine hull_le.mpr fun k hk => ?_
  have h₁ : c k ∈ (byCols P) := unlit (mem_hull c (show k ∈ s \ (lit c s P) from ⟨hk.1.1,hk.2⟩))
  have h₂ : k ∈ (group a P Q j) := by_contra fun hn => hk.2 (h.off_mark hs hj hw ⟨hk.1,hn⟩)
  exact (eq.ge (show c k ∈ (byCols P) ⊓ hull c (group a P Q j) from ⟨h₁,mem_hull c h₂⟩)).1

end Rows

end

theorem special_product {E : Lines F₃} (hE : Special a u Q E) (hX : X ∈ (perp (hull a u)))
    (hY : Y ∈ (byCols (normal Q))) : X * Y ∈ byCols E := by
  obtain ⟨hl,W,hW,hb⟩ := hE
  let f := LinearMap.mulLeft F₃ W
  have he : byCols E = (byCols (normal Q)).map f := Submodule.eq_of_le_of_finrank_le hb
    ((Submodule.finrank_map_le f _).trans (by rw [cols_dim,cols_dim,hl,normal_line H.right]))
  have hn : W ∉ (rectangle P Q) := by
    intro hw
    have hh : (byCols (normal Q)).map f = ⊥ := eq_bot_iff.mpr (by
      rintro _ ⟨Z,hZ,rfl⟩
      exact rows_zero hw.2 hZ)
    have hc := cols_dim E
    rw [hl,he,hh,finrank_bot] at hc
    omega
  have hh : (rectangle P Q) ⊔ F₃ ∙ W = (perp (hull a u)) := by
    have ht : (rectangle P Q) < (rectangle P Q) ⊔ F₃ ∙ W :=
      lt_of_le_not_ge le_sup_left (fun h => hn (h (mem_sup_right (mem_span_singleton_self _))))
    have := finrank_lt_finrank_of_lt ht
    rw [rect_dim H.left,H.right] at this
    exact Submodule.eq_of_le_of_finrank_le
      (sup_le H.incl ((span_singleton_le_iff_mem _ _).mpr hW)) (by rw [H.dim];omega)
  obtain ⟨A,hA,B,hB,rfl⟩ := mem_sup.mp (hh.ge hX)
  obtain ⟨d,rfl⟩ := mem_span_singleton.mp hB
  rw [Matrix.add_mul,rows_zero hA.2 hY,zero_add,Matrix.smul_mul,he]
  exact smul_mem _ _ (mem_map_of_mem hY)

theorem missing_special {E : Lines F₃} (hE : Special a u Q E) (hi : i ∈ uᶜ \ s) :
    c i ∈ byCols E := by
  have ht : s ⊆ uᶜ \ {i} :=
    fun j hj => ⟨H.subset hj,fun h => hi.2 ((show j = i from h) ▸ hj)⟩
  have hw : width b (uᶜ \ {i}) < width b uᶜ := by
    have hh := width_drop b ht
    have := H.b_dim
    have := delete_size hi.1
    have := H.outer
    have := H.b_full
    omega
  obtain ⟨Y,hy,hy'⟩ := unit_input b hw
  obtain ⟨X,hX,hx⟩ := H.full.ge hi.1
  have hh : seen a X ∩ seen b Y ⊆ {i} := fun _ h =>
    hy' ⟨h.2,H.full.le (seen_active a hX h.1)⟩
  have hv : Y ∈ (byCols (normal Q)) := perp_hull_le_cols H.square.rows (mem_perp_hull.mpr fun _ hj =>
    not_ne_iff.mp fun h => (ht hj).2 (hy' ⟨h,H.subset hj⟩))
  have he := H.special_product hE hX hv
  rw [Formula.single_test H.formula hh] at he
  exact ((byCols E).smul_mem_iff (mul_ne_zero hx hy)).mp he

omit H [Fintype I] in
theorem two_planes {B L R : Lines F₃} (hl : L ≤ B) (hr : R ≤ B)
    (hd : finrank F₃ L = 2) (hd' : finrank F₃ R = 2) (hn : L ≠ R) : B = ⊤ := by
  have he : L < B := lt_of_le_not_ge hl (fun h => hn
    (Submodule.eq_of_le_of_finrank_eq (hr.trans h) (hd'.trans hd.symm)).symm)
  have := finrank_lt_finrank_of_lt he
  have := Submodule.finrank_le B
  exact Submodule.eq_top_of_finrank_eq (by have : finrank F₃ (V F₃) = 3 := (by simp [V]);omega)

section

omit H

namespace Rows

variable (h : Rows a b c u s P Q i)
include h

theorem row_hidden (hs : (Sparse I s (lit c s P))) {E : Lines F₃} (hE : Special a u Q E) (hEP : E ≤ P)
    (hX : X ∈ (perp (hull a u))) (hh : X ∈ perp (hull a (lit c s P)))
    {L : Dir Q} (hj : j ∈ (row a s P L)) (hw : 1 ≤ (weight a b P Q j)) :
    normal L ≤ E.comap X.mulVecLin := by
  let B := E.comap X.mulVecLin
  have he : normal Q ≤ B ⊓ normal L := by
    intro v hv
    obtain ⟨r,_,hr⟩ := nonzero_of_dim (A := P) (by rw [h.left];decide)
    have hu := h.toSlice.special_product hE hX (dy_cols hv r)
    rw [dy,mul_vecMulVec] at hu
    refine ⟨?_,fun _ hz => hv _ (L.property.1 hz)⟩
    change X *ᵥ v ∈ E
    exact (dy_cols_iff hr).mp hu
  have hb : (body b s (row a s P L)) ≤ byCols (B ⊓ normal L) := by
    intro Y hY
    have hu : X * Y ∈ byCols E := by
      have hv : seen a X ∩ seen b Y ⊆ ((row a s P L) \ (lit c s P)) ∪ (uᶜ \ s) := by
        intro k hk
        have ht := h.full.le (seen_active a hX hk.1)
        by_cases h : k ∈ s
        · exact .inl ⟨by_contra fun hn => hk.2 (mem_perp_hull.mp hY _ ⟨h,hn⟩),
            fun hl => hk.1 (mem_perp_hull.mp hh _ hl)⟩
        exact .inr ⟨ht,h⟩
      have ht : hull c (((row a s P L) \ (lit c s P)) ∪ (uᶜ \ s)) ≤ byCols E := hull_le.mpr fun k hk =>
        hk.elim (fun h' => h.other_special hs hE hEP hj hw (mem_hull c h'))
          (fun h' => h.toSlice.missing_special hE h')
      exact ht (supported_output h.formula hv)
    have hl := h.toSlice.body_rows L hY
    rw [perp_rows] at hl
    exact fun k => ⟨hu k,hl k⟩
  have hlt : normal Q < B ⊓ normal L := by
    refine lt_of_le_not_ge he ?_
    intro hno
    have hm := h.lit_body hs L (h.touched hs hj hw)
    unfold meter bank at hm
    rw [sup_eq_left.mpr (hb.trans (cols_sub hno)),h.toSlice.tang_dim] at hm
    omega
  have := finrank_lt_finrank_of_lt hlt
  rw [normal_line h.right] at this
  have hu := Submodule.eq_of_le_of_finrank_le
    (show B ⊓ normal L ≤ normal L from inf_le_right)
    (by rw [plane_normal L.property.2];exact this)
  exact hu.ge.trans inf_le_left

theorem hidden_test (hs : (Sparse I s (lit c s P))) {E : Lines F₃} (hE : Special a u Q E) (hEP : E ≤ P)
    {L R : Dir Q} (hn : L ≠ R) (hj : j ∈ (row a s P L)) (hw : 1 ≤ (weight a b P Q j))
    (hk : k ∈ (row a s P R)) (hw' : 1 ≤ (weight a b P Q k)) :
    ∃ X ∈ byCols E, X ∈ (perp (hull a u)) ∧ X ∈ perp (hull a (lit c s P)) ∧ X ≠ 0 := by
  have hL := h.touched hs hj hw
  have hR := h.touched hs hk hw'
  have hu := (h.both hn hL hR).2.2
  have hv : (lit c s P) ⊆ ((row a s P L) ∩ (lit c s P)) ∪ ((row a s P R) ∩ (lit c s P)) := fun _ hi => (hu hi).imp (fun h => ⟨h,hi⟩) (fun h => ⟨h,hi⟩)
  have he := (read_mono a (perp (hull a u)) hv).trans (read_union a (perp (hull a u)) ((row a s P L) ∩ (lit c s P)) ((row a s P R) ∩ (lit c s P)))
  rw [h.two_reads hs L hL,h.two_reads hs R hR] at he
  have := read_sum a (perp (hull a u)) (lit c s P)
  obtain ⟨X,hX,hx⟩ := nonzero_of_dim (A := (perp (hull a u)) ⊓ perp (hull a (lit c s P))) (by have := h.dim;omega)
  refine ⟨X,?_,hX.1,hX.2,hx⟩
  have hh := two_planes (h.row_hidden hs hE hEP hX.1 hX.2 hj hw)
    (h.row_hidden hs hE hEP hX.1 hX.2 hk hw')
    (plane_normal L.property.2) (plane_normal R.property.2)
    (fun h' => hn (Subtype.ext (by rw [← normal_normal L.val,h',normal_normal])))
  have hl : LinearMap.range X.mulVecLin ≤ E := by
    rintro _ ⟨v,rfl⟩
    exact hh.ge (show v ∈ (⊤ : Lines F₃) from trivial)
  exact cPart_le.mp hl

theorem must_miss (hs : (Sparse I s (lit c s P))) {E : Lines F₃} (hE : Special a u Q E) (hz : z ∈ P)
    (he : E = F₃ ∙ z) {L : Dir Q} (hj : j ∈ (row a s P L)) (hw : 1 ≤ (weight a b P Q j))
    (hy : y ∈ Q) (hh : dy z y ∈ perp (hull a (lit c s P))) : y ∈ L.val := by
  obtain ⟨x,hx,hx'⟩ := line_shape L.property.2
  obtain ⟨l,hl,hl'⟩ := h.on_mark hs hj hw
  by_contra hn
  have ha : Apart F₃ x y := ⟨hx,by rwa [← hx']⟩
  exact h.hits_axis hE hz he L (hx'.ge (mem_span_singleton_self _)) hy ha hj hw hl
    (mem_perp_hull.mp hh _ hl')

theorem broad (hs : (Sparse I s (lit c s P))) {E : Lines F₃} (hE : Special a u Q E) (hEP : E ≤ P)
    {L R : Dir Q} (hn : L ≠ R) (hj : j ∈ (row a s P L)) (hw : 1 ≤ (weight a b P Q j))
    (hk : k ∈ (row a s P R)) (hw' : 1 ≤ (weight a b P Q k)) :
    ∃ z ∈ P, ∃ f : V F₃, E = F₃ ∙ z ∧ Q ⊔ F₃ ∙ f = ⊤ ∧
      dy z f ∈ (perp (hull a u)) ∧ dy z f ∈ perp (hull a (lit c s P)) := by
  obtain ⟨X,hX,hX',hh,hx⟩ := h.hidden_test hs hE hEP hn hj hw hk hw'
  have hu := finrank_mono (cPart_le.mpr hX)
  rw [cPart_dim,hE.1] at hu
  obtain ⟨z,f,hz,hf,rfl⟩ := as_dy (show X.rank = 1 by have := rank_nonzero hx;omega)
  have hz' := (dy_cols_iff hf).mp hX
  have he : E = F₃ ∙ z := (Submodule.eq_of_le_of_finrank_eq
    ((span_singleton_le_iff_mem _ _).mpr hz') ((finrank_span_singleton hz).trans hE.1.symm)).symm
  have hf' : f ∉ Q := by
    intro ht
    have hu {S : Dir Q} (hf : f ∈ S.val) : F₃ ∙ f = S.val :=
      Submodule.eq_of_le_of_finrank_eq ((span_singleton_le_iff_mem _ _).mpr hf)
        ((finrank_span_singleton (show f ≠ 0 from fun h' => hx (by rw [h',dy,vecMulVec_zero]))).trans S.property.2.symm)
    exact hn (Subtype.ext ((hu (h.must_miss hs hE (hEP hz') he hj hw ht hh)).symm.trans
      (hu (h.must_miss hs hE (hEP hz') he hk hw' ht hh))))
  have hl : Q < Q ⊔ F₃ ∙ f :=
    lt_of_le_not_ge le_sup_left fun h => hf' (h (mem_sup_right (mem_span_singleton_self _)))
  have := finrank_lt_finrank_of_lt hl
  have := Submodule.finrank_le (Q ⊔ F₃ ∙ f)
  have : finrank F₃ (V F₃) = 3 := by simp [V]
  exact ⟨z,hEP hz',f,he,Submodule.eq_top_of_finrank_eq (by have := h.right;omega),hX',hh⟩

omit h [Fintype I] in
theorem axis_plane {E : Lines F₃} {f : V F₃} (he : E = F₃ ∙ z)
    (hf : Q ⊔ F₃ ∙ f = ⊤) (hh : dy z f ∈ perp (hull a t))
    (ht : ∀ i ∈ t, ∀ q ∈ Q, trace (a i * dy z q) = 0) : hull a t ≤ byRows (normal E) := by
  rw [← perp_cols]
  apply le_perp.mpr
  rw [he,cols_ray]
  intro y
  obtain ⟨p,hp,r,hr,rfl⟩ := mem_sup.mp (hf.ge (show y ∈ (⊤ : Lines F₃) from trivial))
  obtain ⟨d,rfl⟩ := mem_span_singleton.mp hr
  rw [dy,vecMulVec_add,vecMulVec_smul]
  exact add_mem (mem_perp_hull.mpr (fun i hi => ht i hi _ hp)) (smul_mem _ _ hh)

theorem twice_plane (hs : (Sparse I s (lit c s P))) {E : Lines F₃} (hE : Special a u Q E)
    {f : V F₃} (hz : z ∈ P) (he : E = F₃ ∙ z)
    (hf : Q ⊔ F₃ ∙ f = ⊤) (hh : dy z f ∈ perp (hull a (lit c s P)))
    {L : Dir Q} (hj : j ∈ (row a s P L)) (hw : 1 ≤ (weight a b P Q j)) :
    ∃ t ⊆ (row a s P L), 2 ≤ t.ncard ∧ hull a t ≤ byRows (normal E) := by
  obtain ⟨x,hx,hx'⟩ := nonzero_of_dim (A := L.val) (by rw [L.property.2];decide)
  obtain ⟨y,hy,ha⟩ := pair_inside h.right.ge (L.property.1 hx) hx'
  obtain ⟨ht,ht'⟩ := h.twice hs hE hz he L hx hy ha hj hw
  refine ⟨(row a s P L \ seen a (dy z y)),Set.sdiff_subset,ht,axis_plane he hf (perp_anti (hull_mono a ht') hh) ?_⟩
  intro l hl q hq
  obtain ⟨d,e,rfl⟩ := ha.expand h.right (L.property.1 hx) hy hq
  rw [dy,vecMulVec_add,vecMulVec_smul,vecMulVec_smul,Matrix.mul_add,
    Matrix.mul_smul,Matrix.mul_smul,trace_add,trace_smul,trace_smul,
    row_zero hl.1 hz hx,not_ne_iff.mp hl.2,smul_zero,smul_zero,add_zero]

theorem impossible (hs : (Sparse I s (lit c s P))) : False := by
  obtain ⟨L,R,hn,⟨j,hj,hw⟩,k,hk,hw'⟩ := h.both_marks
  obtain ⟨E,hEP,hE⟩ := h.toSlice.cutSquare.special
  obtain ⟨z,hz,f,he,hf,hX,hh⟩ := h.broad hs hE hEP hn hj hw hk hw'
  obtain ⟨t,ht,ht',ht''⟩ := h.twice_plane hs hE hz he hf hh hj hw
  obtain ⟨v,hv,hv',hv''⟩ := h.twice_plane hs hE hz he hf hh hk hw'
  have hu := axis_plane he hf hX (fun _ hi _ hq =>
    mem_perp_hull.mp (h.incl (dy_rect hz hq)) _ hi)
  have hc : hull a (u ∪ (t ∪ v)) ≤ byRows (normal E) := by
    refine hull_le.mpr ?_
    rintro l (hl|hl|hl)
    · exact hu (mem_hull a hl)
    · exact ht'' (mem_hull a hl)
    exact hv'' (mem_hull a hl)
  have hd : Disjoint u (t ∪ v) := by
    refine Set.disjoint_left.mpr fun l hl h' => h.toSlice.subset ?_ hl
    exact h'.elim (fun h => (ht h).1) (fun h => (hv h).1)
  have hb := Cp.physical9 h.count h.formula (plane_normal hE.1) hc
  rw [Set.ncard_union_eq hd,Set.ncard_union_eq ((h.toSlice.row_disjoint hn).mono ht hv),h.size] at hb
  omega

end Rows

include H in
theorem no_clean (hm : Optimal I s) (hs : (Sparse I s (lit c s P))) (hc : (Clean a c s P Q)) : False := by
  obtain ⟨i,h⟩ := H.rows hm hc
  exact h.impossible hs

end

theorem private_word (hm : Optimal I s) (hs : (Sparse I s (lit c s P))) :
    ∃ i ∈ s, ∃ Z ∈ (perp (byCols P)), (uᶜ ∩ seen c Z) ⊆ (group a P Q i) ∧ (uᶜ ∩ seen c Z).Nonempty := by
  obtain ⟨i,hi,he⟩ : ∃ i ∈ s, Ray.extras c P (s \ (group a P Q i)) ≠ 2 := by
    by_contra! h
    exact H.no_clean hm hs h
  have hd : finrank F₃ ((perp (byCols P)) ⊓ perp (hull c s) : Family F₃) <
      finrank F₃ ((perp (byCols P)) ⊓ perp (hull c (s \ (group a P Q i))) : Family F₃) := by
    have := read_sum c (perp (byCols P)) s
    have := read_sum c (perp (byCols P)) (s \ (group a P Q i))
    have h := H.extra_total
    have h' := H.extra_le (t := s \ (group a P Q i)) Set.sdiff_subset
    unfold Ray.extras at h h' he
    omega
  obtain ⟨Z,hZ,hz⟩ := outside hd
  refine ⟨i,hi,Z,hZ.1,fun k hk => ?_,?_⟩
  · have hk' : k ∈ s := (H.cutSquare.extras_active ⟨Z,hZ.1,hk.2⟩).resolve_right hk.1
    exact by_contra fun hn => hk.2 (mem_perp_hull.mp hZ.2 _ ⟨hk',hn⟩)
  exact by_contra fun hn => hz ⟨hZ.1,mem_perp_hull.mpr fun _ hk =>
    by_contra fun he => hn ⟨_,H.subset hk,he⟩⟩

section

variable {S : Family F₃} {r : V F₃}

theorem axis_full (hx : x ∈ P) (hp : dy x p ∈ (perp (hull a u))) (hp' : p ∉ Q) :
    byCols (F₃ ∙ x) ≤ (perp (hull a u)) := by
  have he : Q ⊔ F₃ ∙ p = (⊤ : Lines F₃) := Submodule.eq_top_of_finrank_eq (by
    rw [dim_extend hp',H.right,dimV])
  have hl : Q ⊔ F₃ ∙ p ≤ fiber (perp (hull a u)) x :=
    sup_le (fun _ hz => H.incl (dy_rect hx hz)) ((span_singleton_le_iff_mem _ _).mpr hp)
  exact cols_ray.mpr fun _ => hl (he.ge Submodule.mem_top)

theorem one_axis (h : (Central a b c t P S x y r p q)) (hS : S ≤ (perp (hull a u))) :
    ∃ x y r p q, Central a b c t P S x y r p q ∧ r ∈ Q ∧ p ∈ Q := by
  have hn : ¬ (byCols (F₃ ∙ x) ≤ (perp (hull a u)) ∧ byCols (F₃ ∙ y) ≤ (perp (hull a u))) := by
    rintro ⟨hx,hy⟩
    have he := finrank_mono (sup_le hx hy)
    rw [← cols_sup,h.apart.basis H.left h.left h.right,cols_dim,H.left,H.dim] at he
    omega
  have hr : r ∈ Q := by_contra fun he =>
    hn ⟨H.axis_full h.left (hS h.one) he,H.axis_full h.right (hS h.two) he⟩
  by_cases hp : p ∈ Q
  · exact ⟨_,_,_,_,_,h,hr,hp⟩
  exact ⟨_,_,_,_,_,h.swap,hr,by_contra fun hq =>
    hn ⟨H.axis_full h.left (hS h.side) hp,H.axis_full h.right (hS h.other) hq⟩⟩

structure Gap (a b c : I → M F₃) (u s t v : Set I) (P Q : Lines F₃) (S : Family F₃)
    (x y r p q : V F₃) : Prop extends Slice a b c u s P Q where
  minimal_size : Optimal I s
  minimal_lit : (Sparse I s (lit c s P))
  cent : Central a b c t P S x y r p q
  subspace : S ≤ (perp (hull a u))
  main : r ∈ Q
  edge : p ∈ Q
  core : t.ncard = 13
  complement : v.ncard = 3
  relation : width b v ≤ 2
  split : uᶜ = t ∪ v
  apart : Disjoint t v
  outside : ∃ Z ∈ (perp (byCols P)), v = (uᶜ ∩ seen c Z)

theorem private_cut (hm : Optimal I s) (hs : (Sparse I s (lit c s P))) :
    ∃ t v S x y r p q, Gap a b c u s t v P Q S x y r p q := by
  obtain ⟨i,hi,Z,hz,hv,j,hj⟩ := H.private_word hm hs
  obtain ⟨h3,he⟩ := H.private_three hm hi hz hv hj
  have hb : width b (uᶜ ∩ seen c Z) ≤ 2 := by
    obtain ⟨X,hx,hxi⟩ := H.scope.ge hi
    have hu : seen c Z ∩ seen a X ⊆ (uᶜ ∩ seen c Z) :=
      fun _ hk => ⟨H.subset (H.scope.le ⟨X,hx,hk.2⟩),hk.1⟩
    have := H.formula.cycle.cycle.inter_relation hu ⟨hj.2,cell_seen hx hxi (hv hj)⟩
      (perp_cols_mul hz hx.1)
    omega
  have hn : (uᶜ \ (uᶜ ∩ seen c Z)).ncard = 13 := by
    have := Set.ncard_sdiff_add_ncard_of_subset (show (uᶜ ∩ seen c Z) ⊆ uᶜ from Set.inter_subset_left)
    have := H.outer
    omega
  have hd : finrank F₃ (cut a (perp (hull a u)) j) = 4 := by
    have := dim_cut a (perp (hull a u)) (H.full.ge hj.1)
    have := H.dim
    unfold cut
    omega
  have ht : active a (cut a (perp (hull a u)) j) ⊆ (uᶜ \ (uᶜ ∩ seen c Z)) := by
    rintro k ⟨X,hX,hx⟩
    exact ⟨H.full.le ⟨_,hX.1,hx⟩,fun hk => hx (he k hk X hX)⟩
  have h := Four.thirteen H.formula H.count H.caps H.left
    (cut_le.trans H.block) hd ht hn.le
  rcases h.cases with ⟨x,y,r,p,q,hc⟩|⟨x,y,r,p,q,hc⟩
  · obtain ⟨x,y,r,p,q,hc,hr,hp⟩ := H.one_axis hc cut_le
    exact ⟨_,_,_,_,_,_,_,_,H,hm,hs,hc,cut_le,hr,hp,hn,h3,hb,
      (Set.sdiff_union_of_subset Set.inter_subset_left).symm,
      Set.disjoint_left.mpr fun _ hk => hk.2,Z,hz,rfl⟩
  have := hc.fourteen
  omega

end

omit H

namespace Gap

open Central Ray

variable {S T U : Family F₃} {r d e f g : V F₃} {m n o : Set I}
    {α β γ δ : F₃} (h : Gap a b c u s t v P Q S x y r p q)
include h

abbrev overlap (c : I → M F₃) (t v : Set I) := hull c v ⊓ hull c t

theorem negate : Gap a b c u s t v P Q S x (-y) r p q :=
  ⟨h.toSlice,h.minimal_size,h.minimal_lit,h.cent.negate,h.subspace,h.main,h.edge,h.core,
    h.complement,h.relation,h.split,h.apart,h.outside⟩

theorem pair : F₃ ∙ r ⊔ F₃ ∙ p = Q := h.cent.first.basis h.right h.main h.edge

theorem lost : dy y p ∈ (perp (hull a u)) := h.incl (dy_rect h.cent.right h.edge)

theorem origin : (byCols (F₃ ∙ x)) ⊔ (byCols (F₃ ∙ y)) = byCols P := by
  rw [← cols_sup,h.cent.apart.basis h.left h.cent.left h.cent.right]

theorem actual : (byCols P) ≤ (hull c t) := h.cent.toFour.true_left

theorem missing : ¬ (hull c v) ≤ (hull c t) := by
  obtain ⟨Z,hZ,hv⟩ := h.outside
  obtain ⟨i,hi⟩ := Set.nonempty_of_ncard_ne_zero (show v.ncard ≠ 0 by rw [h.complement];decide)
  have he : Z ∈ perp (hull c t) := by
    refine mem_perp_hull.mpr fun j hj => not_ne_iff.mp fun hz =>
      Set.disjoint_left.mp h.apart hj (hv.ge ⟨?_,hz⟩)
    exact h.split.ge (Or.inl hj)
  exact fun hl => (hv.le hi).2 (mem_perp_hull.mp (perp_anti hl he) i hi)

theorem shared : finrank F₃ (overlap c t v) ≤ 2 := by
  have he : finrank F₃ (overlap c t v) < width c v := by
    apply lt_of_le_of_ne (finrank_mono inf_le_left)
    exact fun hh => h.missing ((Submodule.eq_of_le_of_finrank_eq inf_le_left hh).ge.trans inf_le_right)
  have := width_le c v
  have := h.complement
  omega

theorem closed (hm : m ⊆ t) (hX : X ∈ (byCols P)) (hx : X ∈ hull c m ⊔ (hull c v)) :
    X ∈ hull c m ⊔ (overlap c t v) := by
  rw [overlap,← sup_inf_assoc_of_le _ (hull_mono c hm)]
  exact ⟨hx,h.actual hX⟩

theorem cover (hX : X ∈ (perp (hull a u))) : seen a X ⊆ t ∪ v :=
  (seen_active a hX).trans (h.full.le.trans h.split.le)

theorem route (hX : X ∈ (perp (hull a u))) (hm : m ⊆ t) (hy : seen a X ∩ seen b Y ∩ t ⊆ m) :
    X * Y ∈ hull c m ⊔ (overlap c t v) := by
  refine h.closed hm (cols_sends h.block hX Y) ?_
  rw [← hull_union_eq]
  refine hull_mono _ ?_ (h.formula.inter_product (.refl _) (.refl _))
  intro i hi
  exact (h.cover hX hi.1).imp (fun hi' => hy ⟨hi,hi'⟩) id

theorem local_output (hm : m ⊆ t) (hY : Y ∈ localSpace b t r m) :
    dy y (p ᵥ* Y) ∈ hull c m ⊔ (overlap c t v) := by
  simpa only [dy,vecMulVec_mul] using h.route (Y := Y) h.lost hm
    (fun i hi => by_contra fun hn => hi.1.2 (mem_perp_hull.mp hY.2 i ⟨hi.2,hn⟩))

end Gap

end Slice

section

variable {I : Type} [Fintype I] {a b c : I → M F₃} {X Y Z D E F : M F₃}
    {S T H G : Family F₃} {P Q L R : Lines F₃} {p q r x y z u v w : V F₃}
    {s t d e f : Set I} {i j k l : I}

namespace Central

open Ray

variable (h : Central a b c s P S x y r p q) {g : Set I}
include h

theorem local_dim_le (T : Family F₃) (ht : Disjoint t d) :
    finrank F₃ (localSpace b s r t ⊓ T : Family F₃) +
       finrank F₃ (localSpace b s r d ⊓ T : Family F₃) ≤
       finrank F₃ (localSpace b s r (t ∪ d) ⊓ T : Family F₃) := by
  have he : (localSpace b s r t ⊓ T) ⊓ (localSpace b s r d ⊓ T) = ⊥ :=
    eq_bot_iff.mpr ((inf_le_inf inf_le_left inf_le_left).trans (h.disjoint_space ht).le)
  have hh := finrank_sup_add_finrank_inf_eq (localSpace b s r t ⊓ T) (localSpace b s r d ⊓ T)
  rw [he,finrank_bot,add_zero] at hh
  exact hh.ge.trans (finrank_mono (sup_le (inf_le_inf (space_le Set.subset_union_left) le_rfl)
    (inf_le_inf (space_le Set.subset_union_right) le_rfl)))

theorem tangent_le (hx : localSpace b s r (axial a x y r) ≤ T) (hy : localSpace b s r (axial a y x r) ≤ T)
    (hz : localSpace b s r (mixed a x y r) ≤ T) (hw : localSpace b s r (mixed a x (-y) r) ≤ T)
    (ha : localSpace b s r (leg a x r p) ≤ T) (hb : localSpace b s r (leg a y r q) ≤ T) :
    (tangent r) ≤ T := by
  have he := (add_le_add (h.local_dim_le T apart_xy) (h.local_dim_le T diff)).trans
    (h.local_dim_le T (apart_zw (a := a) (x := x) (y := y) (r := r)))
  rw [cover_belt,inf_eq_left.mpr hx,inf_eq_left.mpr hy,inf_eq_left.mpr hz,inf_eq_left.mpr hw,
    h.piece_rank h.piece_x,h.piece_rank h.piece_y,h.piece_rank h.piece_z,h.piece_rank h.piece_w] at he
  have hh := h.local_dim_le T h.leg_diff
  rw [← h.legs,inf_eq_left.mpr ha,inf_eq_left.mpr hb,h.leg_rank,h.swap.leg_rank] at hh
  have hf := (add_le_add he hh).trans (h.local_dim_le T
    (Set.disjoint_left.mpr fun _ hi hj => hj.2 hi))
  rw [h.reads_all] at hf
  have hy' := perp_dim (byRows (F₃ ∙ r))
  rw [rows_dim,finrank_span_singleton h.first.1] at hy'
  have hl : localSpace b s r ((belt a x y r) ∪ (s \ (belt a x y r))) ⊓ T ≤ (tangent r) := inf_le_left.trans inf_le_left
  exact (Submodule.eq_of_le_of_finrank_le hl ((show finrank F₃ (tangent r) ≤ 6 by unfold tangent;omega).trans hf)).ge.trans inf_le_right

omit h [Fintype I] in
theorem no_load (hh : load b s r p t = 0) : localSpace b s r t ≤ tangent p := by
  intro X hx
  rw [tangent_iff]
  have hv : p ᵥ* X ∈ (localSpace b s r t).map (High.rowEval p) := ⟨_,hx,rfl⟩
  rw [Submodule.finrank_eq_zero.mp hh] at hv
  exact hv

theorem leg_tangent : localSpace b s r (leg a x r p) ≤ tangent q :=
  no_load (h.swap.load_zero (fun _ hi => h.leg_off hi))

theorem axis_tangent : localSpace b s r (axial a x y r) ≤ tangent q :=
  no_load (h.swap.load_zero (fun _ hi => h.swap.axis_off hi))

theorem slot_zero (he : slot c x t = 0) : localSpace b s r t ≤ tangent p :=
  no_load (Nat.eq_zero_of_le_zero ((h.load_le t).trans he.le))

end Central

end

namespace Slice

open Hyper Five Panel

variable {I : Type} [Fintype I] {a b c : I → M F₃} {u s : Set I} {P Q : Lines F₃}
    (H : Slice a b c u s P Q) {i j k l : I}
    {X Y Z D E : M F₃} {x y z p q : V F₃} {t v w : Set I} {L R : Lines F₃}
include H

omit H

namespace Gap

open Central Ray

variable {S T U : Family F₃} {r d e f g : V F₃} {m n o : Set I}
    {α β γ δ : F₃} (h : Gap a b c u s t v P Q S x y r p q)
include h

theorem recover_y (ha : ∀ Y ∈ localSpace b t r (leg a x r p), dy y (p ᵥ* Y) ∈ T)
    (hx : ∀ Y ∈ localSpace b t r (axial a x y r), dy y (p ᵥ* Y) ∈ T)
    (hz : ∀ Y ∈ localSpace b t r (mixed a x y r), dy y (p ᵥ* Y) ∈ T)
    (hw : ∀ Y ∈ localSpace b t r (mixed a x (-y) r), dy y (p ᵥ* Y) ∈ T) :
    (byCols (F₃ ∙ y)) ≤ T := by
  let L := (fiber T y).comap (High.rowEval p)
  have he : tangent p ≤ L := by
    intro X hX
    change p ᵥ* X ∈ fiber T y
    rw [tangent_iff.mp hX]
    exact zero_mem _
  have ht := h.cent.tangent_le
    (show localSpace b t r (axial a x y r) ≤ L from fun _ hY => hx _ hY)
    (h.cent.swap.axis_tangent.trans he) (fun _ hY => hz _ hY)
    (fun _ hY => hw _ hY) (fun _ hY => ha _ hY) (h.cent.swap.leg_tangent.trans he)
  refine cols_ray.mpr fun z => ?_
  obtain ⟨d,hp,hr⟩ := h.cent.first.symm.dual_first
  have hh : p ᵥ* dy d z ∈ fiber T y := ht (tangent_iff.mpr (by
    rw [dy,vecMul_vecMulVec,hr,zero_smul]))
  rw [dy,vecMul_vecMulVec,hp,one_smul] at hh
  exact hh

theorem recovery (hu : (byCols (F₃ ∙ x)) ≤ T) (hm : (overlap c t v) ≤ T)
    (hx : ∀ Y ∈ localSpace b t r (axial a x y r), dy y (p ᵥ* Y) ∈ T)
    (hz : ∀ Y ∈ localSpace b t r (mixed a x y r), dy y (p ᵥ* Y) ∈ T)
    (hw : ∀ Y ∈ localSpace b t r (mixed a x (-y) r), dy y (p ᵥ* Y) ∈ T) :
    (byCols P) ≤ T := by
  rw [← h.origin]
  refine sup_le hu (h.recover_y ?_ hx hz hw)
  exact fun _ hY =>
    sup_le ((h.cent.leg_inside h.core).trans hu) hm (h.local_output h.cent.leg_sub hY)

omit h [Fintype I] in
theorem output_zero (he : localSpace b t r m ≤ tangent p) (Y : M F₃)
    (hY : Y ∈ localSpace b t r m) : dy y (p ᵥ* Y) ∈ T := by
  rw [tangent_iff.mp (he hY),dy,vecMulVec_zero]
  exact zero_mem _

theorem single (hw : width c m = 2) (hk : slot c x m = 1)
    (he : 1 ≤ extras c P m) (hh : (byCols P) ≤ (byCols (F₃ ∙ x)) ⊔ hull c m ⊔ (overlap c t v)) : False := by
  obtain ⟨d,hd,hd'⟩ := nonzero_of_dim (A := fiber (hull c m) x) hk.ge
  have h₀ : 1 ≤ finrank F₃ ((byCols (F₃ ∙ x)) ⊓ hull c m : Family F₃) := by
    rw [← finrank_span_singleton (K := F₃) (dy_ne h.cent.apart.1 hd')]
    exact finrank_mono ((span_singleton_le_iff_mem _ _).mpr
      ⟨dy_cols (mem_span_singleton_self _) d,hd⟩)
  have h₁ := finrank_sup_add_finrank_inf_eq (byCols (F₃ ∙ x)) (hull c m)
  rw [cols_dim,finrank_span_singleton h.cent.apart.1,← width] at h₁
  have h₂ := finrank_sup_add_finrank_inf_eq ((byCols (F₃ ∙ x)) ⊔ hull c m) (overlap c t v)
  have h₃ := h.shared
  have hl : hull c m ≤ (byCols P) :=
    le_sup_right.trans (le_sup_left.trans (Submodule.eq_of_le_of_finrank_le hh
      (by rw [cols_dim,h.left];omega)).ge)
  have hv := read_extra c (byCols P) m
  rw [inf_eq_left.mpr hl,← width] at hv
  unfold Ray.extras at he
  omega

omit h [Fintype I] in
theorem enlarge (hx : X ∈ T ⊔ U) : X ∈ S ⊔ T ⊔ U := by
  exact (show T ⊔ U ≤ S ⊔ T ⊔ U from sup_le_sup_right le_sup_right _) hx

theorem positive : (slot c x (axial a x y r)) = 1 := by
  have he := h.cent.k_one h.core
  by_contra hn
  have hk : (slot c x (axial a x y r)) = 0 := by omega
  have hu := h.cent.zero_data h.core hk
  have hv := h.cent.zero h.core hk
  by_cases hm : (slot c x (mixed a x y r)) = 1
  · apply h.single (m := (mixed a x y r)) (by omega) hm (by omega)
    exact h.recovery (le_sup_left.trans le_sup_left) le_sup_right
      (output_zero (h.cent.slot_zero hk))
      (fun _ hy => enlarge
        (h.local_output (h.cent.piece_z.sub.trans h.cent.belt_sub) hy))
      (output_zero (h.cent.slot_zero (by omega)))
  apply h.single (m := (mixed a x (-y) r)) (by omega) (by omega) (by omega)
  exact h.recovery (le_sup_left.trans le_sup_left) le_sup_right
    (output_zero (h.cent.slot_zero hk)) (output_zero (h.cent.slot_zero (by omega)))
    (fun _ hy => enlarge
      (h.local_output (h.cent.piece_w.sub.trans h.cent.belt_sub) hy))

theorem axis_pure (hm : (slot c x (mixed a x y r)) = 0) (hn : (slot c x (mixed a x (-y) r)) = 0) (hx : width c (axial a x y r) = 2) :
    extras c P (axial a x y r) = 0 := by
  by_contra! hne
  apply h.single hx h.positive (by omega)
  exact h.recovery (le_sup_left.trans le_sup_left) le_sup_right
    (fun _ hy => enlarge
      (h.local_output (h.cent.piece_x.sub.trans h.cent.belt_sub) hy))
    (output_zero (h.cent.slot_zero hm)) (output_zero (h.cent.slot_zero hn))

end Gap

end Slice

section

variable {I : Type} [Fintype I] {a b c : I → M F₃} {X Y Z D E F : M F₃}
    {S T H G : Family F₃} {P Q L R : Lines F₃} {p q r x y z u v w : V F₃}
    {s t d e f : Set I} {i j k l : I}

namespace Central

open Ray

variable (h : Central a b c s P S x y r p q) {g : Set I}
include h

theorem projected (hx : dy x u + dy y v ∈ (hull c (axial a x y r))) :
    ∃ Z ∈ (hull c (mixed a x y r)), ∃ E ∈ (hull c (mixed a x (-y) r)), Z + E = dy y v ∧ dy x v - Z + E ∈ (hull c (axial a x y r)) := by
  have hh : dy y v ∈ hull c ((belt a x y r) \ (axial a y x r)) := by
    have hu : (axial a x y r) ⊆ (belt a x y r) \ (axial a y x r) := fun _ hi => ⟨h.piece_x.sub hi,Set.disjoint_left.mp apart_xy hi⟩
    simpa using sub_mem (hull_mono c hu hx) (h.away_y u)
  have he := h.swap.away_y v
  rw [belt_swap] at he
  have hl : dy y v ∈ (hull c (mixed a x y r)) ⊔ (hull c (mixed a x (-y) r)) := by
    rw [← hull_union_eq]
    refine hull_mono c ?_ (h.piece_x.drop Set.sdiff_subset hh he)
    have : (belt a x y r) ⊆ (axial a x y r) ∪ (axial a y x r) ∪ ((mixed a x y r) ∪ (mixed a x (-y) r)) := cover_belt.ge
    exact fun _ hi => (this hi.1.1).resolve_left (fun hn => hn.elim hi.2 hi.1.2)
  obtain ⟨Z,hZ,E,hE,hze⟩ := mem_sup.mp hl
  have hod : Disjoint (axial a y x r) ((mixed a x y r) ∪ (mixed a x (-y) r)) := apart_zw.mono_left Set.subset_union_right
  have hz : (mixed a x y r) ⊆ (belt a x y r) \ (axial a y x r) :=
    fun _ hi => ⟨h.piece_z.sub hi,Set.disjoint_right.mp hod (Or.inl hi)⟩
  have hw : (mixed a x (-y) r) ⊆ (belt a x y r) \ (axial a y x r) :=
    fun _ hi => ⟨h.piece_w.sub hi,Set.disjoint_right.mp hod (Or.inr hi)⟩
  refine ⟨Z,hZ,E,hE,hze,h.clean (add_mem (sub_mem (h.away_y v)
    (hull_mono c hz hZ)) (hull_mono c hw hE)) ?_ ?_⟩
  · have hg := h.away_z v
    rw [← hze,sub_add_eq_sub_sub] at hg
    have ht : (mixed a x (-y) r) ⊆ (belt a x y r) \ (mixed a x y r) :=
      fun _ hi => ⟨h.piece_w.sub hi,Set.disjoint_right.mp diff hi⟩
    have h₁ := hull_mono c ht hE
    exact add_mem (by simpa using add_mem hg h₁) h₁
  · have hg := h.away_w v
    rw [← hze,← add_assoc] at hg
    have ht : (mixed a x y r) ⊆ (belt a x y r) \ (mixed a x (-y) r) :=
      fun _ hi => ⟨h.piece_z.sub hi,Set.disjoint_left.mp diff hi⟩
    have h₁ := hull_mono c ht hZ
    rw [show dy x v - Z + E = dy x v + Z + E - Z - Z by abel]
    exact sub_mem (sub_mem hg h₁) h₁

omit h [Fintype I] in
theorem physical_le (he : extras c P t = 0) : hull c t ≤ (byCols P) := by
  have hh := Panel.read_extra c (byCols P) t
  unfold extras at he
  rw [he,zero_add] at hh
  exact (Submodule.eq_of_le_of_finrank_eq inf_le_left hh).ge.trans inf_le_right

omit h [Fintype I] in
theorem physical_trivial (he : width c t ≤ extras c P t) (hx : X ∈ hull c t) (hX : X ∈ (byCols P)) :
    X = 0 := by
  have hh := Panel.read_extra c (byCols P) t
  unfold extras at he
  have hl : hull c t ⊓ (byCols P) = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
  exact (show X ∈ (⊥ : Family F₃) from hl.le ⟨hx,hX⟩)

omit h [Fintype I] in
theorem as_dy (hx : X ∈ (byCols (F₃ ∙ x))) : ∃ w, dy x w = X := by
  obtain ⟨w,_,he⟩ := at_iff.mp (show X ∈ sectionAt ⊤ x from ⟨mem_top,hx⟩)
  exact ⟨_,he⟩

omit h [Fintype I] in
theorem slot_empty (hn : slot c x t = 0) (hx : dy x u ∈ hull c t) : u = 0 :=
  (show u ∈ (⊥ : Lines F₃) from (Submodule.finrank_eq_zero.mp hn).le hx)

theorem projected_physical (he : extras c P (axial a x y r) = 0)
    (hx : dy x u + dy y v ∈ (hull c (axial a x y r))) :
    ∃ Z ∈ (hull c (mixed a x y r)), ∃ E ∈ (hull c (mixed a x (-y) r)), Z + E = dy y v ∧ Z ∈ (byCols P) ∧ E ∈ (byCols P) := by
  obtain ⟨Z,hZ,E,hE,hze,hX⟩ := h.projected hx
  have hh : Z + E ∈ (byCols P) := hze.symm ▸ dy_cols h.right v
  have hg : Z - E ∈ (byCols P) := by
    rw [show Z - E = dy x v - (dy x v - Z + E) by abel]
    exact sub_mem (dy_cols h.left _) (physical_le he hX)
  have hz : Z ∈ (byCols P) := by
    apply (Submodule.smul_mem_iff _ (show (2 : F₃) ≠ 0 by decide)).mp
    rw [two_smul,show Z + Z = (Z + E) + (Z - E) by abel]
    exact add_mem hh hg
  exact ⟨Z,hZ,E,hE,hze,hz,by simpa using sub_mem hh hz⟩

theorem need_mixed (hn : s.ncard = 13) (hk : (slot c x (axial a x y r)) = 1)
    (he : extras c P (axial a x y r) = 0) : 1 ≤ (slot c x (mixed a x y r)) + (slot c x (mixed a x (-y) r)) + (slot c y (mixed a x y r)) + (slot c y (mixed a x (-y) r)) := by
  by_contra! hsmall
  have hh := h.no_extra hn hk (by omega)
  have hm : (hull c (axial a x y r)) ≤ (byCols (F₃ ∙ x)) := by
    intro X hX
    have hu := physical_le he hX
    rw [← h.apart.basis h.plane h.left h.right,cols_sup] at hu
    obtain ⟨A,hA,B,hB,rfl⟩ := mem_sup.mp hu
    obtain ⟨u,rfl⟩ := as_dy hA
    obtain ⟨v,rfl⟩ := as_dy hB
    obtain ⟨Z,hZ,E,hE,hze,hz,he'⟩ := h.projected_physical he hX
    have h₀ : v = 0 := by
      have := h.widths hn
      have := h.flags_xz hn
      have := h.flags_xw hn
      by_cases hw : width c (mixed a x (-y) r) ≤ extras c P (mixed a x (-y) r)
      · rw [physical_trivial hw hE he',add_zero] at hze
        exact slot_empty (show (slot c y (mixed a x y r)) = 0 by omega) (hze ▸ hZ)
      rw [physical_trivial (show width c (mixed a x y r) ≤ extras c P (mixed a x y r) by omega) hZ hz,zero_add] at hze
      exact slot_empty (show (slot c y (mixed a x (-y) r)) = 0 by omega) (hze ▸ hE)
    rw [h₀,show dy y 0 = 0 from vecMulVec_zero y,add_zero]
    exact hA
  have ht := fiber_dim (hull c (axial a x y r)) h.apart.1
  rw [sectionAt,inf_eq_left.mpr hm,← width] at ht
  unfold slot at hk
  omega

end Central

end

namespace Slice

open Hyper Five Panel

variable {I : Type} [Fintype I] {a b c : I → M F₃} {u s : Set I} {P Q : Lines F₃}
    (H : Slice a b c u s P Q) {i j k l : I}
    {X Y Z D E : M F₃} {x y z p q : V F₃} {t v w : Set I} {L R : Lines F₃}
include H

omit H

namespace Gap

open Central Ray

variable {S T U : Family F₃} {r d e f g : V F₃} {m n o : Set I}
    {α β γ δ : F₃} (h : Gap a b c u s t v P Q S x y r p q)
include h

theorem unique : (slot c x (mixed a x y r)) + (slot c x (mixed a x (-y) r)) + (slot c y (mixed a x y r)) + (slot c y (mixed a x (-y) r)) = 1 := by
  have hh := h.cent.quota h.core
  have hk := h.positive
  by_contra hn
  have he := h.cent.no_extra h.core hk (by omega)
  have := h.cent.need_mixed h.core hk (h.axis_pure (by omega) (by omega) (by omega))
  omega

theorem standard :
    ∃ z, Gap a b c u s t v P Q S x z r p q ∧
      (slot c x (mixed a x z r) = 1 ∨ slot c z (mixed a x z r) = 1) := by
  have := h.unique
  by_cases hh : (slot c x (mixed a x y r)) = 1 ∨ (slot c y (mixed a x y r)) = 1
  · exact ⟨y,h,hh⟩
  refine ⟨-y,h.negate,?_⟩
  have he : slot c (-y) (mixed a x (-y) r) = (slot c y (mixed a x (-y) r)) := by
    have hu := scaled_fiber (S := (hull c (mixed a x (-y) r))) (x := y) (show (-1 : F₃) ≠ 0 by decide)
    rw [neg_one_smul] at hu
    rw [slot,hu]
  rw [he]
  omega

theorem second (ho : (slot c y (mixed a x y r)) = 1) :
    (slot c x (mixed a x y r)) = 0 ∧ (slot c x (mixed a x (-y) r)) = 0 ∧ (slot c y (mixed a x (-y) r)) = 0 ∧
    width c (axial a y x r) = 2 ∧ width c (axial a x y r) = 2 ∧ width c (mixed a x y r) = 2 ∧ width c (mixed a x (-y) r) = 1 ∧
    Ray.extras c P (axial a y x r) = 1 ∧ Ray.extras c P (axial a x y r) = 0 ∧
    Ray.extras c P (mixed a x y r) = 1 ∧ Ray.extras c P (mixed a x (-y) r) = 1 := by
  have hh := h.cent.swap.extra h.core (h.cent.k_eq.symm.trans h.positive)
  rw [mixed_swap,mixed_neg_swap] at hh
  have := hh ho
  exact ⟨by omega,by omega,by omega,this.2.2.2⟩

theorem second_sizes (ho : (slot c y (mixed a x y r)) = 1) :
    (axial a x y r).ncard = 3 ∧ (leg a x r p).ncard = 2 ∧ (mixed a x (-y) r).ncard = 1 ∧ 1 ≤ (leg a y r q).ncard ∧
    (leg a y r q).ncard + readWidth b (tangent r) (axial a y x r) + readWidth b (tangent r) (mixed a x y r) = 3 := by
  have hh := h.cent.swap.side_sizes h.core (h.cent.k_eq.symm.trans h.positive)
  rw [mixed_swap,mixed_neg_swap] at hh
  exact hh ho

theorem x_inside : (byCols (F₃ ∙ x)) ≤ (byCols P) := cols_sub ((span_singleton_le_iff_mem _ _).mpr h.cent.left)

theorem y_inside : (byCols (F₃ ∙ y)) ≤ (byCols P) := cols_sub ((span_singleton_le_iff_mem _ _).mpr h.cent.right)

theorem disjoint_xy : Disjoint (byCols (F₃ ∙ x)) (byCols (F₃ ∙ y)) := by
  refine Submodule.disjoint_def.mpr ?_
  intro X hx hy
  ext i j
  exact congrFun (h.cent.apart.both (hx j) (hy j)) i

theorem xz_clear (ho : (slot c y (mixed a x y r)) = 0) : Disjoint ((hull c (axial a x y r)) ⊔ (hull c (mixed a x y r))) (byCols (F₃ ∙ y)) := by
  refine Submodule.disjoint_def.mpr ?_
  intro X hx hy
  obtain ⟨d,rfl⟩ := Central.as_dy hy
  have hv := h.cent.swap.away_y d
  rw [belt_swap] at hv
  rw [← hull_union_eq] at hx
  have hl := h.cent.piece_x.drop (Set.union_subset h.cent.piece_x.sub h.cent.piece_z.sub) hx hv
  have hz : dy y d ∈ (hull c (mixed a x y r)) := hull_mono c
    (show ((axial a x y r) ∪ (mixed a x y r)) \ (axial a x y r) ⊆ (mixed a x y r) from fun _ hi => hi.1.resolve_left hi.2) hl
  rw [slot_empty ho hz,dy,vecMulVec_zero]

theorem too_small (hl : Disjoint T (byCols (F₃ ∙ y))) (he : (byCols (F₃ ∙ y)) ≤ T ⊔ (overlap c t v)) : False := by
  have hu := finrank_mono (sup_le_sup_left he T)
  rw [sup_left_idem] at hu
  have hv := finrank_sup_add_finrank_inf_eq T (byCols (F₃ ∙ y))
  rw [disjoint_iff.mp hl,finrank_bot,cols_dim,finrank_span_singleton h.cent.apart.ne] at hv
  have := finrank_sup_add_finrank_inf_eq T (overlap c t v)
  have := h.shared
  omega

end Gap

end Slice

section

variable {I : Type} [Fintype I] {a b c : I → M F₃} {X Y Z D E F : M F₃}
    {S T H G : Family F₃} {P Q L R : Lines F₃} {p q r x y z u v w : V F₃}
    {s t d e f : Set I} {i j k l : I}

namespace Central

open Ray

variable (h : Central a b c s P S x y r p q) {g : Set I}
include h

theorem leg_input (hn : s.ncard = 13) (hi : i ∈ (leg a x r p)) :
    ∃ Y ∈ localSpace b s r {i}, i ∈ seen b Y ∧ p ᵥ* Y ≠ 0 := by
  have he := h.space_rank (leg a x r p)
  rw [h.leg_rank,h.leg_width hn] at he
  have hu := read_union b (tangent r) (s \ (leg a x r p)) ((leg a x r p) \ {i})
  have hv := (read_mono b (tangent r) (show s \ {i} ⊆ s \ (leg a x r p) ∪ ((leg a x r p) \ {i}) from
    fun _ hj => (em _).imp (fun hn => ⟨hj.1,hn⟩) (fun hh => ⟨not_not.mp hh,hj.2⟩))).trans hu
  have hh := read_le b (tangent r) ((leg a x r p) \ {i})
  rw [Set.ncard_sdiff_singleton_of_mem hi] at hh
  have := h.space_rank {i}
  have := (Set.ncard_pos (Set.toFinite _)).mpr (Set.nonempty_of_mem hi)
  obtain ⟨Y,hY,hy⟩ := nonzero_of_dim (A := localSpace b s r {i}) (by omega)
  refine ⟨Y,hY,fun he => hy (h.unused (mem_perp_hull.mpr ?_)),fun hp =>
    hy (h.row_zero (tangent_iff.mp hY.1) hp (tangent_iff.mp (h.leg_tangent
      (space_le (Set.singleton_subset_iff.mpr hi) hY))))⟩
  intro j hj
  by_cases hj' : j = i
  · subst j;exact he
  exact mem_perp_hull.mp hY.2 _ ⟨hj,hj'⟩

end Central

end

namespace Slice

open Hyper Five Panel

variable {I : Type} [Fintype I] {a b c : I → M F₃} {u s : Set I} {P Q : Lines F₃}
    (H : Slice a b c u s P Q) {i j k l : I}
    {X Y Z D E : M F₃} {x y z p q : V F₃} {t v w : Set I} {L R : Lines F₃}
include H

omit H

namespace Gap

open Central Ray

variable {S T U : Family F₃} {r d e f g : V F₃} {m n o : Set I}
    {α β γ δ : F₃} (h : Gap a b c u s t v P Q S x y r p q)
include h

omit h in
theorem without_term (f : I → M F₃) (J : Set I) (hi : i ∈ J)
    (hj : ∀ j ∈ J, j ≠ i → f j ∈ T) : (∑ j ∈ J.toFinset, f j) - f i ∈ T := by
  have h' : i ∈ J.toFinset := Set.mem_toFinset.mpr hi
  rw [← sum_erase_eq_sub h']
  exact sum_mem fun j h => hj j (Set.mem_toFinset.mp (Finset.mem_erase.mp h).2) (Finset.mem_erase.mp h).1

theorem residual (hX : X ∈ (perp (hull a u))) (hi : i ∈ t) (hY : Y ∈ localSpace b t r {i}) :
    X * Y - (trace (a i * X) * trace (b i * Y)) • c i ∈ (overlap c t v) := by
  refine ⟨?_,sub_mem (h.actual (cols_sends h.block hX _)) (smul_mem _ _ (mem_hull c hi))⟩
  rw [(h.formula.gives (h.cover hX)).out]
  refine without_term (fun j => (trace (a j * X) * trace (b j * Y)) • c j) _
    (Or.inl hi) fun j hj' hne => ?_
  rcases hj' with hj|hj
  · rw [mem_perp_hull.mp hY.2 _ ⟨hj,hne⟩,mul_zero,zero_smul]
    exact zero_mem _
  exact smul_mem _ _ (mem_hull c hj)

theorem square_basis (h₁ : (dy x r) ∈ T) (h₂ : (dy y r) ∈ T) (h₃ : (dy x p) ∈ T) (h₅ : (dy y p) ∈ T) :
    (rectangle P Q) ≤ T := by
  refine rect_le h.left ?_
  intro d hd e he
  obtain ⟨α,β,rfl⟩ := h.cent.apart.expand h.left h.cent.left h.cent.right hd
  obtain ⟨γ,δ,rfl⟩ := h.cent.first.expand h.right h.main h.edge he
  rw [dy,add_vecMulVec,smul_vecMulVec,smul_vecMulVec,vecMulVec_add,vecMulVec_add,
    vecMulVec_smul,vecMulVec_smul,vecMulVec_smul,vecMulVec_smul]
  exact add_mem (smul_mem _ _ (add_mem (smul_mem _ _ h₁) (smul_mem _ _ h₃)))
    (smul_mem _ _ (add_mem (smul_mem _ _ h₂) (smul_mem _ _ h₅)))

theorem second_leg (hi : i ∈ (leg a y r q)) (his : i ∈ s) : i ∈ seen a (dy y p) := by
  obtain ⟨X,hX,hx⟩ := h.scope.ge his
  have hh := h.cent.swap.leg_off hi
  rw [h.cent.outer_active] at hh
  intro he
  exact hx (h.square_basis (T := (pairing (a i)).ker)
    (not_ne_iff.mp (fun h => hh (.inl h))) (not_ne_iff.mp hi.2)
    (not_ne_iff.mp (fun h => hh (.inr h))) he hX)

theorem second_output (hi : i ∈ (leg a y r q)) (his : i ∈ s) : c i ∈ (overlap c t v) := by
  obtain ⟨Y,hY,hy,_⟩ := h.cent.swap.leg_input h.core hi
  have hp := tangent_iff.mp (h.cent.swap.leg_tangent (space_le (Set.singleton_subset_iff.mpr hi) hY))
  have he := h.residual h.lost (h.cent.swap.leg_sub hi) hY
  rw [dy,vecMulVec_mul,hp,vecMulVec_zero,zero_sub] at he
  exact (Submodule.smul_mem_iff _ (mul_ne_zero (h.second_leg hi his) hy)).mp
    (neg_mem_iff.mp he)

theorem second_hit (hn : (leg a y r q).ncard = 2) :
    ∃ i ∈ (leg a y r q), c i ≠ 0 ∧ c i ∈ (overlap c t v) ∧ c i ∈ (byCols (F₃ ∙ y)) := by
  have ht := h.toSlice.subset
  obtain ⟨i,hi,his⟩ : ∃ i ∈ (leg a y r q), i ∈ s := by
    by_contra! hno
    have hu : (leg a y r q) ⊆ uᶜ \ s := fun _ hi => ⟨h.split.ge (Or.inl (h.cent.swap.leg_sub hi)),hno _ hi⟩
    have := Set.ncard_mono hu
    have := Set.ncard_sdiff_add_ncard_of_subset ht
    have := h.toSlice.fifteen
    have := h.outer
    omega
  exact ⟨i,hi,h.toSlice.c_ne h.minimal_size his,h.second_output hi his,
    h.cent.swap.leg_inside h.core (mem_hull c hi)⟩

theorem line_inside (hk : slot c x m = 1) (hw : width c m = 2)
    (he : Ray.extras c P m = 1) : hull c m ⊓ (byCols P) ≤ (byCols (F₃ ∙ x)) := by
  have hh : sectionAt (hull c m) x ≤ hull c m ⊓ (byCols P) := inf_le_inf le_rfl h.x_inside
  have hv := read_extra c (byCols P) m
  unfold Ray.extras at he
  exact (Submodule.eq_of_le_of_finrank_le hh
    (by rw [fiber_dim _ h.cent.apart.1];unfold slot at hk;omega)).ge.trans inf_le_right

theorem crossing (hm : (slot c x (mixed a x y r)) = 1) : ¬ (overlap c t v) ≤ (byCols P) := by
  intro hl
  obtain ⟨hn,_,_,nx,_,nz,_,hx,_,hz,_⟩ := h.cent.extra h.core h.positive hm
  have he (m : Set I) (hmi : m ⊆ t) (hk : slot c x m = 1) (hw : width c m = 2)
      (hf : Ray.extras c P m = 1) (Y : M F₃) (hY : Y ∈ localSpace b t r m) :
      dy y (p ᵥ* Y) ∈ (byCols (F₃ ∙ x)) ⊔ (overlap c t v) := by
    obtain ⟨A,hA,B,hB,he⟩ := mem_sup.mp (h.local_output hmi hY)
    have hu : A ∈ (byCols P) := by rw [eq_sub_of_add_eq he];exact sub_mem (dy_cols h.cent.right _) (hl hB)
    exact mem_sup.mpr ⟨A,h.line_inside hk hw hf ⟨hA,hu⟩,B,hB,he⟩
  apply h.too_small h.disjoint_xy
  exact h.y_inside.trans (h.recovery le_sup_left le_sup_right
    (he _ (h.cent.piece_x.sub.trans h.cent.belt_sub) h.positive nx hx)
    (he _ (h.cent.piece_z.sub.trans h.cent.belt_sub) hm nz hz)
    (output_zero (h.cent.slot_zero hn)))

theorem shared_line (hm : (slot c x (mixed a x y r)) = 1) : (overlap c t v) ⊓ (byCols P) ≤ (byCols (F₃ ∙ y)) := by
  have hg := h.cent.side_sizes h.core h.positive hm
  obtain ⟨i,hi,hne,hi',hi''⟩ := h.second_hit hg.2.1
  have ht : (overlap c t v) ⊓ (byCols P) < (overlap c t v) := lt_of_le_not_ge inf_le_left
    (fun hl => h.crossing hm (hl.trans inf_le_right))
  have := finrank_lt_finrank_of_lt ht
  have := h.shared
  have hl : F₃ ∙ c i ≤ (overlap c t v) ⊓ (byCols P) :=
    (span_singleton_le_iff_mem _ _).mpr ⟨hi',h.y_inside hi''⟩
  exact (Submodule.eq_of_le_of_finrank_le hl (by rw [finrank_span_singleton hne];omega)).ge.trans
    ((span_singleton_le_iff_mem _ _).mpr hi'')

theorem first (hm : (slot c x (mixed a x y r)) = 1) : False := by
  obtain ⟨hn,ho,_⟩ := h.cent.extra h.core h.positive hm
  apply h.too_small (h.xz_clear ho)
  refine h.recover_y ?_ ?_ ?_ (output_zero (h.cent.slot_zero hn))
  · intro Y hY
    obtain ⟨A,hA,B,hB,he⟩ := mem_sup.mp (h.local_output h.cent.leg_sub hY)
    have ha := h.cent.leg_inside h.core hA
    have hu : B ∈ (byCols (F₃ ∙ y)) := by
      apply h.shared_line hm
      refine ⟨hB,?_⟩
      rw [eq_sub_of_add_eq' he]
      exact sub_mem (dy_cols h.cent.right _) (h.x_inside ha)
    have hv : A ∈ (byCols (F₃ ∙ y)) := by
      rw [eq_sub_of_add_eq he]
      exact sub_mem (dy_cols (mem_span_singleton_self _) _) hu
    rw [Submodule.disjoint_def.mp h.disjoint_xy _ ha hv,zero_add] at he
    exact mem_sup_right (he ▸ hB)
  · intro Y hY
    exact (show (hull c (axial a x y r)) ⊔ (overlap c t v) ≤ (hull c (axial a x y r)) ⊔ (hull c (mixed a x y r)) ⊔ (overlap c t v) from sup_le_sup_right le_sup_left _)
      (h.local_output (h.cent.piece_x.sub.trans h.cent.belt_sub) hY)
  exact fun _ hY => enlarge (h.local_output (h.cent.piece_z.sub.trans h.cent.belt_sub) hY)

theorem axis_span (ho : (slot c y (mixed a x y r)) = 1) : (byCols (F₃ ∙ x)) ⊔ (hull c (axial a x y r)) ⊔ (overlap c t v) = (byCols P) := by
  obtain ⟨hm,hn,_,_,hw,_⟩ := h.second ho
  have hh : (byCols P) ≤ (byCols (F₃ ∙ x)) ⊔ (hull c (axial a x y r)) ⊔ (overlap c t v) := h.recovery (le_sup_left.trans le_sup_left) le_sup_right
    (fun _ hy => enlarge (h.local_output (h.cent.piece_x.sub.trans h.cent.belt_sub) hy))
    (output_zero (h.cent.slot_zero hm)) (output_zero (h.cent.slot_zero hn))
  have hf := (fiber_dim (hull c (axial a x y r)) h.cent.apart.1).trans h.positive
  rw [sectionAt,inf_comm] at hf
  have hu := finrank_sup_add_finrank_inf_eq (byCols (F₃ ∙ x)) (hull c (axial a x y r))
  rw [cols_dim,finrank_span_singleton h.cent.apart.1,← width] at hu
  have := finrank_sup_add_finrank_inf_eq ((byCols (F₃ ∙ x)) ⊔ (hull c (axial a x y r))) (overlap c t v)
  have := h.shared
  exact (Submodule.eq_of_le_of_finrank_le hh (by rw [cols_dim,h.left];omega)).symm

theorem physical (ho : (slot c y (mixed a x y r)) = 1) : (overlap c t v) ≤ (byCols P) :=
  le_sup_right.trans (h.axis_span ho).le

theorem lit_sub : (lit c t P) ⊆ (lit c s P) := fun _ hi =>
  ⟨(h.toSlice.cutSquare.extras_active hi.2).resolve_right (h.split.ge (Or.inl hi.1)),hi.2⟩

omit h [Fintype I] in
theorem not_in (hi : i ∈ (lit c t P)) : c i ∉ (byCols P) := by
  obtain ⟨Z,hZ,hz⟩ := hi.2
  exact fun hc => hz (mem_perp'.mp hZ _ hc)

theorem all_lit (hZ : Z ∈ (perp (byCols P))) (hi : i ∈ t) (hz : i ∈ seen c Z)
    (hj : j ∈ (lit c t P)) : j ∈ seen c Z := by
  have hh : j ∈ cell c (perp (byCols P)) i := by_contra fun hn => by
    have := lit_two (s := t) ⟨hi,Z,hZ,hz⟩ hj hn hi hj.1
    have := h.cent.one_extra h.core
    omega
  exact cell_seen hZ hz hh

theorem separating (ho : (slot c y (mixed a x y r)) = 1) : ∃ Z ∈ (perp (byCols P)), s ∩ seen c Z = (lit c t P) := by
  obtain ⟨i,hi,hi'⟩ := lit_pick (s := t) (Set.Subset.refl _) (h.cent.one_extra h.core).ge
  have hn : c i ∉ (byCols P) ⊔ (hull c v) := by
    intro he
    have hh : c i ∈ ((byCols P) ⊔ (hull c v)) ⊓ (hull c t) := ⟨he,mem_hull c hi⟩
    rw [sup_inf_assoc_of_le _ h.actual] at hh
    exact not_in hi' ((sup_le (le_refl (byCols P)) (h.physical ho)) hh)
  obtain ⟨Z,hZ,hz⟩ : ∃ Z ∈ perp ((byCols P) ⊔ (hull c v)), i ∈ seen c Z := by
    by_contra! hno
    apply hn
    rw [← perp_perp ((byCols P) ⊔ (hull c v))]
    exact mem_perp.mpr fun Y hY => not_ne_iff.mp (hno Y hY)
  have he : Z ∈ (perp (byCols P)) := perp_anti le_sup_left hZ
  refine ⟨Z,he,Set.Subset.antisymm ?_ fun _ hj => ⟨(h.lit_sub hj).1,h.all_lit he hi hz hj⟩⟩
  intro j hj
  have hv := h.split.le (h.toSlice.subset hj.1)
  exact ⟨hv.resolve_right (fun hj' =>
    hj.2 (mem_perp_hull.mp (perp_anti le_sup_right hZ) _ hj')),Z,he,hj.2⟩

omit h [Fintype I] in
theorem seen_right : (seen a (dy y r)) = (axial a y x r) ∪ ((mixed a x y r) ∪ (mixed a x (-y) r)) := by
  rw [← cover_seen,mixed_swap,mixed_neg_swap]

theorem lit_belt (hi : i ∈ (lit c t P)) : i ∈ (belt a x y r) := by
  by_contra he
  rcases h.cent.legs.le ⟨hi.1,he⟩ with hi'|hi'
  · exact not_in hi (h.x_inside (h.cent.leg_inside h.core (mem_hull c hi')))
  exact not_in hi (h.y_inside (h.cent.swap.leg_inside h.core (mem_hull c hi')))

theorem lit_axis (ho : (slot c y (mixed a x y r)) = 1) : (lit c t P) ⊆ (seen a (dy y r)) := by
  have he := (h.second ho).2.2.2.2.2.2.2.2.1
  intro i hi
  by_contra hn
  exact not_in hi (physical_le he (mem_hull c ⟨h.lit_belt hi,hn⟩))

theorem axis_cost (ho : (slot c y (mixed a x y r)) = 1) : width b (seen a (dy y r)) + 2 = (seen a (dy y r)).ncard := by
  have he := (h.formula.gives (Set.Subset.refl (seen a (dy y r)))).right_space
  rw [rPart_dy h.cent.apart.ne] at he
  have hh := read_extra b (byRows (F₃ ∙ r)) (seen a (dy y r))
  rw [inf_eq_right.mpr he,rows_dim,finrank_span_singleton h.cent.first.1] at hh
  have hv := h.cent.piece_x.right
  rw [axial,Set.sdiff_sdiff_cancel_left (Set.subset_union_right (s := (seen a (dy x r))))] at hv
  have := h.cent.equality.1
  have := h.cent.piece_x.size
  have := h.cent.c_rank
  have := h.cent.belt_one h.core
  have := h.second ho
  have := Set.ncard_sdiff_add_ncard_of_subset (show (seen a (dy y r)) ⊆ (belt a x y r) from Set.subset_union_right)
  unfold axial tangent at *
  omega

theorem lit_line (ho : (slot c y (mixed a x y r)) = 1) : readWidth a (perp (hull a u)) (lit c t P) ≤ 2 := by
  obtain ⟨Z,hZ,hz⟩ := h.separating ho
  have hh := h.toSlice.one_relation hZ
  rw [hz] at hh
  have := h.axis_cost ho
  have := width_drop b (h.lit_axis ho)
  omega

theorem lights (ho : (slot c y (mixed a x y r)) = 1) :
    (2 ≤ ((mixed a x y r) ∩ (lit c t P)).ncard ∧ 2 ≤ ((axial a y x r) ∩ (lit c t P)).ncard) ∧ (mixed a x (-y) r) ⊆ (lit c t P) := by
  obtain ⟨_,_,_,_,_,_,_,_,hx,_,hw⟩ := h.second ho
  have hc := (h.second_sizes ho).2.2.1
  obtain ⟨i,hi,hi'⟩ := lit_pick (h.cent.piece_w.sub.trans h.cent.belt_sub) hw.ge
  obtain ⟨Z,hZ,hz⟩ := h.separating ho
  have hz' : seen c Z ∩ (belt a x y r) ⊆ (lit c t P) := by
    intro j hj
    exact ⟨h.cent.belt_sub hj.2,Z,hZ,hj.1⟩
  have hy : ∀ j ∈ (axial a x y r), j ∉ (lit c t P) := fun _ hj hh => not_in hh (physical_le hx (mem_hull c hj))
  have h₀ {m : Set I} (X : M F₃) (hX : X ∈ (byCols P)) (hs : seen a X ⊆ (belt a x y r))
      (hm : seen a X ⊆ (axial a x y r) ∪ m ∪ (mixed a x (-y) r)) (hiX : i ∈ seen a X) :
      2 ≤ (m ∩ (lit c t P)).ncard := by
    let J := (m ∩ (lit c t P)) ∪ ((mixed a x (-y) r) ∩ (lit c t P))
    have hu : seen c Z ∩ seen a X ⊆ J := by
      intro j hj
      have hh := hz' (show j ∈ seen c Z ∩ (belt a x y r) from ⟨hj.1,hs hj.2⟩)
      exact (hm hj.2).imp (fun he => ⟨he.resolve_left (fun h => hy j h hh),hh⟩) (fun he => ⟨he,hh⟩)
    have hh := h.formula.cycle.cycle.inter_relation hu ⟨(hz.ge hi').2,hiX⟩ (perp_cols_mul hZ hX)
    have := h.toSlice.three_lit h.minimal_size h.minimal_lit
      (show J ⊆ (lit c s P) from (Set.union_subset Set.inter_subset_right Set.inter_subset_right).trans h.lit_sub)
      ((read_mono c (perp (byCols P)) ((Set.union_subset Set.inter_subset_right Set.inter_subset_right).trans
        (Set.inter_subset_left : (lit c t P) ⊆ t))).trans (h.cent.one_extra h.core).le) hh
    have := Set.ncard_union_le (m ∩ (lit c t P)) ((mixed a x (-y) r) ∩ (lit c t P))
    have := Set.ncard_mono (Set.inter_subset_left : (mixed a x (-y) r) ∩ (lit c t P) ⊆ (mixed a x (-y) r))
    unfold J at *
    omega
  refine ⟨⟨?_,?_⟩,?_⟩
  · exact h₀ (m := (mixed a x y r)) (dy x r) (dy_cols h.cent.left _) Set.subset_union_left
      (by rw [Set.union_assoc,cover_seen]) (mixed_neg_mem.mp hi).1
  · refine h₀ (m := (axial a y x r)) (dy (x-y) r) (dy_cols (sub_mem h.cent.left h.cent.right) _)
      (seen_sub ?_) off_z.le (off_z.ge (.inr hi))
    rw [dy,sub_vecMulVec]
    exact sub_mem mem_left mem_right
  have he : (mixed a x (-y) r) = {i} := (Set.eq_of_subset_of_ncard_le (Set.singleton_subset_iff.mpr hi)
    (by rw [Set.ncard_singleton,hc])).symm
  rw [he];exact Set.singleton_subset_iff.mpr hi'

theorem right_belongs : (dy y r) ∈ (rectangle P Q) := dy_rect h.cent.right h.main

theorem on_right : (seen a (dy y r)) ⊆ s := (seen_active a h.right_belongs).trans h.scope.le

theorem q_only (hY : Y ∈ (tangent r)) (hp : Y ∈ tangent p) : Y ∈ (byCols (normal Q)) := by
  rw [← perp_rows,← h.pair,rows_sup]
  apply mem_perp.mpr
  intro X hx
  obtain ⟨A,hA,B,hB,rfl⟩ := mem_sup.mp hx
  rw [Matrix.mul_add,trace_add,mem_perp.mp hY _ hA,mem_perp.mp hp _ hB,zero_add]

theorem marked_piece (hm : Piece b c r (belt a x y r) m) (hs : m = (seen a (dy y r)) \ seen a X)
    (hx : X ∈ (rectangle P Q)) (hl : localSpace b t r m ≤ tangent p)
    (hw : width c m = 2) (hn : m.ncard ≤ 3) (hh : 2 ≤ (m ∩ (lit c t P)).ncard)
    (hD : D ∈ (rectangle P Q)) (hd : D ∈ perp (hull a (lit c t P))) :
    D ∈ perp (hull a m) := by
  by_cases hv : m.ncard ≤ 2
  · have he := Set.eq_of_subset_of_ncard_le (Set.inter_subset_left : m ∩ (lit c t P) ⊆ m) (hv.trans hh)
    exact perp_anti (hull_mono a (he.ge.trans Set.inter_subset_right)) hd
  have hr := hm.size
  obtain ⟨Y,hY,hy⟩ := nonzero_of_dim (A := localSpace b t r m)
    (by rw [h.cent.piece_rank hm];omega)
  obtain ⟨i,hi,hi'⟩ : ∃ i ∈ m, i ∈ seen b Y := by
    by_contra! hno
    apply hy
    refine h.cent.unused (mem_perp_hull.mpr ?_)
    intro i hi
    by_cases hm : i ∈ m
    · exact not_ne_iff.mp (hno i hm)
    exact mem_perp_hull.mp hY.2 _ ⟨hi,hm⟩
  have hi₀ := hs.le hi
  have his := h.on_right hi₀.1
  have he : (group a P Q i) ⊆ m := by
    intro j hj
    refine hs.ge ⟨cell_seen h.right_belongs hi₀.1 hj,fun hX => ?_⟩
    exact hi₀.2 (cell_seen hx hX ((cell_eq hj).le (in_cell (h.scope.ge his))))
  have hb : 1 ≤ (weight a b P Q i) := by
    by_contra! hsmall
    exact (read_zero _ _ _).mp (Nat.lt_one_iff.mp hsmall) (in_cell (h.scope.ge his))
      ⟨Y,h.q_only hY.1 (hl hY),hi'⟩
  have hc : (group a P Q i) = m := Set.eq_of_subset_of_ncard_le he (by
    have := h.toSlice.sizes h.minimal_size his hb
    omega)
  obtain ⟨k,hk,hk'⟩ := Set.nonempty_of_ncard_ne_zero (show (m ∩ (lit c t P)).ncard ≠ 0 by omega)
  refine mem_perp_hull.mpr fun j hj => not_ne_iff.mp fun hj' => ?_
  have hkj := cell_eq (show j ∈ (cell a (rectangle P Q) i) from hc.ge hj)
  exact (cell_seen hD hj' (hkj.le (hc.ge hk))) (mem_perp_hull.mp hd _ hk')

theorem extend_right (ho : (slot c y (mixed a x y r)) = 1) (hD : D ∈ (rectangle P Q)) (hd : D ∈ perp (hull a (lit c t P))) :
    D ∈ perp (hull a (seen a (dy y r))) := by
  have hv := h.second ho
  have hh := h.lights ho
  have hy' := h.marked_piece h.cent.piece_y (axial_seen _ _ _ _) (dy_rect h.cent.left h.main)
    h.cent.swap.axis_tangent hv.2.2.2.1 (by
      have := h.cent.swap.x_rank
      have := h.cent.piece_y.size
      have := h.cent.k_eq
      have := h.positive
      omega) hh.1.2 hD hd
  have he : (mixed a x y r) = (seen a (dy y r)) \ seen a (dy (x-y) r) := by
    refine Set.Subset.antisymm (fun i hi => ⟨?_,hi.2⟩) (fun _ hi => ⟨.inr hi.1,hi.2⟩)
    exact seen_right.ge (Or.inr (Or.inl hi))
  have hz := h.marked_piece h.cent.piece_z he (dy_rect (sub_mem h.cent.left h.cent.right) h.main)
    (h.cent.slot_zero hv.1) hv.2.2.2.2.2.1 (by
      have := h.cent.z_rank
      have := h.cent.piece_z.size
      omega) hh.1.1 hD hd
  rw [seen_right]
  refine mem_perp_hull.mpr fun i hi => ?_
  rcases hi with hi|hi|hi
  · exact mem_perp_hull.mp hy' _ hi
  · exact mem_perp_hull.mp hz _ hi
  exact mem_perp_hull.mp hd _ (hh.2 hi)

theorem left_belongs : (dy x r) ∈ (rectangle P Q) := dy_rect h.cent.left h.main

theorem side_belongs : (dy x p) ∈ (rectangle P Q) := dy_rect h.cent.left h.edge

theorem final_belongs : (dy y p) ∈ (rectangle P Q) := dy_rect h.cent.right h.edge

theorem center_in : center x y r ≤ (rectangle P Q) :=
  sup_le ((span_singleton_le_iff_mem _ _).mpr h.left_belongs)
    ((span_singleton_le_iff_mem _ _).mpr h.right_belongs)

theorem independent (ho : (slot c y (mixed a x y r)) = 1) (hX : X ∈ center x y r) (hx : X ∈ perp (hull a (lit c t P))) :
    X = 0 := by
  obtain ⟨α,β,rfl⟩ := (horizontal h.cent.apart h.cent.first.1).expand h.cent.mid_dim
    mem_left mem_right hX
  have hh := h.extend_right ho (h.center_in hX) hx
  obtain ⟨i,hi⟩ := Set.nonempty_of_ncard_ne_zero (show (axial a y x r).ncard ≠ 0 from by
    have := width_le c (axial a y x r)
    have := h.second ho
    omega)
  obtain ⟨j,hj⟩ := Set.nonempty_of_ncard_ne_zero (show (mixed a x y r).ncard ≠ 0 from by
    have := width_le c (mixed a x y r)
    have := h.second ho
    omega)
  have he := (axial_seen _ _ _ _).le hi
  have hv := mem_perp_hull.mp hh _ he.1
  rw [Matrix.mul_add,trace_add,Matrix.mul_smul,Matrix.mul_smul,trace_smul,trace_smul,
    not_ne_iff.mp he.2,smul_zero,zero_add,smul_eq_mul] at hv
  have hb := (mul_eq_zero.mp hv).resolve_right he.1
  have hg := mem_perp_hull.mp hh _ (seen_right.ge (Or.inr (Or.inl hj)))
  rw [hb,zero_smul,add_zero,Matrix.mul_smul,trace_smul,smul_eq_mul] at hg
  rw [(mul_eq_zero.mp hg).resolve_right (mixed_mem.mp hj).1,hb,zero_smul,zero_smul,zero_add]

theorem fit (ho : (slot c y (mixed a x y r)) = 1) (hX : X ∈ (rectangle P Q)) :
    ∃ α β : F₃, X - (α • (dy x r) + β • (dy y r)) ∈ perp (hull a (seen a (dy y r))) := by
  have hh : center x y r ⊓ perp (hull a (lit c t P)) = ⊥ :=
    (Submodule.eq_bot_iff _).mpr fun _ hh => h.independent ho hh.1 hh.2
  have ht := read_sum a (center x y r) (lit c t P)
  rw [hh,finrank_bot,h.cent.mid_dim,add_zero] at ht
  have hr : (center x y r).map (words a (lit c t P)) = (perp (hull a u)).map (words a (lit c t P)) :=
    Submodule.eq_of_le_of_finrank_le (map_mono (h.center_in.trans h.incl))
      ((h.lit_line ho).trans ht.ge)
  obtain ⟨Y,hY,he⟩ := show words a (lit c t P) X ∈ (center x y r).map (words a (lit c t P)) from
    hr.ge ⟨X,h.incl hX,rfl⟩
  obtain ⟨α,β,rfl⟩ := (horizontal h.cent.apart h.cent.first.1).expand h.cent.mid_dim
    mem_left mem_right hY
  refine ⟨α,β,h.extend_right ho (sub_mem hX (h.center_in hY)) (mem_perp_hull.mpr ?_)⟩
  intro i hi
  rw [Matrix.mul_sub,trace_sub,sub_eq_zero]
  exact (congrFun he ⟨i,hi⟩).symm

theorem fitted (ho : (slot c y (mixed a x y r)) = 1) :
    ∃ γ : F₃, dy x (p - γ • r) ∈ perp (hull a (seen a (dy y r))) := by
  obtain ⟨α,β,he⟩ := h.fit ho h.side_belongs
  obtain ⟨i,hi⟩ := Set.nonempty_of_ncard_ne_zero (show (axial a y x r).ncard ≠ 0 from by
    have := width_le c (axial a y x r)
    have := h.second ho
    omega)
  have hv := (axial_seen _ _ _ _).le hi
  have hh := mem_perp_hull.mp he _ hv.1
  have hu : i ∉ (seen a (dy x p)) := fun hn => h.cent.axis_off hi (h.cent.outer_active.ge (.inr hn))
  rw [Matrix.mul_sub,trace_sub,Matrix.mul_add,trace_add,Matrix.mul_smul,Matrix.mul_smul,
    trace_smul,trace_smul,not_ne_iff.mp hv.2,not_ne_iff.mp hu,smul_zero,zero_add,zero_sub,
    neg_eq_zero,smul_eq_mul] at hh
  rw [(mul_eq_zero.mp hh).resolve_right hv.1,zero_smul,add_zero] at he
  refine ⟨α,?_⟩
  unfold dy
  rw [vecMulVec_sub,vecMulVec_smul]
  exact he

theorem shear (γ : F₃) : Gap a b c u s t v P Q S x y r (p - γ • r) q := by
  have he : p - γ • r ∈ Q := sub_mem h.edge (smul_mem _ _ h.main)
  have hc : Central a b c t P S x y r (p - γ • r) q := by
    refine ⟨h.cent.toFour,⟨h.cent.left,h.cent.right,h.cent.apart,h.cent.first.shear γ,?_⟩,
      h.cent.one,h.cent.two,?_,h.cent.other⟩
    · rw [(h.cent.first.shear γ).basis h.right h.main he,← h.pair]
      exact h.cent.last
    unfold dy
    rw [vecMulVec_sub,vecMulVec_smul]
    exact sub_mem h.cent.side (smul_mem _ γ h.cent.one)
  exact ⟨h.toSlice,h.minimal_size,h.minimal_lit,hc,h.subspace,h.main,he,h.core,h.complement,
    h.relation,h.split,h.apart,h.outside⟩

structure Trim (a b c : I → M F₃) (u s t v : Set I) (P Q : Lines F₃) (S : Family F₃)
    (x y r p q z : V F₃) : Prop extends Gap a b c u s t v P Q S x y r p q where
  joined : (slot c y (mixed a x y r)) = 1
  hidden : (dy x p) ∈ perp (hull a (seen a (dy y r)))
  point : z ∈ P
  hidden' : (dy y p - dy z r) ∈ perp (hull a (seen a (dy y r)))

theorem trimmed (ho : (slot c y (mixed a x y r)) = 1) : ∃ d z, Trim a b c u s t v P Q S x y r d q z := by
  obtain ⟨γ,hg⟩ := h.fitted ho
  have h' := h.shear γ
  obtain ⟨α,β,he⟩ := h'.fit ho h'.final_belongs
  refine ⟨_,α • x + β • y,h',ho,hg,add_mem (smul_mem _ _ h.cent.left)
    (smul_mem _ _ h.cent.right),?_⟩
  unfold dy
  rw [add_vecMulVec,smul_vecMulVec,smul_vecMulVec]
  exact he

end Gap

namespace Gap.Trim

open Central Ray

variable {S T U : Family F₃} {r d e f g : V F₃} {m n o : Set I}
    {α β γ δ : F₃} (h : Trim a b c u s t v P Q S x y r p q z)
include h

theorem left_sub : (axial a x y r ∪ leg a x r p) ⊆ t :=
  Set.union_subset (h.cent.piece_x.sub.trans h.cent.belt_sub) h.cent.leg_sub

theorem side : (seen a (dy x p)) ⊆ (axial a x y r ∪ leg a x r p) := by
  intro i hi
  by_cases he : i ∈ (seen a (dy x r))
  · exact Or.inl ⟨Or.inl he,fun hv => hi (mem_perp_hull.mp h.hidden _ hv)⟩
  exact Or.inr ⟨hi,he⟩

theorem independent : width b (axial a x y r ∪ leg a x r p) = (axial a x y r ∪ leg a x r p).ncard := by
  have he : localSpace b t r (leg a x r p) ⊓ perp (hull b (leg a x r p)) = ⊥ := by
    refine (Submodule.eq_bot_iff _).mpr ?_
    intro Y hY
    apply h.cent.unused
    refine mem_perp_hull.mpr fun i hi => ?_
    by_cases hh : i ∈ (leg a x r p)
    · exact mem_perp_hull.mp hY.2 _ hh
    exact mem_perp_hull.mp hY.1.2 _ ⟨hi,hh⟩
  have hd : (axial a x y r) ⊆ t \ (leg a x r p) :=
    fun _ hi => ⟨h.cent.belt_sub hi.1,Set.disjoint_right.mp h.cent.leg_belt hi.1⟩
  have hh := read_sum b (localSpace b t r (leg a x r p)) (leg a x r p)
  rw [he,finrank_bot,h.cent.leg_rank] at hh
  have hu := read_subspace b (leg a x r p)
    (show localSpace b t r (leg a x r p) ≤ perp (hull b (axial a x y r)) from inf_le_right.trans (perp_anti (hull_mono b hd)))
  have hv := read_extra b (hull b (axial a x y r)) (leg a x r p)
  have hf := finrank_sup_add_finrank_inf_eq (hull b (axial a x y r)) (hull b (leg a x r p))
  rw [← hull_union_eq,inf_comm,← width,← width,← width] at hf
  have := h.cent.leg_width h.core
  have := h.cent.free_x h.core
  rw [Set.ncard_union_eq (h.cent.leg_belt.symm.mono_left h.cent.piece_x.sub)]
  omega

theorem select (hi : i ∈ (axial a x y r ∪ leg a x r p)) : ∃ Y, i ∈ seen b Y ∧ seen b Y ∩ (axial a x y r ∪ leg a x r p) ⊆ {i} := by
  apply unit_input b
  rw [h.independent]
  exact (width_le _ _).trans_lt (by
    rw [Set.ncard_sdiff_singleton_of_mem hi]
    have := (Set.ncard_pos (Set.toFinite _)).mpr (Set.nonempty_of_mem hi)
    omega)

theorem side_pure : hull c (seen a (dy x p)) ≤ (byCols (F₃ ∙ x)) := by
  refine hull_le.mpr fun i hi => ?_
  obtain ⟨Y,hy,hY⟩ := h.select (h.side hi)
  have he := Formula.single_test h.formula (show (seen a (dy x p)) ∩ seen b Y ⊆ {i} from
    fun _ hj => hY ⟨hj.2,h.side hj.1⟩)
  apply (Submodule.smul_mem_iff _ (mul_ne_zero hi hy)).mp
  rw [← he,dy,vecMulVec_mul]
  exact dy_cols (mem_span_singleton_self _) _

theorem atom : (seen a (dy x p)).ncard = 3 := by
  have hh := h.formula.weight (dy x p)
  rw [dy_rank h.cent.apart.1 h.cent.first.ne] at hh
  exact Nat.le_antisymm (Residual.col_cap h.formula.cycle.cycle h.count
    (finrank_span_singleton h.cent.apart.1) h.side_pure) hh

theorem atom_row : hull b (seen a (dy x p)) = (byRows (F₃ ∙ p)) := by
  have hh : wt a (dy x p) = 3 * (dy x p).rank := by rw [dy_rank h.cent.apart.1 h.cent.first.ne];exact h.atom
  rw [h.formula.right_at_min hh,rPart_dy h.cent.apart.1]

theorem atom_cols : hull c (seen a (dy x p)) = (byCols (F₃ ∙ x)) := by
  have hh : wt a (dy x p) = 3 * (dy x p).rank := by rw [dy_rank h.cent.apart.1 h.cent.first.ne];exact h.atom
  rw [h.formula.left_at_min hh,cPart_dy h.cent.first.ne]

theorem left_physical : (hull c (axial a x y r)) ≤ (byCols P) :=
  physical_le (h.toGap.second h.joined).2.2.2.2.2.2.2.2.1

theorem residual_count : (axial a x y r \ seen a (dy x p)).ncard = 2 := by
  have hh := h.toGap.second_sizes h.joined
  have hn := Set.ncard_sdiff_add_ncard_of_subset h.side
  have he : (axial a x y r ∪ leg a x r p) \ (seen a (dy x p)) = (axial a x y r \ seen a (dy x p)) := by
    exact Set.Subset.antisymm
      (fun _ hi => ⟨hi.1.resolve_right (fun he => hi.2 he.1),hi.2⟩)
      fun _ hi => ⟨Or.inl hi.1,hi.2⟩
  rw [he,Set.ncard_union_eq (h.cent.leg_belt.symm.mono_left h.cent.piece_x.sub)] at hn
  have := h.atom
  omega

theorem miss_row (hy : p ᵥ* Y = 0) : ∀ i ∈ (seen a (dy x p)), i ∉ seen b Y := by
  have he := tangent_iff.mpr hy
  rw [tangent,← h.atom_row] at he
  exact fun _ hi hh => hh (mem_perp_hull.mp he _ hi)

theorem remaining_span : hull c (axial a x y r \ seen a (dy x p)) = (hull c (axial a x y r)) := by
  let L := hull c (axial a x y r \ seen a (dy x p)) ⊔ hull c ((belt a x y r) \ (axial a x y r))
  have he : (byCols (F₃ ∙ x)) ≤ L := by
    refine cols_ray.mpr fun d => ?_
    obtain ⟨e,hr,hp⟩ := h.cent.first.dual_first
    have hu := h.miss_row (Y := dy e d) (by rw [dy,vecMul_vecMulVec,hp,zero_smul])
    have hv := h.formula.inter_product (Set.Subset.refl (seen a (dy x r))) (Set.Subset.refl (seen b (dy e d)))
    unfold dy at hv
    rw [vecMulVec_mul_vecMulVec,hr,one_smul] at hv
    unfold L
    rw [← hull_union_eq]
    refine hull_mono c ?_ hv
    intro i hi
    by_cases hn : i ∈ (seen a (dy y r))
    · exact .inr ⟨.inl hi.1,fun h => h.2 hn⟩
    exact .inl ⟨⟨.inl hi.1,hn⟩,fun ht => hu i ht hi.2⟩
  have hf : (byCols (F₃ ∙ y)) ≤ L := by
    refine cols_ray.mpr fun d => mem_sup_right ?_
    have hh := h.cent.swap.away_y d
    rwa [belt_swap] at hh
  have hl := h.toGap.origin.ge.trans (sup_le he hf)
  refine le_antisymm (hull_mono c Set.sdiff_subset) fun X hX => ?_
  obtain ⟨A,hA,B,hB,hAB⟩ := mem_sup.mp (hl (h.left_physical hX))
  have hb : B ∈ (hull c (axial a x y r)) := by
    rw [eq_sub_of_add_eq' hAB]
    exact sub_mem hX (hull_mono c Set.sdiff_subset hA)
  rw [Submodule.disjoint_def.mp h.cent.piece_x.disjoint _ hb hB,add_zero] at hAB
  exact hAB ▸ hA

theorem leg_free : Disjoint (hull c (leg a x r p)) (hull c (axial a x y r)) := by
  obtain ⟨i,hi,hi'⟩ : ∃ i ∈ (seen a (dy x p)), i ∈ (axial a x y r) := by
    by_contra! hno
    have hh : (seen a (dy x p)) ⊆ (leg a x r p) := fun _ hi => (h.side hi).resolve_left (hno _ hi)
    have := Set.ncard_mono hh
    have := h.atom
    have := h.toGap.second_sizes h.joined
    omega
  have hi'' := h.toSlice.c_ne h.minimal_size (h.scope.le ⟨_,h.toGap.side_belongs,hi⟩)
  have hv : F₃ ∙ c i = sectionAt (hull c (axial a x y r)) x := Submodule.eq_of_le_of_finrank_eq
    ((span_singleton_le_iff_mem _ _).mpr ⟨mem_hull c hi',h.side_pure (mem_hull c hi)⟩)
    (by rw [finrank_span_singleton hi'',fiber_dim _ h.cent.apart.1];exact h.toGap.positive.symm)
  have hd : (leg a x r p) ∪ {i} = (seen a (dy x p)) := Set.eq_of_subset_of_ncard_le
    (Set.union_subset (fun _ hj => hj.1) (Set.singleton_subset_iff.mpr hi))
    (by
      have hh := h.toGap.second_sizes h.joined
      rw [Set.ncard_union_eq (Set.disjoint_singleton_right.mpr
        (fun hh => hh.2 ((axial_seen _ _ _ _).le hi').1)),Set.ncard_singleton,h.atom,hh.2.1])
  have ht := finrank_sup_add_finrank_inf_eq (hull c (leg a x r p)) (hull c {i})
  rw [← hull_union_eq,hd,h.atom_cols,cols_dim,finrank_span_singleton h.cent.apart.1,
    ← width,← width] at ht
  have he : (hull c (leg a x r p)) ⊓ hull c {i} = ⊥ := Submodule.finrank_eq_zero.mp (by
    have := width_le c (leg a x r p)
    have hh := h.toGap.second_sizes h.joined
    have hu := width_le c {i}
    rw [Set.ncard_singleton] at hu
    omega)
  refine Submodule.disjoint_def.mpr fun X hx hy => ?_
  have hX : X ∈ F₃ ∙ c i := hv.ge ⟨hy,h.cent.leg_inside h.core hx⟩
  exact (show X ∈ (⊥ : Family F₃) from he.le ⟨hx,
    ((span_singleton_le_iff_mem _ _).mpr (mem_hull c (Set.mem_singleton i))) hX⟩)

theorem meets : (dy y p - dy z r) ∈ (rectangle P Q) := sub_mem h.toGap.final_belongs (dy_rect h.point h.main)

theorem second_misses (hi : i ∈ (seen a (dy y p - dy z r))) : i ∉ (seen a (dy y r)) :=
  fun he => hi (mem_perp_hull.mp h.hidden' _ he)

theorem off (hi : i ∈ t) (hx : i ∈ (seen a (dy y p - dy z r))) (hn : i ∉ (axial a x y r ∪ leg a x r p)) : c i ∈ (overlap c t v) := by
  have hh : i ∉ (belt a x y r) := fun he => hn (.inl ⟨he,h.second_misses hx⟩)
  have he := (h.cent.legs.le ⟨hi,hh⟩).resolve_left (fun hm => hn (.inr hm))
  exact h.toGap.second_output he (h.scope.le ⟨_,h.meets,hx⟩)

theorem target (hl : (overlap c t v) ≤ T) (he : ∀ i ∈ (axial a x y r ∪ leg a x r p), i ∈ (seen a (dy y p - dy z r)) → i ∈ seen b Y → c i ∈ T) :
    (dy y p - dy z r) * Y ∈ T := by
  have hv := h.toGap.route (Y := Y) (h.incl h.meets) Set.inter_subset_right
    (Set.Subset.refl _)
  have hh : hull c ((seen a (dy y p - dy z r)) ∩ seen b Y ∩ t) ≤ T := by
    refine hull_le.mpr fun i hi => ?_
    by_cases hn : i ∈ (axial a x y r ∪ leg a x r p)
    · exact he _ hn hi.1.1 hi.1.2
    exact hl (h.off hi.2 hi.1.1 hn)
  exact sup_le hh hl hv

theorem isolate (hi : i ∈ (axial a x y r ∪ leg a x r p)) (hY : seen b Y ∩ (axial a x y r ∪ leg a x r p) ⊆ {i}) :
    (dy y p - dy z r) * Y - ((trace (a i * (dy y p - dy z r))) * (trace (b i * Y))) • c i ∈ (overlap c t v) := by
  have hf := h.incl h.meets
  refine ⟨?_,sub_mem (h.toGap.actual (cols_sends h.block hf _))
    (smul_mem _ _ (mem_hull c (h.left_sub hi)))⟩
  rw [(h.formula.gives (h.toGap.cover hf)).out]
  refine without_term (fun j => (trace (a j * (dy y p - dy z r)) * trace (b j * Y)) • c j) _
    (Or.inl (h.left_sub hi)) fun j hj' hne => ?_
  rcases hj' with hj|hj
  · by_cases hh : j ∈ (seen a (dy y p - dy z r))
    · by_cases he : j ∈ seen b Y
      · exact smul_mem _ _ (h.off hj hh (fun hv => hne (hY ⟨he,hv⟩))).1
      rw [not_ne_iff.mp he,mul_zero,zero_smul];exact zero_mem _
    rw [not_ne_iff.mp hh,zero_mul,zero_smul];exact zero_mem _
  exact smul_mem _ _ (mem_hull c hj)

theorem ruling : (byCols (F₃ ∙ z)) ≤ (hull c (axial a x y r) ⊔ overlap c t v : Family F₃) := by
  refine cols_ray.mpr fun d => ?_
  obtain ⟨e,hr,hp⟩ := h.cent.first.dual_first
  have he : p ᵥ* dy e d = 0 := by rw [dy,vecMul_vecMulVec,hp,zero_smul]
  have hv : (dy y p - dy z r) * dy e d ∈ (hull c (axial a x y r) ⊔ overlap c t v : Family F₃) := by
    refine h.target le_sup_right fun i hi _ hy => mem_sup_left (mem_hull c ?_)
    exact hi.resolve_right (fun hh => h.miss_row he i hh.1 hy)
  unfold dy at hv
  rw [Matrix.sub_mul,vecMulVec_mul_vecMulVec,vecMulVec_mul_vecMulVec,hr,hp,one_smul,
    zero_smul,vecMulVec_zero,zero_sub] at hv
  exact neg_mem_iff.mp hv

theorem isolate_nonatom (hi : i ∈ (axial a x y r \ seen a (dy x p))) (hz : i ∈ (seen a (dy y p - dy z r))) : c i ∈ (byCols (F₃ ∙ z)) ⊔ (overlap c t v) := by
  obtain ⟨Y,hy,hY⟩ := h.select (Or.inl hi.1)
  have hp : p ᵥ* Y = 0 := tangent_iff.mp (by
    rw [tangent,← h.atom_row]
    exact mem_perp_hull.mpr fun j hj => not_ne_iff.mp fun hj' =>
      hi.2 ((show j = i from hY ⟨hj',h.side hj⟩) ▸ hj))
  have hh : (dy y p - dy z r) * Y ∈ (byCols (F₃ ∙ z)) := by
    unfold dy
    rw [Matrix.sub_mul,vecMulVec_mul,vecMulVec_mul,hp,vecMulVec_zero,zero_sub]
    exact neg_mem (dy_cols (mem_span_singleton_self _) _)
  apply (Submodule.smul_mem_iff _ (mul_ne_zero hz hy)).mp
  have hu := h.isolate (Or.inl hi.1) hY
  simpa using sub_mem (mem_sup_left hh : (dy y p - dy z r) * Y ∈ (byCols (F₃ ∙ z)) ⊔ (overlap c t v)) (mem_sup_right hu)

theorem apart_z : Apart F₃ x z := by
  refine ⟨h.cent.apart.1,fun hz => h.toGap.too_small h.toGap.disjoint_xy ?_⟩
  have hl := cols_sub ((span_singleton_le_iff_mem _ _).mpr hz)
  refine cols_ray.mpr fun d => ?_
  obtain ⟨e,hp,hr⟩ := h.cent.first.symm.dual_first
  have hv : (dy y p - dy z r) * dy e d ∈ (byCols (F₃ ∙ x)) ⊔ (overlap c t v) := by
    refine h.target le_sup_right fun i hi he _ => ?_
    by_cases hn : i ∈ (seen a (dy x p))
    · exact mem_sup_left (h.side_pure (mem_hull c hn))
    have hh := h.isolate_nonatom ⟨hi.resolve_right (fun hh => hn hh.1),hn⟩ he
    exact sup_le_sup_right hl _ hh
  unfold dy at hv
  rw [Matrix.sub_mul,vecMulVec_mul_vecMulVec,vecMulVec_mul_vecMulVec,hp,hr,one_smul,
    zero_smul,vecMulVec_zero,sub_zero] at hv
  exact hv

theorem locked : (byCols (F₃ ∙ x)) ⊓ (hull c (axial a x y r) ⊔ overlap c t v : Family F₃) ≤ (hull c (axial a x y r)) := by
  have hh : Disjoint (byCols (F₃ ∙ x)) (byCols (F₃ ∙ z)) := by
    refine Submodule.disjoint_def.mpr ?_
    intro X hx hz
    ext i j
    exact congrFun (h.apart_z.both (hx j) (hz j)) i
  have he : (byCols (F₃ ∙ x)) ⊓ (hull c (axial a x y r) ⊔ overlap c t v : Family F₃) ⊓ (byCols (F₃ ∙ z)) = ⊥ := disjoint_iff.mp (hh.mono_left inf_le_left)
  have ht := finrank_sup_add_finrank_inf_eq ((byCols (F₃ ∙ x)) ⊓ (hull c (axial a x y r) ⊔ overlap c t v : Family F₃)) (byCols (F₃ ∙ z))
  rw [he,finrank_bot,cols_dim,finrank_span_singleton h.apart_z.ne] at ht
  have hu := finrank_mono (sup_le (show (byCols (F₃ ∙ x)) ⊓ (hull c (axial a x y r) ⊔ overlap c t v : Family F₃) ≤ (hull c (axial a x y r) ⊔ overlap c t v : Family F₃) from inf_le_right) h.ruling)
  have hv := finrank_sup_add_finrank_inf_eq (hull c (axial a x y r)) (overlap c t v)
  rw [← width] at hv
  have := h.toGap.shared
  have := h.toGap.second h.joined
  have hk := (fiber_dim (hull c (axial a x y r)) h.cent.apart.1).trans h.toGap.positive
  have hm : sectionAt (hull c (axial a x y r)) x ≤ (byCols (F₃ ∙ x)) ⊓ (hull c (axial a x y r) ⊔ overlap c t v : Family F₃) :=
    le_inf inf_le_right (inf_le_left.trans le_sup_left)
  exact (Submodule.eq_of_le_of_finrank_le hm (by omega)).ge.trans inf_le_left

theorem transverse (hd : d ∈ P) (hdz : d ∉ (F₃ ∙ z)) (he : dy d e ∈ (hull c (axial a x y r) ⊔ overlap c t v : Family F₃)) :
    dy x e ∈ (hull c (axial a x y r)) := by
  have ha : Apart F₃ z d := ⟨h.apart_z.ne,hdz⟩
  obtain ⟨α,β,hx⟩ := ha.expand h.left h.point hd h.cent.left
  refine h.locked ⟨dy_cols (mem_span_singleton_self _) _,?_⟩
  have hg : dy (α • z + β • d) e ∈ (hull c (axial a x y r) ⊔ overlap c t v : Family F₃) := by
    unfold dy
    rw [add_vecMulVec,smul_vecMulVec,smul_vecMulVec]
    exact add_mem (smul_mem _ _ (h.ruling (dy_cols (mem_span_singleton_self _) e))) (smul_mem _ _ he)
  rw [← hx] at hg
  exact hg

theorem direction : x - y ∈ (F₃ ∙ z) := by
  obtain ⟨d,hd,hd'⟩ := nonzero_of_dim (A := fiber (hull c (mixed a x y r)) y) h.joined.ge
  by_contra hn
  have hv := h.transverse (sub_mem h.cent.left h.cent.right) hn
    (mem_sup_left (h.cent.diagonal_z (v := d) hd))
  have hg := h.cent.swap.along_x hv
  have hh : Disjoint (axial a y x r) (mixed a x y r) := (apart_zw.mono_left Set.subset_union_right).mono_right Set.subset_union_left
  exact dy_ne h.cent.apart.ne hd'
    (Submodule.disjoint_def.mp (h.cent.piece_y.away h.cent.piece_z.sub hh) _ hg hd)

theorem left_lock (hY : Y ∈ localSpace b t r (leg a x r p)) : dy (x-y) p * Y ∈ (overlap c t v) := by
  have he := h.cent.supported hY
  have hv : (dy y p) * Y ∈ (hull c (leg a x r p)) ⊔ (overlap c t v) := by
    rw [dy,vecMulVec_mul]
    exact h.toGap.local_output h.cent.leg_sub hY
  have hu : dy (x-y) p * Y ∈ (hull c (leg a x r p)) ⊔ (overlap c t v) := by
    rw [dy,sub_vecMulVec,Matrix.sub_mul]
    exact sub_mem (mem_sup_left he) hv
  obtain ⟨A,hA,B,hB,hAB⟩ := mem_sup.mp hu
  have hh : dy (x-y) p * Y ∈ (hull c (axial a x y r) ⊔ overlap c t v : Family F₃) := by
    rw [dy,vecMulVec_mul]
    exact h.ruling (dy_cols h.direction _)
  have ht : A ∈ (hull c (axial a x y r) ⊔ overlap c t v : Family F₃) := by
    rw [eq_sub_of_add_eq hAB]
    exact sub_mem hh (mem_sup_right hB)
  have h₀ := Submodule.disjoint_def.mp h.leg_free _ hA
    (h.locked ⟨h.cent.leg_inside h.core hA,ht⟩)
  rw [h₀,zero_add] at hAB
  exact hAB ▸ hB

theorem shared_direction : (overlap c t v) ≤ (byCols (F₃ ∙ z)) := by
  let f := LinearMap.mulLeft F₃ (dy (x-y) p)
  let L := localSpace b t r (leg a x r p)
  have he : L ⊓ f.ker = ⊥ := by
    refine (Submodule.eq_bot_iff _).mpr ?_
    intro Y hY
    have hh : dy (x-y) p * Y = 0 := hY.2
    rw [dy,vecMulVec_mul] at hh
    exact h.cent.row_zero (tangent_iff.mp hY.1.1)
      (by_contra fun hn => dy_ne h.cent.apart.vertex_minus.ne hn hh)
      (tangent_iff.mp (h.cent.leg_tangent hY.1))
  have hl : L.map f ≤ (overlap c t v) := by
    rintro _ ⟨Y,hY,rfl⟩
    exact h.left_lock hY
  have hh := dim_map f L
  rw [he,finrank_bot,add_zero] at hh
  have hg : finrank F₃ L = 2 := h.cent.leg_rank.trans
    ((h.cent.leg_width h.core).trans (h.toGap.second_sizes h.joined).2.1)
  apply (Submodule.eq_of_le_of_finrank_le hl (h.toGap.shared.trans (hh.trans hg).ge)).ge.trans
  rintro _ ⟨Y,hY,rfl⟩
  change dy (x-y) p * Y ∈ _
  rw [dy,vecMulVec_mul]
  exact dy_cols h.direction _

theorem apart_y : Apart F₃ z y := by
  refine ⟨h.apart_z.ne,fun hh => h.apart_z.symm.2 ?_⟩
  simpa using add_mem h.direction hh

theorem avoids_second (hi : i ∈ (leg a y r q)) : i ∉ (seen a (dy y p - dy z r)) := by
  intro hi'
  have hs := h.scope.le (seen_active a h.meets hi')
  have hy := h.cent.swap.leg_inside h.core (mem_hull c hi)
  have hz := h.shared_direction (h.toGap.second_output hi hs)
  apply h.toSlice.c_ne h.minimal_size hs
  ext j k
  exact congrFun (h.apart_y.both (hz k) (hy k)) j

theorem direction_product (Y : M F₃) : ((dy y p - dy z r) - (dy x p)) * Y ∈ (byCols (F₃ ∙ z)) := by
  have hh : y - x ∈ (F₃ ∙ z) := by rw [← neg_sub];exact neg_mem h.direction
  rw [show (dy y p - dy z r) - (dy x p) = dy (y-x) p - dy z r by
    unfold dy;rw [sub_vecMulVec];abel]
  rw [Matrix.sub_mul,dy,dy,vecMulVec_mul,vecMulVec_mul]
  exact sub_mem (dy_cols hh _) (dy_cols (mem_span_singleton_self _) _)

theorem avoids_first (hi : i ∈ (seen a (dy x p))) : i ∉ seen a ((dy y p - dy z r) - (dy x p)) := by
  obtain ⟨Y,hy,hY⟩ := h.select (h.side hi)
  have hs := Formula.single_test h.formula (show (seen a (dy x p)) ∩ seen b Y ⊆ {i} from
    fun _ hj => hY ⟨hj.2,h.side hj.1⟩)
  have hv := h.direction_product Y
  rw [Matrix.sub_mul,hs] at hv
  have he := sub_mem hv (h.shared_direction (h.isolate (h.side hi) hY))
  rw [sub_sub_sub_cancel_left,← sub_smul,← sub_mul] at he
  intro hn
  change trace (a i * ((dy y p - dy z r) - (dy x p))) ≠ 0 at hn
  rw [Matrix.mul_sub,trace_sub] at hn
  have hz := (Submodule.smul_mem_iff _ (mul_ne_zero hn hy)).mp he
  have hx := h.side_pure (mem_hull c hi)
  apply h.toSlice.c_ne h.minimal_size (h.scope.le (seen_active a h.toGap.side_belongs hi))
  ext j k
  exact congrFun (h.apart_z.both (hx k) (hz k)) j

theorem short : ((axial a x y r \ seen a (dy x p)) ∩ (seen a (dy y p - dy z r))).ncard ≤ 1 := by
  by_contra! hsmall
  have he : (axial a x y r \ seen a (dy x p)) ∩ (seen a (dy y p - dy z r)) = (axial a x y r \ seen a (dy x p)) := Set.eq_of_subset_of_ncard_le Set.inter_subset_left
    (by rw [h.residual_count];omega)
  have ht : (hull c (axial a x y r)) ≤ (byCols (F₃ ∙ z)) := by
    rw [← h.remaining_span]
    refine hull_le.mpr fun i hi => ?_
    have hh := h.isolate_nonatom hi (he.ge hi).2
    exact sup_eq_left.mpr h.shared_direction ▸ hh
  obtain ⟨d,hd,hd'⟩ := nonzero_of_dim (A := fiber (hull c (axial a x y r)) x) h.toGap.positive.ge
  exact hd' (zero_right h.apart_z.symm (ht (show dy x d ∈ (hull c (axial a x y r)) from hd)))

theorem side_zero (hi : i ∈ (seen a (dy y r))) : i ∉ seen a ((dy y p - dy z r) - (dy x p)) :=
  fun he => he (mem_perp_hull.mp (sub_mem h.hidden' h.hidden) i hi)

theorem support : seen a ((dy y p - dy z r) - (dy x p)) ⊆ v ∪ ((axial a x y r \ seen a (dy x p)) ∩ (seen a (dy y p - dy z r))) := by
  intro i hi
  have hv := h.toGap.cover (h.incl (sub_mem h.meets h.toGap.side_belongs)) hi
  rcases hv with hi'|hi'
  · have hd : i ∉ (seen a (dy x p)) := fun h' => h.avoids_first h' hi
    have hz : i ∈ (seen a (dy y p - dy z r)) := by
      intro hn
      apply hi
      rw [Matrix.mul_sub,trace_sub,hn,not_ne_iff.mp hd,sub_zero]
    have hn : i ∉ (seen a (dy y r)) := fun he => h.side_zero he hi
    refine Or.inr ⟨⟨⟨?_,hn⟩,hd⟩,hz⟩
    exact by_contra fun he => (h.cent.legs.le ⟨hi',he⟩).elim (fun hl => hd hl.1)
      (fun hr => h.avoids_second hr hz)
  exact Or.inl hi'

theorem last_dyad : ∃ d ≠ 0, (dy y p - dy z r) - (dy x p) = dy z d := by
  obtain ⟨α,hα⟩ := mem_span_singleton.mp h.direction
  refine ⟨(-α) • p - r,sub_ne_zero.mpr (fun he =>
    h.cent.first.symm.2 (mem_span_singleton.mpr ⟨_,he⟩)),?_⟩
  have hh : (-α) • z = y - x := by rw [neg_smul,hα,neg_sub]
  rw [show dy y p - dy z r - dy x p = dy (y-x) p - dy z r by
    unfold dy;rw [sub_vecMulVec];abel,← hh]
  unfold dy
  rw [vecMulVec_sub,vecMulVec_smul,smul_vecMulVec]

theorem impossible : False := by
  obtain ⟨d,hd,he⟩ := h.last_dyad
  have hr := dy_rank h.apart_z.ne hd
  have hv := h.support
  rw [he] at hv
  have hs : wt a (dy z d) = 3 := by
    have hh := Set.ncard_mono hv
    have := Set.ncard_union_le v ((axial a x y r \ seen a (dy x p)) ∩ (seen a (dy y p - dy z r)))
    have := h.short
    have := h.complement
    rcases Residual.dyad h.formula h.count hr with hh|hh
    · exact hh
    unfold wt at hh;omega
  have ht := h.formula.left_at_min (X := dy z d) (by rw [hr,hs])
  rw [cPart_dy hd] at ht
  obtain ⟨Z,hZ,hv'⟩ := h.outside
  have hh : seen a (dy z d) ⊆ (axial a x y r \ seen a (dy x p)) ∩ (seen a (dy y p - dy z r)) := by
    intro i hi
    refine (hv hi).resolve_left fun hi' => (hv'.le hi').2 (mem_perp'.mp hZ _ ?_)
    exact cols_sub ((span_singleton_le_iff_mem _ _).mpr h.point) (ht.le (mem_hull c hi))
  have := (Set.ncard_mono hh).trans h.short
  unfold wt at hs
  omega

end Gap.Trim

end Slice

variable {I : Type} [Fintype I] {a b c : I → M F₃} {X Y Z D E F : M F₃}
    {S T H G : Family F₃} {P Q L R : Lines F₃} {p q r x y z u v w : V F₃}
    {s t d e f : Set I} {i j k l : I}

theorem Slice.impossible (H : Slice a b c s t P Q) : False := by
  obtain ⟨a,b,c,u,s,P,Q,H,hm⟩ := H.optimize
  obtain ⟨a,b,c,u,P,Q,H,hm,hs⟩ := H.sparse hm
  obtain ⟨t,v,S,x,y,r,p,q,h⟩ := H.private_cut hm hs
  obtain ⟨z,h,hz⟩ := h.standard
  obtain ⟨d,w,hw⟩ := h.trimmed (hz.resolve_left h.first)
  exact hw.impossible

theorem bound (hu : CpCaps I) (hn : Fintype.card I ≤ 22) : Bound I := by
  intro a b c P S s h hp hl hd ha
  by_contra! hsmall
  obtain ⟨t,Q,H⟩ := slice_of_small hu h hn hp hl hd ha (by omega)
  exact H.impossible

theorem middle (hu : CpCaps I) (hn : Fintype.card I ≤ 22) : CqMiddle I :=
  (bound hu hn).middle hu hn

end

end Lemmata.MatmulRank23.Ternary.Cq
