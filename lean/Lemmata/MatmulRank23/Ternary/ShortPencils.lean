module

public import Lemmata.MatmulRank23.Ternary.ShortRulings

/-!
# Eight-position pencils and the bound of fourteen for a ruling
-/

@[expose] public section

namespace Lemmata.MatmulRank23.Ternary

open Matrix Module Submodule Finset
open scoped Classical

noncomputable section

section

variable {I : Type} [Fintype I] {a b c : I → M F₃} {X Y Z : M F₃}
    {S T : Family F₃} {P Q L : Lines F₃} {p x z q y u v r : V F₃}
    {s t w : Set I} {i j k l e : I}

theorem Formula.singleton_projection (h : Formula a b c) (_hi : i ∈ sᶜ)
    (hx : ∀ j ∈ s \ t, b j *ᵥ x = 0) (hz : ∀ j ∈ t, trace (c j * Z) = 0)
    (hy : ∀ j ∈ sᶜ, j ≠ i → trace (a j * Y) = 0) :
    Z *ᵥ (Y *ᵥ x) = (trace (c i * Z) * trace (a i * Y)) • (b i *ᵥ x) := by
  rw [mulVec_mulVec,h.cycle.cycle.output,sum_mulVec,
    Finset.sum_eq_single_of_mem i (mem_univ i),smul_mulVec]
  intro j _ hji
  rw [smul_mulVec]
  by_cases hj : j ∈ s
  · by_cases ht : j ∈ t
    · rw [hz j ht,zero_mul,zero_smul]
    rw [hx j ⟨hj,ht⟩,smul_zero]
  rw [hy j hj hji,mul_zero,zero_smul]

namespace Eight

theorem isolated_label (h : Eight a b c s p Q)
    (hX : X ∈ rectangle Q (normal (F₃ ∙ p))) (hY : Y ∈ rectangle Q (normal (F₃ ∙ p)))
    (hxy : Apart F₃ X Y) (hx : wt c X = 7) :
    ∃ i ∈ sᶜ, trace (c i * X) = 0 ∧ trace (c i * Y) ≠ 0 ∧
      ∃ U : M F₃, trace (a i * U) ≠ 0 ∧ ∀ j ∈ sᶜ, j ≠ i → trace (a j * U) = 0 := by
  have he := hxy.seen_union h.pencil_dim hX hY c
  rw [h.scope] at he
  have hrX := pure_cols h.line inf_le_left X hX hxy.1
  have hw := h.formula.cycle.cycle.factor_rank X
  rw [hrX,hx] at hw
  have := h.formula.cycle.cycle.small_twenty_one h.count hrX
  have hl : width a (seen c X) ≤ 5 := by omega
  have hh : width a sᶜ = 6 := by rw [width,h.inside_ranks.2,rows_dim,h.plane]
  obtain ⟨i,hi,hi'⟩ : ∃ i ∈ sᶜ, a i ∉ hull a (seen c X) := by
    by_contra! hsmall
    have hu : width a sᶜ ≤ width a (seen c X) := finrank_mono (hull_le.mpr hsmall)
    omega
  obtain ⟨U,hU,hu⟩ := separator hi'
  have hn : i ∉ seen c X := fun he => hi' (mem_hull a he)
  have heq : seen c X = sᶜ \ {i} := by
    have hf : seen c X ⊆ sᶜ := (seen_active c hX).trans h.scope.le
    refine Set.eq_of_subset_of_ncard_le (fun j hj => ⟨hf hj,fun h => hn
      ((show j = i from h) ▸ hj)⟩) ?_
    have := delete_size hi
    have := h.size
    unfold wt at hx
    omega
  refine ⟨i,hi,not_not.mp hn,(show i ∈ seen c X ∪ seen c Y from he.ge hi).resolve_left hn,
    U,hu,fun j hj hji => ?_⟩
  exact mem_perp_hull.mp hU j (heq.ge ⟨hj,hji⟩)

theorem seen_column (h : Eight a b c s p Q)
    (hX : X ∈ rectangle Q (normal (F₃ ∙ p))) (hY : Y ∈ rectangle Q (normal (F₃ ∙ p)))
    (hxy : Apart F₃ X Y) (hx : wt c X = 7)
    (ht : t ⊆ s) (hkill : ∀ j ∈ s \ t, b j *ᵥ x = 0) (hvis : ∀ j ∈ sᶜ, b j *ᵥ x ≠ 0)
    (hz : ∀ j ∈ t, trace (c j * Z) = 0) :
    ∃ v : V F₃, X *ᵥ v = 0 ∧ Y *ᵥ v ≠ 0 ∧ Z *ᵥ v ∈ Q := by
  obtain ⟨i,hi,hxi,hyi,U,hu,hU⟩ := h.isolated_label hX hY hxy hx
  have heX := h.formula.singleton_projection hi hkill
    (Z := X) (fun j hj => by_contra fun hj' => (h.scope.le ⟨X,hX,hj'⟩) (ht hj)) hU
  have heY := h.formula.singleton_projection hi hkill
    (Z := Y) (fun j hj => by_contra fun hj' => (h.scope.le ⟨Y,hY,hj'⟩) (ht hj)) hU
  have heZ := h.formula.singleton_projection hi hkill hz hU
  refine ⟨U *ᵥ x,by rw [heX,hxi,zero_mul,zero_smul],?_,?_⟩
  · rw [heY]
    exact smul_ne_zero (mul_ne_zero hyi hu) (hvis i hi)
  have hc := column_value hY.1 (U *ᵥ x)
  rw [heY] at hc
  rw [heZ]
  exact smul_mem _ _ ((Q.smul_mem_iff (mul_ne_zero hyi hu)).mp hc)

theorem projection_full (h : Eight a b c s p Q)
    (hX : X ∈ rectangle Q (normal (F₃ ∙ p))) (hY : Y ∈ rectangle Q (normal (F₃ ∙ p)))
    (hxy : Apart F₃ X Y) (hZ : Z ∈ byRows (normal (F₃ ∙ p)))
    (hv : X *ᵥ v = 0) (hv' : Y *ᵥ v ≠ 0) (hvz : Z *ᵥ v ∈ Q)
    (hu : Y *ᵥ u = 0) (hu' : X *ᵥ u ≠ 0) (huz : Z *ᵥ u ∈ Q) :
    Z ∈ byCols Q := by
  obtain ⟨q,hq,hq0⟩ := nonzero_of_dim (A := Q) (by rw [h.line];decide)
  have he (r : V F₃) (hr : r ∈ normal Q) : r ᵥ* Z = 0 := by
    have hh : r ᵥ* Z ∈ normal (F₃ ∙ p) :=
      rPart_le.mpr hZ ⟨r,rfl⟩
    have hW := dy_rect hq hh
    obtain ⟨d,e,hw⟩ := hxy.expand h.pencil_dim hX hY hW
    have hzero (y : V F₃) (hy : Z *ᵥ y ∈ Q) :
        (d • (X *ᵥ y) + e • (Y *ᵥ y)) = 0 := by
      rw [← smul_mulVec,← smul_mulVec,← add_mulVec,← hw,dy,vecMulVec_mulVec,
        ← dotProduct_mulVec,normal_mem.mp hr _ hy]
      simp
    have hd := hzero u huz
    have he := hzero v hvz
    rw [hu,smul_zero,add_zero] at hd
    rw [hv,smul_zero,zero_add] at he
    rw [(smul_eq_zero.mp hd).resolve_right hu',(smul_eq_zero.mp he).resolve_right hv',
      zero_smul,zero_smul,zero_add] at hw
    exact dy_inj hq0 (hw.trans (vecMulVec_zero q).symm)
  rw [mem_cols]
  intro j
  rw [← normal_normal Q]
  intro r hr
  rw [dotProduct_comm]
  exact congrFun (he r hr) j

end Eight

namespace Eight

theorem off_face (h : Eight a b c s p Q) (x : V F₃) :
    active a (rectangle (F₃ ∙ p) (normal (F₃ ∙ x))) = s \ face a s p x := by
  ext i
  constructor
  · rintro ⟨X,hX,hx⟩
    rw [ray_rectangle _ h.nonzero] at hX
    obtain ⟨q,hq,rfl⟩ := hX
    exact ⟨h.exterior_size.1.le ⟨_,dy_cols (mem_span_singleton_self p) q,hx⟩,
      fun hi => face_orthogonal hi hq hx⟩
  rintro ⟨hi,hg⟩
  by_contra hn
  refine hg ⟨hi,?_⟩
  rw [← normal_normal (F₃ ∙ x)]
  intro v hv
  have he := mem_perp.mp (inactive.mp hn) _ (dy_rect (mem_span_singleton_self p) hv)
  rwa [dy,mul_vecMulVec,trace_vecMulVec] at he

theorem face_data (h : Eight a b c s p Q) (hx : x ≠ 0) :
    (face a s p x).ncard ≤ 5 ∧
    byRows (normal (F₃ ∙ x)) ≤ hull b (s \ face a s p x) ∧
    byCols (F₃ ∙ p) ≤ hull c (s \ face a s p x) ∧
    width b (s \ face a s p x) + width c (s \ face a s p x) ≤ (s \ face a s p x).ncard + 3 := by
  have he := h.off_face x
  have hp : finrank F₃ (F₃ ∙ p) = 1 := finrank_span_singleton h.nonzero
  have hq := plane_normal (finrank_span_singleton hx)
  have hc := h.formula.computes he.le
  have ht := h.formula.pencil_eight_cols h.count hp inf_le_left
    (pencil_dim_rows hp hq).ge he.le
  have hh := (pencil_cost_rows I hp hq).joint hc he.ge inf_le_left inf_le_right
  rw [hp,hq] at hh
  have hm := Set.ncard_sdiff_add_ncard_of_subset (face_subset (a := a) (s := s) (p := p) (x := x))
  have hs := h.exterior_size.2
  refine ⟨by omega,rows_le_iff.mpr ?_,?_,by omega⟩
  · intro q hq u
    have hv := (hc (dy_rect (mem_span_singleton_self p) hq)).right_space
    rw [rPart_dy h.nonzero] at hv
    exact rows_ray.mp hv u
  obtain ⟨q,hq,hq0⟩ := nonzero_of_dim (A := normal (F₃ ∙ x)) (by omega)
  have hv := (hc (dy_rect (mem_span_singleton_self p) hq)).left_space
  rwa [cPart_dy hq0] at hv

end Eight

namespace Eight

theorem visible_inside (h : Eight a b c s p Q) (hx : x ≠ 0)
    (hkill : ∀ j ∈ s \ face a s p x, b j *ᵥ x = 0) :
    ∀ j ∈ sᶜ, b j *ᵥ x ≠ 0 := by
  let A := active b (byCols (F₃ ∙ x))
  have he : A ⊆ sᶜ ∪ face a s p x := by
    intro j hj
    by_cases hj' : j ∈ s
    · exact Or.inr (by_contra fun hn => hidden_line (hkill j ⟨hj',hn⟩) hj)
    exact Or.inl hj'
  have hu : 13 ≤ A.ncard := h.formula.cycle.ruling_support13 h.count
    (finrank_span_singleton hx) (Set.Subset.refl _)
  have := Set.ncard_union_le sᶜ (face a s p x)
  have := (h.face_data hx).1
  have := h.size
  have hs := Set.eq_of_subset_of_ncard_le he (by omega)
  exact fun j hj hn => hidden_line hn (hs.ge (Or.inl hj))

end Eight

end

section

variable {I : Type} [Fintype I] {a b c : I → M F₃} {X Y Z : M F₃}
    {S T : Family F₃} {P Q L : Lines F₃} {p x z q y u v r : V F₃}
    {s t w : Set I} {i j k l e : I}

/-- A form zero at two specified directions cannot kill a third one. -/
def Intercepts (x y z : V F₃) : Prop :=
  ∀ v : V F₃, v ≠ 0 → x ⬝ᵥ v = 0 → y ⬝ᵥ v = 0 → z ⬝ᵥ v ≠ 0

theorem Intercepts.normalize (h : Intercepts x y z) :
    ∃ v : V F₃, x ⬝ᵥ v = 0 ∧ y ⬝ᵥ v = 0 ∧ z ⬝ᵥ v = 1 := by
  let L : Lines F₃ := F₃ ∙ x ⊔ F₃ ∙ y
  have hh : finrank F₃ L ≤ 2 :=
    (dim_join (F₃ ∙ x) (F₃ ∙ y)).trans (Nat.add_le_add (dim_line_le x) (dim_line_le y))
  have := normal_dim L
  obtain ⟨v,hv,hv0⟩ := nonzero_of_dim (A := normal L) (by omega)
  have hx : x ⬝ᵥ v = 0 := (dotProduct_comm _ _).trans
    (normal_mem.mp hv _ (mem_sup_left (mem_span_singleton_self x)))
  have hy : y ⬝ᵥ v = 0 := (dotProduct_comm _ _).trans
    (normal_mem.mp hv _ (mem_sup_right (mem_span_singleton_self y)))
  refine ⟨(z ⬝ᵥ v)⁻¹ • v,?_,?_,?_⟩
  · rw [dotProduct_smul,hx,smul_zero]
  · rw [dotProduct_smul,hy,smul_zero]
  rw [dotProduct_smul,smul_eq_mul,inv_mul_cancel₀ (h v hv0 hx hy)]

theorem Intercepts.separates (h : Intercepts x y z)
    (huv : u ≠ v) (hu : x ⬝ᵥ u = 0) (hv : x ⬝ᵥ v = 0)
    (huz : z ⬝ᵥ u = 1) (hvz : z ⬝ᵥ v = 1) :
    y ⬝ᵥ u ≠ y ⬝ᵥ v :=
  fun he => h (u-v) (sub_ne_zero.mpr huv) (by rw [dotProduct_sub,hu,hv,sub_zero])
    (by rw [dotProduct_sub,he,sub_self]) (by rw [dotProduct_sub,huz,hvz,sub_self])

private theorem ternary_three_nonzero (r t u : F₃) :
    r ≠ 0 → t ≠ 0 → u ≠ 0 → r ≠ t → r ≠ u → t ≠ u → False := by
  revert r t u
  decide

/-- Five projective points include a collinear triple because there
are only two nonzero values for the three normalized readings. -/
theorem no_five_directions {w e : V F₃}
    (h₁ : Intercepts x y e) (h₂ : Intercepts x z e) (h₃ : Intercepts y z e)
    (h₄ : Intercepts x w e) (h₅ : Intercepts y w e) (h₆ : Intercepts z w e)
    (h₇ : Intercepts x y w) (h₈ : Intercepts x z w) (h₉ : Intercepts y z w)
    (h₁₀ : Intercepts x y z) (h₁₁ : Intercepts x z y) : False := by
  obtain ⟨u,hux,huy,hue⟩ := h₁.normalize
  obtain ⟨v,hvx,hvz,hve⟩ := h₂.normalize
  obtain ⟨r,hry,hrz,hre⟩ := h₃.normalize
  have hu : u ≠ 0 := by intro h;simp [h] at hue
  have hv : v ≠ 0 := by intro h;simp [h] at hve
  have hr : r ≠ 0 := by intro h;simp [h] at hre
  have huv : u ≠ v := fun h => h₁₀ _ hu hux huy (h.symm ▸ hvz)
  have hur : u ≠ r := fun h => h₁₀ _ hu hux huy (h.symm ▸ hrz)
  have hvr : v ≠ r := fun h => h₁₁ _ hv hvx hvz (h.symm ▸ hry)
  exact ternary_three_nonzero _ _ _ (h₇ _ hu hux huy) (h₈ _ hv hvx hvz) (h₉ _ hr hry hrz)
    (h₄.separates huv hux hvx hue hve) (h₅.separates hur huy hry hue hre)
    (h₆.separates hvr hvz hrz hve hre)

/-- The projective obstruction for rulings of lengths thirteen through
fifteen. A cell of positive exterior rank costs at least three positions.
Rank two costs all but ten. A short word can miss two large cells, but
cannot miss a third point outside them. -/
theorem no_large_cells (hp : finrank F₃ P = 1) (hs : S = byCols P)
    (ht : (active a S).ncard ≤ 15) (hl : 4 ≤ readWidth c T (active a S))
    (hmore : 14 ≤ (active a S).ncard → 5 ≤ readWidth c T (active a S))
    (hw : ∀ X ∈ S, X ≠ 0 → 7 ≤ wt a X ∧ ((active a S).ncard = 15 → wt a X ≠ 8))
    (hshort : 14 ≤ (active a S).ncard → ∀ X ∈ S, X ≠ 0 → wt a X = 7 →
      readWidth c T (seen a X) ≤ 2)
    (hc : ∀ i ∈ active a S, 1 ≤ readWidth c T (cell a S i) →
      2 + readWidth c T (cell a S i) ≤ (cell a S i).ncard ∧
        ((active a S).ncard = 15 → 2 ≤ readWidth c T (cell a S i) →
          (cell a S i).ncard = 5 ∧ readWidth c T (cell a S i) = 2)) : False := by
  obtain ⟨p,hp',rfl⟩ := line_shape hp
  have hd : finrank F₃ S = 3 := by rw [hs,cols_dim,hp]
  have cost (i : I) (hi : i ∈ active a S) (hi' : 1 ≤ readWidth c T (cell a S i)) :
      3 ≤ (cell a S i).ncard ∧ (cell a S i).ncard + 10 ≤ (active a S).ncard ∧
      (2 ≤ readWidth c T (cell a S i) →
        (cell a S i).ncard + 10 = (active a S).ncard ∧ readWidth c T (cell a S i) = 2) := by
    have he : finrank F₃ (cut a S i) = 2 := by
      have := dim_cut a S hi
      unfold cut
      omega
    have := (counts (by decide) (Set.Subset.refl (active a (cut a S i)))
      (fun X hx hn => (hw X hx.1 hn).1)).2.1 he
    have hm : (cell a S i).ncard + (active a (cut a S i)).ncard = (active a S).ncard :=
      Set.ncard_sdiff_add_ncard_of_subset (active_mono a cut_le)
    have := hc i hi hi'
    omega
  have hf {i j k : I} (hi : 3 ≤ (cell a S i).ncard) (hj : 3 ≤ (cell a S j).ncard)
      (hd : j ∉ cell a S i) (hk : k ∈ active a S) (hki : k ∉ cell a S i) (hkj : k ∉ cell a S j) :
      Intercepts (a i *ᵥ p) (a j *ᵥ p) (a k *ᵥ p) := by
    intro v hv hvi hvj
    let X := dy p v
    have he (l : I) : l ∈ seen a X ↔ (a l *ᵥ p) ⬝ᵥ v ≠ 0 := by
      change trace (a l * dy p v) ≠ 0 ↔ _
      rw [dy,mul_vecMulVec,trace_vecMulVec]
    have hx : X ∈ S := hs.ge (dy_cols (mem_span_singleton_self p) v)
    have ha := Set.union_subset (avoids_cell (a := a) (i := i) hx (fun h => (he i).mp h hvi))
      (avoids_cell (i := j) hx (fun h => (he j).mp h hvj))
    apply (he k).mp
    by_contra hn
    have hh := Set.ncard_mono (Set.insert_subset (show k ∈ active a S \ seen a X from ⟨hk,hn⟩) ha)
    rw [Set.ncard_insert_of_notMem (show k ∉ cell a S i ∪ cell a S j from
      fun h => h.elim hki hkj),Set.ncard_union_eq (distinct_cells hd)] at hh
    have := Set.ncard_sdiff_add_ncard_of_subset (seen_active a hx)
    have hx0 : X ≠ 0 := dy_ne hp' hv
    have hwt := hw X hx hx0
    unfold wt at hwt
    have := hshort (by omega) X hx hx0 (by unfold wt;omega)
    have hcost (l : I) (hl : 3 ≤ (cell a S l).ncard) :
        2 ≤ readWidth c T (cell a S l) → (cell a S l).ncard + 10 = (active a S).ncard := by
      intro hr
      obtain ⟨m,hm⟩ := Set.nonempty_of_ncard_ne_zero (show (cell a S l).ncard ≠ 0 by omega)
      obtain ⟨Y,hy,hy'⟩ := hm.1
      have hl' : l ∈ active a S := ⟨Y,hy,fun h => hm.2 ⟨Y,⟨hy,h⟩,hy'⟩⟩
      exact ((cost _ hl' (by omega)).2.2 hr).1
    have := hcost i hi
    have := hcost j hj
    have := read_union c T (cell a S i) (cell a S j)
    have := read_union c T (cell a S i ∪ cell a S j) (seen a X)
    obtain ⟨e,he,he',he''⟩ := new_cell (a := a) (c := c) (S := S) (L := T)
      (t := cell a S i ∪ cell a S j ∪ seen a X) (by omega)
    have := (cost e he he'').1
    have hv := Set.ncard_mono (Set.union_subset ha (avoids_cell (i := e) hx (fun h => he' (Or.inr h))))
    rw [Set.ncard_union_eq (Set.disjoint_union_left.mpr
      ⟨distinct_cells (fun h => he' (Or.inl (Or.inl h))),
        distinct_cells (fun h => he' (Or.inl (Or.inr h)))⟩),
      Set.ncard_union_eq (distinct_cells hd)] at hv
    omega
  -- Start with the cell of largest exterior rank.
  obtain ⟨i,hi,hi',hmax⟩ : ∃ i ∈ active a S, 1 ≤ readWidth c T (cell a S i) ∧
      ∀ j ∈ active a S, readWidth c T (cell a S j) ≤ readWidth c T (cell a S i) := by
    by_cases he : ∃ i ∈ active a S, 2 ≤ readWidth c T (cell a S i)
    · obtain ⟨i,hi,hi'⟩ := he
      exact ⟨i,hi,by omega,fun j hj => by have := cost j hj;omega⟩
    push Not at he
    obtain ⟨i,hi,_,hi'⟩ := new_cell (a := a) (c := c) (S := S) (L := T) (t := ∅)
      (by have := read_le c T ∅;rw [Set.ncard_empty] at this;omega)
    exact ⟨i,hi,hi',fun j hj => by have := he j hj;omega⟩
  obtain ⟨hi₁,hi₂,hci⟩ := cost i hi hi'
  have := hc i hi hi'
  have hh (j) (hj : j ∈ active a S) (hji : j ∉ cell a S i) (hj' : 1 ≤ readWidth c T (cell a S j)) :
      3 ≤ (cell a S j).ncard ∧ readWidth c T (cell a S j) = 1 ∧
        (readWidth c T (active a S) ≤ readWidth c T (cell a S i) + 3 →
          (cell a S j).ncard = 3) := by
    obtain ⟨X,hx,hx0,hxi,hxj⟩ := pair_hidden a S hd
      (show i ≠ j by rintro rfl;exact hji (in_cell hi))
    have he := Set.ncard_mono (Set.union_subset (avoids_cell hx hxi) (avoids_cell hx hxj))
    rw [Set.ncard_union_eq (distinct_cells hji)] at he
    have := Set.ncard_sdiff_add_ncard_of_subset (seen_active a hx)
    have hm := (hw X hx hx0).1
    unfold wt at hm
    have := hc j hj hj'
    have := cost j hj hj'
    have := hmax j hj
    omega
  obtain ⟨j,hj,hji,hj'⟩ := new_cell (a := a) (S := S) (L := T) (c := c) (t := cell a S i) (by omega)
  obtain ⟨hj₁,hj₂,_⟩ := hh _ hj hji hj'
  have := read_union c T (cell a S i) (cell a S j)
  obtain ⟨k,hk,hk0,hk'⟩ := new_cell (a := a) (S := S) (L := T) (c := c)
    (t := cell a S i ∪ cell a S j) (by omega)
  obtain ⟨hki,hkj⟩ := not_or.mp hk0
  obtain ⟨hk₁,hk₂,_⟩ := hh _ hk hki hk'
  have := read_union c T (cell a S i ∪ cell a S j) (cell a S k)
  obtain ⟨l,hl',hl0,hl''⟩ := new_cell (a := a) (S := S) (L := T) (c := c)
    (t := cell a S i ∪ cell a S j ∪ cell a S k) (by omega)
  obtain ⟨hl₁,hl₂,hl₃⟩ := hh _ hl' (fun hc => hl0 (Or.inl (Or.inl hc))) hl''
  obtain ⟨h0,hlk⟩ := not_or.mp hl0
  obtain ⟨hli,hlj⟩ := not_or.mp h0
  let w := cell a S i ∪ cell a S j ∪ cell a S k ∪ cell a S l
  obtain ⟨e,he,hne⟩ : ∃ e ∈ active a S, e ∉ w := by
    by_contra! hsmall
    have hw : w = active a S := Set.Subset.antisymm
      (Set.union_subset (Set.union_subset (Set.union_subset cell_sub_active cell_sub_active)
          cell_sub_active) cell_sub_active) (fun i hi => hsmall i hi)
    have hm := read_union c T (cell a S i ∪ cell a S j ∪ cell a S k) (cell a S l)
    rw [show cell a S i ∪ cell a S j ∪ cell a S k ∪ cell a S l = active a S from hw] at hm
    have := (hh _ hj hji hj').2.2
    have := (hh _ hk hki hk').2.2
    have h₁ := Set.ncard_union_le (cell a S i ∪ cell a S j ∪ cell a S k) (cell a S l)
    rw [show cell a S i ∪ cell a S j ∪ cell a S k ∪ cell a S l = active a S from hw] at h₁
    have := Set.ncard_union_le (cell a S i) (cell a S j)
    have := Set.ncard_union_le (cell a S i ∪ cell a S j) (cell a S k)
    omega
  simp only [w,Set.mem_union,not_or] at hne
  obtain ⟨⟨⟨hei,hej⟩,hek⟩,hel⟩ := hne

  exact no_five_directions (hf hi₁ hj₁ hji he hei hej) (hf hi₁ hk₁ hki he hei hek)
    (hf hj₁ hk₁ hkj he hej hek) (hf hi₁ hl₁ hli he hei hel) (hf hj₁ hl₁ hlj he hej hel)
    (hf hk₁ hl₁ hlk he hek hel) (hf hi₁ hj₁ hji hl' hli hlj) (hf hi₁ hk₁ hki hl' hli hlk)
    (hf hj₁ hk₁ hkj hl' hlj hlk) (hf hi₁ hj₁ hji hk hki hkj)
    (hf hi₁ hk₁ hki hj hji (Set.disjoint_left.mp (distinct_cells hkj) (in_cell hj)))

theorem no_cells_thirteen (hp : finrank F₃ P = 1) (h : ∀ X ∈ S, X.rank = 1 → 7 ≤ wt a X)
    (hs : S = byCols P) (ht : (active a S).ncard = 13)
    (hl : 4 ≤ readWidth c T (active a S))
    (hh : ∀ i ∈ active a S, 1 ≤ readWidth c T (cell a S i) →
      (cell a S i).ncard = 3 ∧ readWidth c T (cell a S i) = 1) : False := by
  refine no_large_cells hp hs (by omega) hl (by omega) ?_ (by omega) ?_
  · intro X hx hn
    exact ⟨h _ hx (pure_cols hp hs.le _ hx hn),by omega⟩
  intro i hi hr
  have := hh i hi hr
  omega

/-- A minimal ruling where the extra output directions account for all input relations. -/
structure MinRuling (a b c : I → M F₃) (s : Set I) (P : Lines F₃) : Prop where
  formula : Formula a b c
  count : Fintype.card I ≤ 21
  line : finrank F₃ P = 1
  scope : active a (byCols P) = s
  least : LeastSupport a (byCols P)
  full : width c s + 6 = s.ncard

namespace MinRuling

theorem tight (h : MinRuling a b c s P) :
    width b s + readWidth c (perp (byCols P)) s = s.ncard := by
  obtain ⟨hc,hb,_⟩ := (h.formula.computes h.scope.le).ruling_width h.line
  have he : readWidth c (perp (byCols P)) s + 3 * finrank F₃ P = width c s :=
    exteriorTests_dim hc
  rw [h.line] at he
  have := h.full
  omega

theorem of_thirteen (h : Formula a b c) (hn : Fintype.card I ≤ 21)
    (hp : finrank F₃ P = 1) (ha : active a (byCols P) = t) (hs : t.ncard = 13) :
    MinRuling a b c t P := by
  subst t
  let t := active a (byCols P)
  change t.ncard = 13 at hs
  have hl : LeastSupport a (byCols P) :=
    fun _ _ _ h' => hs.le.trans (h'.ruling_support13 hn hp (Set.Subset.refl _))
  have hh : width c t + 6 = t.ncard := by
    have ⟨hc,_,hw⟩ := (h.computes (Set.Subset.refl t)).ruling_width hp
    have := ncard_parts t
    have := dim_perp_hull c t
    have he : 3 ≤ finrank F₃ (perp (hull c t)) → 10 ≤ tᶜ.ncard := fun hd =>
      h.cycle.cycle.three_support10' hn (plane_normal hp) (perp_hull_le_rows hc)
        hd (perp_scope _ _)
    omega
  exact ⟨h,hn,hp,rfl,hl,hh⟩

theorem group_read (h : MinRuling a b c s P) (hi : i ∈ s)
    (hw : 1 ≤ readWidth c (perp (byCols P)) (cell a (byCols P) i)) :
    2 + readWidth c (perp (byCols P)) (cell a (byCols P) i) ≤ (cell a (byCols P) i).ncard :=
  h.least.cell_bound h.formula (cols_sends (le_refl (byCols P))) h.scope
    h.tight (h.scope.ge hi) hw

theorem face_eq (h : MinRuling a b c s (F₃ ∙ p)) (i : I) :
    face a s p (a i *ᵥ p) = cell a (byCols (F₃ ∙ p)) i := by
  ext j
  constructor
  · intro hj
    refine ⟨h.scope.ge hj.1,?_⟩
    rintro ⟨X,hX,hx⟩
    obtain ⟨q,hq⟩ : ∃ q, dy p q = X := by
      have hh := hX.1
      rw [← fan_image] at hh; exact hh
    have h₀ : trace (a i * X) = 0 := hX.2
    rw [← hq,dy,mul_vecMulVec,trace_vecMulVec] at h₀
    rw [← hq] at hx
    apply face_orthogonal hj _ hx
    intro v hv
    obtain ⟨r,rfl⟩ := mem_span_singleton.mp hv
    rw [dotProduct_smul,dotProduct_comm,h₀,smul_zero]
  intro hj
  refine ⟨h.scope.le hj.1,?_⟩
  rw [← normal_normal (F₃ ∙ (a i *ᵥ p))]
  intro v hv
  have hv' : dy p v ∈ cut a (byCols (F₃ ∙ p)) i := by
    refine ⟨dy_cols (mem_span_singleton_self p) v,?_⟩
    change trace (a i * dy p v) = 0
    rw [dy,mul_vecMulVec,trace_vecMulVec,dotProduct_comm]
    exact normal_mem.mp hv _ (mem_span_singleton_self _)
  have he := mem_perp.mp (inactive.mp hj.2) _ hv'
  rwa [dy,mul_vecMulVec,trace_vecMulVec] at he

end MinRuling

/-- Every visible cell costs three positions for one independent read.
A word of weight five would leave three independent reads on eight
positions, which is too few. Thus the same projective count applies
as in the case where every dyad already has weight at least seven. -/
theorem MinRuling.impossible (h : MinRuling a b c s P) (hs : s.ncard = 13)
    (hk : ∀ i ∈ s, (cell a (byCols P) i).ncard ≤ 3) : False := by
  let S := byCols P
  let L := perp (byCols P)
  have he : active a S = s := h.scope
  have hr : readWidth c L s = 4 := by
    have := h.tight
    have := (h.formula.computes h.scope.le).ruling_width h.line
    unfold L
    omega
  have hg (i) (hi : i ∈ active a S) (hw : 1 ≤ readWidth c L (cell a S i)) :
      (cell a S i).ncard = 3 ∧ readWidth c L (cell a S i) = 1 := by
    have := h.group_read (he.le hi) hw
    have := hk i (he.le hi)
    unfold S L at *
    omega
  refine no_cells_thirteen h.line (S := S) (T := L) (c := c) ?_ rfl
    (by rw [he,hs]) (by rw [he,hr]) hg
  intro X hx hx'
  have hu := h.formula.small_twenty_one h.count hx'
  have h₃ : wt a X ≠ 3 := fun hw => h.formula.no_three_short h.count ⟨_,hx',hw⟩
  by_contra! hsmall
  have hw : width c (seen a X) = 4 := by omega
  have hp : byCols P ≤ hull c (seen a X) := by
    have hm := (h.formula.gives (Set.Subset.refl (seen a X))).left_space
    rwa [Submodule.eq_of_le_of_finrank_eq (cPart_le.mpr hx)
      ((cPart_dim X).trans (hx'.trans h.line.symm))] at hm
  have hv : readWidth c L (seen a X) = 1 := by
    have := exteriorTests_dim hp
    rw [hw,h.line] at this
    change readWidth c L (seen a X) + 3 * 1 = 4 at this
    omega
  have ht := (seen_active a hx).trans he.le
  have ha := cell_average_on a c S L (d := 3) (e := 1) (fun i hi => by
    by_cases hw : 1 ≤ readWidth c L (cell a S i)
    · have := hg i hi hw
      omega
    omega) (s \ seen a X) (Set.sdiff_subset.trans he.ge)
      (fun i hi => (avoids_cell hx hi.2).trans (Set.sdiff_subset_sdiff he.le (.refl _)))
  have hh := read_union c L (s \ seen a X) (seen a X)
  rw [Set.sdiff_union_of_subset ht] at hh
  have := Set.ncard_sdiff_add_ncard_of_subset ht
  unfold wt at *
  omega

namespace Eight

theorem minimal (h : Eight a b c s p Q) : MinRuling a b c s (F₃ ∙ p) :=
  MinRuling.of_thirteen h.formula h.count (finrank_span_singleton h.nonzero)
    h.exterior_size.1 h.exterior_size.2

/-- A face has at most five positions. Its nonzero reads cost two
additional positions, so they eliminate at most three of the six
tests. The original pencil has only two dimensions. -/
theorem outside_section (h : Eight a b c s p Q) (hx : x ≠ 0) :
    ∃ Z ∈ byRows (normal (F₃ ∙ p)), Z ∉ byCols Q ∧
      ∀ j ∈ face a s p x, trace (c j * Z) = 0 := by
  have hd : readWidth c (perp (byCols (F₃ ∙ p))) (face a s p x) ≤ 3 := by
    have hu := (h.face_data hx).1
    by_contra! hlarge
    have := read_le c (perp (byCols (F₃ ∙ p))) (face a s p x)
    obtain ⟨i,hi⟩ := Set.nonempty_of_ncard_ne_zero
      (s := face a s p x) (by omega)
    have he : F₃ ∙ (a i *ᵥ p) = F₃ ∙ x :=
      Submodule.eq_of_le_of_finrank_eq ((span_singleton_le_iff_mem _ _).mpr hi.2)
        ((finrank_span_singleton (h.visible hi.1)).trans (finrank_span_singleton hx).symm)
    have hf : face a s p x = cell a (byCols (F₃ ∙ p)) i := by
      rw [← h.minimal.face_eq]
      unfold face
      rw [he]
    rw [hf] at hlarge hu
    have := h.minimal.group_read hi.1 (by omega)
    omega
  rw [perp_cols] at hd
  have hm := read_sum c (byRows (normal (F₃ ∙ p))) (face a s p x)
  rw [rows_dim,h.plane] at hm
  have := h.pencil_dim
  obtain ⟨Z,hZ,hz⟩ := outside
    (A := byRows (normal (F₃ ∙ p)) ⊓ perp (hull c (face a s p x)))
    (B := rectangle Q (normal (F₃ ∙ p))) (by omega)
  exact ⟨Z,hZ.1,fun hq => hz ⟨hq,hZ.1⟩,mem_perp_hull.mp hZ.2⟩

/-- A group of full opposing width would force a private test into
the original pencil by the two singleton projections. -/
theorem off_width (h : Eight a b c s p Q) (hx : x ≠ 0) :
    7 ≤ width b (s \ face a s p x) := by
  by_contra! hsmall
  have he := (h.face_data hx).2.1
  have hl := (Submodule.eq_of_le_of_finrank_le he (by
    rw [rows_dim,plane_normal (finrank_span_singleton hx)]
    exact Nat.le_of_lt_succ hsmall)).ge
  have hkill : ∀ j ∈ s \ face a s p x, b j *ᵥ x = 0 :=
    fun _ hj => mulVec_normal (hl (mem_hull b hj))
  have hvis := h.visible_inside hx hkill
  obtain ⟨Z,hZ,hz,he⟩ := h.outside_section hx
  obtain ⟨X,hX,Y,hY,hxy,hx',hy⟩ := h.two_sevens
  obtain ⟨v,hv,hv',hvz⟩ := h.seen_column hX hY hxy hx' face_subset hkill hvis he
  obtain ⟨u,hu,hu',huz⟩ := h.seen_column hY hX hxy.symm hy face_subset hkill hvis he
  exact hz (h.projection_full hX hY hxy hZ hv hv' hvz hu hu' huz)

theorem face_three (h : Eight a b c s p Q) (hx : x ≠ 0) : (face a s p x).ncard ≤ 3 := by
  let t := s \ face a s p x
  have ⟨hl,_,hc,hw⟩ := h.face_data hx
  have hb := h.off_width hx
  have hs : t.ncard + (face a s p x).ncard = 13 :=
    (Set.ncard_sdiff_add_ncard_of_subset face_subset).trans h.exterior_size.2
  have hd := dim_perp_hull c t
  have hn := h.count
  have ht := ncard_parts t
  have hu : 4 ≤ finrank F₃ (perp (hull c t)) → 13 ≤ tᶜ.ncard := fun h₀ =>
    h.formula.cycle.cycle.four_support13' hn h.plane (perp_hull_le_rows hc)
      h₀ (perp_scope _ _)
  have hv : 5 ≤ finrank F₃ (perp (hull c t)) → 16 ≤ tᶜ.ncard := by
    intro h₀
    apply h.formula.cycle.cycle.flip.five_support hn h.plane
      (S := turn (perp (hull c t))) (flip_subset (perp_hull_le_rows hc))
    · rwa [turn_dim]
    rw [flip_active]; exact perp_scope _ _
  unfold t at *
  omega

theorem impossible (h : Eight a b c s p Q) : False := by
  apply h.minimal.impossible h.exterior_size.2
  intro i hi
  rw [← h.minimal.face_eq]
  exact h.face_three (h.visible hi)

end Eight

/-- Over the ternary field an entire ruling pencil sees at least nine positions. -/
theorem Formula.pencil_nine_cols (h : Formula a b c) (hn : Fintype.card I ≤ 21)
    (hp : finrank F₃ P = 1) (hl : S ≤ byCols P) (hd : 2 ≤ finrank F₃ S)
    (ha : active a S ⊆ s) : 9 ≤ s.ncard := by
  by_contra! hsmall
  have hh := h.pencil_eight_cols hn hp hl hd (Set.Subset.refl _)
  have := Set.ncard_mono ha
  have hs : (active a S).ncard = 8 := by omega
  have hd' : finrank F₃ S = 2 := by
    have := (h.computes (Set.Subset.refl (active a S))).on_ruling hp hl
    omega
  obtain ⟨p,hp0,rfl⟩ := line_shape hp
  have hs' : sectionAt S p = S := inf_eq_left.mpr hl
  have hP : finrank F₃ (fiber S p) = 2 := by rw [←fiber_dim S hp0,hs',hd']
  have he : rectangle (F₃ ∙ p) (fiber S p) = S := by rw [ray_rectangle _ hp0,fiber_image,hs']
  obtain ⟨q,hq0,hq⟩ := line_shape (normal_line hP)
  have hq' : normal (F₃ ∙ q) = fiber S p := by rw [← hq,normal_normal]
  exact Eight.impossible (a:=b) (b:=c) (c:=a) (s:=(active a S)ᶜ) (p:=q) (Q:= F₃ ∙ p)
    ⟨h.cycle,hn,hq0,hp,by rwa [compl_compl], by rw [compl_compl,hq',he]⟩

/-- Nine would require seven input dimensions, leaving at most
five output dimensions and hence four complementary block tests. -/
theorem Formula.pencil_ten_cols (h : Formula a b c) (hn : Fintype.card I ≤ 21)
    (hp : finrank F₃ P = 1) (hl : S ≤ byCols P) (hd : 2 ≤ finrank F₃ S)
    (ha : active a S ⊆ s) : 10 ≤ s.ncard := by
  let t := active a S
  have hc := h.computes (Set.Subset.refl t)
  have he := h.pencil_nine_cols hn hp hl hd (Set.Subset.refl t)
  have ht := ncard_parts t
  have hb : 7 ≤ width b t := by
    by_contra! hsmall
    have := column_ruling_dim hp hl
    have := hc.right_dim
    have hQ : finrank F₃ (rightDirs S) = 2 := by omega
    have hu := (Submodule.eq_of_le_of_finrank_le hc.right_dirs
      (by rw [rows_dim,hQ];change width b t ≤ _;omega)).ge
    have := h.cycle.physical13' hn hQ hu
    omega
  have hw : byCols P ≤ hull c t := by
    obtain ⟨X,hx,hx0⟩ := nonzero_of_dim (A := S) (by omega)
    have hh := (hc hx).left_space
    rwa [Submodule.eq_of_le_of_finrank_eq (cPart_le.mpr (hl hx))
      ((cPart_dim X).trans ((pure_cols hp hl X hx hx0).trans hp.symm))] at hh
  have hu : readWidth c (perp (byCols P)) t + 3 * finrank F₃ P = width c t := exteriorTests_dim hw
  have hh : width b t + readWidth c (perp (byCols P)) t ≤ t.ncard := h.active_read (cols_sends hl)
  have hs : t.ncard ≤ s.ncard := Set.ncard_mono ha
  have := dim_perp_hull c t
  by_contra! hsmall
  have := h.cycle.cycle.four_support13' hn (plane_normal hp) (perp_hull_le_rows hw)
    (by omega) (perp_scope _ _)
  omega

theorem Formula.pencil_ten (h : Formula a b c) (hn : Fintype.card I ≤ 21)
    (hp : finrank F₃ P = 1) (hl : S ≤ byRows P) (hd : 2 ≤ finrank F₃ S)
    (ha : active a S ⊆ s) : 10 ≤ s.ncard := by
  apply h.flip.pencil_ten_cols hn hp (S := turn S)
  · exact flip_subset hl
  · rwa [turn_dim]
  rwa [flip_active]

theorem MinRuling.group_cap (h : MinRuling a b c s P) (hi : i ∈ s) :
    (cell a (byCols P) i).ncard + 10 ≤ s.ncard := by
  have hi' := h.scope.ge hi
  have he : finrank F₃ (cut a (byCols P) i) = 2 := by
    have hh := dim_cut a (byCols P) hi'
    rw [cols_dim,h.line] at hh
    unfold cut;omega
  have := h.formula.pencil_ten_cols h.count h.line cut_le he.ge (Set.Subset.refl _)
  have := Set.ncard_sdiff_add_ncard_of_subset (active_mono a
    (cut_le (a := a) (S := byCols P) (i := i)))
  rw [← h.scope]
  unfold cell
  omega

/-- At thirteen all active cells are triples, impossible over the ternary field. -/
theorem Formula.ruling_support14 (h : Formula a b c) (hn : Fintype.card I ≤ 21)
    (hp : finrank F₃ P = 1) (ha : active a (byCols P) ⊆ s) : 14 ≤ s.ncard := by
  by_contra! hsmall
  let t := active a (byCols P)
  have hs : t.ncard = 13 := by
    have := h.ruling_support13 hn hp (Set.Subset.refl t)
    have : t.ncard ≤ s.ncard := Set.ncard_mono ha
    omega
  have hu := MinRuling.of_thirteen h hn hp rfl hs
  apply hu.impossible hs
  intro i hi
  have := hu.group_cap hi
  unfold t at hs
  omega

theorem Formula.ruling_support14' (h : Formula a b c) (hn : Fintype.card I ≤ 21)
    (hp : finrank F₃ P = 1) (ha : active a (byRows P) ⊆ s) : 14 ≤ s.ncard := by
  apply h.flip.ruling_support14 hn hp
  rwa [← turn_rows,flip_active]

theorem Formula.physical14 (h : Formula a b c) (hn : Fintype.card I ≤ 21)
    (hp : finrank F₃ P = 2) (ha : hull a s ≤ byCols P) : 14 ≤ sᶜ.ncard := by
  apply h.ruling_support14' hn (normal_line hp)
  rw [← perp_cols]
  exact (active_mono _ (perp_anti ha)).trans (perp_scope _ _)

theorem Formula.physical14' (h : Formula a b c) (hn : Fintype.card I ≤ 21)
    (hp : finrank F₃ P = 2) (ha : hull a s ≤ byRows P) : 14 ≤ sᶜ.ncard := by
  apply h.ruling_support14 hn (normal_line hp)
  rw [← perp_rows]
  exact (active_mono _ (perp_anti ha)).trans (perp_scope _ _)

theorem Formula.plane_eight (h : Formula a b c) (hn : Fintype.card I ≤ 21)
    (hp : finrank F₃ P = 2) (ha : byCols P ≤ hull a s) (hs : 12 ≤ s.ncard) :
    8 ≤ width a s := by
  by_contra! hsmall
  have := dim_perp_hull a s
  have := h.pencil_ten hn (normal_line hp) (perp_hull_le_rows ha)
    (by omega) (perp_scope _ _)
  have := ncard_parts s
  omega

theorem Formula.plane_eight' (h : Formula a b c) (hn : Fintype.card I ≤ 21)
    (hp : finrank F₃ P = 2) (ha : byRows P ≤ hull a s) (hs : 12 ≤ s.ncard) :
    8 ≤ width a s := by
  have hh := h.flip.plane_eight hn hp (s := s) (by rw [turn_hull];exact flip_subset ha) hs
  rwa [flip_width] at hh

theorem Formula.four_support14 (h : Formula a b c) (hn : Fintype.card I ≤ 21)
    (hp : finrank F₃ P = 2) (hl : S ≤ byCols P) (hd : 4 ≤ finrank F₃ S)
    (ha : active a S ⊆ s) : 14 ≤ s.ncard := by
  let t := active a S
  have hc := h.computes (Set.Subset.refl t)
  have hk := four_lb I hp hl hd
  have ht := h.four_support13 hn hp hl hd (Set.Subset.refl t)
  have hh := h.cycle.cycle.plane_eight hn hp (hc.has_plane hp hl hd)
    (Nat.le_trans (by decide : 12 ≤ 13) ht)
  have hs : t.ncard ≤ s.ncard := Set.ncard_mono ha
  by_cases hr : finrank F₃ (rightDirs S) = 3
  · have := (wide_four_lb I hp hl hd hr).output hc (cols_sends hl)
    rw [cols_dim,hp] at this
    omega
  have hr' : finrank F₃ (rightDirs S) = 2 := by
    have := rect_bound hp hl
    have hj := (rightDirs S).finrank_le
    rw [dimV] at hj
    omega
  have hb := h.cycle.plane_eight' hn hr' hc.right_dirs (by omega)
  have hf := hk.joint hc (.refl _) hl (right_min.mp le_rfl)
  rw [hp,hr'] at hf
  omega

theorem Formula.five_cap (h : Formula a b c) (hn : Fintype.card I ≤ 21)
    (hp : finrank F₃ P = 1) (hs : byRows P ≤ hull a s) (hw : width a s ≤ 5) :
    s.ncard ≤ 7 := by
  have := dim_perp_hull a s
  have := h.four_support14 hn (plane_normal hp) (perp_hull_le_cols hs)
    (by omega) (perp_scope _ _)
  have := ncard_parts s
  omega

theorem Formula.short_dyad (h : Formula a b c) (hn : Fintype.card I ≤ 21)
    (hx : X.rank = 1) :
    wt a X = 3 ∨ (wt a X = 5 ∧ width b (seen a X) = 4 ∧ width c (seen a X) = 4) ∨
    (wt a X = 7 ∧ width b (seen a X) = 5 ∧ width c (seen a X) = 5) ∨
    (9 ≤ wt a X ∧ 6 ≤ width b (seen a X) ∧ 6 ≤ width c (seen a X)) := by
  have he := h.small_twenty_one hn hx
  have ht := h.gives (Set.Subset.refl (seen a X))
  have hh := h.factor_rank X
  have := h.cycle.five_cap hn ((rPart_dim X).trans hx) ht.right_space
  have hc := h.flip.cycle.five_cap hn
    ((rPart_dim Xᵀ).trans (show Xᵀ.rank = 1 by rwa [rank_transpose]))
    (h.flip.gives (Set.Subset.refl (seen (flipList a) Xᵀ))).right_space
  rw [hx] at hh
  rw [seen_transpose,flip_width] at hc
  unfold wt at *
  omega

end

end

end Lemmata.MatmulRank23.Ternary

namespace Lemmata.MatmulRank23.Ternary.Five

open Hyper Matrix Module Submodule Finset
open scoped Classical

noncomputable section

variable {K I : Type} [Field K] [Fintype I] {a b c : I → M K} {X Y Z : M K}
    {P Q L : Lines K} {S T : Family K} {p q r x y z : V K} {s t u : Set I}

section

variable {a b c : I → M F₃} {X Y Z : M F₃} {P Q L : Lines F₃}
    {S T : Family F₃} {i j k : I}

/-- The cut associated with a weight-five read of the third list. The
inside indices are u and the square has active set s. -/
structure Slice (a b c : I → M F₃) (u s : Set I) (P Q : Lines F₃) (Z : M F₃) : Prop
    extends SquareFrame a b c u s P Q where
  count : Fintype.card I ≤ 21
  rank : Z.rank = 1
  support : seen c Z = u
  size : u.ncard = 5
  outer : uᶜ.ncard = 16

theorem make_slice (h : Formula a b c) (hn : Fintype.card I ≤ 21)
    (hz : Z.rank = 1) (hw : wt c Z = 5) : ∃ u s P Q, Slice a b c u s P Q Z := by
  let u := seen c Z
  let P := normal (rPart Z)
  have he := h.cycle.cycle.short_dyad hn hz
  have ha : width a u = 4 := by unfold u; omega
  have hd := dim_perp_hull a u
  have hp : finrank F₃ P = 2 := plane_normal ((rPart_dim Z).trans hz)
  have hl : perp (hull a u) ≤ byCols P :=
    perp_hull_le_cols (h.cycle.cycle.gives (Set.Subset.refl u)).right_space
  have hm := perp_scope a u
  have hh := h.five_support hn hp hl (by omega) (Set.Subset.refl _)
  have := ncard_parts u
  have : u.ncard = 5 := hw
  have := Set.ncard_mono hm
  obtain ⟨Q,hq,hi⟩ := h.five_rectangle hn hp hl (by omega) (by omega)
  exact ⟨u,_,P,Q,⟨h,hp,hq,by omega,hl,Set.eq_of_subset_of_ncard_le hm (by omega),hi,rfl⟩,
    hn,hz,rfl,hw,by omega⟩

namespace Slice

theorem upper (H : Slice a b c u s P Q Z) : s.ncard ≤ 16 :=
  (Set.ncard_mono H.subset).trans H.outer.le

theorem lower (H : Slice a b c u s P Q Z) : 14 ≤ s.ncard :=
  H.formula.four_support14 H.count H.left inf_le_left
    (by rw [rect_dim H.left,H.right]) H.scope.le

theorem c_full (H : Slice a b c u s P Q Z) : width c s = 8 ∧ width c uᶜ = 8 := by
  have hc := H.short.has_plane H.left inf_le_left (by rw [rect_dim H.left,H.right])
  have := H.formula.cycle.cycle.plane_eight H.count H.left hc
    ((by decide : 12 ≤ 14).trans H.lower)
  have hf := (five_lb I H.left H.block H.dim.ge).output H.long (cols_sends H.block)
  rw [H.outer,cols_dim,H.left] at hf
  have := width_mono c H.subset
  omega

theorem cutSquare (H : Slice a b c u s P Q Z) : SquareCut a b c u s P Q where
  toSquareFrame := H.toSquareFrame
  tight := by rw [H.c_full.1,H.outer]
  four hl hd ha := by
    have := H.formula.four_support13 H.count H.left hl hd ha
    have := H.outer
    omega
  ruling hv := by
    have := H.formula.cycle.cycle.ruling_support14' H.count (normal_line H.left) hv
    have := H.c_full.1
    have := H.size
    omega

theorem square (H : Slice a b c u s P Q Z) : Square a b c s P Q := H.cutSquare.square

theorem b_dim (H : Slice a b c u s P Q Z) : width b s + 7 = s.ncard := by
  have := H.square.count
  have := H.c_full.1
  omega

end Slice

end

variable {a b c : I → M F₃} {X Y Z : M F₃} {P Q L : Lines F₃}
    {S T : Family F₃} {i j k : I}

namespace Slice

theorem large (H : Slice a b c u s P Q Z) (hi : i ∈ s)
    (hm : 4 ≤ (cell a (rectangle P Q) i).ncard) :
    s.ncard = 16 ∧ (cell a (rectangle P Q) i).ncard = 5 ∧
    readWidth b (byCols (normal Q)) (s \ cell a (rectangle P Q) i) ≤ 1 := by
  let G := cell a (rectangle P Q) i
  let T := cut a (rectangle P Q) i
  have hd : finrank F₃ T = 3 := by
    have hh := dim_cut a (rectangle P Q) (H.scope.ge hi)
    rw [rect_dim H.left,H.right] at hh
    unfold T cut
    omega
  have he : active a T = s \ G := by
    have hi' : active a T ⊆ s := (active_mono a cut_le).trans H.scope.le
    unfold G cell
    rw [H.scope]
    exact (Set.sdiff_sdiff_cancel_left hi').symm
  have hp := H.left
  have hq := H.right
  have hG : G ⊆ s := cell_sub_active.trans H.scope.le
  have heq := Set.ncard_sdiff_add_ncard_of_subset hG
  have hc := H.formula.computes he.le
  have hb := square_right hp hq hc cut_le hd.ge
  have hz := square_left hp hq hc cut_le hd.ge
  have hh := (square_hyperplane_lb I hp hq cut_le hd).joint hc he.ge
    (cut_le.trans inf_le_left) (cut_le.trans inf_le_right)
  rw [hp,hq] at hh
  have hn := H.formula.square_hyperplane_support H.count hp hq cut_le hd he.le
  have := H.upper
  have hG4 : 4 ≤ G.ncard := hm
  have hs : (s \ G).ncard = 11 := by
    by_contra hn'
    have hh₁ := H.formula.cycle.plane_eight' H.count hq hb (by omega)
    have hh₂ := H.formula.cycle.cycle.plane_eight H.count hp hz (by omega)
    omega
  have h₁ : 7 ≤ width b (s \ G) := by
    by_contra! hsmall
    have heq := (Submodule.eq_of_le_of_finrank_le hb (by
      rw [rows_dim,hq];exact Nat.le_of_lt_succ hsmall)).ge
    have := H.formula.cycle.physical14' H.count hq heq
    have := H.count
    have := ncard_parts (s \ G)
    omega
  have h₂ : 7 ≤ width c (s \ G) := by
    by_contra! hsmall
    have heq := (Submodule.eq_of_le_of_finrank_le hz (by
      rw [cols_dim,hp];exact Nat.le_of_lt_succ hsmall)).ge
    have := H.formula.cycle.cycle.physical14 H.count hp heq
    have := H.count
    have := ncard_parts (s \ G)
    omega
  have hd' := dim_perp_hull c (s \ G)
  have hu : active c (perp (hull c (s \ G))) ⊆ G ∪ u := by
    intro j hj
    have hj' : j ∈ active c (perp (byCols P)) := active_mono c (perp_anti hz) hj
    apply (H.cutSquare.extras_active hj').imp_left
    intro hjs
    exact by_contra fun hn => perp_scope c (s \ G) hj ⟨hjs,hn⟩
  have := (H.formula.cycle.cycle.pencil_ten H.count (normal_line hp)
    (perp_hull_le_rows hz) (by omega) hu).trans (Set.ncard_union_le _ _)
  have := H.size
  have := ruling_read hq hb
  change _ ∧ G.ncard = 5 ∧ readWidth b _ (s \ G) ≤ 1
  omega

end Slice

end

end Lemmata.MatmulRank23.Ternary.Five
