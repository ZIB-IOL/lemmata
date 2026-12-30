module

public import Lemmata.MatmulRank23.Ternary.Nineteen
public import Lemmata.MatmulRank23.Ternary.PhysicalPlanes
public import Lemmata.MatmulRank23.Ternary.RulingExtension1
public import Lemmata.MatmulRank23.Ternary.SevenExterior2

/-!
# Common estimates on triangles, supports and products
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

/-- A nonzero projected word on the mixed positions and confined
to one cell of the X,Z ruling pencil. -/
structure TriWord (c b : I → M F₃) (X Z : M F₃) (s : Set I) : Prop where
  read : ∃ D ∈ perp (byCols (cPart X)), seen c X ∩ seen b D = s
  localized : ∃ i, s ⊆ cell c (triPencil X Z) i
  nonempty : s.Nonempty

omit [Fintype I] in
theorem TriWord.subset (h : TriWord c b X Z s) : s ⊆ seen c X := by
  obtain ⟨_,_,rfl⟩ := h.read;exact Set.inter_subset_left

namespace ExactTriangle

theorem private_word (h : ExactTriangle c a b X Y Z) (hi : i ∈ triPair c X Z)
    (hi' : i ∈ active b (perp (byCols (cPart X)))) :
    ∃ t, TriWord c b X Z t ∧ t ⊆ cell c (triPencil X Z) i := by
  let L := perp (byCols (cPart X))
  let T := triPencil X Z
  let u := active c (cut c T i)
  have he : cell c T i = triPair c X Z \ u := by rw [cell,h.pair_scope]
  obtain ⟨U,hu,hui⟩ := h.pair_scope.ge hi
  have hh := (h.formula.split_count (cols_sends h.side.2) h.pair_scope
    (show active c (cut c T i) = u from rfl) cut_le h.saturated hu
    (he ▸ cell_seen hu hui)).2.2.2
  have hm : 0 < readWidth b L (triPair c X Z \ u) := by
    by_contra! hsmall
    exact (read_zero _ _ _).mp (Nat.eq_zero_of_le_zero hsmall)
      (he.le (in_cell (h.pair_scope.ge hi))) hi'
  have := read_sum b L u
  have := read_sum b L (triPair c X Z)
  obtain ⟨D,hD,hd⟩ := outside (A := L ⊓ perp (hull b u))
    (B := L ⊓ perp (hull b (triPair c X Z))) (by unfold L at *;omega)
  have ht : seen c X ∩ seen b D ⊆ cell c T i := by
    rw [he]
    exact fun _ hj => ⟨Or.inl hj.1,fun h => hj.2 (mem_perp_hull.mp hD.2 _ h)⟩
  refine ⟨_,⟨⟨D,hD.1,rfl⟩,⟨i,ht⟩,?_⟩,ht⟩
  by_contra hn
  apply hd
  refine ⟨hD.1,mem_perp_hull.mpr fun j hj => ?_⟩
  by_cases hj' : j ∈ seen c X
  · exact Classical.byContradiction fun he => hn ⟨j,hj',he⟩
  exact mem_perp'.mp hD.1 _ (h.pure_b ⟨hj.resolve_left hj',hj'⟩)

end ExactTriangle

namespace TriWord

theorem dependent (hw : TriWord c b X Z s) (h : Formula c a b) (hi : i ∈ s) :
    a i ∈ hull a (s \ {i}) := by
  by_contra hn
  obtain ⟨E,hE,hei⟩ := separator hn
  obtain ⟨D,hD,hd⟩ := hw.read
  have he := h.cycle.cycle D X E
  have hz : D * X = 0 := perp_cols_mul hD (cPart_le.mp le_rfl)
  rw [hz,Matrix.zero_mul,trace_zero,Finset.sum_eq_single i] at he
  · have hh := hd.ge hi
    exact mul_ne_zero (mul_ne_zero hh.2 hh.1) hei he.symm
  · intro j _ hji
    by_cases hj : trace (b j * D) = 0
    · rw [hj,zero_mul,zero_mul]
    by_cases hj' : trace (c j * X) = 0
    · rw [hj',mul_zero,zero_mul]
    rw [mem_perp_hull.mp hE _ ⟨hd.le ⟨hj',hj⟩,hji⟩,mul_zero]
  simp

theorem two (hw : TriWord c b X Z s) (h : Formula c a b)
    (hn : ∀ i ∈ seen c X, a i ≠ 0) : 2 ≤ s.ncard := by
  obtain ⟨i,hi⟩ := hw.nonempty
  by_contra! hsmall
  have hl : hull a (s \ {i}) ≤ ⊥ := hull_le.mpr fun j hj => False.elim
    (hj.2 ((Set.ncard_le_one (s := s)).mp (by omega) j hj.1 i hi))
  exact hn i (hw.subset hi) (hl (hw.dependent h hi))

omit [Fintype I] in
theorem site (hw : TriWord c b X Z s) (hi : i ∈ s) :
    s ⊆ cell c (triPencil X Z) i := by
  obtain ⟨j,hj⟩ := hw.localized
  rwa [← cell_eq (hj hi)]

theorem three (hw : TriWord c b X Z s) (h : TriangleData c a b X Y Z)
    (hl : LeastSupport c (triPencil X Z)) : 3 ≤ s.ncard := by
  have he := hw.two h.formula (fun _ hi =>
    hl.nonzero h.formula (seen_active c in_triPencil hi))
  obtain ⟨i,hi,j,hj,hij⟩ := (Set.one_lt_ncard (s := s)).mp he
  have hh := hl.apart h.formula (seen_active c in_triPencil (hw.subset hi))
    (hw.site hi hj) hij
  by_contra! hn
  have := delete_size hi
  have ht : hull a (s \ {i}) ≤ F₃ ∙ a j := by
    refine hull_le.mpr fun k hk => ?_
    have he := (Set.ncard_le_one (s := s \ {i})).mp (by omega) k hk j ⟨hj,hij.symm⟩
    rw [he];exact mem_span_singleton_self _
  exact hh.2 (ht (hw.dependent h.formula hi))

theorem pencil_cut (hw : TriWord c b X Z s) (h : TriangleData c a b X Y Z) :
    ∃ U ∈ triPencil X Z, Apart F₃ X U ∧ seen c U ⊆ triPair c X Z \ s := by
  obtain ⟨i,hi⟩ := hw.nonempty
  have hxi := hw.subset hi
  have hti := seen_active c (in_triPencil (Z := Z)) hxi
  have hd : 0 < finrank F₃ (cut c (triPencil X Z) i) := by
    have := dim_cut c _ hti
    have := h.side.1.dim
    unfold cut triPencil at *;omega
  obtain ⟨U,hU,hu⟩ := nonzero_of_dim hd
  refine ⟨U,hU.1,⟨h.side.1.1,fun hh => ?_⟩,fun j hj =>
    ⟨h.pair_scope.le (seen_active c hU.1 hj),fun he => (hw.site hi he).2 ⟨U,hU,hj⟩⟩⟩
  obtain ⟨r,rfl⟩ := mem_span_singleton.mp hh
  have he : trace (c i * (r • X)) = 0 := hU.2
  rw [Matrix.mul_smul,trace_smul,smul_eq_mul] at he
  rw [(mul_eq_zero.mp he).resolve_right hxi,zero_smul] at hu
  exact hu rfl

end TriWord

omit [Fintype I] in
theorem TriWord.read_dual (hw : TriWord (flipList c) (flipList a) Xᵀ Yᵀ t) :
    ∃ D ∈ perp (byRows (rPart X)), seen c X ∩ seen a D = t := by
  obtain ⟨D,hD,hd⟩ := hw.read
  refine ⟨Dᵀ,?_,?_⟩
  · rw [perp_rows,← flip_rows]
    rw [perp_cols,cPart,mulVecLin_transpose] at hD
    simpa [rPart]
  rw [← seen_transpose a Dᵀ,transpose_transpose,← seen_transpose c X]
  exact hd

theorem TriWord.meet (hw : TriWord c b X Z s)
    (ht : TriWord (flipList c) (flipList a) Xᵀ Yᵀ t)
    (h : Formula c a b) (hi : i ∈ s ∩ t) : 2 ≤ (s ∩ t).ncard := by
  obtain ⟨D,hD,hd⟩ := hw.read
  obtain ⟨E,_,he⟩ := ht.read_dual
  have hh := h.cycle.cycle D X E
  have hz : D * X = 0 := perp_cols_mul hD (cPart_le.mp le_rfl)
  by_contra! hsmall
  rw [hz,Matrix.zero_mul,trace_zero,Finset.sum_eq_single i] at hh
  · have hm := hd.ge hi.1
    exact mul_ne_zero (mul_ne_zero hm.2 hm.1) (he.ge hi.2).2 hh.symm
  · intro j _ hji
    by_cases hj : trace (b j * D) = 0
    · rw [hj,zero_mul,zero_mul]
    by_cases hj' : trace (c j * X) = 0
    · rw [hj',mul_zero,zero_mul]
    by_cases hj'' : trace (a j * E) = 0
    · rw [hj'',mul_zero]
    exact (hji ((Set.ncard_le_one (s := s ∩ t)).mp (by omega) j
      ⟨hd.le ⟨hj',hj⟩,he.le ⟨hj',hj''⟩⟩ _ hi)).elim
  simp

theorem TriangleData.varying_in (h : TriangleData c a b X Y Z)
    (hx : byRows (rPart X) ≤ T) (hz : ∀ D, D * Z ∈ T) : 6 ≤ finrank F₃ T := by
  have hh : byRows (rPart Z) ≤ T := by
    rw [← image_right];rintro _ ⟨D,rfl⟩;exact hz D
  obtain ⟨p,x,q,y,hp,hq,rfl,rfl,rfl⟩ := h.frame
  rw [rPart_dy hp.1] at hx hh
  have he : byRows (F₃ ∙ q ⊔ F₃ ∙ y) ≤ T := by
    refine rows_le_iff.mpr fun w hw v => ?_
    obtain ⟨d,e,rfl⟩ := hq.expand hq.dim
      (mem_sup_left (mem_span_singleton_self _)) (mem_sup_right (mem_span_singleton_self _)) hw
    unfold dy;rw [vecMulVec_add,vecMulVec_smul,vecMulVec_smul]
    exact add_mem (smul_mem _ _ (rows_ray.mp hx v)) (smul_mem _ _ (rows_ray.mp hh v))
  have hd := finrank_mono he
  rw [rows_dim,hq.dim] at hd
  exact hd

theorem TriWord.escape (hw : TriWord c b X Z s)
    (ht : TriWord (flipList c) (flipList a) Xᵀ Yᵀ t)
    (h : ExactTriangle c a b X Y Z) (ha : width a (triPair c X Z) ≤ 6) : ¬ t ⊆ s := by
  intro hts
  obtain ⟨E,hE,he⟩ := ht.read_dual
  let L := byRows (rPart X) ⊔ hull a (seen c X \ s)
  have hl : L < hull a (seen c X) := by
    refine lt_of_le_not_ge (sup_le (h.formula.gives (.refl _)).right_space
      (hull_mono _ Set.sdiff_subset)) (fun hg => ?_)
    have hu : E ∈ perp (hull a (seen c X)) := by
      apply perp_anti hg
      apply mem_perp'.mpr
      rintro _ hd
      obtain ⟨D,hD,U,hU,rfl⟩ := mem_sup.mp hd
      have hh : E ∈ perp (hull a (seen c X \ s)) := by
        refine mem_perp_hull.mpr fun i hi => ?_
        exact Classical.byContradiction fun hj => hi.2 (hts (he.le ⟨hi.1,hj⟩))
      rw [Matrix.add_mul,trace_add,mem_perp'.mp hE _ hD,mem_perp'.mp hh _ hU,add_zero]
    obtain ⟨i,hi⟩ := ht.nonempty
    exact (he.ge hi).2 (mem_perp_hull.mp hu _ (he.ge hi).1)
  let T := L ⊔ hull a (triExtra c X Z)
  have hx : byRows (rPart X) ≤ T := le_sup_left.trans le_sup_left
  obtain ⟨U,hU,hxu,hh⟩ := hw.pencil_cut h.toTriangleData
  have hm : hull a (triPair c X Z \ s) ≤ T := by
    refine hull_le.mpr fun i hi => ?_
    by_cases hxi : i ∈ seen c X
    · exact mem_sup_left (mem_sup_right (mem_hull _ ⟨hxi,hi.2⟩))
    exact mem_sup_right (mem_hull _ ⟨hi.1.resolve_left hxi,hxi⟩)
  have hd : 6 ≤ finrank F₃ T := by
    refine h.varying_in hx fun D => ?_
    obtain ⟨r,u,hu⟩ := hxu.expand h.side.1.dim in_triPencil hU in_triPencil'
    have h₁ : D * X ∈ byRows (rPart X) := by rw [← image_right];exact ⟨D,rfl⟩
    have h₂ : D * U ∈ byRows (rPart U) := by rw [← image_right];exact ⟨D,rfl⟩
    rw [hu,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_smul]
    exact add_mem (smul_mem _ _ (hx h₁))
      (smul_mem _ _ (hm ((h.formula.gives hh).right_space h₂)))
  have he : finrank F₃ L < width a (seen c X) := finrank_lt_finrank_of_lt hl
  have hh : finrank F₃ T ≤ finrank F₃ L + width a (triExtra c X Z) := dim_join _ _
  have := h.gain_z
  have := width_le a (triExtra c X Z)
  omega

/-- Occupancy at seven mixed positions. Two disjoint triples cannot
coexist with two disjoint sets that meet each triple in at least two or zero
positions and cannot be contained in either triple. -/
theorem seven_intersections {A B C D m : Set I}
    (hm : m.ncard = 7) (hA : A ⊆ m) (hB : B ⊆ m)
    (hC : C ⊆ m) (hD : D ⊆ m) (hab : Disjoint A B) (hcd : Disjoint C D)
    (ha : A.ncard = 3) (hb : B.ncard = 3) (hc : 2 ≤ C.ncard) (hd : 2 ≤ D.ncard)
    (hu : ¬C ⊆ A) (hv : ¬C ⊆ B) (hw : ¬D ⊆ A) (hz : ¬D ⊆ B)
    (hac : ∀ i ∈ A ∩ C, 2 ≤ (A ∩ C).ncard) (had : ∀ i ∈ A ∩ D, 2 ≤ (A ∩ D).ncard)
    (hbc : ∀ i ∈ B ∩ C, 2 ≤ (B ∩ C).ncard) (hbd : ∀ i ∈ B ∩ D, 2 ≤ (B ∩ D).ncard) :
    False := by
  let R := m \ (A ∪ B)
  have hr : R.ncard ≤ 1 := by
    have := Set.ncard_sdiff_add_ncard_of_subset (Set.union_subset hA hB)
    rw [Set.ncard_union_eq hab] at this
    unfold R;omega
  have he (U : Set I) (hn : U.ncard = 3)
      (hx : ∀ i ∈ U ∩ C, 2 ≤ (U ∩ C).ncard)
      (hy : ∀ i ∈ U ∩ D, 2 ≤ (U ∩ D).ncard) : Disjoint U C ∨ Disjoint U D := by
    by_contra! h
    obtain ⟨i,hi,hic⟩ := Set.not_disjoint_iff.mp h.1
    obtain ⟨j,hj,hjd⟩ := Set.not_disjoint_iff.mp h.2
    have := hx i ⟨hi,hic⟩
    have := hy j ⟨hj,hjd⟩
    have hh := Set.ncard_mono (Set.union_subset
      (show U ∩ C ⊆ U from Set.inter_subset_left)
      (show U ∩ D ⊆ U from Set.inter_subset_left))
    rw [Set.ncard_union_eq (hcd.mono Set.inter_subset_right Set.inter_subset_right)] at hh
    omega
  have hf {U V} (hu : U ⊆ m) (hv : Disjoint V U)
      (hn : ¬ U ⊆ A) (hW : V = B) : ∃ i ∈ R, i ∈ U := by
    subst V
    obtain ⟨i,hi,hi'⟩ := Set.not_subset.mp hn
    exact ⟨i,⟨hu hi,fun h => Set.disjoint_left.mp hv (h.resolve_left hi') hi⟩,hi⟩
  have hg {U} (hs : U ⊆ m) (hl : Disjoint A U) (hn : ¬ U ⊆ B) : ∃ i ∈ R, i ∈ U := by
    obtain ⟨i,hi,hi'⟩ := Set.not_subset.mp hn
    exact ⟨i,⟨hs hi,fun h => Set.disjoint_left.mp hl (h.resolve_right hi') hi⟩,hi⟩
  have ht {U} (hs : U ⊆ m) (hl : Disjoint A U) (hn : Disjoint B U)
      (hu : 2 ≤ U.ncard) : False := by
    have hh := Set.ncard_mono (show U ⊆ R from fun _ hi => ⟨hs hi,
      fun h => Set.disjoint_left.mp (Disjoint.union_left hl hn) h hi⟩)
    omega
  rcases he A ha hac had with h₁|h₁ <;> rcases he B hb hbc hbd with h₂|h₂
  · exact ht hC h₁ h₂ hc
  · obtain ⟨i,hi,hic⟩ := hg hC h₁ hv
    obtain ⟨j,hj,hjd⟩ := hf hD h₂ hw rfl
    exact Set.disjoint_left.mp hcd hic (((Set.ncard_le_one (s := R)).mp hr j hj i hi) ▸ hjd)
  · obtain ⟨i,hi,hic⟩ := hf hC h₂ hu rfl
    obtain ⟨j,hj,hjd⟩ := hg hD h₁ hz
    exact Set.disjoint_left.mp hcd hic (((Set.ncard_le_one (s := R)).mp hr j hj i hi) ▸ hjd)
  exact ht hD h₁ h₂ hd

end

section

variable {I : Type} [Fintype I] {a b c : I → M F₃} {X Y Z : M F₃}
    {S T : Family F₃} {P Q L : Lines F₃} {p x z q y u v r : V F₃}
    {s t w : Set I} {i j k l e : I}

omit [Fintype I] in
/-- At equality every evaluation on one part is realized by a test
vanishing on the other part. -/
theorem read_isolate (c : I → M F₃) (S : Family F₃) (s t : Set I)
    (he : readWidth c S s = readWidth c S (s \ t) + readWidth c S t)
    (hz : Z ∈ S) :
    ∃ W ∈ S, (∀ i ∈ s \ t, trace (c i * W) = trace (c i * Z)) ∧
      (∀ i ∈ t, trace (c i * W) = 0) := by
  have hh : S.map (words c (s \ t)) ≤ (S ⊓ perp (hull c t)).map (words c (s \ t)) := by
    refine (Submodule.eq_of_le_of_finrank_le (map_mono inf_le_left) ?_).ge
    change readWidth c S (s \ t) ≤ readWidth c (S ⊓ perp (hull c t)) (s \ t)
    have := read_drop c S s t
    omega
  obtain ⟨W,hW,hw⟩ := hh (show words c (s \ t) Z ∈ S.map (words c (s \ t)) from ⟨Z,hz,rfl⟩)
  exact ⟨W,hW.1,fun j hj => congrFun hw ⟨j,hj⟩,mem_perp_hull.mp hW.2⟩

/-- Nonzero pairwise nonproportional ternary labels in a cell. -/
theorem LeastSupport.ternary_cell (hl : LeastSupport a S) (h : Formula a b c) (i : I) :
    2 * (cell a S i).ncard < 3 ^ width b (cell a S i) := by
  let t := cell a S i
  let f : F₃ˣ × t → hull b t := fun z =>
    ⟨(z.1 : F₃) • b z.2,smul_mem _ _ (mem_hull b z.2.property)⟩
  have he : Function.Injective f := by
    rintro ⟨r,j,hj⟩ ⟨u,k,hk⟩ he
    have hh : (r : F₃) • b j = (u : F₃) • b k := congrArg Subtype.val he
    have hjk : j = k := by
      by_contra hn
      apply (hl.apart h hj.1 ((cell_eq hj).le hk) hn).2
      apply (smul_mem_iff _ r.ne_zero).mp
      rw [hh]
      exact smul_mem _ _ (mem_span_singleton_self _)
    subst k
    have : r = u := Units.ext (smul_left_injective F₃ (hl.nonzero h hj.1) hh)
    subst u;rfl
  have hn : ¬ Function.Surjective f := by
    intro hs
    obtain ⟨⟨r,j,hj⟩,he⟩ := hs 0
    exact smul_ne_zero r.ne_zero (hl.nonzero h hj.1) (congrArg Subtype.val he)
  have := Fintype.card_lt_of_injective_not_surjective f he hn
  rw [Fintype.card_prod,Fintype.card_units,Set.fintypeCard_eq_ncard,
    Module.card_eq_pow_finrank (K := F₃) (V := hull b t),show Fintype.card F₃ = 3 by decide] at this
  exact this

omit [Fintype I] in
theorem read_disjoint (ha : T ≤ hull a s) (hS : T ⊓ S = ⊥) :
    finrank F₃ T ≤ readWidth a (perp S) s := by
  have he : perp (T ⊔ S) = perp S ⊓ perp T := by
    refine le_antisymm (le_inf (perp_anti le_sup_right) (perp_anti le_sup_left)) ?_
    exact le_perp.mp (sup_le (le_perp.mp inf_le_right) (le_perp.mp inf_le_left))
  have hr := read_sum a (perp S) s
  have hh := finrank_mono (inf_le_inf_left (perp S) (perp_anti ha))
  rw [← he] at hh
  have := perp_dim (T ⊔ S)
  have := perp_dim S
  have ht := finrank_sup_add_finrank_inf_eq T S
  rw [hS,finrank_bot] at ht
  omega

omit [Fintype I] in
theorem no_mul_into (hx : X ∈ byCols (F₃ ∙ x)) (hy : Y *ᵥ x ∉ P)
    (hz : Y * X ∈ byCols P) : X = 0 := by
  ext i j
  obtain ⟨r,hr⟩ := mem_span_singleton.mp (mem_cols.mp hx j)
  have he : (Y * X)ᵀ j = r • (Y *ᵥ x) := by
    rw [← mulVec_smul,hr];rfl
  have hu := mem_cols.mp hz j
  rw [he] at hu
  have : r = 0 := by_contra fun hn => hy ((smul_mem_iff _ hn).mp hu)
  rw [this,zero_smul] at hr
  exact (congrFun hr i).symm

namespace TightRay

abbrev domain (a b : I → M F₃) (s : Set I) (P : Lines F₃) (i : I) :=
  perp (hull b (s \ group a P i))

end TightRay

omit [Fintype I] in
theorem read_strict (ht : t ⊆ s) (hv : Z ∈ S) (hi : i ∈ s) (hi' : i ∈ seen c Z)
    (hu : ∀ j ∈ t, trace (c j * Z) = 0) : readWidth c S t < readWidth c S s := by
  have hh : S ⊓ perp (hull c s) < S ⊓ perp (hull c t) := by
    refine lt_of_le_not_ge (inf_le_inf_left _ (perp_anti (hull_mono c ht))) ?_
    intro he
    exact hi' (mem_perp_hull.mp (he ⟨hv,mem_perp_hull.mpr hu⟩).2 _ hi)
  have := finrank_lt_finrank_of_lt hh
  have := read_sum c S s
  have := read_sum c S t
  omega

theorem Formula.read_orth_cross (h : Formula c a b) (hx : s ∩ seen c X ⊆ t)
    (ht : t ⊆ s ∩ seen c X)
    (hz : ∀ Y ∈ S, ∀ Z ∈ T, trace (X * Y * Z) = 0)
    (hh : ∀ Y ∈ S, ∀ Z ∈ T, ∀ i ∈ sᶜ, trace (a i * Y) * trace (b i * Z) = 0) :
    readWidth a S t + readWidth b T t ≤ t.ncard := by
  refine h.orth_on (ht.trans Set.inter_subset_right) hz ?_
  rintro Y hy Z hz' i ⟨⟨hc,ha⟩,hb⟩
  exact hx ⟨by_contra (fun hi => mul_ne_zero ha hb (hh Y hy Z hz' i hi)),hc⟩

section

open TightRay

omit [Fintype I] in
theorem read_restrict (ht : t ⊆ s) (h : width b s ≤ readWidth b S s) :
    width b t ≤ readWidth b S t := by
  have hh : S ⊔ perp (hull b s) = ⊤ := by
    refine Submodule.eq_of_le_of_finrank_le le_top ?_
    have he := finrank_sup_add_finrank_inf_eq S (perp (hull b s))
    have := read_sum b S s
    have := dim_perp_hull b s
    rw [finrank_top,dimM]
    omega
  have hv := finrank_mono (show (⊤ : Family F₃) ≤ S ⊔ perp (hull b t) by
    rw [← hh]
    exact sup_le_sup_left (perp_anti (hull_mono b ht)) _)
  rw [finrank_top,dimM] at hv
  have he := finrank_sup_add_finrank_inf_eq S (perp (hull b t))
  have := read_sum b S t
  have := dim_perp_hull b t
  omega

end

omit [Fintype I] in
theorem hull_union_eq (a : I → M F₃) (s t : Set I) :
    hull a (s ∪ t) = hull a s ⊔ hull a t := by
  rw [hull,hull,hull,Set.image_union,span_union]

theorem row_disjoint {U : Family F₃} (hp : finrank F₃ P = 1) (hq : finrank F₃ Q = 1)
    (hpq : P ≠ Q) (hl : T ≤ byRows P) (hu : U ≤ byRows Q) : T ⊓ U = ⊥ := by
  refine eq_bot_iff.mpr fun X hX => ?_
  by_contra hn
  have hr := rank_nonzero (X := X) hn
  have h₁ := Submodule.eq_of_le_of_finrank_le (rPart_le.mpr (hl hX.1))
    (by rw [rPart_dim,hp];exact hr)
  have h₂ := Submodule.eq_of_le_of_finrank_le (rPart_le.mpr (hu hX.2))
    (by rw [rPart_dim,hq];exact hr)
  exact hpq (h₁.symm.trans h₂)

omit [Fintype I] in
theorem active_ray (a : I → M F₃) (X : M F₃) : active a (F₃ ∙ X) = seen a X := by
  apply Set.Subset.antisymm
  · rintro i ⟨Y,hy,hi⟩
    obtain ⟨d,rfl⟩ := mem_span_singleton.mp hy
    intro he
    change trace (a i * X) = 0 at he
    change trace (a i * (d • X)) ≠ 0 at hi
    simp [he] at hi
  exact fun _ hi => ⟨X,mem_span_singleton_self _,hi⟩

omit [Fintype I] in
theorem cell_ray (hi : i ∈ seen a X) (hj : j ∈ seen a X) : j ∈ cell a (F₃ ∙ X) i := by
  refine ⟨(active_ray a X).ge hj,?_⟩
  rintro ⟨Y,hy,hj'⟩
  obtain ⟨d,rfl⟩ := mem_span_singleton.mp hy.1
  have hh : trace (a i * (d • X)) = 0 := hy.2
  rw [Matrix.mul_smul,trace_smul,smul_eq_mul] at hh
  have hd : d = 0 := (mul_eq_zero.mp hh).resolve_right hi
  change trace (a j * (d • X)) ≠ 0 at hj'
  simp [hd] at hj'

end

variable {I : Type} [Fintype I] {a b c : I → M F₃} {X Y Z : M F₃}
    {S T : Family F₃} {P Q L : Lines F₃} {p x z q y r : V F₃}
    {s t w u v : Set I} {i j k l e : I}

namespace SixFace

open Hyper Five

namespace Center

open High

omit [Fintype I] in
theorem width_cut (a : I → M F₃) (s t : Set I) :
    width a (s ∪ t) + width a (s ∩ t) ≤ width a s + width a t := by
  have he := finrank_mono (le_inf (hull_mono a (Set.inter_subset_left (s := s) (t := t)))
    (hull_mono a Set.inter_subset_right))
  rw [width,hull,Set.image_union,span_union]
  exact (Nat.add_le_add_left he _).trans (finrank_sup_add_finrank_inf_eq _ _).le

end Center

end SixFace

open Hyper High

theorem Uniform.any_five (hu : Uniform I 5) (h : Formula a b c) (hx : X ≠ 0) :
    5 ≤ wt a X ∧ (wt a X ≤ 5 → X.rank = 1) := by
  have := rank_nonzero hx
  have := h.weight X
  have := (hu h).fst X
  omega

namespace FiveOuter

abbrev focus (b : I → M F₃) (s t : Set I) := perp (hull b (s \ t))
abbrev omitOn (a : I → M F₃) (S : Family F₃) (t : Set I) := S ⊓ perp (hull a t)

omit [Fintype I] in
theorem focus_scope (b : I → M F₃) (s t : Set I) : active b (focus b s t) ⊆ sᶜ ∪ t :=
  fun _ hi => or_iff_not_imp_left.mpr fun hs => by_contra fun ht =>
    perp_scope b _ hi ⟨not_not.mp hs,ht⟩

abbrev rawWord (a c : I → M F₃) (S : Family F₃) (s : Set I) (Z : M F₃) : Space F₃ s :=
  (S.map (words a s)).map (scale (words c s Z))

def relations (a c : I → M F₃) (S T : Family F₃) (s : Set I) : Space F₃ s :=
  ⨆ Z ∈ T, rawWord a c S s Z

def pull {s t : Set I} (ht : t ⊆ s) : (s → F₃) →ₗ[F₃] (t → F₃) where
  toFun f i := f ⟨i.val,ht i.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype I] in
theorem pull_raw (ht : t ⊆ s) (a c : I → M F₃) (S : Family F₃) (Z : M F₃) :
    (rawWord a c S s Z).map (pull ht) = rawWord a c S t Z := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨_,⟨_,⟨X,hx,rfl⟩,rfl⟩,rfl⟩
    exact ⟨_,⟨X,hx,rfl⟩,rfl⟩
  rintro _ ⟨_,⟨X,hx,rfl⟩,rfl⟩
  exact ⟨_,⟨_,⟨X,hx,rfl⟩,rfl⟩,rfl⟩

omit [Fintype I] in
theorem pull_relations (ht : t ⊆ s) (a c : I → M F₃) (S T : Family F₃) :
    (relations a c S T s).map (pull ht) = relations a c S T t := by
  simp only [relations,Submodule.map_iSup,pull_raw]

omit [Fintype I] in
theorem raw_sub (a c : I → M F₃) (S : Family F₃) (s : Set I) (hz : Z ∈ T) :
    rawWord a c S s Z ≤ relations a c S T s :=
  le_iSup_of_le Z (le_iSup_of_le hz le_rfl)

omit [Fintype I] in
theorem raw_size (a : I → M F₃) (S : Family F₃) (ht : t ⊆ seen c Z) :
    finrank F₃ (rawWord a c S t Z) = readWidth a S t :=
  dim_inj _ _ (scale_inj (fun i => ht i.property : ∀ i : t, words c t Z i ≠ 0))

theorem rank_pair (a c : I → M F₃) (S : Family F₃)
    (ht : t ⊆ s) (hz : Z ∈ T) (hi : t ⊆ seen c Z)
    (hy : Y ∈ T) (hw : w ⊆ s) (hw' : w ⊆ seen c Y) (ha : t ⊆ (seen c Y)ᶜ) :
    readWidth a S t + readWidth a S w ≤ finrank F₃ (relations a c S T s) := by
  let R := relations a c S T s
  let f := pull ht
  have h₁ : readWidth a S t ≤ finrank F₃ (R.map f) := by
    rw [← raw_size a S hi,show R.map f = relations a c S T t from pull_relations ht _ _ _ _]
    exact finrank_mono (raw_sub _ _ _ _ hz)
  have h₂ : rawWord a c S s Y ≤ R ⊓ f.ker := by
    refine le_inf (raw_sub _ _ _ _ hy) ?_
    rintro _ ⟨_,⟨X,hx,rfl⟩,rfl⟩
    refine LinearMap.mem_ker.mpr (funext fun i => ?_)
    exact mul_eq_zero_of_left (not_not.mp (ha i.property)) _
  have hx := finrank_map_le (pull hw) (rawWord a c S s Y)
  rw [pull_raw,raw_size a S hw'] at hx
  exact (Nat.add_le_add h₁ (hx.trans (finrank_mono h₂))).trans (dim_map f R).le

omit [Fintype I] in
theorem group_cover {g : Set I} (hd : finrank F₃ T = 2)
    (ha : active (maskList c s) T = u) (hz : Z ∈ T) (hz0 : Z ≠ 0)
    (hg : g ⊆ u \ seen (maskList c s) Z) :
    g ⊆ (seen c Z)ᶜ ∧ ∃ Y ∈ T, Apart F₃ Z Y ∧ g ⊆ seen c Y := by
  obtain ⟨Y,hy,hzy⟩ := pair_inside hd.ge hz hz0
  have hh := (hzy.seen_union hd hz hy (maskList c s)).trans ha
  have hs := (hg.trans Set.sdiff_subset).trans (ha.ge.trans (mask_sub _ _ _))
  refine ⟨fun _ h hh => (hg h).2 ((mask_seen c s Z).ge ⟨hs h,hh⟩),Y,hy,hzy,hg.trans ?_⟩
  rw [← hh,mask_seen,mask_seen]
  exact fun _ h => (h.1.resolve_left h.2).2

/-- On one pencil group the product words have the same dimension
as the first list restricted there. On adding the complementary
positions we gain at least the rank read on those positions. -/
theorem group_rank (a : I → M F₃) (S : Family F₃) {g : Set I}
    (hd : finrank F₃ T = 2) (ha : active (maskList c s) T = u)
    (hz : Z ∈ T) (hz0 : Z ≠ 0) (hg : g ⊆ u \ seen (maskList c s) Z) :
    finrank F₃ (relations a c S T g) = readWidth a S g ∧
    readWidth a S g + readWidth a S (seen (maskList c s) Z)
      ≤ finrank F₃ (relations a c S T s) := by
  obtain ⟨hi,Y,hy,hzy,he⟩ := group_cover hd ha hz hz0 hg
  have hs : g ⊆ s := (hg.trans Set.sdiff_subset).trans (ha.ge.trans (mask_sub _ _ _))
  have hw : relations a c S T g = rawWord a c S g Y := by
    refine le_antisymm (iSup_le fun X => iSup_le fun hX => ?_) (raw_sub _ _ _ _ hy)
    obtain ⟨u,v,rfl⟩ := hzy.expand hd hz hy hX
    rintro _ ⟨_,⟨B,hB,rfl⟩,rfl⟩
    refine ⟨_,⟨v • B,smul_mem _ _ hB,rfl⟩,?_⟩
    have hv : words c g Z = 0 := funext fun i => not_not.mp (hi i.property)
    rw [map_add,map_smul (words c g),map_smul (words c g),hv,smul_zero,zero_add,map_smul (words a g)]
    exact (mul_smul_comm _ _ _).trans (smul_mul_assoc _ _ _).symm
  rw [hw,raw_size a S he]
  exact ⟨rfl,rank_pair _ _ _ hs hy he hz (by rw [mask_seen];exact Set.inter_subset_left)
    (by rw [mask_seen];exact Set.inter_subset_right) hi⟩

end FiveOuter

open FiveOuter

variable {u : Set I}

theorem Formula.inter_dot (h : Formula a b c) (hV : seen a X ∩ seen c Z ⊆ u) (Y : M F₃) :
    (words b u Y) ⬝ᵥ (words c u Z * words a u X) = trace (X * Y * Z) := by
  rw [dotProduct_comm,trace_mul_cycle]
  exact (h.cycle.cycle.projected_trace
    (fun _ hi => hV ⟨hi.1.2,hi.1.1⟩ : seen c Z ∩ seen a X ∩ seen b Y ⊆ u)).symm

theorem Formula.inter_ann (h : Formula a b c) (he : S ≤ byCols P)
    (ht : T ≤ perp (byCols P))
    (hs : active a S ∩ active c T ⊆ u) :
    relations a c S T u ≤ ann (words b u).range := by
  refine iSup_le fun Z => iSup_le fun hz => ?_
  rintro _ ⟨_,⟨A,hA,rfl⟩,rfl⟩
  apply mem_ann.mpr
  rintro _ ⟨Y,rfl⟩
  rw [dotProduct_comm,scale,LinearMap.mulLeft_apply,
    h.inter_dot ((Set.inter_subset_inter (seen_active a hA) (seen_active c hz)).trans hs)]
  exact mem_perp'.mp (ht hz) _ (cols_sends he hA Y)

namespace AtRead

omit [Fintype I] in
theorem swap_le : relations a b S T s ≤ relations b a T S s := by
  refine iSup_le fun Y => iSup_le fun hy => ?_
  rintro _ ⟨_,⟨A,hA,rfl⟩,rfl⟩
  apply raw_sub _ _ _ _ hA
  exact ⟨_,⟨_,hy,rfl⟩,mul_comm _ _⟩

omit [Fintype I] in
theorem swap (a b : I → M F₃) (S T : Family F₃) (s : Set I) :
    relations a b S T s = relations b a T S s := le_antisymm swap_le swap_le

/-- Every relation takes a dimension away from the complementary evaluations. -/
theorem cost (h : relations a c S T s ≤ ann (words b s).range) :
    finrank F₃ (relations a c S T s) + width b s ≤ s.ncard := by
  have := finrank_mono h
  have he := ann_dim (words b s).range
  rw [show finrank F₃ (words b s).range = width b s from read_rank _ _,Set.fintypeCard_eq_ncard] at he
  omega

/-- After restriction to t, the loss in relation rank is at most the
nullity of the complementary list. -/
theorem lower (h : relations a b S T s ≤ ann (words c s).range) (ht : t ⊆ s) :
    t.ncard + finrank F₃ (relations a b S T s) ≤
      finrank F₃ (focus c s t) + finrank F₃ (relations a b S T t) + s.ncard - 9 := by

  let f := pull ht
  let e := pull (show s \ t ⊆ s from Set.sdiff_subset)
  let R := relations a b S T s
  let U := R ⊓ f.ker
  have he : U ⊓ e.ker = ⊥ := by
    refine eq_bot_iff.mpr fun w hw => ?_
    have hf : f w = 0 := hw.1.2
    have hg : e w = 0 := hw.2
    change w = 0
    funext i
    by_cases h : i.val ∈ t
    · exact congrFun hf ⟨_,h⟩
    exact congrFun hg ⟨_,i.property,h⟩
  have hu : U.map e ≤ ann (words c (s \ t)).range := by
    rintro _ ⟨w,hw,rfl⟩
    apply mem_ann.mpr
    rintro _ ⟨Y,rfl⟩
    refine Eq.trans ?_ (mem_ann.mp (h hw.1) _ ⟨Y,rfl⟩)
    let i : ↥(s \ t) → s := fun i => ⟨i.val,i.property.1⟩
    rw [dotProduct,dotProduct]
    refine Fintype.sum_of_injective i (fun x y h => Subtype.ext (congrArg (fun z : s => z.val) h))
      _ _ ?_ (fun _ => rfl)
    intro k hk'
    have h : k.val ∈ t := by_contra fun hn => hk' ⟨⟨k.val,k.property,hn⟩,rfl⟩
    have hf : f w = 0 := hw.2
    rw [show w k = 0 from congrFun hf ⟨_,h⟩,zero_mul]
  have h₁ := ann_dim (words c (s \ t)).range
  rw [show finrank F₃ (words c (s \ t)).range = width c (s \ t) from read_rank _ _,
    Set.fintypeCard_eq_ncard] at h₁
  have h₂ := finrank_mono hu
  have h₃ := dim_map e U
  rw [he,finrank_bot] at h₃
  have h₄ := dim_map f R
  change finrank F₃ (R.map f) + finrank F₃ U = finrank F₃ R at h₄
  rw [show R.map f = relations a b S T t from pull_relations ht _ _ _ _] at h₄
  have h₅ := dim_perp_hull c (s \ t)
  have := Set.ncard_sdiff_add_ncard_of_subset ht
  change t.ncard + finrank F₃ R ≤ _
  unfold focus
  omega

/-- Evaluations supported on t are orthogonal to the projected relations. -/
theorem upper_focus (h : relations a c S T s ≤ ann (words b s).range)
    (hw : width b s = 9) (ht : t ⊆ s) :
    finrank F₃ (focus b s t) + finrank F₃ (relations a c S T t) ≤ t.ncard := by
  have he : finrank F₃ (focus b s t) = readWidth b (focus b s t) t := by
    have hh := read_drop b ⊤ s (s \ t)
    rw [Set.sdiff_sdiff_cancel_left ht,read_top,hw,read_top,top_inf_eq] at hh
    refine le_antisymm ?_ (finrank_map_le _ _)
    have := dim_perp_hull b (s \ t)
    unfold focus
    omega
  rw [he,readWidth,← pull_relations ht,← Set.fintypeCard_eq_ncard]
  apply code_orth
  rintro _ ⟨Y,hy,rfl⟩ _ ⟨x,hx,rfl⟩
  rw [dotProduct_comm]
  refine Eq.trans ?_ (mem_ann.mp (h hx) _ ⟨Y,rfl⟩)
  let i : t → s := fun i => ⟨i.val,ht i.property⟩
  rw [dotProduct,dotProduct]
  refine Fintype.sum_of_injective i (fun x y h => Subtype.ext (congrArg (fun z : s => z.val) h))
    _ _ ?_ (fun _ => rfl)
  intro k hk'
  have h : k.val ∉ t := fun hn => hk' ⟨⟨k.val,hn⟩,rfl⟩
  rw [show words b s Y k = 0 from mem_perp_hull.mp hy _ ⟨k.property,h⟩,mul_zero]

end AtRead

end

end Lemmata.MatmulRank23.Ternary
