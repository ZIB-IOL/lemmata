module

public import Lemmata.MatmulRank23.Ternary.TenLabels1

/-!
# Ten positions in a physical six-space (2 of 3)
-/

@[expose] public section

namespace Lemmata.MatmulRank23.Ternary.Cp

open Matrix Module Submodule Finset
open scoped Classical

noncomputable section

section

variable {I : Type} [Fintype I] {a b c : I → M F₃} {X Y Z D E F : M F₃}
    {S T H G : Family F₃} {P Q L R : Lines F₃} {p q r x y z u v w : V F₃}
    {s t d e f : Set I} {i j k l : I}

theorem free_reads (h : width a s = s.ncard) : Function.Surjective (words a s) := by
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  rw [words,read_rank,h,finrank_fintype_fun_eq_card,Set.fintypeCard_eq_ncard]

theorem free_dual (h : width a s = s.ncard) (hi : i ∈ s) :
    ∃ D, trace (a i * D) = 1 ∧ ∀ j ∈ s, j ≠ i → trace (a j * D) = 0 := by
  obtain ⟨D,hd⟩ := free_reads h (Pi.single ⟨i,hi⟩ 1)
  exact ⟨D,(congrFun hd ⟨i,hi⟩).trans (Pi.single_eq_same _ _),fun j hj hji =>
    (congrFun hd ⟨j,hj⟩).trans (Pi.single_eq_of_ne (fun he => hji (congrArg Subtype.val he)) _)⟩

theorem free_unique (h : width a s = s.ncard) (hi : i ∈ s) (hj : j ∈ s)
    (hij : i ≠ j) (z : F₃) : a i ≠ z • a j := by
  intro he
  obtain ⟨D,hd,hz⟩ := free_dual h hi
  rw [he,Matrix.smul_mul,trace_smul,hz _ hj hij.symm,smul_zero] at hd
  exact zero_ne_one hd

theorem free_nonzero (h : width a s = s.ncard) (hi : i ∈ s) : a i ≠ 0 := by
  intro he
  obtain ⟨D,hd,_⟩ := free_dual h hi
  rw [he,zero_mul,trace_zero] at hd
  exact zero_ne_one hd

theorem plus_one (S : Family F₃) (X : M F₃) :
    finrank F₃ ((S ⊔ F₃ ∙ X) : Family F₃) ≤ finrank F₃ S + 1 := by
  have he := finrank_sup_add_finrank_inf_eq S (F₃ ∙ X)
  have ht := finrank_span_le_card (R := F₃) ({X} : Set (M F₃))
  simp only [Set.toFinset_singleton,card_singleton] at ht
  omega

namespace Atomic

variable (h : Atomic c a b X)
include h

theorem free_a : width a (seen c X) = (seen c X).ncard := by
  rw [width,h.rows,rows_dim,h.rline,h.three]

theorem free_b : width b (seen c X) = (seen c X).ncard := by
  rw [width,h.cols,cols_dim,h.cline,h.three]

theorem nz_a (hi : i ∈ seen c X) : a i ≠ 0 := free_nonzero h.free_a hi

theorem nz_b (hi : i ∈ seen c X) : b i ≠ 0 := free_nonzero h.free_b hi

theorem disjoint (hY : Atomic c a b Y) (hne : rPart X ≠ rPart Y) :
    Disjoint (seen c X) (seen c Y) := by
  apply Set.disjoint_left.mpr
  intro i hi hj
  exact h.nz_a hi (different_rulings h.rank hY.rank hne (h.at_row.mpr hi) (hY.at_row.mpr hj))

end Atomic

namespace Wide

variable (h : Wide a b c s P S)
include h

theorem compressed (hi : i ∈ wideCore b s) (ht : T ≤ S) (hl : T ≤ byRows L) :
    hull a (active c T) ≤ byRows L ⊔ F₃ ∙ a i := by
  refine hull_le.mpr ?_
  rintro j ⟨X,hx,hj⟩
  by_cases hij : i = j
  · rw [hij]
    exact mem_sup_right (mem_span_singleton_self _)
  obtain ⟨D,_,t,hd⟩ := h.pair_dual hi (h.scope ⟨_,ht hx,hj⟩) hij
  have hm : D * X ∈ byRows L := by
    apply rows_sub (rPart_le.mpr (hl hx))
    rw [← image_right]
    exact ⟨D,rfl⟩
  apply (smul_mem_iff _ hj).mp
  rw [hd X (ht hx)] at hm
  exact (Submodule.add_mem_iff_left _
    (mem_sup_right (smul_mem (F₃ ∙ a i) (t * trace (c i * X))
      (mem_span_singleton_self _)))).mp (mem_sup_left hm)

theorem short_apart (hx : X ∈ S) (hr : X.rank = 1) (hy : Y ∈ S) (hxy : Apart F₃ X Y) :
    rPart X ≠ rPart Y := by
  by_cases hne : (wideCore b s).Nonempty
  · obtain ⟨i,hi⟩ := hne
    intro he
    let T := F₃ ∙ X ⊔ F₃ ∙ Y
    have ht : T ≤ S := sup_le ((span_singleton_le_iff_mem _ _).mpr hx)
      ((span_singleton_le_iff_mem _ _).mpr hy)
    have hl : T ≤ byRows (rPart X) :=
      sup_le ((span_singleton_le_iff_mem _ _).mpr (rPart_le.mp le_rfl))
        ((span_singleton_le_iff_mem _ _).mpr (rPart_le.mp he.ge))
    have hrx := (rPart_dim _).trans hr
    have hh := h.formula.cycle.cycle.pencil_seven h.count hrx hl hxy.dim.ge (.refl _)
    have hw := (finrank_mono (h.compressed hi ht hl)).trans (plus_one _ _)
    rw [rows_dim,hrx] at hw
    have hx' : X ∈ T := mem_sup_left (mem_span_singleton_self _)
    have hs := (h.formula.cycle.cycle.computes (.refl (active c T)) hx').right_space
    have := h.formula.panel_four h.count hrx hs hw
    have := ncard_parts (active c T)
    have := h.count
    omega
  rw [Set.not_nonempty_iff_eq_empty] at hne
  exact h.distinct_dyads (by simp [hne]) hx hr hy hxy

end Wide

structure Tripod (a b c : I → M F₃) (s : Set I) (P : Lines F₃) (S : Family F₃)
    (X Y Z : M F₃) : Prop extends Wide a b c s P S where
  x : X ∈ S
  y : Y ∈ S
  z : Z ∈ S
  rx : X.rank = 1
  ry : Y.rank = 1
  atom_z : Atomic c a b Z
  xy : rPart X ≠ rPart Y
  xz : rPart X ≠ rPart Z
  yz : rPart Y ≠ rPart Z
  span : S = F₃ ∙ X ⊔ F₃ ∙ Y ⊔ F₃ ∙ Z

structure Fork (a b c : I → M F₃) (s : Set I) (P : Lines F₃) (S : Family F₃)
    (X Y Z : M F₃) : Prop extends Tripod a b c s P S X Y Z where
  heavy_x : 5 ≤ wt c X
  heavy_y : 5 ≤ wt c Y

theorem Tripod.flip (h : Tripod a b c s P S X Y Z) : Tripod a b c s P S Y X Z :=
  ⟨h.toWide,h.y,h.x,h.z,h.ry,h.rx,h.atom_z,h.xy.symm,h.yz,h.xz,
    by rw [h.span,sup_comm (F₃ ∙ X)]⟩

theorem Wide.tripod (h : Wide a b c s P S) : ∃ X Y Z, Tripod a b c s P S X Y Z := by
  obtain ⟨Z,hz,hat⟩ := h.atom
  have hn : Z ≠ 0 := by
    intro he
    have := hat.rank
    rw [he,rank_zero] at this
    contradiction
  obtain ⟨T,ht,hd,hzt⟩ := plane_through h.dim hz hn
  obtain ⟨X,hx,hx',hr⟩ := h.computes.projected_dyad h.size h.full h.plane h.short h.dim ht hd
  have hzX : Apart F₃ Z X :=
    ⟨hn,fun hu => hx' ((span_singleton_le_iff_mem Z T).mpr hzt hu)⟩
  have hs := sup_le ((span_singleton_le_iff_mem _ _).mpr hx) ((span_singleton_le_iff_mem _ _).mpr hz)
  obtain ⟨Y,hy,hy',hr'⟩ := h.computes.projected_dyad h.size h.full h.plane h.short h.dim hs hzX.symm.dim
  have hxY : Apart F₃ X Y := ⟨hzX.symm.1,fun hu => hy' (mem_sup_left hu)⟩
  have hzY : Apart F₃ Z Y := ⟨hn,fun hu => hy' (mem_sup_right hu)⟩
  refine ⟨X,Y,Z,h,hx,hy,hz,hr,hr',hat,h.short_apart hx hr hy hxY,
    h.short_apart hx hr hz hzX.symm,h.short_apart hy hr' hz hzY.symm,?_⟩
  rw [sup_right_comm]
  exact (Submodule.eq_of_le_of_finrank_eq (sup_le hs ((span_singleton_le_iff_mem _ _).mpr hy))
    (by rw [Submodule.finrank_sup_span_singleton hy',hzX.symm.dim,h.dim])).symm

namespace Wide

variable (h : Wide a b c s P S)
include h

theorem unique (hx : X ∈ S) (hr : X.rank = 1) (hw : 5 ≤ wt c X)
    (hy : Atomic c a b Y) (hne : rPart X ≠ rPart Y)
    (hi : i ∈ wideCore b s) (hj : j ∈ wideCore b s)
    (hi' : i ∈ seen c Y) (hj' : j ∈ seen c Y) : i = j := by
  by_contra hij
  obtain ⟨D,_,t,hd⟩ := h.pair_dual hi hj.1 hij
  have hm : D * X ∈ byRows (rPart X) := by rw [← image_right]; exact ⟨D,rfl⟩
  have he : D * X ∈ byRows (rPart Y) := by
    rw [hd X hx]
    exact add_mem (smul_mem _ _ (hy.at_row.mpr hj')) (smul_mem _ _ (hy.at_row.mpr hi'))
  have hz := different_rulings hr hy.rank hne hm he
  rw [hd _ hx] at hz
  have hu := congrArg ((trace (c j * X))⁻¹ • ·) (eq_neg_of_add_eq_zero_left hz)
  rw [inv_smul_smul₀ (h.dyad_overflow hx hr hw hj).1,smul_neg,← mul_smul,← neg_smul] at hu
  exact free_unique hy.free_a hj' hi' (Ne.symm hij) _ hu

end Wide

namespace Fork

variable (h : Fork a b c s P S X Y Z)
include h

theorem outside (hi : i ∈ wideCore b s) (hj : j ∈ wideCore b s) (hij : i ≠ j)
    (he : trace (c j * X) / trace (c i * X) = trace (c j * Y) / trace (c i * Y)) :
    j ∈ seen c Z := by
  obtain ⟨D,hD,hd⟩ := h.pair_proportional h.x h.rx h.heavy_x h.y h.ry h.heavy_y h.xy
    hi hj hij he
  have hz : ∀ W ∈ S, a j ∉ byRows (rPart W) → D * W = 0 := by
    intro W hw hn
    obtain ⟨t,ht⟩ := mem_span_singleton.mp (hd W hw)
    by_cases h₀ : t = 0
    · rw [← ht,h₀,zero_smul]
    exact (hn ((smul_mem_iff _ h₀).mp (by rw [ht,← image_right];exact ⟨D,rfl⟩))).elim
  by_contra hn
  have hx := hz X h.x (h.dyad_overflow h.x h.rx h.heavy_x hj).2
  have hy := hz Y h.y (h.dyad_overflow h.y h.ry h.heavy_y hj).2
  have he := hz Z h.z (fun hm => hn (h.atom_z.at_row.mp hm))
  have hl : S ≤ (LinearMap.mulLeft F₃ D).ker := by
    rw [h.span]
    exact sup_le (sup_le ((span_singleton_le_iff_mem _ _).mpr hx)
      ((span_singleton_le_iff_mem _ _).mpr hy)) ((span_singleton_le_iff_mem _ _).mpr he)
  exact hD (h.long_faithful fun _ hw => hl hw)

theorem ratios (hi : i ∈ wideCore b s) (hj : j ∈ wideCore b s) (hij : i ≠ j) :
    trace (c j * X) / trace (c i * X) ≠ trace (c j * Y) / trace (c i * Y) := by
  intro he
  have hi' := h.outside hj hi hij.symm (by simpa only [inv_div] using congrArg Inv.inv he)
  exact hij (h.unique h.x h.rx h.heavy_x h.atom_z h.xz hi hj hi' (h.outside hi hj hij he))

theorem pair : (wideCore b s).ncard = 2 := by
  refine le_antisymm ?_ (h.two_core h.x h.rx h.heavy_x)
  let f := fun i : I => trace (c i * X) / trace (c i * Y)
  let t : Set F₃ := {x | x ≠ 0}
  have ht : t.ncard = 2 := by rw [← Set.fintypeCard_eq_ncard]; decide
  rw [← ht]
  apply Set.ncard_le_ncard_of_injOn f
  · exact fun i hi => div_ne_zero (h.dyad_overflow h.x h.rx h.heavy_x hi).1
      (h.dyad_overflow h.y h.ry h.heavy_y hi).1
  intro i hi j hj he
  by_contra hij
  apply h.ratios hi hj hij
  rw [div_eq_div_iff (h.dyad_overflow h.x h.rx h.heavy_x hi).1
    (h.dyad_overflow h.y h.ry h.heavy_y hi).1]
  rw [mul_comm _ (trace (c i * X))]
  exact ((div_eq_div_iff (h.dyad_overflow h.y h.ry h.heavy_y hi).1
    (h.dyad_overflow h.y h.ry h.heavy_y hj).1).mp he).symm

end Fork

namespace Wide

variable (h : Wide a b c s P S)
include h

theorem core_depend (hx : X ∈ S) (hr : X.rank = 1) (hw : 5 ≤ wt c X)
    (hi : i ∈ wideCore b s) (ht : ∀ j ∈ wideCore b s, j ≠ i → b j ∈ T) : b i ∈ T := by
  obtain ⟨hxi,hai⟩ := h.dyad_overflow hx hr hw hi
  obtain ⟨Y,hy,hyi⟩ := separator hai
  have hz : X * Y = 0 := perp_cols_mul
    (by rw [perp_cols,normal_normal];exact rPart_le.mp le_rfl) (by rwa [perp_rows] at hy)
  have he := (h.computes hx).out Y
  rw [hz,← Finset.add_sum_erase _ _ (Set.mem_toFinset.mpr hi.1)] at he
  apply (smul_mem_iff _ (mul_ne_zero hxi hyi)).mp
  rw [eq_neg_of_add_eq_zero_left he.symm]
  apply neg_mem
  apply Submodule.sum_mem
  intro j hj
  by_cases hm : j ∈ wideCore b s
  · exact smul_mem _ _ (ht _ hm (Finset.mem_erase.mp hj).1)
  by_cases hjc : trace (c j * X) = 0
  · rw [hjc,zero_mul,zero_smul];exact zero_mem _
  rw [mem_perp'.mp hy _ (h.ordinary hx hjc hm),mul_zero,zero_smul]
  exact zero_mem _

end Wide

namespace Fork

variable (h : Fork a b c s P S X Y Z)
include h

theorem outside_atom : Disjoint (seen c Z) (wideCore b s) := by
  apply Set.disjoint_left.mpr
  intro i hi hc
  obtain ⟨j,hj,hij⟩ : ∃ j ∈ wideCore b s, i ≠ j := by
    obtain ⟨k,hk,l,hl,hkl⟩ := (Set.one_lt_ncard (s := wideCore b s)).mp (by rw [h.pair];decide)
    by_cases he : i = k
    · exact ⟨l,hl,he ▸ hkl⟩
    exact ⟨k,hk,he⟩
  have he : ({i,j} : Set I) = wideCore b s :=
    Set.eq_of_subset_of_ncard_le (Set.insert_subset hc (Set.singleton_subset_iff.mpr hj)) (by rw [h.pair,Set.ncard_pair hij])
  have hj' : j ∈ seen c Z := by
    apply h.atom_z.at_col.mp
    apply h.core_depend h.x h.rx h.heavy_x hj
    intro l hl hlj
    rw [← he] at hl
    rcases hl with rfl | (rfl : l = j)
    · exact h.atom_z.at_col.mpr hi
    exact (hlj rfl).elim
  exact hij (h.unique h.x h.rx h.heavy_x h.atom_z h.xz hc hj hi hj')

theorem outside_x : Disjoint (seen c X) (seen c Z) := by
  apply Set.disjoint_left.mpr
  intro i hi hj
  have hn := Set.disjoint_left.mp h.outside_atom hj
  exact h.atom_z.nz_a hj (different_rulings h.rx h.atom_z.rank h.xz
    (h.ordinary h.x hi hn) (h.atom_z.at_row.mpr hj))

end Fork

namespace Atomic

variable (h : Atomic c a b X)
include h

theorem nz_all_a (i : I) : a i ≠ 0 := by
  intro he
  exact h.nz_a (h.at_row.mp (by rw [he];exact zero_mem _)) he

end Atomic

namespace Fork

variable (h : Fork a b c s P S X Y Z)
include h

theorem flip : Fork a b c s P S Y X Z :=
  ⟨h.toTripod.flip,h.heavy_y,h.heavy_x⟩

theorem common : seen c X ∩ seen c Y ⊆ wideCore b s := by
  rintro i ⟨hi,hj⟩
  by_contra hn
  exact h.atom_z.nz_all_a i (different_rulings h.rx h.ry h.xy
    (h.ordinary h.x hi hn) (h.ordinary h.y hj hn))

theorem impossible : False := by
  have hh : Disjoint (seen c X ∪ seen c Y) (seen c Z) :=
    Set.disjoint_union_left.mpr ⟨h.outside_x,h.flip.outside_x⟩
  have hs : seen c X ∪ seen c Y ∪ seen c Z ⊆ s := by
    rintro i ((hi | hi) | hi)
    · exact h.scope ⟨_,h.x,hi⟩
    · exact h.scope ⟨_,h.y,hi⟩
    exact h.scope ⟨_,h.z,hi⟩
  have ht := (Set.ncard_mono hs).trans h.size
  rw [Set.ncard_union_eq hh,h.atom_z.three] at ht
  have hd := Set.ncard_union_add_ncard_inter (seen c X) (seen c Y)
  have hc := (Set.ncard_mono h.common).trans h.pair.le
  have hx : 5 ≤ (seen c X).ncard := h.heavy_x
  have hy : 5 ≤ (seen c Y).ncard := h.heavy_y
  omega

end Fork

namespace Wide

variable (h : Wide a b c s P S)
include h

theorem pair : ∃ X Y Z, Tripod a b c s P S X Y Z ∧ Atomic c a b Y := by
  obtain ⟨X,Y,Z,t⟩ := h.tripod
  rcases h.choose t.ry with hy|hy
  · exact ⟨X,Y,Z,t,hy⟩
  rcases h.choose t.rx with hx|hx
  · exact ⟨Y,X,Z,t.flip,hx⟩
  exact False.elim (Fork.impossible ⟨t,hx,hy⟩)

end Wide

end

section

variable {X Y Z D E F : M F₃} {P Q L R : Lines F₃}
    {p q r x y z u v w : V F₃} {i j k l : Axis}

theorem axis_dual {p : Axis → V F₃} (hp : LinearIndependent F₃ p) :
    ∃ r : Axis → V F₃, ∀ i j, r i ⬝ᵥ p j = if i = j then 1 else 0 := by
  obtain ⟨B,hB⟩ := (Matrix.linearIndependent_row_iff_isUnit.mp
    (show LinearIndependent F₃ (of p).row from hp)).exists_right_inv
  refine ⟨B.col,fun i j => ?_⟩
  rw [dotProduct_comm]
  change ((of p) * B) j i = _
  simp only [hB,Matrix.one_apply,eq_comm]

theorem dual_free {p r : Axis → V F₃} (hr : ∀ i j, r i ⬝ᵥ p j = if i = j then 1 else 0) :
    LinearIndependent F₃ r := by
  apply Fintype.linearIndependent_iff.mpr
  intro z hz i
  have he := congrArg (· ⬝ᵥ p i) hz
  simpa only [sum_dotProduct,smul_dotProduct,hr,smul_ite,smul_zero,smul_eq_mul,mul_ite,mul_zero,mul_one,
    sum_ite_eq',mem_univ,ite_true,zero_dotProduct] using he

theorem basis_three (h : finrank F₃ (F₃ ∙ x ⊔ F₃ ∙ y ⊔ F₃ ∙ z : Lines F₃) = 3) :
    LinearIndependent F₃ ![x,y,z] := by
  let f : Axis → V F₃ := ![x,y,z]
  have hs : F₃ ∙ x ⊔ F₃ ∙ y ⊔ F₃ ∙ z ≤ span F₃ (Set.range f) := by
    refine sup_le (sup_le ?_ ?_) ?_
    · exact (span_singleton_le_iff_mem _ _).mpr (subset_span (Set.mem_range_self 0))
    · exact (span_singleton_le_iff_mem _ _).mpr (subset_span (Set.mem_range_self 1))
    · exact (span_singleton_le_iff_mem _ _).mpr (subset_span (Set.mem_range_self 2))
  have ht := Submodule.eq_top_of_finrank_eq
    (show finrank F₃ (F₃ ∙ x ⊔ F₃ ∙ y ⊔ F₃ ∙ z : Lines F₃) = finrank F₃ (V F₃) by rw [h,dimV])
  rw [ht] at hs
  exact linearIndependent_of_top_le_span_of_card_eq_finrank hs (by rw [dimV];rfl)

theorem dual_two (h : Apart F₃ x y) :
    ∃ u v, x ⬝ᵥ u = 1 ∧ y ⬝ᵥ u = 0 ∧ x ⬝ᵥ v = 0 ∧ y ⬝ᵥ v = 1 := by
  obtain ⟨z,hz⟩ := Submodule.exists_of_finrank_lt (F₃ ∙ x ⊔ F₃ ∙ y : Lines F₃)
    (by rw [h.dim,dimV];decide)
  have hn := hz 1 one_ne_zero
  rw [one_smul] at hn
  obtain ⟨r,hr⟩ := axis_dual (basis_three (show finrank F₃
    (F₃ ∙ x ⊔ F₃ ∙ y ⊔ F₃ ∙ z : Lines F₃) = 3 by rw [finrank_sup_span_singleton hn,h.dim]))
  exact ⟨r 0,r 1,(dotProduct_comm _ _).trans (hr 0 0),(dotProduct_comm _ _).trans (hr 0 1),
    (dotProduct_comm _ _).trans (hr 1 0),(dotProduct_comm _ _).trans (hr 1 1)⟩

end

section

variable {I : Type} [Fintype I] {a b c : I → M F₃} {X Y Z D E F : M F₃}
    {S T H G : Family F₃} {P Q L R : Lines F₃} {p q r x y z u v w : V F₃}
    {s t d e f : Set I} {i j k l : I}

namespace Tripod

variable (h : Tripod a b c s P S X Y Z)
include h

theorem long_basis {p : Axis → V F₃}
    (hx : X = dy (p 0) x) (hy : Y = dy (p 1) y) (hz : Z = dy (p 2) z) :
    LinearIndependent F₃ p := by
  let L : Lines F₃ := Submodule.span F₃ (Set.range p)
  have hc : ∀ i w, dy (p i) w ∈ byCols L :=
    fun i w => dy_cols (subset_span (Set.mem_range_self i)) w
  have ht : leftDirs S ≤ L := by
    apply left_min.mpr
    rw [h.span,hx,hy,hz]
    exact sup_le (sup_le ((span_singleton_le_iff_mem _ _).mpr (hc _ _))
      ((span_singleton_le_iff_mem _ _).mpr (hc _ _))) ((span_singleton_le_iff_mem _ _).mpr (hc _ _))
  have he : leftDirs S = ⊤ := eq_top_of_finrank_eq (h.long.trans dimV.symm)
  rw [he] at ht
  exact linearIndependent_of_top_le_span_of_card_eq_finrank ht (by rw [dimV];rfl)

end Tripod

end

section

variable {X Y Z D E F : M F₃} {P Q L R : Lines F₃}
    {p q r x y z u v w : V F₃} {i j k l : Axis}

theorem vector_apart (hx : x ≠ 0) (hy : y ≠ 0) (he : (F₃ ∙ x) ≠ F₃ ∙ y) : Apart F₃ x y := by
  refine ⟨hx,fun hyx => he ?_⟩
  exact line_of_mem hyx hy (finrank_span_singleton hx).le

theorem dy_short (hn : p ≠ 0) (hn' : q ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0)
    (he : rPart (dy p x) ≠ rPart (dy q y)) : Apart F₃ x y :=
  vector_apart hx hy (by rwa [rPart_dy hn,rPart_dy hn'] at he)

theorem axes_canonical (hp : finrank F₃ P = 2)
    (hx : x ∈ P) (hy : y ∈ P) (hz : z ∈ P)
    (hxy : Apart F₃ x y) (hxz : Apart F₃ x z) (hyz : Apart F₃ y z) :
    ∃ a b : F₃, a ≠ 0 ∧ b ≠ 0 ∧ z = a • x + b • y := by
  obtain ⟨a,b,he⟩ := hxy.expand hp hx hy hz
  refine ⟨a,b,?_,?_,he⟩
  · intro hn
    rw [hn,zero_smul,zero_add] at he
    exact hyz.2 (mem_span_singleton.mpr ⟨_,he.symm⟩)
  intro hn
  rw [hn,zero_smul,add_zero] at he
  exact hxz.2 (mem_span_singleton.mpr ⟨_,he.symm⟩)

theorem dy_rescale {a : F₃} (ha : a ≠ 0) : dy (a⁻¹ • p) (a • x) = dy p x := by
  rw [dy,dy,smul_vecMulVec,vecMulVec_smul,inv_smul_smul₀ ha]

end

section

variable {I : Type} [Fintype I] {a b c : I → M F₃} {X Y Z D E F : M F₃}
    {S T H G : Family F₃} {P Q L R : Lines F₃} {p q r x y z u v w : V F₃}
    {s t d e f : Set I} {i j k l : I}

namespace Tripod

variable (h : Tripod a b c s P S X Y Z)
include h

theorem rows_mem : S ≤ byRows P := by
  intro W hw
  exact h.short ((h.computes hw).right_space (rPart_le.mp le_rfl))

theorem shape : ∃ (p : Axis → V F₃) (x y : V F₃),
    X = dy (p 0) x ∧ Y = dy (p 1) y ∧ Z = dy (p 2) (x+y) ∧
    LinearIndependent F₃ p ∧ x ∈ P ∧ y ∈ P ∧ Apart F₃ x y := by
  obtain ⟨p,x,hp,hx,he⟩ := as_dy h.rx
  obtain ⟨q,y,hq,hy,hf⟩ := as_dy h.ry
  obtain ⟨r,z,hr,hz,hg⟩ := as_dy h.atom_z.rank
  subst X Y Z
  have hx' := (dy_rows_iff hp).mp (h.rows_mem h.x)
  have hy' := (dy_rows_iff hq).mp (h.rows_mem h.y)
  have hz' := (dy_rows_iff hr).mp (h.rows_mem h.z)
  obtain ⟨a,b,ha,hb,hc⟩ := axes_canonical h.plane hx' hy' hz'
    (dy_short hp hq hx hy h.xy) (dy_short hp hr hx hz h.xz) (dy_short hq hr hy hz h.yz)
  let t : Axis → V F₃ := ![a⁻¹ • p,b⁻¹ • q,r]
  have h₀ : dy p x = dy (t 0) (a • x) := (dy_rescale ha).symm
  have h₁ : dy q y = dy (t 1) (b • y) := (dy_rescale hb).symm
  have h₂ : dy r z = dy (t 2) (a • x + b • y) := by rw [hc];rfl
  have hu := h.long_basis h₀ h₁ h₂
  refine ⟨t,a • x,b • y,h₀,h₁,h₂,hu,smul_mem _ _ hx',smul_mem _ _ hy',?_⟩
  apply dy_short (hu.ne_zero 0) (hu.ne_zero 1) (smul_ne_zero ha hx) (smul_ne_zero hb hy)
  rw [← h₀,← h₁]
  exact h.xy

end Tripod

structure Chart (a b c : I → M F₃) (s : Set I) (P : Lines F₃) (p r : Axis → V F₃)
    (x y u v : V F₃) : Prop extends Wall a b c s P where
  dual (i j : Axis) : r i ⬝ᵥ p j = if i = j then 1 else 0
  hx : x ∈ normal P
  hy : y ∈ normal P
  xu : x ⬝ᵥ u = 1
  yu : y ⬝ᵥ u = 0
  xv : x ⬝ᵥ v = 0
  yv : y ⬝ᵥ v = 1
  data : Tripod a b c sᶜ (normal P) (perp (hull c s))
    (dy (p 0) x) (dy (p 1) y) (dy (p 2) (x+y))
  atom_y : Atomic c a b (dy (p 1) y)

theorem Wall.chart (h : Wall a b c s P)
    (hw : WideBlock a b c sᶜ (normal P) (perp (hull c s))) :
    ∃ p r x y u v, Chart a b c s P p r x y u v := by
  obtain ⟨X,Y,Z,t,ha⟩ := (show Wide a b c sᶜ (normal P) (perp (hull c s)) from ⟨hw⟩).pair
  obtain ⟨p,x,y,hX,hY,hZ,hp,hx,hy,hxy⟩ := t.shape
  subst X Y Z
  obtain ⟨r,hr⟩ := axis_dual hp
  obtain ⟨u,v,hxu,hyu,hxv,hyv⟩ := dual_two hxy
  exact ⟨p,r,x,y,u,v,h,hr,hx,hy,hxu,hyu,hxv,hyv,t,ha⟩

def short (x y : V F₃) : Axis → V F₃ := ![x,y,x+y]

def transverse (u v : V F₃) : Axis → V F₃ := ![v,-u,u-v]

def test3 (p : Axis → V F₃) (x y : V F₃) (m : Axis) := dy (p m) (short x y m)

namespace Chart

variable {p r : Axis → V F₃} (h : Chart a b c s P p r x y u v)
    {m n o : Axis}
include h

theorem atom_z : Atomic c a b (dy (p 2) (x+y)) := h.data.atom_z

theorem independent : LinearIndependent F₃ r := dual_free h.dual

theorem xy : Apart F₃ x y := by
  have hn : x ≠ 0 := fun he => zero_ne_one (by rw [← h.xu,he,zero_dotProduct])
  refine ⟨hn,?_⟩
  intro hy
  obtain ⟨d,rfl⟩ := mem_span_singleton.mp hy
  have he := h.yv
  rw [smul_dotProduct,h.xv,smul_zero] at he
  exact zero_ne_one he

theorem plane_expand (hz : z ∈ normal P) : z = (z ⬝ᵥ u) • x + (z ⬝ᵥ v) • y := by
  obtain ⟨a,b,rfl⟩ := h.xy.expand h.plane h.hx h.hy hz
  simp only [add_dotProduct,smul_dotProduct,h.xu,h.yu,h.xv,h.yv,smul_eq_mul,mul_one,mul_zero,
    add_zero,zero_add]

theorem on_test (m : Axis) : test3 p x y m ∈ perp (hull c s) := by
  fin_cases m
  · exact h.data.x
  · exact h.data.y
  exact h.data.z

theorem killed (m : Axis) : short x y m ⬝ᵥ transverse u v m = 0 := by
  fin_cases m
  · exact h.xv
  · change y ⬝ᵥ -u = 0
    rw [dotProduct_neg,h.yu,neg_zero]
  change (x+y) ⬝ᵥ (u-v) = 0
  rw [dotProduct_sub,add_dotProduct,add_dotProduct,h.xu,h.yu,h.xv,h.yv,add_zero,zero_add,sub_self]

theorem along (m : Axis) (hz : z ∈ normal P) (he : z ⬝ᵥ transverse u v m = 0) :
    z ∈ F₃ ∙ short x y m := by
  have hw := h.plane_expand hz
  apply mem_span_singleton.mpr
  fin_cases m
  · change z ⬝ᵥ v = 0 at he
    rw [he,zero_smul,add_zero] at hw
    exact ⟨_,hw.symm⟩
  · change z ⬝ᵥ -u = 0 at he
    rw [dotProduct_neg,neg_eq_zero] at he
    rw [he,zero_smul,zero_add] at hw
    exact ⟨_,hw.symm⟩
  change z ⬝ᵥ (u-v) = 0 at he
  rw [dotProduct_sub,sub_eq_zero] at he
  rw [he,← smul_add] at hw
  exact ⟨_,hw.symm⟩

theorem reconstruct (Z : M F₃) : Z = ∑ m, dy (p m) (r m ᵥ* Z) := by
  apply Matrix.vecMul_injective
  funext w
  have ht := h.independent.span_eq_top_of_card_eq_finrank (by rw [dimV];rfl)
  obtain ⟨z,hz⟩ := (mem_span_range_iff_exists_fun F₃).mp
    (show w ∈ Submodule.span F₃ (Set.range r) by rw [ht];exact mem_top)
  dsimp only
  rw [← hz,sum_vecMul,sum_vecMul]
  refine sum_congr rfl fun m _ => ?_
  rw [smul_vecMul,smul_vecMul,vecMul_sum,sum_eq_single m]
  · rw [dy,vecMul_vecMulVec,h.dual,ite_eq_left rfl,one_smul]
  · intro j _ hj
    rw [dy,vecMul_vecMulVec,h.dual,ite_eq_right hj.symm,zero_smul]
  simp

theorem kernel (Z : M F₃) (hz : Z ∈ byRows (normal P))
    (he : coord r (transverse u v) Z = 0) : Z ∈ perp (hull c s) := by
  rw [h.reconstruct Z]
  apply Submodule.sum_mem
  intro m _
  have hw : r m ᵥ* Z ∈ normal P := by
    rw [vecMul_eq_sum]
    exact Submodule.sum_mem _ (fun j _ => smul_mem _ _ (mem_rows.mp hz j))
  have hk : r m ᵥ* Z ⬝ᵥ transverse u v m = 0 := by
    rw [← dotProduct_mulVec]
    exact congrFun he m
  obtain ⟨z,ht⟩ := mem_span_singleton.mp (h.along m hw hk)
  rw [← ht,dy,vecMulVec_smul]
  exact smul_mem _ _ (h.on_test m)

omit h [Fintype I] in
theorem total : ∑ m, transverse u v m = 0 := by
  rw [Fin.sum_univ_three]
  change v + -u + (u-v) = 0
  abel

end Chart

namespace Atomic

variable (h : Atomic c a b (dy p x))
include h

theorem pnz : p ≠ 0 := by
  intro he
  have ht := h.rank
  rw [dy,he,zero_vecMulVec,rank_zero] at ht
  contradiction

theorem xnz : x ≠ 0 := by
  intro he
  have ht := h.rank
  rw [dy,he,vecMulVec_zero,rank_zero] at ht
  contradiction

theorem dy_b (hi : i ∈ seen c (dy p x)) : ∃ w, dy p w = b i := by
  have hb := h.at_col.mpr hi
  rw [cPart_dy h.xnz,← fan_image] at hb
  exact hb

theorem dy_a (hi : i ∈ seen c (dy p x)) : ∃ w, dy w x = a i := by
  have ha := h.at_row.mpr hi
  rw [rPart_dy h.pnz] at ha
  have hr : (a i)ᵀ ∈ byCols (F₃ ∙ x) :=
    mem_cols.mpr fun j => by rw [transpose_transpose]; exact mem_rows.mp ha j
  rw [← fan_image] at hr
  obtain ⟨w,hw⟩ := hr
  change dy x w = (a i)ᵀ at hw
  exact ⟨w,by rw [← transpose_inj,← hw];ext j k;exact mul_comm _ _⟩

theorem recover_b (hr : r ⬝ᵥ p = 1) (hi : i ∈ seen c (dy p x)) :
    dy p (r ᵥ* b i) = b i := by
  obtain ⟨w,hw⟩ := h.dy_b hi
  rw [← hw,dy,vecMul_vecMulVec,hr,one_smul]

theorem recover_a (hu : x ⬝ᵥ u = 1) (hi : i ∈ seen c (dy p x)) :
    dy (a i *ᵥ u) x = a i := by
  obtain ⟨w,hw⟩ := h.dy_a hi
  rw [← hw,dy,vecMulVec_mulVec,hu,op_smul_eq_smul,one_smul]

theorem kill_b (hr : r ⬝ᵥ p = 0) (hi : i ∈ seen c (dy p x)) : r ᵥ* b i = 0 := by
  obtain ⟨w,hw⟩ := h.dy_b hi
  rw [← hw,dy,vecMul_vecMulVec,hr,zero_smul]

theorem kill_a (hu : x ⬝ᵥ u = 0) (hi : i ∈ seen c (dy p x)) : a i *ᵥ u = 0 := by
  obtain ⟨w,hw⟩ := h.dy_a hi
  rw [← hw,dy,vecMulVec_mulVec,hu,op_smul_eq_smul,zero_smul]

theorem action (q z : V F₃) :
    (x ⬝ᵥ q) • dy p z = ∑ i ∈ (seen c (dy p x)).toFinset,
      (trace (c i * dy p x) * ((a i *ᵥ q) ⬝ᵥ z)) • b i := by
  have he := (h.formula.gives (Set.Subset.refl (seen c (dy p x)))).out (dy q z)
  simpa only [dy,mul_vecMulVec,vecMulVec_mulVec,op_smul_eq_smul,smul_vecMulVec,
    trace_vecMulVec] using he

theorem dual (hr : r ⬝ᵥ p = 1) (hi : i ∈ seen c (dy p x)) (hj : j ∈ seen c (dy p x))
    (q : V F₃) : trace (c j * dy p x) * ((a j *ᵥ q) ⬝ᵥ (r ᵥ* b i)) =
    if i = j then x ⬝ᵥ q else 0 := by
  obtain ⟨D,hd,hz⟩ := free_dual h.free_b hj
  have he := congrArg (fun A => trace (A * D)) (h.action q (r ᵥ* b i))
  rw [h.recover_b hr hi,Matrix.smul_mul,trace_smul,Matrix.sum_mul,trace_sum,
    Finset.sum_eq_single_of_mem j (Set.mem_toFinset.mpr hj)] at he
  · rw [Matrix.smul_mul,trace_smul,hd,smul_eq_mul,smul_eq_mul,mul_one] at he
    rw [← he]
    split_ifs with hji
    · rw [hji,hd,mul_one]
    rw [hz i hi hji,mul_zero]
  intro k hk hkj
  rw [Matrix.smul_mul,trace_smul,hz k (Set.mem_toFinset.mp hk) hkj,smul_zero]

theorem basis_ext (hr : r ⬝ᵥ p = 1)
    (he : ∀ i ∈ seen c (dy p x), X *ᵥ (r ᵥ* b i) = Y *ᵥ (r ᵥ* b i)) : X = Y := by
  apply Matrix.mulVec_injective
  funext z
  have hn := h.xnz
  have ho : ∃ q, x ⬝ᵥ q ≠ 0 := by
    by_contra! hz
    exact hn (dotProduct_eq_zero _ hz)
  obtain ⟨q,hq⟩ := ho
  have hh := congrArg (r ᵥ* ·) (h.action q z)
  simp only [vecMul_smul,dy,vecMul_vecMulVec,hr,one_smul,vecMul_sum] at hh
  apply smul_right_injective _ hq
  dsimp only
  rw [← mulVec_smul,← mulVec_smul,hh,mulVec_sum,mulVec_sum]
  exact sum_congr rfl fun i hi => by rw [mulVec_smul,mulVec_smul,he i (Set.mem_toFinset.mp hi)]

theorem eigen (hr : r ⬝ᵥ p = 1) (hi : i ∈ seen c (dy p x))
    (q : V F₃) (Z : M F₃) : ∃ t : F₃,
    slice a b c (seen c (dy p x)) Z r q *ᵥ (r ᵥ* b i) = t • (r ᵥ* b i) := by
  rw [slice,Matrix.sum_mulVec,Finset.sum_eq_single_of_mem i (Set.mem_toFinset.mpr hi)]
  · rw [smul_mulVec,dy,vecMulVec_mulVec,op_smul_eq_smul,← mul_smul]
    exact ⟨_,rfl⟩
  intro j hj hji
  have hm := Set.mem_toFinset.mp hj
  have he := h.dual hr hi hm q
  rw [ite_eq_right hji.symm] at he
  rw [smul_mulVec,dy,vecMulVec_mulVec,(mul_eq_zero.mp he).resolve_left hm,op_smul_eq_smul,
    zero_smul,smul_zero]

theorem outer_eigen (hr : r ⬝ᵥ p = 1) (hi : i ∈ seen c (dy p x)) (q : V F₃)
    (he : X + slice a b c (seen c (dy p x)) Z r q = (r ⬝ᵥ Z *ᵥ q) • 1) :
    ∃ t : F₃, X *ᵥ (r ᵥ* b i) = t • (r ᵥ* b i) := by
  obtain ⟨t,ht⟩ := h.eigen hr hi q Z
  exact ⟨(r ⬝ᵥ Z *ᵥ q) - t,by rw [eq_sub_of_add_eq he,sub_mulVec,ht,smul_mulVec,one_mulVec,sub_smul]⟩

theorem commute (hr : r ⬝ᵥ p = 1)
    (he : X + slice a b c (seen c (dy p x)) Z r q = (r ⬝ᵥ Z *ᵥ q) • 1)
    (hf : Y + slice a b c (seen c (dy p x)) D r u = (r ⬝ᵥ D *ᵥ u) • 1) : X * Y = Y * X := by
  apply h.basis_ext hr
  intro i hi
  obtain ⟨t,ht⟩ := h.outer_eigen hr hi q he
  obtain ⟨w,hw⟩ := h.outer_eigen hr hi u hf
  rw [← mulVec_mulVec,← mulVec_mulVec,ht,hw,mulVec_smul,mulVec_smul,ht,hw,smul_comm]

theorem cube (hr : r ⬝ᵥ p = 1)
    (he : X + slice a b c (seen c (dy p x)) Z r q = (r ⬝ᵥ Z *ᵥ q) • 1) : X * X * X = X := by
  apply h.basis_ext hr
  intro i hi
  obtain ⟨t,ht⟩ := h.outer_eigen hr hi q he
  rw [← mulVec_mulVec,← mulVec_mulVec,ht,mulVec_smul,ht,mulVec_smul,mulVec_smul,ht,
    ← mul_smul,← mul_smul,(by decide : ∀ t : F₃, t * t * t = t)]

end Atomic

structure Star (a b c : I → M F₃) (s : Set I) (P : Lines F₃) (p r : Axis → V F₃)
    (x y u v : V F₃) : Prop extends Chart a b c s P p r x y u v where
  atom_x : Atomic c a b (dy (p 0) x)

def occupied (c : I → M F₃) (p : Axis → V F₃) (x y : V F₃) :=
  seen c (test3 p x y 0) ∪ seen c (test3 p x y 1) ∪ seen c (test3 p x y 2)

omit [Fintype I] in
theorem occupied_iff {p : Axis → V F₃} :
    i ∈ occupied c p x y ↔ ∃ m, i ∈ seen c (test3 p x y m) := by
  constructor
  · rintro ((hi | hi) | hi)
    · exact ⟨0,hi⟩
    · exact ⟨1,hi⟩
    exact ⟨2,hi⟩
  rintro ⟨m,hm⟩
  fin_cases m
  · exact Or.inl (Or.inl hm)
  · exact Or.inl (Or.inr hm)
  exact Or.inr hm

namespace Star

variable {p r : Axis → V F₃} (h : Star a b c s P p r x y u v)
    {m n o : Axis}
include h

theorem atom_at (m : Axis) : Atomic c a b (test3 p x y m) := by
  fin_cases m
  · exact h.atom_x
  · exact h.atom_y
  exact h.atom_z

theorem sub : occupied c p x y ⊆ sᶜ := by
  intro i hi
  obtain ⟨m,hm⟩ := occupied_iff.mp hi
  exact h.data.scope ⟨_,h.on_test m,hm⟩

theorem nine : (occupied c p x y).ncard = 9 := by
  have ha := h.atom_x.disjoint h.atom_y h.data.xy
  have hb := h.atom_x.disjoint h.atom_z h.data.xz
  have hc := h.atom_y.disjoint h.atom_z h.data.yz
  change (seen c (dy (p 0) x) ∪ seen c (dy (p 1) y) ∪ seen c (dy (p 2) (x+y))).ncard = 9
  rw [Set.ncard_union_eq (Set.disjoint_union_left.mpr ⟨hb,hc⟩),Set.ncard_union_eq ha,
    h.atom_x.three,h.atom_y.three,h.atom_z.three]

theorem spare : ∃ i ∉ s, (insert i s)ᶜ = occupied c p x y := by
  have ht := Set.ncard_sdiff h.sub
  rw [h.ten,h.nine] at ht
  obtain ⟨i,hi⟩ := Set.ncard_eq_one.mp ht
  have he : i ∈ sᶜ \ occupied c p x y := hi.ge rfl
  refine ⟨i,he.1,?_⟩
  ext j
  constructor
  · intro hj
    by_contra hn
    have hu : j ∈ sᶜ \ occupied c p x y := ⟨fun hs => hj (Or.inr hs),hn⟩
    exact hj (Or.inl (hi.le hu))
  intro hj
  rintro (rfl | hs)
  · exact he.2 hj
  exact h.sub hj hs

theorem slice_eq (hi : (insert i s)ᶜ = occupied c p x y) (m : Axis) (Z : M F₃) (q : V F₃) :
    slice a b c (insert i s) Z (r m) q + slice a b c (seen c (test3 p x y m)) Z (r m) q =
    (r m ⬝ᵥ Z *ᵥ q) • 1 := by
  have he := slice_pair h.formula (insert i s) Z (r m) q
  rw [hi] at he
  suffices slice a b c (occupied c p x y) Z (r m) q =
      slice a b c (seen c (test3 p x y m)) Z (r m) q by rwa [this] at he
  apply slice_of_subset (fun j hj => occupied_iff.mpr ⟨m,hj⟩)
  intro j hj hn
  obtain ⟨n,hj'⟩ := occupied_iff.mp hj
  have hmn : m ≠ n := fun hmn => hn (hmn ▸ hj')
  exact Or.inr (Or.inl ((h.atom_at n).kill_b (by rw [h.dual,ite_eq_right hmn]) hj'))

theorem diag (hi : (insert i s)ᶜ = occupied c p x y) (m : Axis) (Z : M F₃) :
    slice a b c (insert i s) Z (r m) (transverse u v m) =
      coord r (transverse u v) Z m • (1 : M F₃) := by
  have hz : slice a b c (seen c (test3 p x y m)) Z (r m) (transverse u v m) = 0 :=
    slice_zero (fun _ hj => Or.inr (Or.inr ((h.atom_at m).kill_a (h.killed m) hj)))
  have he := h.slice_eq hi m Z (transverse u v m)
  rw [hz,add_zero] at he
  exact he

theorem impossible : False := by
  obtain ⟨i,hi,he⟩ := h.spare
  have hr (m : Axis) : r m ⬝ᵥ p m = 1 := by rw [h.dual,ite_eq_left rfl]
  apply Gate.impossible (a := a) (b := b) (c := c) (s := s) (P := P)
    (i := i) (r := r) (q := transverse u v)
  exact ⟨h.toWall,hi,h.independent,Chart.total,h.kernel,fun Z m => h.diag he m Z,
    fun X Y m n o => (h.atom_at m).commute (hr m)
      (h.slice_eq he m X (transverse u v n)) (h.slice_eq he m Y (transverse u v o)),
    fun Z m n => (h.atom_at m).cube (hr m) (h.slice_eq he m Z (transverse u v n))⟩

end Star

namespace Chart

variable {p r : Axis → V F₃} (h : Chart a b c s P p r x y u v)
    {m n o : Axis}
include h

theorem heavy : 5 ≤ wt c (dy (p 0) x) :=
  (h.data.choose h.data.rx).resolve_left (fun ha => Star.impossible ⟨h,ha⟩)

end Chart

def extent (a b c : I → M F₃) (s : Set I) (X : M F₃) : M F₃ →ₗ[F₃] M F₃ where
  toFun Y := ∑ i ∈ s.toFinset, (trace (c i * X) * trace (b i * Y)) • a i
  map_add' Y Z := by
    simp only [trace_add,mul_add,add_smul,sum_add_distrib]
  map_smul' t Y := by
    simp only [trace_smul,mul_smul_comm,smul_assoc,RingHom.id_apply,smul_sum]

def probe (a b c : I → M F₃) (s : Set I) (X : M F₃) (r z : V F₃) :=
  extent a b c s X (dy z r)

theorem probe_sum :
    probe a b c s X r z =
      ∑ i ∈ s.toFinset, (trace (c i * X) * ((r ᵥ* b i) ⬝ᵥ z)) • a i := by
  refine sum_congr rfl fun i _ => ?_
  rw [dy,mul_vecMulVec,trace_vecMulVec,dotProduct_comm,dotProduct_mulVec]

theorem probe_union (hd : Disjoint s t) :
    probe a b c (s ∪ t) X r z = probe a b c s X r z + probe a b c t X r z := by
  rw [probe_sum,probe_sum,probe_sum,Set.toFinset_union,Finset.sum_union]
  exact Finset.disjoint_left.mpr fun _ hi hj =>
    Set.disjoint_left.mp hd (Set.mem_toFinset.mp hi) (Set.mem_toFinset.mp hj)

theorem probe_mem : probe a b c s X r z ∈ hull a (s ∩ seen c X) := by
  rw [probe_sum]
  apply Submodule.sum_mem
  intro i hi
  by_cases hn : trace (c i * X) = 0
  · rw [hn,zero_mul,zero_smul];exact zero_mem _
  exact smul_mem _ _ (mem_hull _ ⟨Set.mem_toFinset.mp hi,hn⟩)

theorem probe_full (h : Formula a b c) (hs : seen c X ⊆ s) :
    probe a b c s X r z = dy z (r ᵥ* X) := by
  have he := (h.cycle.cycle.gives hs).right (dy z r)
  change dy z r * X = probe a b c s X r z at he
  rw [← he,dy,vecMulVec_mul]

theorem probe_pair (h : Formula a b c) (s : Set I) (X : M F₃) (r z : V F₃) :
    probe a b c s X r z + probe a b c sᶜ X r z = dy z (r ᵥ* X) := by
  rw [← probe_union disjoint_compl_right,Set.union_compl_self,probe_full h (Set.subset_univ _)]

theorem probe_zero
    (he : ∀ i ∈ s, trace (c i * X) = 0 ∨ r ᵥ* b i = 0 ∨ b i *ᵥ z = 0) :
    probe a b c s X r z = 0 := by
  rw [probe_sum]
  refine sum_eq_zero fun i hi => ?_
  rcases he _ (Set.mem_toFinset.mp hi) with h|h|h
  · rw [h,zero_mul,zero_smul]
  · rw [h,zero_dotProduct,mul_zero,zero_smul]
  rw [← dotProduct_mulVec,h,dotProduct_zero,mul_zero,zero_smul]

theorem probe_left (α : F₃) :
    probe a b c s X (α • r) z = α • probe a b c s X r z := by
  rw [probe,probe,dy,vecMulVec_smul,map_smul]

theorem probe_right (α : F₃) :
    probe a b c s X r (α • z) = α • probe a b c s X r z := by
  rw [probe,probe,dy,smul_vecMulVec,map_smul]

theorem probe_add :
    probe a b c s X r (z+w) = probe a b c s X r z + probe a b c s X r w := by
  rw [probe,probe,probe,dy,add_vecMulVec,map_add]

namespace Atomic

variable (h : Atomic c a b (dy p x))
include h

theorem probe_miss (hr : r ⬝ᵥ p = 0) (X : M F₃) (z : V F₃) :
    probe a b c (seen c (dy p x)) X r z = 0 :=
  probe_zero (fun _ hi => Or.inr (Or.inl (h.kill_b hr hi)))

theorem probe_dy (Z : M F₃) (r z : V F₃) :
    ∃ e, probe a b c (seen c (dy p x)) Z r z = dy e x := by
  let E := probe a b c (seen c (dy p x)) Z r z
  have he : E ∈ byRows (rPart (dy p x)) :=
    h.rows.le ((hull_mono _ Set.inter_subset_left) probe_mem)
  rw [rPart_dy h.pnz] at he
  have hf : Eᵀ ∈ byCols (F₃ ∙ x) :=
    mem_cols.mpr fun j => by rw [transpose_transpose]; exact mem_rows.mp he j
  rw [← fan_image] at hf
  obtain ⟨e,he'⟩ := hf
  change dy x e = Eᵀ at he'
  exact ⟨e,by rw [← transpose_inj];change Eᵀ = _;rw [← he'];ext j k;exact mul_comm _ _⟩

theorem probe_focus (hr : r ⬝ᵥ p = 1) (hu : x ⬝ᵥ u = 1)
    (hi : i ∈ seen c (dy p x)) (Z : M F₃) :
    probe a b c (seen c (dy p x)) Z r (a i *ᵥ u) =
      (trace (c i * Z) / trace (c i * dy p x)) • a i := by
  rw [probe_sum,sum_eq_single_of_mem i (Set.mem_toFinset.mpr hi)]
  · have he := h.dual hr hi hi u
    rw [ite_eq_left rfl,hu] at he
    rw [dotProduct_comm,← inv_eq_of_mul_eq_one_right he,div_eq_mul_inv]
  intro j hj hji
  have he := h.dual hr (Set.mem_toFinset.mp hj) hi u
  rw [ite_eq_right hji] at he
  rw [dotProduct_comm,(mul_eq_zero.mp he).resolve_left hi,mul_zero,zero_smul]

end Atomic

abbrev primary (p : Axis → V F₃) (x : V F₃) := dy (p 0) x
abbrev first (c : I → M F₃) (p : Axis → V F₃) (y : V F₃) := seen c (dy (p 1) y)
abbrev second (c : I → M F₃) (p : Axis → V F₃) (x y : V F₃) := seen c (dy (p 2) (x+y))
def rest (c : I → M F₃) (s : Set I) (p : Axis → V F₃) (x y : V F₃) :=
  sᶜ \ (first c p y ∪ second c p x y)

namespace Chart

variable {p r : Axis → V F₃} (h : Chart a b c s P p r x y u v)
    {m n o : Axis}
include h

theorem apart : Disjoint (first c p y) (second c p x y) :=
  h.atom_y.disjoint h.atom_z h.data.yz

theorem union_sub : first c p y ∪ second c p x y ⊆ sᶜ := by
  rintro i (hi | hi)
  · exact h.data.scope ⟨_,h.data.y,hi⟩
  exact h.data.scope ⟨_,h.data.z,hi⟩

theorem rest_size : (rest c s p x y).ncard = 4 := by
  have h₁ : (first c p y).ncard = 3 := h.atom_y.three
  have h₂ : (second c p x y).ncard = 3 := h.atom_z.three
  rw [rest,Set.ncard_sdiff h.union_sub,Set.ncard_union_eq h.apart,h₁,h₂,h.ten]

theorem mixed :
    ∃ i ∈ seen c (primary p x), i ∈ first c p y ∨ i ∈ second c p x y := by
  by_contra hn
  have ht : seen c (primary p x) ⊆ rest c s p x y :=
    fun i hi => ⟨h.data.scope ⟨_,h.data.x,hi⟩,fun h' => hn ⟨i,hi,h'⟩⟩
  have he := h.heavy.trans ((Set.ncard_mono ht).trans h.rest_size.le)
  omega

theorem total_probe (X : M F₃) (w z : V F₃) :
    probe a b c sᶜ X w z = probe a b c (rest c s p x y) X w z +
      (probe a b c (first c p y) X w z + probe a b c (second c p x y) X w z) := by
  rw [← probe_union h.apart,rest,← probe_union Set.disjoint_sdiff_left,
    Set.sdiff_union_of_subset h.union_sub]

theorem primary_probe (w z : V F₃) :
    probe a b c (rest c s p x y) (primary p x) w z +
      (probe a b c (first c p y) (primary p x) w z +
        probe a b c (second c p x y) (primary p x) w z) =
    (w ⬝ᵥ p 0) • dy z x := by
  rw [← h.total_probe,probe_full h.formula (fun i hi => h.data.scope ⟨_,h.data.x,hi⟩)]
  unfold dy
  rw [vecMul_vecMulVec,vecMulVec_smul]

theorem match_r (i : Axis) : r i ⬝ᵥ p i = 1 := by rw [h.dual,ite_eq_left rfl]

theorem miss_r (hm : m ≠ n) : r m ⬝ᵥ p n = 0 := by rw [h.dual,ite_eq_right hm]

theorem primary_zero (z : V F₃) :
    probe a b c (rest c s p x y) (primary p x) (r 0) z = dy z x := by
  have he := h.primary_probe (r 0) z
  rw [h.atom_y.probe_miss (h.miss_r (by decide : (0 : Axis) ≠ 1)),
    h.atom_z.probe_miss (h.miss_r (by decide : (0 : Axis) ≠ 2)),
    add_zero,add_zero,h.match_r,one_smul] at he
  exact he

theorem primary_first (z : V F₃) :
    probe a b c (rest c s p x y) (primary p x) (r 1) z =
    -probe a b c (first c p y) (primary p x) (r 1) z := by
  have he := h.primary_probe (r 1) z
  rw [h.atom_z.probe_miss (h.miss_r (by decide : (1 : Axis) ≠ 2)),
    add_zero,h.miss_r (by decide : (1 : Axis) ≠ 0),zero_smul] at he
  exact eq_neg_of_add_eq_zero_left he

theorem primary_second (z : V F₃) :
    probe a b c (rest c s p x y) (primary p x) (r 2) z =
    -probe a b c (second c p x y) (primary p x) (r 2) z := by
  have he := h.primary_probe (r 2) z
  rw [h.atom_y.probe_miss (h.miss_r (by decide : (2 : Axis) ≠ 1)),
    zero_add,h.miss_r (by decide : (2 : Axis) ≠ 0),zero_smul] at he
  exact eq_neg_of_add_eq_zero_left he

end Chart

abbrev channel (c : I → M F₃) (s : Set I) (p : Axis → V F₃) (x y : V F₃) :=
  rest c s p x y ∩ seen c (primary p x)

abbrev house (a c : I → M F₃) (s : Set I) (p : Axis → V F₃) (x y : V F₃) :=
  hull a (channel c s p x y)

theorem mixed_mem {W : M F₃}
    (h : Atomic c a b (dy p x))
    (hr : r ⬝ᵥ p = 1) (hu : x ⬝ᵥ u = 1)
    (he : ∀ z, probe a b c s W r z = -probe a b c (seen c (dy p x)) W r z)
    (hi : i ∈ seen c (dy p x)) (hi' : i ∈ seen c W) : a i ∈ hull a (s ∩ seen c W) := by
  let t := trace (c i * W) / trace (c i * dy p x)
  have ht : t ≠ 0 := div_ne_zero hi' hi
  have hm : probe a b c s W r (a i *ᵥ u) ∈ hull a (s ∩ seen c W) := probe_mem
  rw [he,h.probe_focus hr hu hi,neg_mem_iff] at hm
  exact (smul_mem_iff _ ht).mp hm

namespace Chart

variable {p r : Axis → V F₃} (h : Chart a b c s P p r x y u v)
    {m n o : Axis}
include h

theorem primary_in (z : V F₃) : dy z x ∈ house a c s p x y := by
  rw [← h.primary_zero]
  exact probe_mem

theorem mixed_in (hi : i ∈ seen c (primary p x)) (ha : i ∈ first c p y ∨ i ∈ second c p x y) :
    a i ∈ house a c s p x y := by
  rcases ha with ha|ha
  · exact mixed_mem h.atom_y (h.match_r 1) h.yv h.primary_first ha hi
  exact mixed_mem h.atom_z (h.match_r 2) (u := v) (by rw [add_dotProduct,h.xv,h.yv,zero_add])
    h.primary_second ha hi

theorem mixed_axis : ∃ w ≠ 0, dy w y ∈ house a c s p x y := by
  obtain ⟨i,hi,ha⟩ := h.mixed
  have hm := h.mixed_in hi ha
  have hn := h.atom_y.nz_all_a i
  rcases ha with hy|hz
  · obtain ⟨w,hw⟩ := h.atom_y.dy_a hy
    refine ⟨w,?_,by rw [hw];exact hm⟩
    rintro rfl
    exact hn (by rw [← hw,dy,zero_vecMulVec])
  obtain ⟨w,hw⟩ := h.atom_z.dy_a hz
  have he : dy w x + dy w y = a i := by
    rw [← hw]
    exact (vecMulVec_add _ _ _).symm
  rw [← he] at hm
  refine ⟨w,?_,(Submodule.add_mem_iff_right _ (h.primary_in w)).mp hm⟩
  rintro rfl
  exact hn (by rw [← hw,dy,zero_vecMulVec])

end Chart

end

section

variable {X Y Z D E F : M F₃} {P Q L R : Lines F₃}
    {p q r x y z u v w : V F₃} {i j k l : Axis}

def strip (x y w : V F₃) := byRows (F₃ ∙ x) ⊔ F₃ ∙ dy w y

theorem mem_rows_ray : X ∈ byRows (F₃ ∙ x) ↔ ∃ z, X = dy z x := by
  constructor
  · intro he
    have hf : Xᵀ ∈ byCols (F₃ ∙ x) :=
      mem_cols.mpr fun j => by rw [transpose_transpose]; exact mem_rows.mp he j
    rw [← fan_image] at hf
    obtain ⟨z,hz⟩ := hf
    change dy x z = Xᵀ at hz
    exact ⟨z,by rw [← transpose_inj,← hz];ext j k;exact mul_comm _ _⟩
  rintro ⟨z,rfl⟩
  exact dy_rows (mem_span_singleton_self _) z

theorem strip_mem : X ∈ strip x y w ↔ ∃ z, ∃ t : F₃, X = dy z x + t • dy w y := by
  constructor
  · intro he
    obtain ⟨A,ha,B,hb,rfl⟩ := mem_sup.mp he
    obtain ⟨z,rfl⟩ := mem_rows_ray.mp ha
    obtain ⟨t,rfl⟩ := mem_span_singleton.mp hb
    exact ⟨z,t,rfl⟩
  rintro ⟨z,t,rfl⟩
  exact mem_sup.mpr ⟨_,mem_rows_ray.mpr ⟨z,rfl⟩,_,smul_mem _ _ (mem_span_singleton_self _),rfl⟩

theorem strip_dim (hxy : Apart F₃ x y) (hw : w ≠ 0) : finrank F₃ (strip x y w) = 4 := by
  have hn : dy w y ∉ byRows (F₃ ∙ x) := fun he => hxy.2 ((dy_rows_iff hw).mp he)
  rw [strip,finrank_sup_span_singleton hn,rows_dim,finrank_span_singleton hxy.1]

theorem strip_base (z : V F₃) : dy z x ∈ strip x y w :=
  mem_sup_left (mem_rows_ray.mpr ⟨z,rfl⟩)

theorem strip_side : dy w y ∈ strip x y w := mem_sup_right (mem_span_singleton_self _)

theorem strip_both : dy w (x+y) ∈ strip x y w := by
  rw [dy,vecMulVec_add]
  exact add_mem (strip_base w) strip_side

theorem strip_projection (he : X ∈ strip x y w)
    (hx : x ⬝ᵥ v = 0) (hy : y ⬝ᵥ v = 1) : X *ᵥ v ∈ F₃ ∙ w := by
  obtain ⟨z,t,rfl⟩ := strip_mem.mp he
  rw [add_mulVec,smul_mulVec,dy_project,dy_project,hx,hy,zero_smul,one_smul,zero_add]
  exact smul_mem _ _ (mem_span_singleton_self _)

end

section

variable {I : Type} [Fintype I] {a b c : I → M F₃} {X Y Z D E F : M F₃}
    {S T H G : Family F₃} {P Q L R : Lines F₃} {p q r x y z u v w : V F₃}
    {s t d e f : Set I} {i j k l : I}

structure Deck (a b c : I → M F₃) (s : Set I) (P : Lines F₃) (p r : Axis → V F₃)
    (x y u v d : V F₃) : Prop extends Chart a b c s P p r x y u v where
  dnz : d ≠ 0
  scope_d : rest c s p x y ⊆ seen c (primary p x)
  space : hull a (rest c s p x y) = strip x y d
  free : width a (rest c s p x y) = (rest c s p x y).ncard

theorem Chart.deck {p r : Axis → V F₃} (h : Chart a b c s P p r x y u v) :
    ∃ d, Deck a b c s P p r x y u v d := by
  obtain ⟨d,hd,ht⟩ := h.mixed_axis
  have he : strip x y d ≤ house a c s p x y :=
    sup_le (rows_ray.mpr h.primary_in) ((span_singleton_le_iff_mem _ _).mpr ht)
  have hc : channel c s p x y ⊆ rest c s p x y := Set.inter_subset_left
  have hg := finrank_mono he
  rw [strip_dim h.xy hd] at hg
  have hu : 4 ≤ width a (channel c s p x y) := hg
  have hn := hu.trans (width_le _ _)
  have hs := Set.eq_of_subset_of_ncard_le hc (h.rest_size.le.trans hn)
  have hl : rest c s p x y ⊆ seen c (primary p x) := hs.ge.trans Set.inter_subset_right
  have hd' := width_le a (rest c s p x y)
  rw [hs] at hu
  have hf := le_antisymm hd' (h.rest_size.le.trans hu)
  unfold house at he
  rw [hs] at he
  exact ⟨d,h,hd,hl,(Submodule.eq_of_le_of_finrank_eq he
    (by rw [strip_dim h.xy hd];exact (hf.trans h.rest_size).symm)).symm,hf⟩

namespace Deck

variable {p r : Axis → V F₃} {d : V F₃} (h : Deck a b c s P p r x y u v d)
    {m n o : Axis}
include h

theorem projection (hi : i ∈ seen c (primary p x)) (ha : i ∈ first c p y ∨ i ∈ second c p x y) :
    a i *ᵥ v ∈ F₃ ∙ d := by
  have hm := h.mixed_in hi ha
  have hu := hull_mono a (show channel c s p x y ⊆ rest c s p x y from Set.inter_subset_left) hm
  exact strip_projection (h.space.le hu) h.xv h.yv

theorem exceptional (hi : i ∈ seen c (primary p x)) (ha : i ∈ first c p y ∨ i ∈ second c p x y) :
    i ∈ wideCore b sᶜ := by
  by_contra hn
  have hc := h.data.ordinary h.data.x hi hn
  rcases ha with hy|hz
  · exact h.atom_y.nz_a hy (different_rulings h.data.rx h.data.ry h.data.xy hc
      (h.atom_y.at_row.mpr hy))
  exact h.atom_z.nz_a hz (different_rulings h.data.rx h.atom_z.rank h.data.xz hc
    (h.atom_z.at_row.mpr hz))

theorem at_first (hi : i ∈ seen c (primary p x)) (hy : i ∈ first c p y)
    (hj : j ∈ seen c (primary p x)) (hy' : j ∈ first c p y) : i = j :=
  h.data.unique h.data.x h.data.rx h.heavy h.atom_y h.data.xy
    (h.exceptional hi (Or.inl hy)) (h.exceptional hj (Or.inl hy')) hy hy'

theorem at_second (hi : i ∈ seen c (primary p x)) (hz : i ∈ second c p x y)
    (hj : j ∈ seen c (primary p x)) (hz' : j ∈ second c p x y) : i = j :=
  h.data.unique h.data.x h.data.rx h.heavy h.atom_z h.data.xz
    (h.exceptional hi (Or.inr hz)) (h.exceptional hj (Or.inr hz')) hz hz'

end Deck

structure Leg (a b c : I → M F₃) (X : M F₃) (p x r v d : V F₃) : Prop where
  atom : Atomic c a b (dy p x)
  dual : r ⬝ᵥ p = 1
  side : x ⬝ᵥ v = 1
  unique : ∀ {i}, i ∈ seen c X → i ∈ seen c (dy p x) →
    ∀ {j}, j ∈ seen c X → j ∈ seen c (dy p x) → i = j
  projection : ∀ {i}, i ∈ seen c X → i ∈ seen c (dy p x) → a i *ᵥ v ∈ F₃ ∙ d

structure Slot (a b c : I → M F₃) (X : M F₃) (p x r v d : V F₃) (i : I) (t : F₃) :
    Prop extends Leg a b c X p x r v d where
  main : i ∈ seen c X
  position : i ∈ seen c (dy p x)
  tnz : t ≠ 0
  vector : a i *ᵥ v = t • d

structure Arm (a b c : I → M F₃) (X : M F₃) (p x r d θ : V F₃) : Prop where
  value : θ = 0 ∨ θ ⬝ᵥ d = 1
  primary (z : V F₃) : probe a b c (seen c (dy p x)) X r z = (θ ⬝ᵥ z) • dy d x
  general (Z : M F₃) (z : V F₃) :
    ∃ e, probe a b c (seen c (dy p x)) Z r z = dy e x ∧
      (θ ⬝ᵥ z = 0 → θ ⬝ᵥ e = 0) ∧ (θ ⬝ᵥ d = 1 → z = d → e ∈ F₃ ∙ d)

def factor (c : I → M F₃) (X : M F₃) (p x : V F₃) (i : I) : F₃ :=
  trace (c i * dy p x) / trace (c i * X)

def design (b c : I → M F₃) (p x r : V F₃) (i : I) (t : F₃) : V F₃ :=
  (trace (c i * dy p x) * t) • (r ᵥ* b i)

namespace Deck

variable {p r : Axis → V F₃} {d : V F₃} (h : Deck a b c s P p r x y u v d)
    {m n o : Axis}
include h

theorem first_leg : Leg a b c (primary p x) (p 1) y (r 1) v d :=
  ⟨h.atom_y,h.match_r _,h.yv,fun {_} hi hy {_} hj hy' => h.at_first hi hy hj hy',
    fun {_} hi hy => h.projection hi (Or.inl hy)⟩

theorem second_leg : Leg a b c (primary p x) (p 2) (x+y) (r 2) v d :=
  ⟨h.atom_z,h.match_r _,by rw [add_dotProduct,h.xv,h.yv,zero_add],
    fun {_} hi hz {_} hj hz' => h.at_second hi hz hj hz',fun {_} hi hz => h.projection hi (Or.inr hz)⟩

end Deck

namespace Slot

variable {d : V F₃} {t : F₃} (h : Slot a b c X p x r v d i t)
include h

theorem scale : factor c X p x i ≠ 0 := div_ne_zero h.position h.main

theorem scalar : trace (c i * X) * factor c X p x i = trace (c i * dy p x) :=
  mul_div_cancel₀ _ h.main

theorem one : design b c p x r i t ⬝ᵥ d = 1 := by
  have he := h.atom.dual h.dual h.position h.position v
  rw [h.vector,smul_dotProduct,smul_eq_mul,ite_eq_left rfl,h.side] at he
  rw [design,smul_dotProduct,smul_eq_mul,mul_assoc,dotProduct_comm]
  exact he

theorem kill (hj : j ∈ seen c (dy p x)) (hji : j ≠ i) :
    (r ᵥ* b j) ⬝ᵥ d = 0 := by
  have he := h.atom.dual h.dual hj h.position v
  rw [h.vector,smul_dotProduct,ite_eq_right hji] at he
  rw [dotProduct_comm]
  exact (smul_eq_zero_iff_right h.tnz).mp ((mul_eq_zero.mp he).resolve_left h.position)

theorem low (hj : j ∈ seen c (dy p x)) (hji : j ≠ i) :
    design b c p x r i t ⬝ᵥ (a j *ᵥ v) = 0 := by
  have he := h.atom.dual h.dual h.position hj v
  rw [ite_eq_right hji.symm] at he
  rw [design,smul_dotProduct,dotProduct_comm,(mul_eq_zero.mp he).resolve_left hj,smul_zero]

theorem row : a i = t • dy d x := by
  rw [← h.atom.recover_a h.side h.position,h.vector,dy,dy,smul_vecMulVec]

theorem primary (z : V F₃) :
    probe a b c (seen c (dy p x)) X (factor c X p x i • r) z =
      (design b c p x r i t ⬝ᵥ z) • dy d x := by
  rw [probe_sum,sum_eq_single_of_mem i (Set.mem_toFinset.mpr h.position)]
  · rw [smul_vecMul,smul_dotProduct,smul_eq_mul,← mul_assoc,h.scalar,h.row,design,
      smul_dotProduct,smul_eq_mul,← mul_smul,mul_assoc,mul_assoc,mul_comm _ t]
  intro j hj hji
  have hn : trace (c j * X) = 0 := by
    by_contra ht
    exact hji (h.unique ht (Set.mem_toFinset.mp hj) h.main h.position)
  rw [hn,zero_mul,zero_smul]

theorem unmixed (Z : M F₃) (z : V F₃) (hz : design b c p x r i t ⬝ᵥ z = 0) :
    design b c p x r i t ⬝ᵥ
      (probe a b c (seen c (dy p x)) Z (factor c X p x i • r) z *ᵥ v) = 0 := by
  rw [probe_sum,Matrix.sum_mulVec,dotProduct_sum]
  apply Finset.sum_eq_zero
  intro j hj
  rw [smul_mulVec,dotProduct_smul]
  by_cases hji : j = i
  · rw [design,smul_dotProduct,smul_eq_zero_iff_right (mul_ne_zero h.position h.tnz)] at hz
    rw [hji,smul_vecMul,smul_dotProduct,hz,smul_zero,mul_zero,zero_smul]
  rw [h.low (Set.mem_toFinset.mp hj) hji,smul_zero]

theorem on_d (Z : M F₃) :
    probe a b c (seen c (dy p x)) Z (factor c X p x i • r) d *ᵥ v ∈ F₃ ∙ d := by
  rw [probe_sum,sum_eq_single_of_mem i (Set.mem_toFinset.mpr h.position)]
  · rw [smul_mulVec,h.vector]
    exact smul_mem _ _ (smul_mem _ _ (mem_span_singleton_self _))
  intro j hj hji
  rw [smul_vecMul,smul_dotProduct,h.kill (Set.mem_toFinset.mp hj) hji,
    smul_zero,mul_zero,zero_smul]

theorem arm : Arm a b c X p x (factor c X p x i • r) d (design b c p x r i t) := by
  refine ⟨Or.inr h.one,h.primary,?_⟩
  intro Z z
  obtain ⟨e,he⟩ := h.atom.probe_dy Z (factor c X p x i • r) z
  have hf := congrArg (· *ᵥ v) he
  rw [dy_project,h.side,one_smul] at hf
  refine ⟨e,he,fun hz => ?_,?_⟩
  · rw [← hf]
    exact h.unmixed Z z hz
  rintro _ rfl
  rw [← hf]
  exact h.on_d Z

end Slot

theorem Leg.arm {d : V F₃} (h : Leg a b c X p x r v d) :
    ∃ μ : F₃, μ ≠ 0 ∧ ∃ θ, Arm a b c X p x (μ • r) d θ := by
  by_cases hm : ∃ i ∈ seen c X, i ∈ seen c (dy p x)
  · obtain ⟨i,hi,hi'⟩ := hm
    obtain ⟨t,ht⟩ := mem_span_singleton.mp (h.projection hi hi')
    have hn : t ≠ 0 := by
      intro hz
      rw [hz,zero_smul] at ht
      exact h.atom.nz_a hi' (by rw [← h.atom.recover_a h.side hi',← ht,dy,zero_vecMulVec])
    have hs : Slot a b c X p x r v d i t := ⟨h,hi,hi',hn,ht.symm⟩
    exact ⟨_,hs.scale,_,hs.arm⟩
  refine ⟨1,one_ne_zero,0,Or.inl rfl,?_,?_⟩
  · intro z
    rw [zero_dotProduct,zero_smul]
    exact probe_zero fun i hi => Or.inl (by_contra fun he => hm ⟨_,he,hi⟩)
  intro Z z
  obtain ⟨e,he⟩ := h.atom.probe_dy Z ((1 : F₃) • r) z
  exact ⟨e,he,fun _ => zero_dotProduct _,fun hz => False.elim
    (zero_ne_one ((zero_dotProduct d).symm.trans hz))⟩

structure MixedChart (a b c : I → M F₃) (s : Set I) (P : Lines F₃) (p r : Axis → V F₃)
    (x y u v d : V F₃) (μ ν : F₃) (θ ψ : V F₃) :
    Prop extends Deck a b c s P p r x y u v d where
  left_nz : μ ≠ 0
  right_nz : ν ≠ 0
  arm1 : Arm a b c (primary p x) (p 1) y (μ • r 1) d θ
  arm2 : Arm a b c (primary p x) (p 2) (x+y) (ν • r 2) d ψ

theorem Deck.arms {p r : Axis → V F₃} {d : V F₃} (h : Deck a b c s P p r x y u v d) :
    ∃ μ ν θ ψ, MixedChart a b c s P p r x y u v d μ ν θ ψ := by
  obtain ⟨μ,hμ,θ,hθ⟩ := h.first_leg.arm
  obtain ⟨ν,hν,ψ,hψ⟩ := h.second_leg.arm
  exact ⟨μ,ν,θ,ψ,h,hμ,hν,hθ,hψ⟩

end

abbrev EndM := Module.End F₃ (M F₃)

def armEquation (T : V F₃ → M F₃) (D : EndM) (x w d θ : V F₃) (f : F₃) : Prop :=
  ∀ z, ∃ e, T z = f • dy z x + dy e w + (θ ⬝ᵥ z) • D (dy d w) ∧
    (θ ⬝ᵥ z = 0 → θ ⬝ᵥ e = 0) ∧ (θ ⬝ᵥ d = 1 → z = d → e ∈ F₃ ∙ d)

def commonRelation (T : Axis → V F₃ → M F₃) : Prop :=
  ∀ z, T 0 z - T 1 z + T 2 z = 0

/-- Linear data from the three exterior sections of a block containing two atoms. -/
structure MixedSystem where
  x : V F₃
  y : V F₃
  u : V F₃
  v : V F₃
  d : V F₃
  θ : V F₃
  ψ : V F₃
  t : V F₃
  xu : x ⬝ᵥ u = 1
  yu : y ⬝ᵥ u = 0
  xv : x ⬝ᵥ v = 0
  yv : y ⬝ᵥ v = 1
  dnz : d ≠ 0
  left : θ = 0 ∨ θ ⬝ᵥ d = 1
  right : ψ = 0 ∨ ψ ⬝ᵥ d = 1
  T : Axis → Axis → V F₃ → M F₃
  H : Axis → Family F₃
  b : Axis → ℕ
  z : Axis → V F₃
  mem (m i w) : T m i w ∈ H m
  size (m) : b m = 2 ∨ b m = 3
  dim (m) : finrank F₃ (H m) ≤ b m
  nz (m) : z m ≠ 0
  kill (m n) : b m = 3 → n ≠ m → ∀ i, T n i (z m) = 0
  large (m) : b m = 2 → finrank F₃ (H m) = 2 →
    ∀ W : Family F₃, (∀ i, T m i (z m) ∈ W) → 2 ≤ finrank F₃ W
  shared (m n) : m ≠ n → b m = 2 → finrank F₃ (H m) = 2 →
    b n = 2 → finrank F₃ (H n) = 2 → commonRelation (T m) → commonRelation (T n) →
    ∀ i, T n i (z m) = 0
  D : Axis → EndM
  amp : Axis → F₃
  norm (m) : amp m = 0 ∨ amp m = 1
  preserve (m X) : X ∈ strip x y d → D m X ∈ strip x y d
  comm (m n X) : D m (D n X) = D n (D m X)
  eigen (m) : D m (dy d y + dy t x) = amp m • (dy d y + dy t x)
  φ : Axis → V F₃
  free : LinearIndependent F₃ φ
  main (m w) : T m 0 w = φ m 0 • dy w y - D m (dy w x)
  arm1 (m) : armEquation (T m 1) (D m) x y d θ (φ m 1)
  arm2 (m) : armEquation (T m 2) (D m) x (x+y) d ψ (φ m 2)

section

variable {I : Type} [Fintype I] {a b c : I → M F₃} {X Y Z D E F : M F₃}
    {S T H G : Family F₃} {P Q L R : Lines F₃} {p q r x y z u v w : V F₃}
    {s t d e f : Set I} {i j k l : I}

structure DualOn (a g : I → M F₃) (s : Set I) : Prop where
  one : ∀ i ∈ s, trace (a i * g i) = 1
  zero : ∀ i ∈ s, ∀ j ∈ s, j ≠ i → trace (a j * g i) = 0

def diagonalOn (a g : I → M F₃) (s : Set I) (f : I → F₃) : EndM where
  toFun Z := ∑ i ∈ s.toFinset, (f i * trace (Z * g i)) • a i
  map_add' X Y := by simp only [add_mul,trace_add,mul_add,add_smul,sum_add_distrib]
  map_smul' t X := by
    simp only [Matrix.smul_mul,trace_smul,mul_smul_comm,smul_assoc,RingHom.id_apply,smul_sum]

theorem dual_exists (he : width a s = s.ncard) : ∃ g, DualOn a g s := by
  have ht (i : I) : ∃ D, i ∈ s → trace (a i * D) = 1 ∧ ∀ j ∈ s, j ≠ i → trace (a j * D) = 0 := by
    by_cases hi : i ∈ s
    · obtain ⟨D,hd⟩ := free_dual he hi
      exact ⟨D,fun _ => hd⟩
    exact ⟨0,fun h => (hi h).elim⟩
  choose g hg using ht
  exact ⟨g,fun i hi => (hg i hi).1,fun i hi => (hg i hi).2⟩

namespace DualOn

variable {g : I → M F₃} (h : DualOn a g s)
include h

theorem at_label (f : I → F₃) (hi : i ∈ s) : diagonalOn a g s f (a i) = f i • a i := by
  change (∑ j ∈ s.toFinset, (f j * trace (a i * g j)) • a j) = _
  rw [sum_eq_single_of_mem i (Set.mem_toFinset.mpr hi)]
  · rw [h.one i hi,mul_one]
  intro j hj hji
  rw [h.zero _ (Set.mem_toFinset.mp hj) _ hi hji.symm,mul_zero,zero_smul]

theorem commute (f u : I → F₃) (X : M F₃) :
    diagonalOn a g s f (diagonalOn a g s u X) = diagonalOn a g s u (diagonalOn a g s f X) := by
  change diagonalOn a g s f (∑ i ∈ s.toFinset, (u i * trace (X * g i)) • a i) =
    diagonalOn a g s u (∑ i ∈ s.toFinset, (f i * trace (X * g i)) • a i)
  rw [map_sum,map_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [map_smul,map_smul,h.at_label f (Set.mem_toFinset.mp hi),h.at_label u (Set.mem_toFinset.mp hi),
    ← mul_smul,← mul_smul]
  congr 1
  ac_rfl

end DualOn

theorem diagonal_mem (g : I → M F₃) (f : I → F₃) (X : M F₃) :
    diagonalOn a g s f X ∈ hull a s :=
  Submodule.sum_mem _ (fun _ hi => smul_mem _ _ (mem_hull a (Set.mem_toFinset.mp hi)))

def labelVal (c : I → M F₃) (X A : M F₃) (r u : V F₃) (i : I) : F₃ :=
  trace (c i * A) / trace (c i * X) - r ⬝ᵥ A *ᵥ u

omit [Fintype I] in
theorem labelVal_scale (c : I → M F₃) (X A : M F₃) (r u : V F₃) (i : I) (α : F₃) :
    labelVal c X (α • A) r u i = α * labelVal c X A r u i := by
  rw [labelVal,labelVal,Matrix.mul_smul,trace_smul,smul_eq_mul,smul_mulVec,dotProduct_smul,
    smul_eq_mul,mul_sub,mul_div_assoc]

theorem DualOn.probe {g : I → M F₃} (h : DualOn a g s) (hs : s ⊆ seen c X)
    (A : M F₃) (w u : V F₃) :
    diagonalOn a g s (labelVal c X A w u) (Cp.probe a b c s X r z) =
      Cp.probe a b c s A r z - (w ⬝ᵥ A *ᵥ u) • Cp.probe a b c s X r z := by
  rw [probe_sum,probe_sum,map_sum,smul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  have hm := Set.mem_toFinset.mp hi
  rw [map_smul,h.at_label _ hm,← mul_smul,← mul_smul,← sub_smul,labelVal,mul_comm _ (_ - _),
    sub_mul,← mul_assoc,div_mul_cancel₀ _ (hs hm)]

namespace Deck

variable {p r : Axis → V F₃} {d : V F₃} (h : Deck a b c s P p r x y u v d)
    {m n o : Axis}
include h

theorem eigen_site :
    ∃ i ∈ rest c s p x y, ∃ t, ∃ α : F₃, α ≠ 0 ∧ dy d y + dy t x = α • a i := by
  have hn : ¬ ∀ i ∈ rest c s p x y, a i ∈ byRows (F₃ ∙ x) := by
    intro ht
    have hh := finrank_mono (hull_le.mpr ht)
    rw [h.space,strip_dim h.xy h.dnz,rows_dim,finrank_span_singleton h.xy.1] at hh
    omega
  push Not at hn
  obtain ⟨i,hi,hu⟩ := hn
  obtain ⟨z,t,he⟩ := strip_mem.mp (h.space.le (mem_hull _ hi))
  have ht : t ≠ 0 := by
    rintro rfl
    rw [zero_smul,add_zero] at he
    exact hu (mem_rows_ray.mpr ⟨_,he⟩)
  refine ⟨i,hi,t⁻¹ • z,t⁻¹,inv_ne_zero ht,?_⟩
  rw [he,smul_add,inv_smul_smul₀ ht,add_comm]
  exact congrArg (· + dy d y) (smul_vecMulVec _ _ _)

theorem normalized_sections (i : I) :
    ∃ J A, Trio a b c s P J A ∧ ∀ m,
      labelVal c (primary p x) (A m) (r 0) u i = 0 ∨ labelVal c (primary p x) (A m) (r 0) u i = 1 := by
  obtain ⟨J,A,H⟩ := h.trio
  let f m := labelVal c (primary p x) (A m) (r 0) u i
  let t (m : Axis) : F₃ := if f m = 0 then 1 else (f m)⁻¹
  have ht (m) : t m ≠ 0 := by
    unfold t
    split_ifs with he
    · exact one_ne_zero
    exact inv_ne_zero he
  refine ⟨J,fun m => t m • A m,⟨h.toWall,fun m => (H.lift m).scale (ht m),H.disjoint⟩,?_⟩
  intro m
  rw [labelVal_scale]
  change t m * f m = 0 ∨ t m * f m = 1
  unfold t
  split_ifs with he
  · exact Or.inl (by rw [he,mul_zero])
  exact Or.inr (inv_mul_cancel₀ he)

end Deck

def rho (r : Axis → V F₃) (μ ν : F₃) : Axis → V F₃ := ![r 0,μ • r 1,ν • r 2]
def height (u v : V F₃) : Axis → V F₃ := ![v,u,u-v]
def exterior (a b c : I → M F₃) (s : Set I) (r : Axis → V F₃) (A : Axis → M F₃)
    (m n : Axis) (z : V F₃) := probe a b c s (A m) (r n) z

def mode (a c g : I → M F₃) (s : Set I) (p r : Axis → V F₃) (x y u : V F₃) (Z : M F₃) :=
  diagonalOn a g (rest c s p x y) (labelVal c (primary p x) Z (r 0) u)

namespace MixedChart

variable {p r : Axis → V F₃} {d θ ψ : V F₃} {μ ν : F₃}
    (h : MixedChart a b c s P p r x y u v d μ ν θ ψ) {J : Axis → I} {A : Axis → M F₃}
    {m n o : Axis}
include h

theorem row_free : LinearIndependent F₃ (rho r μ ν) := by
  let f : V F₃ := ![1,μ,ν]
  have hf (m) : f m ≠ 0 := by
    fin_cases m
    · exact one_ne_zero
    · exact h.left_nz
    exact h.right_nz
  have he : rho r μ ν = (fun m => Units.mk0 _ (hf m)) • r := by
    funext m
    change rho r μ ν m = f m • r m
    fin_cases m
    · exact (one_smul F₃ (r 0)).symm
    · rfl
    rfl
  rw [he]
  exact h.independent.units_smul _

theorem coord_ker (hz : Z ∈ byRows (normal P))
    (he : coord (rho r μ ν) (height u v) Z = 0) : Z ∈ perp (hull c s) := by
  apply h.kernel Z hz
  funext m
  fin_cases m
  · exact congrFun he 0
  · have hh : (μ • r 1) ⬝ᵥ Z *ᵥ u = 0 := congrFun he 1
    change r 1 ⬝ᵥ Z *ᵥ -u = 0
    rw [smul_dotProduct,smul_eq_zero_iff_right h.left_nz] at hh
    rw [mulVec_neg,dotProduct_neg,hh,neg_zero]
  have hh : (ν • r 2) ⬝ᵥ Z *ᵥ (u-v) = 0 := congrFun he 2
  rw [smul_dotProduct,smul_eq_zero_iff_right h.right_nz] at hh
  exact hh

theorem coord_free (t : Trio a b c s P J A) :
    LinearIndependent F₃ (fun m => coord (rho r μ ν) (height u v) (A m)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro z hz m
  have he : Fintype.linearCombination F₃ A z ∈ perp (hull c s) := by
    apply h.coord_ker
    · rw [Fintype.linearCombination_apply]
      exact Submodule.sum_mem _ (fun j _ => smul_mem _ _ (t.lift j).rows)
    funext j
    rw [Fintype.linearCombination_apply]
    have hc := congrFun hz j
    simp only [Finset.sum_apply,coord,Pi.smul_apply] at hc
    simpa only [coord,Matrix.sum_mulVec,dotProduct_sum,smul_mulVec,dotProduct_smul] using hc
  exact congrFun (t.independent he) m

end MixedChart

theorem dy_linear {f k : F₃} :
    dy z (f • x + k • y) = f • dy z x + k • dy z y := by
  rw [dy,vecMulVec_add,vecMulVec_smul,vecMulVec_smul,dy,dy]

theorem arm_calc {α β γ : F₃} {d θ e : V F₃} {T U : M F₃} {A : EndM}
    (hs : T + (U + dy e y) = dy z (α • x + β • y))
    (hu : A (-((θ ⬝ᵥ z) • dy d y)) = U - γ • -((θ ⬝ᵥ z) • dy d y))
    (he : θ ⬝ᵥ z = 0 → θ ⬝ᵥ e = 0)
    (hd : θ ⬝ᵥ d = 1 → z = d → e ∈ F₃ ∙ d) :
    ∃ e', T = α • dy z x + dy e' y + (θ ⬝ᵥ z) • A (dy d y) ∧
      (θ ⬝ᵥ z = 0 → θ ⬝ᵥ e' = 0) ∧ (θ ⬝ᵥ d = 1 → z = d → e' ∈ F₃ ∙ d) := by
  refine ⟨β • z - e + γ • (θ ⬝ᵥ z) • d,?_,?_,?_⟩
  · rw [map_neg,map_smul,smul_neg,sub_neg_eq_add] at hu
    have hh := eq_sub_of_add_eq hu.symm
    rw [eq_sub_of_add_eq hs,hh,dy_linear]
    have ht : dy (β • z - e + γ • (θ ⬝ᵥ z) • d) y =
        β • dy z y - dy e y + γ • (θ ⬝ᵥ z) • dy d y := by
      rw [dy,add_vecMulVec,sub_vecMulVec,smul_vecMulVec,smul_vecMulVec,smul_vecMulVec,dy,dy,dy]
    rw [ht]
    abel
  · intro hn
    rw [hn,zero_smul,smul_zero,add_zero,dotProduct_sub,dotProduct_smul,hn,he hn,smul_zero,sub_self]
  intro hn hz
  have hc := hd hn hz
  rw [hz]
  exact add_mem (sub_mem (smul_mem _ _ (mem_span_singleton_self _)) hc)
    (smul_mem _ _ (smul_mem _ _ (mem_span_singleton_self _)))

theorem arm_finish {d θ : V F₃} {α β γ : F₃} {A : EndM}
    (h : Arm a b c X p y r d θ)
    (hs : ∀ z, probe a b c s Z r z + (probe a b c t Z r z + probe a b c (seen c (dy p y)) Z r z)
      = dy z (α • x + β • y))
    (ht : ∀ z, probe a b c t X r z = -probe a b c (seen c (dy p y)) X r z)
    (hu : ∀ z, A (probe a b c t X r z) = probe a b c t Z r z - γ • probe a b c t X r z) :
    armEquation (probe a b c s Z r) A x y d θ α := by
  intro z
  obtain ⟨e,he,h₀,h₁⟩ := h.general Z z
  have hh := hs z
  rw [he] at hh
  have hf := hu z
  rw [ht,h.primary] at hf
  exact arm_calc hh hf h₀ h₁

theorem row_block_mem (hz : Z ∈ byRows P) (r : V F₃) : r ᵥ* Z ∈ P := by
  rw [vecMul_eq_sum]
  exact Submodule.sum_mem _ (fun j _ => smul_mem _ _ (mem_rows.mp hz j))

namespace Deck

variable {p r : Axis → V F₃} {d : V F₃} (h : Deck a b c s P p r x y u v d)
    {m n o : Axis}
include h

theorem expand (hz : Z ∈ byRows (normal P)) (l : V F₃) :
    l ᵥ* Z = (l ⬝ᵥ Z *ᵥ u) • x + (l ⬝ᵥ Z *ᵥ v) • y := by
  rw [dotProduct_mulVec,dotProduct_mulVec]
  exact h.plane_expand (row_block_mem hz l)

theorem expand₂ (hz : Z ∈ byRows (normal P)) (l : V F₃) :
    l ᵥ* Z = (l ⬝ᵥ Z *ᵥ (u-v)) • x + (l ⬝ᵥ Z *ᵥ v) • (x+y) := by
  rw [h.expand hz,mulVec_sub,dotProduct_sub,sub_smul,smul_add]
  abel

theorem main {g : I → M F₃} (hg : DualOn a g (rest c s p x y))
    (hz : Z ∈ byRows (normal P)) (w : V F₃) :
    probe a b c s Z (r 0) w = (r 0 ⬝ᵥ Z *ᵥ v) • dy w y - mode a c g s p r x y u Z (dy w x) := by
  have hd := hg.probe (b := b) (r := r 0) (z := w) h.scope_d Z (r 0) u
  rw [h.primary_zero] at hd
  have he := probe_pair h.formula s Z (r 0) w
  rw [h.total_probe,h.atom_y.probe_miss (h.miss_r (by decide : (0 : Axis) ≠ 1)),
    h.atom_z.probe_miss (h.miss_r (by decide : (0 : Axis) ≠ 2)),
    add_zero,add_zero,h.expand hz,dy_linear] at he
  rw [mode,hd,eq_sub_of_add_eq he]
  abel

end Deck

namespace MixedChart

variable {p r : Axis → V F₃} {d θ ψ : V F₃} {μ ν : F₃}
    (h : MixedChart a b c s P p r x y u v d μ ν θ ψ) {J : Axis → I} {A : Axis → M F₃}
    {m n o : Axis}
include h

theorem arm_left {g : I → M F₃} (hg : DualOn a g (rest c s p x y)) (hz : Z ∈ byRows (normal P)) :
    armEquation (probe a b c s Z (μ • r 1)) (mode a c g s p r x y u Z)
      x y d θ ((μ • r 1) ⬝ᵥ Z *ᵥ u) := by
  apply arm_finish (β := (μ • r 1) ⬝ᵥ Z *ᵥ v) (γ := r 0 ⬝ᵥ Z *ᵥ u)
    (t := rest c s p x y) h.arm1
  · intro z
    have he := probe_pair h.formula s Z (μ • r 1) z
    have h₀ : (μ • r 1) ⬝ᵥ p 2 = 0 := by
      rw [smul_dotProduct,h.miss_r (by decide : (1 : Axis) ≠ 2),smul_zero]
    rw [h.total_probe,h.atom_z.probe_miss h₀,add_zero,h.expand hz] at he
    exact he
  · intro z
    rw [probe_left,probe_left,h.primary_first,smul_neg]
  exact fun _ => hg.probe h.scope_d _ _ _

theorem arm_right {g : I → M F₃} (hg : DualOn a g (rest c s p x y)) (hz : Z ∈ byRows (normal P)) :
    armEquation (probe a b c s Z (ν • r 2)) (mode a c g s p r x y u Z)
      x (x+y) d ψ ((ν • r 2) ⬝ᵥ Z *ᵥ (u-v)) := by
  apply arm_finish (β := (ν • r 2) ⬝ᵥ Z *ᵥ v) (γ := r 0 ⬝ᵥ Z *ᵥ u)
    (t := rest c s p x y) h.arm2
  · intro z
    have he := probe_pair h.formula s Z (ν • r 2) z
    have h₀ : (ν • r 2) ⬝ᵥ p 1 = 0 := by
      rw [smul_dotProduct,h.miss_r (by decide : (2 : Axis) ≠ 1),smul_zero]
    rw [h.total_probe,h.atom_y.probe_miss h₀,zero_add,h.expand₂ hz] at he
    exact he
  · intro z
    rw [probe_left,probe_left,h.primary_second,smul_neg]
  exact fun _ => hg.probe h.scope_d _ _ _

theorem preserves (g : I → M F₃) (Z A : M F₃) :
    mode a c g s p r x y u Z A ∈ strip x y d :=
  h.space.le (diagonal_mem _ _ _)

end MixedChart

structure ExteriorImage (B : Family F₃) (F : EndM) : Prop where
  bound : perp B ≤ F.ker

theorem SectionAt.image (h : SectionAt a b c s P i Z) :
    ExteriorImage (hull b (Border.part a P i)) (extent a b c s Z) := by
  constructor
  intro X hx
  rw [LinearMap.mem_ker]
  change ∑ j ∈ s.toFinset, (trace (c j * Z) * trace (b j * X)) • a j = 0
  apply sum_eq_zero
  intro j hj
  by_cases hn : trace (c j * Z) = 0
  · rw [hn,zero_mul,zero_smul]
  rw [mem_perp_hull.mp hx j (h.subset ⟨Set.mem_toFinset.mp hj,hn⟩),mul_zero,zero_smul]

theorem basis_in {r : Axis → V F₃} {B : Family F₃} {A : V F₃ →ₗ[F₃] M F₃}
    (hr : LinearIndependent F₃ r) (he : ∀ i, A (r i) ∈ B) : A.range ≤ B := by
  rintro _ ⟨z,rfl⟩
  have ht := hr.span_eq_top_of_card_eq_finrank (by rw [dimV];rfl)
  obtain ⟨t,rfl⟩ := (mem_span_range_iff_exists_fun F₃).mp
    (show z ∈ Submodule.span F₃ (Set.range r) by rw [ht];exact mem_top)
  rw [map_sum]
  exact Submodule.sum_mem _ (fun j _ => by rw [map_smul];exact smul_mem _ _ (he _))

end

section

variable {X Y Z D E F : M F₃} {P Q L R : Lines F₃}
    {p q r x y z u v w : V F₃} {i j k l : Axis}

namespace ExteriorImage

variable {F : EndM} {B C : Family F₃} {r : Axis → V F₃}
    (h : ExteriorImage B F)
include h

theorem dim : finrank F₃ F.range ≤ finrank F₃ B := by
  have ht := finrank_mono h.bound
  have hn := F.finrank_range_add_finrank_ker
  rw [dimM] at hn
  have := perp_dim B
  omega

theorem exact_ker (hd : finrank F₃ F.range = finrank F₃ B) : F.ker = perp B := by
  apply Eq.symm
  apply Submodule.eq_of_le_of_finrank_eq h.bound
  have hn := F.finrank_range_add_finrank_ker
  rw [dimM] at hn
  have := perp_dim B
  omega

theorem along_ker (hd : finrank F₃ F.range = finrank F₃ B) (z : V F₃) :
    (F.comp (fan z)).ker = normal (B.map (evalColumn z)) := by
  ext u
  rw [LinearMap.mem_ker,LinearMap.comp_apply,← LinearMap.mem_ker,h.exact_ker hd,
    mem_perp',normal_mem]
  constructor
  · rintro he _ ⟨Y,hy,rfl⟩
    change u ⬝ᵥ Y *ᵥ z = 0
    specialize he Y hy
    change trace (Y * dy z u) = 0 at he
    rwa [dy,mul_vecMulVec,trace_vecMulVec,dotProduct_comm] at he
  intro he Y hy
  change trace (Y * dy z u) = 0
  rw [dy,mul_vecMulVec,trace_vecMulVec,dotProduct_comm]
  exact he _ ⟨_,hy,rfl⟩

theorem large (hd : finrank F₃ F.range = finrank F₃ B)
    (hz : Evaluator B C z) (hr : LinearIndependent F₃ r) (W : Family F₃)
    (he : ∀ i, F (dy z (r i)) ∈ W) : finrank F₃ B ≤ finrank F₃ W := by
  have ht := finrank_mono (basis_in (A := F.comp (fan z)) hr he)
  have he := (F.comp (fan z)).finrank_range_add_finrank_ker
  rw [h.along_ker hd,dimV] at he
  have hn := normal_dim (B.map (evalColumn z))
  rw [hz.rank] at hn
  omega

end ExteriorImage

def commonAxis (r : Axis → V F₃) := r 0 - r 1 + r 2

theorem common_nz {r : Axis → V F₃} (hr : LinearIndependent F₃ r) :
    commonAxis r ≠ 0 := by
  intro he
  have ht : ∑ i, (![1,-1,1] : Axis → F₃) i • r i = 0 := by
    rw [Fin.sum_univ_three]
    change (1 : F₃) • r 0 + (-1 : F₃) • r 1 + (1 : F₃) • r 2 = 0
    rw [neg_smul,one_smul,one_smul,one_smul,← sub_eq_add_neg]
    exact he
  exact one_ne_zero (show (1 : F₃) = 0 from Fintype.linearIndependent_iff.mp hr _ ht 0)

def testRow (F : EndM) (r : Axis → V F₃) (i : Axis) (z : V F₃) := F (dy z (r i))

theorem common_zero {F : EndM} {r : Axis → V F₃} (h : commonRelation (testRow F r))
    (z : V F₃) : F (dy z (commonAxis r)) = 0 := by
  rw [commonAxis,← show fan z (r 0 - r 1 + r 2) = dy z (r 0 - r 1 + r 2) from rfl,
    map_add,map_sub,map_add,map_sub]
  exact h z

namespace ExteriorImage

variable {F : EndM} {B C : Family F₃} {r : Axis → V F₃}
    (h : ExteriorImage B F)
include h

theorem in_plane (hd : finrank F₃ F.range = finrank F₃ B)
    (ht : commonRelation (testRow F r)) (z : V F₃) :
    B.map (evalColumn z) ≤ normal (F₃ ∙ commonAxis r) := by
  rintro _ ⟨Y,hy,rfl⟩
  have he : commonAxis r ∈ (F.comp (fan z)).ker := common_zero ht z
  rw [h.along_ker hd] at he
  refine normal_mem.mpr ?_
  intro w hw
  obtain ⟨t,rfl⟩ := mem_span_singleton.mp hw
  rw [dotProduct_smul,dotProduct_comm,normal_mem.mp he _ ⟨_,hy,rfl⟩,smul_zero]

theorem fill (hd : finrank F₃ F.range = finrank F₃ B)
    (ht : commonRelation (testRow F r)) (hr : LinearIndependent F₃ r)
    (hz : Evaluator B C z) (hb : finrank F₃ B = 2) :
    B.map (evalColumn z) = normal (F₃ ∙ commonAxis r) := by
  refine Submodule.eq_of_le_of_finrank_eq (h.in_plane hd ht z) ?_
  have he := normal_dim (F₃ ∙ commonAxis r)
  rw [finrank_span_singleton (common_nz hr)] at he
  rw [hz.rank,hb]
  omega

theorem shared {L : Family F₃} {E : EndM}
    (hd : finrank F₃ F.range = finrank F₃ B) (ht : commonRelation (testRow F r))
    (hr : LinearIndependent F₃ r) (hz : Evaluator B C z) (hb : finrank F₃ B = 2)
    (hL : L ≤ C) (h' : ExteriorImage L E)
    (hd' : finrank F₃ E.range = finrank F₃ L) (ht' : commonRelation (testRow E r))
    (w : V F₃) : E (dy z w) = 0 := by
  have he := h'.in_plane hd' ht' z
  rw [← h.fill hd ht hr hz hb] at he
  have hx : w ∈ (E.comp (fan z)).ker := by
    rw [h'.along_ker hd']
    apply normal_mem.mpr
    rintro u hu
    obtain ⟨Y,hy,hy'⟩ := hu
    obtain ⟨X,hx,hx'⟩ := he (show u ∈ L.map (evalColumn z) from ⟨Y,hy,hy'⟩)
    have h₀ := hz.clear hx (hL hy) (hx'.trans hy'.symm)
    rw [h₀,map_zero] at hx'
    rw [← hx',dotProduct_zero]
  exact hx

theorem vanish (hz : Evaluator C B z) (hb : finrank F₃ C = 3) (w : V F₃) :
    F (dy z w) = 0 := by
  have he : dy z w ∈ perp B := by
    apply mem_perp'.mpr
    intro Y hy
    rw [dy,mul_vecMulVec,trace_vecMulVec,hz.vanish hb hy,zero_dotProduct]
  exact h.bound he

end ExteriorImage

end

section

variable {I : Type} [Fintype I] {a b c : I → M F₃} {X Y Z D E F : M F₃}
    {S T H G : Family F₃} {P Q L R : Lines F₃} {p q r x y z u v w : V F₃}
    {s t d e f : Set I} {i j k l : I}

section

open Border

namespace Trio

variable {J : Axis → I} {A : Axis → M F₃} (h : Trio a b c s P J A)
    {m n o : Axis}
include h

theorem opposite (hn : n ≠ m) : hull b (part a P (J n)) ≤ hull b (s \ part a P (J m)) :=
  hull_mono _ (fun _ hj => ⟨h.sub _ hj,fun he => Set.disjoint_left.mp (h.disjoint _ _ hn) hj he⟩)

theorem bound (m : Axis) : width b (part a P (J m)) = 2 ∨ width b (part a P (J m)) = 3 := by
  have := h.at_least (h.lift m).live
  have := h.at_most (h.lift m).live
  omega

theorem kill (hn : n ≠ m)
    (hz : Evaluator (hull b (part a P (J m))) (hull b (s \ part a P (J m))) z)
    (hb : width b (part a P (J m)) = 3) (w : V F₃) : probe a b c s (A n) w z = 0 := by
  have he : ExteriorImage (hull b (s \ part a P (J m))) (extent a b c s (A n)) :=
    ⟨(perp_anti (h.opposite hn)).trans (h.lift n).image.bound⟩
  exact he.vanish hz hb w

end Trio

end

theorem normal_two (hx : x ≠ 0) : finrank F₃ (normal (F₃ ∙ x)) = 2 := by
  have he := normal_dim (F₃ ∙ x)
  rw [finrank_span_singleton hx] at he
  omega

namespace MixedChart

variable {p r : Axis → V F₃} {d θ ψ : V F₃} {μ ν : F₃}
    (h : MixedChart a b c s P p r x y u v d μ ν θ ψ) {J : Axis → I} {A : Axis → M F₃}
    {m n o : Axis}
include h

theorem system : Nonempty MixedSystem := by
  obtain ⟨i,hi,t,α,_,ht⟩ := h.eigen_site
  obtain ⟨J,A,H,hA⟩ := h.normalized_sections i
  obtain ⟨g,hg⟩ := dual_exists h.free
  choose z hz using fun m => (H.lift m).evaluator
  let R := rho r μ ν
  let B m := hull b (Border.part a P (J m))
  let E m := extent a b c s (A m)
  let D m := mode a c g s p r x y u (A m)
  let f m := labelVal c (primary p x) (A m) (r 0) u i
  let φ m := coord R (height u v) (A m)
  refine ⟨⟨x,y,u,v,d,θ,ψ,t,h.xu,h.yu,h.xv,h.yv,h.dnz,h.arm1.value,h.arm2.value,
    fun m => testRow (E m) R,fun m => (E m).range,fun m => finrank F₃ (B m),z,
    fun _ _ _ => ⟨_,rfl⟩,H.bound,fun m => (H.lift m).image.dim,fun m => (hz m).nonzero,
    ?_,?_,?_,D,f,hA,fun m Z _ => h.preserves _ _ _,fun _ _ _ => hg.commute _ _ _,?_,
    φ,h.coord_free H,fun m w => h.main hg (H.lift m).rows w,
    fun m => h.arm_left hg (H.lift m).rows,fun m => h.arm_right hg (H.lift m).rows⟩⟩
  · intro m n hb hne j
    exact H.kill hne (hz m) hb (R j)
  · intro m hb hd W he
    have hu : finrank F₃ (E m).range = finrank F₃ (B m) := hd.trans hb.symm
    exact hb.ge.trans ((H.lift m).image.large hu (hz m) h.row_free W he)
  · intro m n hne hb hd hb' hd' h₁ h₂ j
    exact (H.lift m).image.shared (hd.trans hb.symm) h₁ h.row_free (hz m) hb
      (H.opposite hne.symm) (H.lift n).image (hd'.trans hb'.symm) h₂ (R j)
  intro m
  rw [ht,map_smul]
  unfold D mode f
  rw [hg.at_label _ hi,smul_comm]

end MixedChart

end

section

variable {X Y Z D E F : M F₃} {P Q L R : Lines F₃}
    {p q r x y z u v w : V F₃} {i j k l : Axis}

namespace armEquation

variable {T : V F₃ → M F₃} {E : EndM} {d θ : V F₃} {a : F₃}
    (h : armEquation T E x w d θ a)
include h

theorem project (hx : x ⬝ᵥ q = 1) (hw : w ⬝ᵥ q = 0) (z : V F₃) :
    T z *ᵥ q = a • z + (θ ⬝ᵥ z) • E (dy d w) *ᵥ q := by
  obtain ⟨e,he,_⟩ := h z
  rw [he,add_mulVec,add_mulVec,smul_mulVec,smul_mulVec,dy_project,dy_project,
    hx,hw,one_smul,zero_smul,add_zero]

theorem on_ker (hx : x ⬝ᵥ q = 1) (hw : w ⬝ᵥ q = 0) (hz : θ ⬝ᵥ z = 0) :
    T z *ᵥ q = a • z := by rw [h.project hx hw,hz,zero_smul,add_zero]

theorem zero_all (hx : x ⬝ᵥ q = 1) (hw : w ⬝ᵥ q = 0)
    (hz : θ = 0) (ht : T z = 0) (hn : z ≠ 0) : a = 0 := by
  have he := h.on_ker hx hw (z := z) (by rw [hz,zero_dotProduct])
  rwa [ht,zero_mulVec,eq_comm,smul_eq_zero_iff_left hn] at he

theorem full_width (hx : x ⬝ᵥ q = 1) (hw : w ⬝ᵥ q = 0)
    (hz : θ = 0) (ha : a ≠ 0) {H : Family F₃} (hm : ∀ z, T z ∈ H) :
    3 ≤ finrank F₃ H := by
  have he : H.map (evalColumn q) = ⊤ := by
    apply top_le_iff.mp
    intro z _
    apply (smul_mem_iff _ ha).mp
    exact ⟨_,hm z,h.on_ker hx hw (by rw [hz,zero_dotProduct])⟩
  have ht := dim_map (evalColumn q) H
  rw [he,finrank_top,dimV] at ht
  omega

end armEquation

end

namespace MixedSystem

variable (h : MixedSystem) {m n o i j k : Axis} {X Y Z : M F₃} {w z t : V F₃}

theorem normal_x (h : MixedSystem) : h.x ⬝ᵥ (h.u - h.v) = 1 := by
  rw [dotProduct_sub,h.xu,h.xv,sub_zero]

theorem normal_y (h : MixedSystem) : (h.x+h.y) ⬝ᵥ (h.u - h.v) = 0 := by
  rw [dotProduct_sub,add_dotProduct,add_dotProduct,h.xu,h.yu,h.xv,h.yv,add_zero,zero_add,sub_self]

theorem φ_lead (i : Axis) : ∃ m, h.φ m i ≠ 0 := by
  by_contra! hn
  have he : (Pi.single i (1 : F₃) : V F₃) = 0 :=
    basis_zero h.free (fun j => (dotProduct_single_one _ i).trans (hn j))
  exact one_ne_zero (show (1 : F₃) = 0 by simpa using congrFun he i)

theorem row_nz (m : Axis) (h₀ : h.φ m 0 = 0) : h.φ m 1 ≠ 0 ∨ h.φ m 2 ≠ 0 := by
  by_contra! hn
  apply h.free.ne_zero m
  funext i
  fin_cases i
  · exact h₀
  · exact hn.1
  exact hn.2

theorem single_row (hmn : m ≠ n) (s : Sep i j k)
    (hi : h.φ m i = 0) (hj : h.φ m j = 0) (hi' : h.φ n i = 0) (hj' : h.φ n j = 0) : False := by
  have hk : h.φ n k = 0 := by
    apply axes_apart h.free hmn (b := h.φ m k)
    funext l
    simp only [Pi.smul_apply,smul_eq_mul]
    rcases s.all l with rfl | rfl | rfl
    · rw [hi,hi',mul_zero,mul_zero]
    · rw [hj,hj',mul_zero,mul_zero]
    exact mul_comm _ _
  apply h.free.ne_zero n
  funext l
  rcases s.all l with rfl | rfl | rfl
  · exact hi'
  · exact hj'
  exact hk

end MixedSystem

section

variable {X Y Z D E F : M F₃} {P Q L R : Lines F₃}
    {p q r x y z u v w : V F₃} {i j k l : Axis}

namespace armEquation

variable {T : V F₃ → M F₃} {E : EndM} {d θ : V F₃} {a : F₃}
    (h : armEquation T E x w d θ a)
include h

theorem compare {T' : V F₃ → M F₃} {E' : EndM} {b α β : F₃}
    (h' : armEquation T' E' x w d θ b) (hx : x ⬝ᵥ q = 1) (hw : w ⬝ᵥ q = 0)
    (hd : d ≠ 0) (ht : T d *ᵥ q = 0) (ht' : T' d *ᵥ q = 0)
    (he : α • E (dy d w) = β • E' (dy d w)) : α * a = β * b := by
  have hu := h.project hx hw d
  have hv := h'.project hx hw d
  rw [ht] at hu
  rw [ht'] at hv
  apply smul_left_injective F₃ hd
  change (α * a) • d = (β * b) • d
  rw [mul_smul,mul_smul,eq_neg_of_add_eq_zero_left hu.symm,eq_neg_of_add_eq_zero_left hv.symm,
    smul_neg,smul_neg,smul_comm α,smul_comm β,← smul_mulVec,← smul_mulVec,he,smul_mulVec,smul_mulVec]

theorem third_mem {H : Family F₃} (hd : θ ⬝ᵥ d = 1)
    (hm : dy d x ∈ H) (hw : dy d w ∈ H) (he : E (dy d w) ∈ H) : T d ∈ H := by
  obtain ⟨e,he',_,h₁⟩ := h d
  obtain ⟨t,rfl⟩ := mem_span_singleton.mp (h₁ hd rfl)
  have ht : dy (t • d) w = t • dy d w := smul_vecMulVec _ _ _
  rw [he',ht]
  exact add_mem (add_mem (smul_mem _ _ hm) (smul_mem _ _ hw)) (smul_mem _ _ he)

end armEquation

end

namespace MixedSystem

variable (h : MixedSystem) {m n o i j k : Axis} {X Y Z : M F₃} {w z t : V F₃}

theorem move (hm : h.T m 0 h.d = 0) : h.D m (dy h.d h.x) = h.φ m 0 • dy h.d h.y := by
  rw [h.main,sub_eq_zero] at hm
  exact hm.symm

def Vanishes (m : Axis) : Prop :=
  h.T m 0 h.d = 0 ∧ h.T m 1 h.d *ᵥ h.u = 0 ∧ h.T m 2 h.d *ᵥ (h.u-h.v) = 0

theorem compare (hm : h.Vanishes m) (hn : h.Vanishes n) :
    h.φ n 0 • h.φ m = h.φ m 0 • h.φ n := by
  have he := h.comm m n (dy h.d h.x)
  rw [h.move hm.1,h.move hn.1,map_smul,map_smul] at he
  have hf : h.φ n 0 • h.D m (dy h.d (h.x+h.y)) =
      h.φ m 0 • h.D n (dy h.d (h.x+h.y)) := by
    rw [show dy h.d (h.x+h.y) = dy h.d h.x + dy h.d h.y from vecMulVec_add _ _ _,
      map_add,map_add,smul_add,smul_add,h.move hm.1,h.move hn.1,he,smul_comm]
  funext i
  simp only [Pi.smul_apply,smul_eq_mul]
  fin_cases i
  · exact mul_comm _ _
  · exact (h.arm1 m).compare (h.arm1 n) h.xu h.yu h.dnz hm.2.1 hn.2.1 he
  exact (h.arm2 m).compare (h.arm2 n) h.normal_x h.normal_y h.dnz hm.2.2 hn.2.2 hf

theorem both_zero (hmn : m ≠ n) (hm : h.Vanishes m)
    (hn : h.Vanishes n) : h.φ n 0 = 0 :=
  axes_apart h.free hmn (h.compare hm hn)

end MixedSystem

section

variable {X Y Z D E F : M F₃} {P Q L R : Lines F₃}
    {p q r x y z u v w : V F₃} {i j k l : Axis}

namespace armEquation

variable {T : V F₃ → M F₃} {E : EndM} {d θ : V F₃} {a : F₃}
    (h : armEquation T E x w d θ a)
include h

theorem vanish (hx : x ⬝ᵥ q = 1) (hw : w ⬝ᵥ q = 0)
    (hz : z ∈ F₃ ∙ d) (hn : z ≠ 0) (ht : T z = 0) : T d *ᵥ q = 0 := by
  obtain ⟨b,rfl⟩ := mem_span_singleton.mp hz
  have hb : b ≠ 0 := fun he => hn (by rw [he,zero_smul])
  have he := h.project hx hw (b • d)
  rw [ht,zero_mulVec,dotProduct_smul,smul_eq_mul,mul_smul,smul_comm a,
    ← smul_add,eq_comm,smul_eq_zero_iff_right hb] at he
  rw [h.project hx hw,he]

end armEquation

end

namespace MixedSystem

variable (h : MixedSystem) {m n o i j k : Axis} {X Y Z : M F₃} {w z t : V F₃}

theorem vanish (hz : z ∈ F₃ ∙ h.d) (hn : z ≠ 0) (ht : ∀ i, h.T m i z = 0) :
    h.Vanishes m := by
  refine ⟨?_,(h.arm1 m).vanish h.xu h.yu hz hn (ht 1),
    (h.arm2 m).vanish h.normal_x h.normal_y hz hn (ht 2)⟩
  obtain ⟨b,rfl⟩ := mem_span_singleton.mp hz
  have hb : b ≠ 0 := fun he => hn (by rw [he,zero_smul])
  have he := ht 0
  rw [h.main,show dy (b • h.d) h.y = b • dy h.d h.y from smul_vecMulVec _ _ _,
    show dy (b • h.d) h.x = b • dy h.d h.x from smul_vecMulVec _ _ _,map_smul,
    smul_comm (h.φ m 0),← smul_sub,smul_eq_zero_iff_right hb] at he
  rw [h.main,he]

theorem outside_zero (hz : z ∉ F₃ ∙ h.d) (ht : h.T m 0 z = 0) : h.φ m 0 = 0 := by
  by_contra hn
  have hm := h.preserve m _ (strip_base z)
  rw [h.main,sub_eq_zero] at ht
  rw [← ht,smul_mem_iff _ hn] at hm
  have hu := strip_projection hm h.xv h.yv
  rw [dy_project,h.yv,one_smul] at hu
  exact hz hu

theorem on_others (hb : h.b m = 3) (hn : n ≠ m) : h.φ n 0 = 0 := by
  by_cases he : h.z m ∈ F₃ ∙ h.d
  · obtain ⟨o,s⟩ := Sep.third hn
    exact h.both_zero s.ik.symm (h.vanish he (h.nz m) (h.kill m o hb s.jk.symm))
      (h.vanish he (h.nz m) (h.kill m n hb hn))
  exact h.outside_zero he (h.kill m n hb hn 0)

theorem left_active (h : MixedSystem) : h.θ ≠ 0 := by
  intro hz
  obtain ⟨m,hm⟩ := h.φ_lead 1
  have he := (h.arm1 m).full_width h.xu h.yu hz hm (h.mem m 1)
  have hc := he.trans (h.dim m)
  have hb : h.b m = 3 := by rcases h.size m with hw|hw <;> omega
  have hu : ∀ n, n ≠ m → h.φ n 1 = 0 := fun n hn =>
    (h.arm1 n).zero_all h.xu h.yu hz (h.kill m n hb hn 1) (h.nz m)
  obtain ⟨n,o,s⟩ := Sep.exists m
  have hs : Sep 0 1 2 := by constructor <;> decide
  exact h.single_row s.jk hs (h.on_others hb s.ij.symm) (hu _ s.ij.symm)
    (h.on_others hb s.ik.symm) (hu _ s.ik.symm)

theorem right_active (h : MixedSystem) : h.ψ ≠ 0 := by
  intro hz
  obtain ⟨m,hm⟩ := h.φ_lead 2
  have he := (h.arm2 m).full_width h.normal_x h.normal_y hz hm (h.mem m 2)
  have hc := he.trans (h.dim m)
  have hb : h.b m = 3 := by rcases h.size m with hw|hw <;> omega
  have hu : ∀ n, n ≠ m → h.φ n 2 = 0 := fun n hn =>
    (h.arm2 n).zero_all h.normal_x h.normal_y hz (h.kill m n hb hn 2) (h.nz m)
  obtain ⟨n,o,s⟩ := Sep.exists m
  have hs : Sep 0 2 1 := by constructor <;> decide
  exact h.single_row s.jk hs (h.on_others hb s.ij.symm) (hu _ s.ij.symm)
    (h.on_others hb s.ik.symm) (hu _ s.ik.symm)

theorem left_one (h : MixedSystem) : h.θ ⬝ᵥ h.d = 1 := h.left.resolve_left h.left_active

theorem right_one (h : MixedSystem) : h.ψ ⬝ᵥ h.d = 1 := h.right.resolve_left h.right_active

theorem apart (h : MixedSystem) : Apart F₃ h.x h.y := by
  refine ⟨fun he => zero_ne_one (show (0 : F₃) = 1 by rw [← h.xu,he,zero_dotProduct]),?_⟩
  intro he
  obtain ⟨a,ha⟩ := mem_span_singleton.mp he
  have ht := h.yv
  rw [← ha,smul_dotProduct,h.xv,smul_zero] at ht
  exact zero_ne_one ht

theorem full (hm : h.φ m 0 ≠ 0) : byRows (F₃ ∙ h.x ⊔ F₃ ∙ h.y) ≤
    h.H m ⊔ strip h.x h.y h.d := by
  rw [rows_sup]
  apply sup_le (le_trans (show byRows (F₃ ∙ h.x) ≤ strip h.x h.y h.d from le_sup_left) le_sup_right)
  apply rows_ray.mpr
  intro z
  apply (smul_mem_iff _ hm).mp
  have he := h.mem m 0 z
  rw [h.main] at he
  have hr := add_mem (mem_sup_left (T := strip h.x h.y h.d) he)
    (mem_sup_right (h.preserve m _ (strip_base z)))
  rwa [sub_add_cancel] at hr

theorem disjoint (hm : h.φ m 0 ≠ 0) (hb : h.b m = 2) :
    Disjoint (h.H m) (strip h.x h.y h.d) := by
  have hf := finrank_mono (h.full hm)
  rw [rows_dim,h.apart.dim] at hf
  have ht := finrank_sup_add_finrank_inf_eq (h.H m) (strip h.x h.y h.d)
  rw [strip_dim h.apart h.dnz] at ht
  have := h.dim m
  exact disjoint_iff.mpr (Submodule.finrank_eq_zero.mp (by omega))

theorem inside_left (m : Axis) : h.T m 1 h.d ∈ strip h.x h.y h.d :=
  (h.arm1 m).third_mem h.left_one (strip_base _) strip_side (h.preserve m _ strip_side)

theorem inside_right (m : Axis) : h.T m 2 h.d ∈ strip h.x h.y h.d :=
  (h.arm2 m).third_mem h.right_one (strip_base _) strip_both (h.preserve m _ strip_both)

theorem zero_on_d (hm : h.φ m 0 ≠ 0) (hb : h.b m = 2) : h.Vanishes m := by
  have he (i) := Submodule.disjoint_def.mp (h.disjoint hm hb) _ (h.mem m i h.d)
  have hc : h.T m 0 h.d ∈ strip h.x h.y h.d := by
    rw [h.main]
    exact sub_mem (smul_mem _ _ strip_side) (h.preserve _ _ (strip_base _))
  exact ⟨he _ hc,by rw [he _ (h.inside_left m),zero_mulVec],
    by rw [he _ (h.inside_right m),zero_mulVec]⟩

def Small (m : Axis) : Prop := h.b m = 2 ∧ h.φ m 0 = 0

theorem others (hm : h.φ m 0 ≠ 0) (hn : n ≠ m) : h.Small n := by
  have hb : h.b n = 2 := (h.size n).resolve_right (fun he => hm (h.on_others he hn.symm))
  refine ⟨hb,?_⟩
  rcases h.size m with hw|hw
  · by_contra ht
    exact hm (h.both_zero hn (h.zero_on_d ht hb) (h.zero_on_d hm hw))
  exact h.on_others hw hn

end MixedSystem

section

variable {X Y Z D E F : M F₃} {P Q L R : Lines F₃}
    {p q r x y z u v w : V F₃} {i j k l : Axis}

abbrev orth (θ : V F₃) := normal (F₃ ∙ θ)

theorem mem_orth : z ∈ orth x ↔ x ⬝ᵥ z = 0 := by
  constructor
  · intro hm
    rw [dotProduct_comm]
    exact normal_mem.mp hm _ (mem_span_singleton_self _)
  intro he
  apply normal_mem.mpr
  intro u hu
  obtain ⟨a,rfl⟩ := mem_span_singleton.mp hu
  rw [dotProduct_smul,dotProduct_comm,he,smul_zero]

theorem line_orth (hx : x ⬝ᵥ w = 1) (hz : z ∈ F₃ ∙ w) (he : x ⬝ᵥ z = 0) : z = 0 := by
  obtain ⟨t,rfl⟩ := mem_span_singleton.mp hz
  rw [dotProduct_smul,hx,smul_eq_mul,mul_one] at he
  rw [he,zero_smul]

theorem strip_shape (he : X ∈ strip x y w)
    (hx : x ⬝ᵥ v = 0) (hy : y ⬝ᵥ v = 1) (hu : x ⬝ᵥ u = 1)
    (hz : X *ᵥ v = 0) : X = dy (X *ᵥ u) x := by
  obtain ⟨z,t,rfl⟩ := strip_mem.mp he
  rw [add_mulVec,smul_mulVec,dy_project,dy_project,hx,hy,zero_smul,one_smul,zero_add] at hz
  rw [show t • dy w y = dy (t • w) y from (smul_vecMulVec _ _ _).symm,hz]
  simp only [dy,zero_vecMulVec,add_zero,vecMulVec_mulVec,op_smul_eq_smul,hu,one_smul]

namespace armEquation

variable {T : V F₃ → M F₃} {E : EndM} {d θ : V F₃} {a : F₃}
    (h : armEquation T E x w d θ a)
include h

theorem supported (hz : z ∈ orth θ) : T z ∈ byCols (orth θ) := by
  obtain ⟨e,he,h₀,_⟩ := h z
  have hh := mem_orth.mp hz
  rw [he,hh,zero_smul,add_zero]
  exact add_mem (smul_mem _ _ (dy_cols hz x)) (dy_cols (mem_orth.mpr (h₀ hh)) w)

theorem image {H : Family F₃} (hm : ∀ z, T z ∈ H) (hd : finrank F₃ H ≤ 2)
    (hx : x ⬝ᵥ q = 1) (hw : w ⬝ᵥ q = 0)
    (hn : θ ≠ 0) (ha : a ≠ 0) :
    finrank F₃ H = 2 ∧ H ≤ byCols (orth θ) := by
  let G := H ⊓ byCols (orth θ)
  have he : orth θ ≤ G.map (evalColumn q) := by
    intro z hz
    apply (smul_mem_iff _ ha).mp
    exact ⟨_,⟨hm z,h.supported hz⟩,h.on_ker hx hw (mem_orth.mp hz)⟩
  have hh := finrank_mono he
  rw [show finrank F₃ (orth θ) = 2 from normal_two hn] at hh
  have := dim_map (evalColumn q) G
  have ht := finrank_mono (show G ≤ H from inf_le_left)
  have hG := Submodule.eq_of_le_of_finrank_le (show G ≤ H from inf_le_left) (by omega)
  exact ⟨by omega,hG.ge.trans inf_le_right⟩

end armEquation

end

namespace MixedSystem

variable (h : MixedSystem) {m n o i j k : Axis} {X Y Z : M F₃} {w z t : V F₃}

structure Plane (h : MixedSystem) (m : Axis) (ξ : V F₃) : Prop where
  small : h.Small m
  one : ξ ⬝ᵥ h.d = 1
  rank : finrank F₃ (h.H m) = 2
  projection : h.H m ≤ byCols (orth ξ)

theorem plane_left (hm : h.Small m) (he : h.φ m 1 ≠ 0) : h.Plane m h.θ := by
  obtain ⟨hr,hp⟩ := (h.arm1 m).image (h.mem m 1) ((h.dim m).trans hm.1.le) h.xu h.yu
    h.left_active he
  exact ⟨hm,h.left_one,hr,hp⟩

theorem plane_right (hm : h.Small m) (he : h.φ m 2 ≠ 0) : h.Plane m h.ψ := by
  obtain ⟨hr,hp⟩ := (h.arm2 m).image (h.mem m 2) ((h.dim m).trans hm.1.le)
    h.normal_x h.normal_y h.right_active he
  exact ⟨hm,h.right_one,hr,hp⟩

theorem plane (hm : h.Small m) : ∃ ξ, h.Plane m ξ := by
  rcases h.row_nz m hm.2 with he|he
  · exact ⟨_,h.plane_left hm he⟩
  exact ⟨_,h.plane_right hm he⟩

section

variable {ξ η : V F₃}

theorem projected (hm : h.Plane m ξ) (he : X ∈ h.H m) (q : V F₃) :
    ξ ⬝ᵥ X *ᵥ q = 0 := by
  apply mem_orth.mp
  exact cPart_le.mpr (hm.projection he) ⟨q,rfl⟩

theorem in_strip (hm : h.Plane m ξ) (he : X ∈ h.H m)
    (ht : X ∈ strip h.x h.y h.d) : X = dy (X *ᵥ h.u) h.x :=
  strip_shape ht h.xv h.yv h.xu
    (line_orth hm.one (strip_projection ht h.xv h.yv) (h.projected hm he _))

def R (m : Axis) : V F₃ →ₗ[F₃] V F₃ where
  toFun z := h.D m (dy z h.x) *ᵥ h.u
  map_add' z w := by simp only [dy,add_vecMulVec,map_add,add_mulVec]
  map_smul' t z := by simp only [dy,smul_vecMulVec,map_smul,smul_mulVec,RingHom.id_apply]

theorem kept (hm : h.Small m) (z : V F₃) : h.D m (dy z h.x) ∈ h.H m := by
  have he := h.mem m 0 z
  rwa [h.main,hm.2,zero_smul,zero_sub,neg_mem_iff] at he

theorem R_orth (hm : h.Plane m ξ) (z : V F₃) : ξ ⬝ᵥ h.R m z = 0 :=
  h.projected hm (h.kept hm.small z) h.u

theorem restrict (hm : h.Small m) (z : V F₃) : h.D m (dy z h.x) = dy (h.R m z) h.x := by
  obtain ⟨ξ,he⟩ := h.plane hm
  exact h.in_strip he (h.kept hm z) (h.preserve m _ (strip_base z))

theorem R_comm (hm : h.Small m) (hn : h.Small n) (z : V F₃) :
    h.R m (h.R n z) = h.R n (h.R m z) := by
  change h.D m (dy (h.R n z) h.x) *ᵥ h.u = h.D n (dy (h.R m z) h.x) *ᵥ h.u
  rw [← h.restrict hm,← h.restrict hn,h.comm]

theorem on_main (hm : h.Small m) (z : V F₃) : h.T m 0 z = -dy (h.R m z) h.x := by
  rw [h.main,hm.2,zero_smul,zero_sub,h.restrict hm]

theorem on_side (hm : h.Small m) :
    h.D m (dy h.d h.y) = h.amp m • (dy h.d h.y + dy h.t h.x) - dy (h.R m h.t) h.x := by
  have he := h.eigen m
  rw [map_add,h.restrict hm] at he
  exact eq_sub_of_add_eq he

theorem on_u (hm : h.Small m) :
    h.D m (dy h.d h.y) *ᵥ h.u = h.amp m • h.t - h.R m h.t := by
  rw [h.on_side hm,sub_mulVec,smul_mulVec,add_mulVec,dy_project,dy_project,dy_project,
    h.xu,h.yu,one_smul,one_smul,zero_smul,zero_add]

theorem on_v (hm : h.Small m) :
    h.D m (dy h.d h.y) *ᵥ h.v = h.amp m • h.d := by
  rw [h.on_side hm,sub_mulVec,smul_mulVec,add_mulVec,dy_project,dy_project,dy_project,
    h.xv,h.yv,one_smul,zero_smul,zero_smul,add_zero,sub_zero]

theorem on_sum (hm : h.Small m) :
    h.D m (dy h.d (h.x+h.y)) *ᵥ (h.u-h.v) =
      h.amp m • (h.t - h.d) + (h.R m h.d - h.R m h.t) := by
  rw [show dy h.d (h.x+h.y) = dy h.d h.x + dy h.d h.y from vecMulVec_add _ _ _,
    map_add,h.restrict hm,add_mulVec,dy_project,h.normal_x,one_smul,
    mulVec_sub,h.on_u hm,h.on_v hm,smul_sub]
  abel

theorem projected_left (hm : h.Small m) (z : V F₃) :
    h.T m 1 z *ᵥ h.u =
      h.φ m 1 • z + (h.θ ⬝ᵥ z) • (h.amp m • h.t - h.R m h.t) := by
  rw [(h.arm1 m).project h.xu h.yu,h.on_u hm]

theorem projected_right (hm : h.Small m) (z : V F₃) :
    h.T m 2 z *ᵥ (h.u-h.v) =
      h.φ m 2 • z + (h.ψ ⬝ᵥ z) • (h.amp m • (h.t - h.d) + (h.R m h.d - h.R m h.t)) := by
  rw [(h.arm2 m).project h.normal_x h.normal_y,h.on_sum hm]

theorem left_value (hm : h.Plane m ξ) : h.φ m 1 = -(h.amp m * (ξ ⬝ᵥ h.t)) := by
  have he := h.projected hm (h.mem m 1 h.d) h.u
  rw [h.projected_left hm.small,h.left_one,one_smul,dotProduct_add,dotProduct_smul,
    hm.one,smul_eq_mul,mul_one,dotProduct_sub,dotProduct_smul,smul_eq_mul,
    h.R_orth hm,sub_zero] at he
  exact eq_neg_of_add_eq_zero_left he

theorem right_value (hm : h.Plane m ξ) : h.φ m 2 = -(h.amp m * (ξ ⬝ᵥ h.t - 1)) := by
  have he := h.projected hm (h.mem m 2 h.d) (h.u-h.v)
  rw [h.projected_right hm.small,h.right_one,one_smul,dotProduct_add,dotProduct_smul,
    hm.one,smul_eq_mul,mul_one,dotProduct_add,dotProduct_smul,smul_eq_mul,
    dotProduct_sub,hm.one,dotProduct_sub,h.R_orth hm,h.R_orth hm,sub_zero,add_zero] at he
  exact eq_neg_of_add_eq_zero_left he

theorem amp_one (hm : h.Small m) : h.amp m = 1 := by
  obtain ⟨ξ,he⟩ := h.plane hm
  refine (h.norm m).resolve_left ?_
  intro hn
  rcases h.row_nz m hm.2 with hl|hr
  · exact hl (by rw [h.left_value he,hn,zero_mul,neg_zero])
  exact hr (by rw [h.right_value he,hn,zero_mul,neg_zero])

theorem different (hm : h.Plane m ξ) (hn : h.Plane n ξ) : m = n := by
  apply h.free.injective
  funext i
  fin_cases i
  · exact hm.small.2.trans hn.small.2.symm
  · change h.φ m 1 = h.φ n 1
    rw [h.left_value hm,h.left_value hn,h.amp_one hm.small,h.amp_one hn.small]
  change h.φ m 2 = h.φ n 2
  rw [h.right_value hm,h.right_value hn,h.amp_one hm.small,h.amp_one hn.small]

end

structure Split (h : MixedSystem) (o m n : Axis) : Prop where
  sep : Sep o m n
  primary : h.φ o 0 ≠ 0
  first : h.Plane m h.θ
  second : h.Plane n h.ψ
  at_θ : h.θ ⬝ᵥ h.t = 1
  at_ψ : h.ψ ⬝ᵥ h.t = 0

theorem form (hs : Sep o m n) (ho : h.φ o 0 ≠ 0) (hm : h.φ m 1 ≠ 0) : h.Split o m n := by
  have h₁ := h.others ho hs.ij.symm
  have h₂ := h.others ho hs.ik.symm
  have hθ := h.plane_left h₁ hm
  have h₃ : h.φ n 1 = 0 := by
    by_contra he
    exact hs.jk (h.different hθ (h.plane_left h₂ he))
  have hn := (h.row_nz n h₂.2).resolve_left (not_ne_iff.mpr h₃)
  have hψ := h.plane_right h₂ hn
  have h₄ : h.φ m 2 = 0 := by
    by_contra he
    exact hs.jk (h.different (h.plane_right h₁ he) hψ)
  rw [h.right_value hθ,h.amp_one h₁,one_mul,neg_eq_zero,sub_eq_zero] at h₄
  rw [h.left_value hψ,h.amp_one h₂,one_mul,neg_eq_zero] at h₃
  exact ⟨hs,ho,hθ,hψ,h₄,h₃⟩

theorem split (h : MixedSystem) : ∃ o m n, h.Split o m n := by
  obtain ⟨o,ho⟩ := h.φ_lead 0
  obtain ⟨m,n,hs⟩ := Sep.exists o
  have h₁ := h.others ho hs.ij.symm
  have h₂ := h.others ho hs.ik.symm
  by_cases hm : h.φ m 1 ≠ 0
  · exact ⟨_,_,_,h.form hs ho hm⟩
  have he := (h.row_nz m h₁.2).resolve_left hm
  have hn : h.φ n 1 ≠ 0 := by
    rcases h.row_nz n h₂.2 with he'|he'
    · exact he'
    exact False.elim (hs.jk (h.different (h.plane_right h₁ he) (h.plane_right h₂ he')))
  exact ⟨_,_,_,h.form hs.last ho hn⟩

end MixedSystem

namespace MixedSystem.Split

variable {h : MixedSystem} {o m n i j k : Axis} {X Y Z : M F₃} {w z t : V F₃}
    (s : h.Split o m n)
include s

theorem left : h.φ m 1 = -1 := by
  rw [h.left_value s.first,h.amp_one s.first.small,s.at_θ,one_mul]

theorem right : h.φ m 2 = 0 := by
  rw [h.right_value s.first,h.amp_one s.first.small,s.at_θ,sub_self,mul_zero,neg_zero]

theorem left' : h.φ n 1 = 0 := by
  rw [h.left_value s.second,h.amp_one s.second.small,s.at_ψ,mul_zero,neg_zero]

theorem right' : h.φ n 2 = 1 := by
  rw [h.right_value s.second,h.amp_one s.second.small,s.at_ψ,one_mul,zero_sub,neg_neg]

theorem comm (z : V F₃) : h.R n (h.R m z) = h.R m (h.R n z) :=
  h.R_comm s.second.small s.first.small z

end MixedSystem.Split

namespace MixedSystem

variable (h : MixedSystem) {m n o i j k : Axis} {X Y Z : M F₃} {w z t : V F₃}

def diff (m : Axis) := h.t - h.R m h.t

theorem value_left (hm : h.Small m) (z : V F₃) : h.T m 1 z *ᵥ h.u =
    h.φ m 1 • z + (h.θ ⬝ᵥ z) • h.diff m := by
  rw [h.projected_left hm,h.amp_one hm,one_smul,diff]

theorem value_right (hm : h.Small m) (z : V F₃) : h.T m 2 z *ᵥ (h.u-h.v) =
    h.φ m 2 • z + (h.ψ ⬝ᵥ z) • (h.diff m + (h.R m h.d - h.d)) := by
  rw [h.projected_right hm,h.amp_one hm,one_smul,diff]
  congr 2
  abel

theorem value_main (hm : h.Small m) (z : V F₃) : h.T m 0 z *ᵥ h.u = -h.R m z := by
  rw [h.on_main hm,neg_mulVec,dy_project,h.xu,one_smul]

theorem from_main (hm : h.Small m) (he : h.T m 0 z = 0) : h.R m z = 0 := by
  have ht := h.value_main hm z
  rwa [he,zero_mulVec,eq_comm,neg_eq_zero] at ht

end MixedSystem

namespace MixedSystem.Split

variable {h : MixedSystem} {o m n i j k : Axis} {X Y Z : M F₃} {w z t : V F₃}
    (s : h.Split o m n)
include s

theorem killed_left (ht : h.T m 1 z = 0) : z = (h.θ ⬝ᵥ z) • h.diff m := by
  have he := h.value_left s.first.small z
  rw [ht,zero_mulVec,s.left,neg_smul,one_smul,eq_comm,neg_add_eq_zero] at he
  exact he

theorem killed_right (ht : h.T n 1 z = 0) (hn : h.θ ⬝ᵥ z ≠ 0) : h.R n h.t = h.t := by
  have he := h.value_left s.second.small z
  rw [ht,zero_mulVec,s.left',zero_smul,zero_add,eq_comm,smul_eq_zero_iff_right hn,
    diff,sub_eq_zero] at he
  exact he.symm

theorem clear (hz : z ≠ 0) (hm : ∀ i, h.T m i z = 0) (hn : ∀ i, h.T n i z = 0) : False := by
  have he := s.killed_left (hm 1)
  have ht : h.θ ⬝ᵥ z ≠ 0 := by
    intro ht
    rw [ht,zero_smul] at he
    exact hz he
  have hu := s.killed_right (hn 1) ht
  have hf : h.R n (h.diff m) = h.diff m := by
    rw [diff,map_sub,s.comm,hu]
  apply hz
  calc
    _ = h.R n z := by rw [he,map_smul,hf]
    _ = _ := h.from_main s.second.small (hn 0)

theorem width : h.b o = 2 := by
  refine (h.size o).resolve_right (fun hb => ?_)
  exact s.clear (h.nz o) (h.kill o m hb s.sep.ij.symm) (h.kill o n hb s.sep.ik.symm)

theorem move : h.D o (dy h.d h.x) = h.φ o 0 • dy h.d h.y :=
  h.move (h.zero_on_d s.primary s.width).1

end MixedSystem.Split

namespace MixedSystem

variable (h : MixedSystem) {m n o i j k : Axis} {X Y Z : M F₃} {w z t : V F₃}

theorem unchanged (hm : h.Small m) (he : X ∈ strip h.x h.y h.d) :
    h.D m X *ᵥ h.v = X *ᵥ h.v := by
  obtain ⟨z,t,rfl⟩ := strip_mem.mp he
  rw [map_add,map_smul,h.restrict hm,add_mulVec,add_mulVec,smul_mulVec,smul_mulVec,
    h.on_v hm,h.amp_one hm,one_smul,dy_project,dy_project,dy_project,h.xv,h.yv,
    zero_smul,zero_smul,one_smul]

def through (o : Axis) (z : V F₃) := h.D o (dy z h.x) *ᵥ h.v

theorem through_smul (o : Axis) (a : F₃) (z : V F₃) :
    h.through o (a • z) = a • h.through o z := by
  simp only [through,dy,smul_vecMulVec,map_smul,smul_mulVec]

theorem through_R (hm : h.Small m) (o : Axis) (z : V F₃) :
    h.through o (h.R m z) = h.through o z := by
  rw [through,through,← h.restrict hm,h.comm,h.unchanged hm (h.preserve o _ (strip_base z))]

theorem same_multiple (hm : h.Small m) (hn : h.through o w ≠ 0) (he : h.R m w ∈ F₃ ∙ w) :
    h.R m w = w := by
  obtain ⟨t,ht⟩ := mem_span_singleton.mp he
  have hc := congrArg (h.through o) ht
  rw [h.through_R hm,h.through_smul] at hc
  have hv : t = 1 := smul_left_injective F₃ hn (hc.trans (one_smul F₃ _).symm)
  rw [← ht,hv,one_smul]

end MixedSystem

namespace MixedSystem.Split

variable {h : MixedSystem} {o m n i j k : Axis} {X Y Z : M F₃} {w z t : V F₃}
    (s : h.Split o m n)
include s

theorem pass : h.through o h.d ≠ 0 := by
  rw [through,s.move,smul_mulVec,dy_project,h.yv,one_smul]
  exact smul_ne_zero s.primary h.dnz

theorem span (hw : w ≠ 0) (hθ : h.θ ⬝ᵥ w = 0) (hψ : h.ψ ⬝ᵥ w = 0) (z : V F₃) :
    ∃ a : F₃, z = (h.θ ⬝ᵥ z) • h.t + (h.ψ ⬝ᵥ z) • (h.d-h.t) + a • w := by
  have hf (a b c : F₃) : h.θ ⬝ᵥ (a • h.t + b • (h.d-h.t) + c • w) = a := by
    simp only [dotProduct_add,dotProduct_sub,dotProduct_smul,s.at_θ,h.left_one,hθ,
      smul_eq_mul,mul_one,sub_self,mul_zero,add_zero]
  have hg (a b c : F₃) : h.ψ ⬝ᵥ (a • h.t + b • (h.d-h.t) + c • w) = b := by
    simp only [dotProduct_add,dotProduct_sub,dotProduct_smul,s.at_ψ,h.right_one,hψ,
      smul_eq_mul,mul_one,sub_zero,mul_zero,add_zero,zero_add]
  have hi : ∀ a b c : F₃, a • h.t + b • (h.d-h.t) + c • w = 0 →
      a = 0 ∧ b = 0 ∧ c = 0 := by
    intro a b c he
    have hu := hf a b c
    have hv := hg a b c
    rw [he,dotProduct_zero] at hu hv
    rw [← hu,← hv,zero_smul,zero_smul,zero_add,zero_add,smul_eq_zero_iff_left hw] at he
    exact ⟨hu.symm,hv.symm,he⟩
  obtain ⟨a,b,c,he⟩ := span_three hi z
  exact ⟨c,by rw [he,hf,hg]⟩

end MixedSystem.Split

namespace MixedSystem

variable (h : MixedSystem) {m n o i j k : Axis} {X Y Z : M F₃} {w z t : V F₃}

structure Fixed (h : MixedSystem) (o m n : Axis) (w : V F₃) : Prop extends h.Split o m n where
  nz : w ≠ 0
  ker1 : h.θ ⬝ᵥ w = 0
  ker2 : h.ψ ⬝ᵥ w = 0
  fix1 : h.R m w = w
  fix2 : h.R n w = w

theorem fixed (h : MixedSystem) : ∃ o m n w, h.Fixed o m n w := by
  obtain ⟨o,m,n,s⟩ := h.split
  let w := h.R m (h.R n h.d)
  have hn : h.through o w ≠ 0 := by
    unfold w
    rw [h.through_R s.first.small,h.through_R s.second.small]
    exact s.pass
  have h₁ : h.θ ⬝ᵥ w = 0 := h.R_orth s.first _
  have h₂ : h.ψ ⬝ᵥ w = 0 := by unfold w;rw [← s.comm,h.R_orth s.second]
  have hw : w ≠ 0 := by
    intro hz
    apply hn
    rw [hz,through,dy,zero_vecMulVec,map_zero,zero_mulVec]
  have line (z) (ha : h.θ ⬝ᵥ z = 0) (hb : h.ψ ⬝ᵥ z = 0) : z ∈ F₃ ∙ w := by
    obtain ⟨a,he⟩ := s.span hw h₁ h₂ z
    rw [ha,hb,zero_smul,zero_smul,zero_add,zero_add] at he
    exact mem_span_singleton.mpr ⟨a,he.symm⟩
  have hi : h.R m w ∈ F₃ ∙ w ∧ h.R n w ∈ F₃ ∙ w := by
    refine ⟨line _ (h.R_orth s.first _) ?_,line _ ?_ (h.R_orth s.second _)⟩
    · unfold w
      rw [← s.comm,← s.comm,h.R_orth s.second]
    unfold w
    rw [s.comm,h.R_orth s.first]
  exact ⟨o,m,n,w,s,hw,h₁,h₂,h.same_multiple s.first.small hn hi.1,
    h.same_multiple s.second.small hn hi.2⟩

end MixedSystem

section

variable {X Y Z D E F : M F₃} {P Q L R : Lines F₃}
    {p q r x y z u v w : V F₃} {i j k l : Axis}

theorem dy_distinct (hx : x ≠ 0) (hw : Apart F₃ w t) :
    Apart F₃ (dy w x) (dy t x) := by
  refine ⟨dy_ne hw.1 hx,?_⟩
  intro he
  obtain ⟨a,ha⟩ := mem_span_singleton.mp he
  have ht := cPart_le.mpr (show dy t x ∈ byCols (F₃ ∙ w) by
    rw [← ha]
    exact smul_mem _ _ (dy_cols (mem_span_singleton_self _) _))
  rw [cPart_dy hx] at ht
  exact hw.2 ((span_singleton_le_iff_mem _ _).mp ht)

theorem line_capacity {H : Family F₃} (hx : x ≠ 0) (hd : finrank F₃ H = 2)
    (hw : Apart F₃ w t) (h₁ : dy w x ∈ H) (h₂ : dy t x ∈ H) :
    H ≤ byRows (F₃ ∙ x) := by
  have he := (dy_distinct hx hw).dim
  have hh := Submodule.eq_of_le_of_finrank_eq (sup_le ((span_singleton_le_iff_mem _ _).mpr h₁)
    ((span_singleton_le_iff_mem _ _).mpr h₂)) (he.trans hd.symm)
  rw [← hh]
  exact sup_le ((span_singleton_le_iff_mem _ _).mpr (dy_rows (mem_span_singleton_self _) _))
    ((span_singleton_le_iff_mem _ _).mpr (dy_rows (mem_span_singleton_self _) _))

theorem apart_test (hw : w ≠ 0) (hv : v ⬝ᵥ w = 0) (ht : v ⬝ᵥ t ≠ 0) : Apart F₃ w t := by
  refine ⟨hw,?_⟩
  intro he
  obtain ⟨a,rfl⟩ := mem_span_singleton.mp he
  exact ht (by rw [dotProduct_smul,hv,smul_zero])

end

namespace MixedSystem

variable (h : MixedSystem) {m n o i j k : Axis} {X Y Z : M F₃} {w z t : V F₃}

theorem R_mem (hm : h.Small m) (z : V F₃) : dy (h.R m z) h.x ∈ h.H m := by
  rw [← h.restrict hm]
  exact h.kept hm z

theorem t_mem (hm : h.Small m) : dy (h.φ m 1 • h.d + h.t) h.x ∈ h.H m := by
  obtain ⟨ξ,he⟩ := h.plane hm
  have hu := h.mem m 1 h.d
  have ht := h.in_strip he hu (h.inside_left m)
  rw [h.value_left hm,h.left_one,one_smul,diff,← add_sub_assoc] at ht
  rw [ht] at hu
  have hv := add_mem hu (h.R_mem hm h.t)
  simp only [dy,sub_vecMulVec,sub_add_cancel] at hv
  exact hv

end MixedSystem

namespace MixedSystem.Fixed

variable {h : MixedSystem} {o m n i j k : Axis} {X Y Z : M F₃} {w z t : V F₃}
    (s : h.Fixed o m n w)
include s

theorem left_lines : h.H m ≤ byRows (F₃ ∙ h.x) := by
  refine line_capacity h.apart.1 s.first.rank
    (apart_test s.nz s.ker2 (t := h.φ m 1 • h.d + h.t) ?_) ?_ (h.t_mem s.first.small)
  rotate_left
  · rw [← s.fix1]
    exact h.R_mem s.first.small w
  rw [dotProduct_add,dotProduct_smul,s.left,s.at_ψ,h.right_one,smul_eq_mul,mul_one,add_zero]
  exact neg_ne_zero.mpr one_ne_zero

theorem right_lines : h.H n ≤ byRows (F₃ ∙ h.x) := by
  refine line_capacity h.apart.1 s.second.rank
    (apart_test s.nz s.ker1 (t := h.φ n 1 • h.d + h.t) ?_) ?_ (h.t_mem s.second.small)
  rotate_left
  · rw [← s.fix2]
    exact h.R_mem s.second.small w
  rw [dotProduct_add,dotProduct_smul,s.left',s.at_θ,zero_smul,zero_add]
  exact one_ne_zero

theorem left_eval (z : V F₃) (i : Axis) : h.T m i z = dy (h.T m i z *ᵥ h.u) h.x := by
  obtain ⟨t,ht⟩ := mem_rows_ray.mp (s.left_lines (h.mem m i z))
  rw [ht,dy_project,h.xu,one_smul]

theorem difference (hf : h.R i w = w) (z : V F₃) :
    z - h.R i z = (h.θ ⬝ᵥ z) • h.diff i - (h.ψ ⬝ᵥ z) • (h.diff i + (h.R i h.d - h.d)) := by
  obtain ⟨k,he⟩ := s.span s.nz s.ker1 s.ker2 z
  have hh := congrArg (h.R i) he
  rw [map_add,map_add,map_smul,map_smul,map_sub,map_smul,hf] at hh
  rw [hh]
  nth_rw 1 [he]
  simp only [diff,smul_add,smul_sub]
  abel

theorem combination (hm : h.Small i) (hf : h.R i w = w) (hs : h.φ i 2 - h.φ i 1 = 1)
    (z : V F₃) :
    h.T i 0 z *ᵥ h.u - h.T i 1 z *ᵥ h.u + h.T i 2 z *ᵥ (h.u-h.v) = 0 := by
  have he := s.difference hf z
  have ht : h.φ i 2 • z - h.φ i 1 • z = z := by rw [← sub_smul,hs,one_smul]
  rw [h.value_main hm,h.value_left hm,h.value_right hm]
  calc
    _ = (h.φ i 2 • z - h.φ i 1 • z) - h.R i z -
        ((h.θ ⬝ᵥ z) • h.diff i - (h.ψ ⬝ᵥ z) • (h.diff i + (h.R i h.d - h.d))) := by abel
    _ = _ := by rw [ht,he,sub_self]

theorem relation (hm : h.Small i) (hf : h.R i w = w) (hs : h.φ i 2 - h.φ i 1 = 1)
    (hl : h.H i ≤ byRows (F₃ ∙ h.x)) : commonRelation (h.T i) := by
  intro z
  have hh (j : Axis) {q : V F₃} (hq : h.x ⬝ᵥ q = 1) :
      h.T i j z = dy (h.T i j z *ᵥ q) h.x := by
    obtain ⟨a,ha⟩ := mem_rows_ray.mp (hl (h.mem i j z))
    rw [ha,dy_project,hq,one_smul]
  have he := congrArg (fun y => dy y h.x) (s.combination hm hf hs z)
  simp only [dy,add_vecMulVec,sub_vecMulVec,zero_vecMulVec] at he
  rw [hh 0 h.xu,hh 1 h.xu,hh 2 h.normal_x]
  exact he

theorem kill_other (i : Axis) : h.T n i (h.z m) = 0 :=
  h.shared m n s.sep.jk s.first.small.1 s.first.rank s.second.small.1 s.second.rank
    (s.relation s.first.small s.fix1 (by rw [s.right,s.left,sub_neg_eq_add,zero_add]) s.left_lines)
    (s.relation s.second.small s.fix2 (by rw [s.right',s.left',sub_zero]) s.right_lines) i

end MixedSystem.Fixed

section

variable {X Y Z D E F : M F₃} {P Q L R : Lines F₃}
    {p q r x y z u v w : V F₃} {i j k l : Axis}

theorem ker_plane {E : Module.End F₃ (V F₃)} (hd : finrank F₃ P ≤ 2)
    (hw : w ∈ P) (he : E w ≠ 0) : finrank F₃ (P ⊓ E.ker : Lines F₃) ≤ 1 := by
  have ht : P ⊓ E.ker < P :=
    lt_of_le_not_ge inf_le_left (fun hl => he (hl hw).2)
  have := finrank_lt_finrank_of_lt ht
  omega

theorem ker_small {E : Module.End F₃ (V F₃)} (hd : 2 ≤ finrank F₃ E.range) :
    finrank F₃ E.ker ≤ 1 := by
  have he := E.finrank_range_add_finrank_ker
  rw [dimV] at he
  omega

end

namespace MixedSystem.Fixed

variable {h : MixedSystem} {o m n i j k : Axis} {X Y Z : M F₃} {w z t : V F₃}
    (s : h.Fixed o m n w)
include s

theorem other_zero : h.R n (h.z m) = 0 := h.from_main s.second.small (s.kill_other 0)

theorem low (he : h.θ ⬝ᵥ h.z m = 0) : h.R m (h.z m) ∈ F₃ ∙ h.z m := by
  have hz : h.z m ∈ (orth h.θ ⊓ (h.R n).ker : Lines F₃) :=
    ⟨mem_orth.mpr he,s.other_zero⟩
  have ht := ker_plane (normal_two h.left_active).le (mem_orth.mpr s.ker1)
    (show h.R n w ≠ 0 by rw [s.fix2];exact s.nz)
  rw [← line_of_mem hz (h.nz _) ht]
  exact ⟨mem_orth.mpr (h.R_orth s.first _),by change h.R n (h.R m (h.z m)) = 0;rw [s.comm,s.other_zero,map_zero]⟩

theorem high (he : h.θ ⬝ᵥ h.z m ≠ 0) : h.R m (h.z m) = 0 := by
  have hh := s.killed_right (s.kill_other 1) he
  have hd : 2 ≤ finrank F₃ (h.R n).range := by
    refine at_least_two (show w ∈ (h.R n).range from ⟨_,s.fix2⟩)
      (show h.t ∈ (h.R n).range from ⟨_,hh⟩) s.nz ?_
    intro r hr
    exact (apart_test s.nz s.ker1 (show h.θ ⬝ᵥ h.t ≠ 0 by rw [s.at_θ];exact one_ne_zero)).2
      (mem_span_singleton.mpr ⟨_,hr.symm⟩)
  have ht : h.R m (h.z m) ∈ (h.R n).ker := by
    rw [LinearMap.mem_ker,s.comm,s.other_zero,map_zero]
  rw [line_of_mem (show h.z m ∈ (h.R n).ker from s.other_zero) (h.nz _) (ker_small hd)] at ht
  obtain ⟨r,hr⟩ := mem_span_singleton.mp ht
  have h₀ := h.R_orth s.first (h.z m)
  rw [← hr,dotProduct_smul,smul_eq_zero_iff_left he] at h₀
  rw [← hr,h₀,zero_smul]

theorem cost (h₀ : h.T m 0 (h.z m) ∈ F₃ ∙ X) (h₁ : h.T m 1 (h.z m) ∈ F₃ ∙ X) : False := by
  have hc := s.relation s.first.small s.fix1 (by rw [s.right,s.left,sub_neg_eq_add,zero_add])
    s.left_lines (h.z m)
  have he : h.T m 2 (h.z m) ∈ F₃ ∙ X := by
    rw [eq_neg_of_add_eq_zero_right hc]
    exact neg_mem (sub_mem h₀ h₁)
  have hh : ∀ i, h.T m i (h.z m) ∈ F₃ ∙ X := by
    intro i
    fin_cases i
    · exact h₀
    · exact h₁
    exact he
  have ht := h.large m s.first.small.1 s.first.rank _ hh
  have hd := finrank_span_le_card (R := F₃) ({X} : Set (M F₃))
  simp only [Set.toFinset_singleton,card_singleton] at hd
  omega

theorem impossible : False := by
  by_cases he : h.θ ⬝ᵥ h.z m = 0
  · apply s.cost (X := dy (h.z m) h.x)
    · obtain ⟨r,hr⟩ := mem_span_singleton.mp (s.low he)
      rw [h.on_main s.first.small,← hr,dy,dy,smul_vecMulVec]
      exact neg_mem (smul_mem _ _ (mem_span_singleton_self _))
    rw [s.left_eval _ 1,h.value_left s.first.small,s.left,he,zero_smul,add_zero,dy,dy,smul_vecMulVec]
    exact smul_mem _ _ (mem_span_singleton_self _)
  apply s.cost (X := h.T m 1 (h.z m)) _ (mem_span_singleton_self _)
  rw [h.on_main s.first.small,s.high he,dy,zero_vecMulVec,neg_zero]
  exact zero_mem _

end MixedSystem.Fixed

variable {I : Type} [Fintype I] {a b c : I → M F₃} {X Y Z D E F : M F₃}
    {S T H G : Family F₃} {P Q L R : Lines F₃} {p q r x y z u v w : V F₃}
    {s t d e f : Set I} {i j k l : I}

theorem MixedSystem.impossible (h : MixedSystem) : False := by
  obtain ⟨o,m,n,w,hs⟩ := h.fixed
  exact hs.impossible

theorem Wall.no_wide (h : Wall a b c s P)
    (hw : WideBlock a b c sᶜ (normal P) (perp (hull c s))) : False := by
  obtain ⟨p,r,x,y,u,v,hc⟩ := h.chart hw
  obtain ⟨d,hd⟩ := hc.deck
  obtain ⟨μ,ν,θ,ψ,hm⟩ := hd.arms
  obtain ⟨H⟩ := hm.system
  exact H.impossible

theorem Wall.narrow (h : Wall a b c s P) :
    ∃ Q, NarrowBlock c a b sᶜ Q (normal P) (perp (hull c s)) :=
  h.either.resolve_left h.no_wide

structure Pivot (a b c : I → M F₃) (s : Set I) (P Q : Lines F₃)
    (κ η : V F₃) (o : I) (τ : I → F₃) : Prop extends Wall a b c s P where
  core : NarrowBlock c a b sᶜ Q (normal P) (perp (hull c s))
  norm : normal Q = F₃ ∙ κ
  knz : κ ≠ 0
  eta : η ≠ 0
  pivot : o ∈ sᶜ
  unit : τ o = 1
  scalar : ∀ i ∈ sᶜ, κ ᵥ* b i = τ i • η

theorem col_zero (hn : normal Q = F₃ ∙ r) : r ᵥ* X = 0 ↔ X ∈ byCols Q := by
  constructor
  · intro h
    rw [← normal_normal Q,hn]
    refine mem_cols.mpr fun i v hv => ?_
    obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp hv
    rw [dotProduct_smul,dotProduct_comm]
    change t • (r ᵥ* X) i = 0
    simp [h]
  · intro h
    have hr : r ∈ normal Q := hn.symm ▸ Submodule.mem_span_singleton_self r
    exact funext fun i => hr _ (mem_cols.mp h i)

namespace Wall

variable (h : Wall a b c s P)
include h

theorem core_hull (hc : NarrowBlock c a b sᶜ Q (normal P) (perp (hull c s))) :
    byCols Q ≤ hull b sᶜ := by
  have hh := left_min.mpr (hc.sub.trans inf_le_left)
  have hk := rect_upper h.plane (leftDirs (perp (hull c s)))
  have hv : turn (perp (hull c s)) ≤ rectangle (normal P)
      (leftDirs (perp (hull c s))) :=
    le_inf (flip_subset h.row_block) (by rw [← turn_cols];exact flip_subset (left_min.mp le_rfl))
  have hd := (finrank_mono hv).trans hk
  rw [turn_dim,h.triple] at hd
  change 3 ≤ 2 * finrank F₃ (leftDirs (perp (hull c s))) at hd
  rw [← Submodule.eq_of_le_of_finrank_le hh (by rw [hc.cols];omega)]
  exact h.interior.left_dirs

theorem choose_pivot : ∃ Q κ η o τ, Pivot a b c s P Q κ η o τ := by
  obtain ⟨Q,hc⟩ := h.narrow
  obtain ⟨κ,hk,hk₀⟩ := nonzero_of_dim (A := normal Q) (by rw [normal_line hc.cols];decide)
  have hK := line_of_mem hk hk₀ (normal_line hc.cols).le
  obtain ⟨o,ho,hb⟩ : ∃ o ∈ sᶜ, b o ∉ byCols Q := by
    by_contra! hh
    have hd : width b sᶜ ≤ finrank F₃ (byCols Q) := finrank_mono (hull_le.mpr hh)
    rw [hc.wide,cols_dim,hc.cols] at hd
    omega
  have hn := mt (col_zero hK).mp hb
  have he : byCols Q ⊔ F₃ ∙ b o = hull b sᶜ := by
    apply Submodule.eq_of_le_of_finrank_eq
    · exact sup_le (h.core_hull hc) (Submodule.span_le.mpr <| Set.singleton_subset_iff.mpr (mem_hull b ho))
    rw [Submodule.finrank_sup_span_singleton hb,cols_dim,hc.cols]
    exact hc.wide.symm
  have he' : ∀ i, ∃ t : F₃, i ∈ sᶜ → κ ᵥ* b i = t • (κ ᵥ* b o) := by
    intro i
    by_cases hi : i ∈ sᶜ
    · obtain ⟨A,hA,B,hB,hAB⟩ := Submodule.mem_sup.mp (he.ge (mem_hull b hi))
      obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp hB
      exact ⟨t,fun _ => by rw [← hAB,vecMul_add,vecMul_smul,(col_zero hK).mpr hA,zero_add]⟩
    exact ⟨0,fun h => False.elim (hi h)⟩
  choose τ hτ using he'
  refine ⟨Q,κ,_,o,τ,h,hc,hK,hk₀,hn,ho,?_,hτ⟩
  exact smul_left_injective F₃ hn ((hτ o ho).symm.trans (one_smul _ _).symm)

end Wall

theorem extent_sum :
    extent a b c s X Y =
      ∑ i ∈ s.toFinset, (trace (c i * X) * trace (b i * Y)) • a i := rfl

theorem extent_pair (h : Formula a b c) (s : Set I) (X Y : M F₃) :
    extent a b c s X Y + extent a b c sᶜ X Y = Y * X := by
  have he := (h.cycle.cycle.gives (X := X) (Set.subset_univ _)).right Y
  rw [extent_sum,extent_sum,he,← Finset.sum_union]
  · congr 1
    ext i
    simp
  simp [Finset.disjoint_left]

theorem gives_extent (he : ∀ Y, extent a b c s X Y = Y * X) : Gives c a b s X := by
  intro Y Z
  rw [trace_mul_cycle,← he,extent_sum,Finset.sum_mul,trace_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.smul_mul,trace_smul,smul_eq_mul,mul_right_comm]

def remains (a b c : I → M F₃) (s : Set I) (X : M F₃) : M F₃ →ₗ[F₃] M F₃ :=
  LinearMap.mulRight F₃ X - extent a b c s X

theorem remains_apply : remains a b c s X Y = Y * X - extent a b c s X Y := rfl

theorem gives_remains : Gives c a b s X ↔ ∀ Y, remains a b c s X Y = 0 := by
  refine ⟨fun h Y => sub_eq_zero.mpr (h.right Y),fun h => gives_extent fun Y => ?_⟩
  exact (sub_eq_zero.mp (h Y)).symm

theorem remains_add (X Z : M F₃) : remains a b c s (X+Z) Y =
    remains a b c s X Y + remains a b c s Z Y := by
  simp only [remains_apply,extent_sum,mul_add,trace_add,add_mul,add_smul,sum_add_distrib]
  abel

theorem remains_smul (t : F₃) : remains a b c s (t • X) Y = t • remains a b c s X Y := by
  simp only [remains_apply,extent_sum,Matrix.mul_smul,trace_smul,smul_sub,smul_sum,
    smul_mul_assoc,smul_assoc]

def condense (a c : I → M F₃) (s : Set I) (τ : I → F₃) (X : M F₃) :=
  ∑ i ∈ s.toFinset, (trace (c i * X) * τ i) • a i

def trimmed (b : I → M F₃) (τ : I → F₃) (o i : I) := b i - τ i • b o

namespace Pivot

variable {κ η : V F₃} {o : I} {τ : I → F₃}
    (h : Pivot a b c s P Q κ η o τ)
include h

theorem beta : κ ᵥ* b o = η := by rw [h.scalar o h.pivot,h.unit,one_smul]

theorem erase : trimmed b τ o o = 0 := by rw [trimmed,h.unit,one_smul,sub_self]

theorem nine : (sᶜ \ {o}).ncard = 9 := by rw [Set.ncard_sdiff_singleton_of_mem h.pivot,h.ten]

theorem remove :
    extent a (trimmed b τ o) c (sᶜ \ {o}) X Y =
      extent a b c sᶜ X Y - trace (b o * Y) • condense a c sᶜ τ X := by
  calc
    _ = extent a (trimmed b τ o) c sᶜ X Y := by
      apply Finset.sum_subset
      · intro i hi
        simp at hi ⊢
        exact hi.1
      intro i hi hn
      obtain rfl : i = o := by
        simp at hi hn
        exact hn hi
      simp [h.erase]
    _ = _ := by
      rw [extent_sum,extent_sum,condense,smul_sum,←Finset.sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [trimmed,Matrix.sub_mul,Matrix.smul_mul,trace_sub,trace_smul,smul_eq_mul,
        mul_sub,sub_smul,smul_smul]
      ring_nf

theorem residual :
    remains a (trimmed b τ o) c (sᶜ \ {o}) X Y =
      extent a b c s X Y + trace (b o * Y) • condense a c sᶜ τ X := by
  rw [remains_apply,h.remove,← extent_pair h.formula s X Y]
  abel

theorem external (X : M F₃) (z : V F₃) :
    probe a b c s X κ z + (η ⬝ᵥ z) • condense a c sᶜ τ X = dy z (κ ᵥ* X) := by
  rw [← probe_pair h.formula s,probe_sum,probe_sum,condense,smul_sum]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  rw [h.scalar i (by simpa using hi),smul_dotProduct,smul_eq_mul,smul_smul]
  ring_nf

theorem projected (hx : X ∈ perp (hull c s)) : κ ᵥ* X = 0 :=
  (col_zero h.norm).mpr (h.core.sub hx).1

theorem relation (hx : X ∈ perp (hull c s)) : condense a c sᶜ τ X = 0 := by
  obtain ⟨z,hz⟩ := dual_vector h.eta
  have he := h.external X z
  rwa [probe_zero (fun i hi => Or.inl (mem_perp_hull.mp hx i hi)),
    zero_add,hz,one_smul,h.projected hx,dy,vecMulVec_zero] at he

theorem retained_opt : Computes c a (trimmed b τ o) (sᶜ \ {o}) (perp (hull c s)) := by
  intro X hx
  refine gives_remains.mpr fun Y => ?_
  rw [h.residual,h.relation hx,smul_zero,add_zero,extent_sum]
  apply Finset.sum_eq_zero
  intro i hi
  rw [mem_perp_hull.mp hx i (by simpa using hi),zero_mul,zero_smul]

theorem ambient (hx : X ∈ byCols Q) :
    condense a c sᶜ τ X ∈ (extent a b c s X).range := by
  obtain ⟨z,hz⟩ := dual_vector h.eta
  have he := h.external X z
  rw [hz,one_smul,(col_zero h.norm).mpr hx,dy,vecMulVec_zero] at he
  refine ⟨-dy z κ,?_⟩
  rw [map_neg]
  exact neg_eq_iff_add_eq_zero.mpr he

theorem contained (hx : X ∈ byCols Q) :
    (remains a (trimmed b τ o) c (sᶜ \ {o}) X).range ≤ (extent a b c s X).range := by
  rintro _ ⟨Y,rfl⟩
  rw [h.residual]
  exact add_mem (LinearMap.mem_range_self _ _) (smul_mem _ _ (h.ambient hx))

end Pivot

theorem separator_one (hx : X ∉ S) : ∃ Z ∈ perp S, trace (Z * X) = 1 := by
  obtain ⟨Z,hZ,hz⟩ := separator hx
  refine ⟨(trace (X * Z))⁻¹ • Z,smul_mem _ _ hZ,?_⟩
  rw [Matrix.smul_mul,trace_smul,trace_mul_comm Z X,smul_eq_mul,inv_mul_cancel₀ hz]

theorem remains_pair (Z : M F₃) :
    trace (Z * remains a b c s X Y) =
      trace ((X*Z - ∑ i ∈ s.toFinset, (trace (c i * X) * trace (Z * a i)) • b i) * Y) := by
  rw [remains_apply,extent_sum,Matrix.mul_sub,trace_sub,← Matrix.mul_assoc,
    ← trace_mul_cycle,←trace_mul_cycle,Matrix.sub_mul,trace_sub,Finset.sum_mul,Finset.mul_sum,
    trace_sum,trace_sum]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_smul,Matrix.smul_mul,trace_smul,trace_smul,smul_eq_mul,smul_eq_mul,mul_right_comm]

theorem remains_one (hd : finrank F₃ (remains a b c s X).range ≤ 1) :
    ∃ B D : M F₃, ∀ Y, remains a b c s X Y = trace (D * Y) • B := by
  by_cases hn : finrank F₃ (remains a b c s X).range = 0
  · refine ⟨0,0,fun Y => ?_⟩
    rw [smul_zero]
    exact Submodule.mem_bot F₃ |>.mp ((Submodule.finrank_eq_zero.mp hn).le
      (LinearMap.mem_range_self _ Y))
  obtain ⟨B,hB,hb⟩ := nonzero_of_dim (Nat.pos_of_ne_zero hn)
  have he : F₃ ∙ B = (remains a b c s X).range := by
    refine Submodule.eq_of_le_of_finrank_le
      (Submodule.span_le.mpr <| Set.singleton_subset_iff.mpr hB) ?_
    rwa [finrank_span_singleton hb]
  obtain ⟨Z,_,hz⟩ := separator_one (S := ⊥) (X := B) (by simpa using hb)
  refine ⟨B,X*Z - ∑ i ∈ s.toFinset, (trace (c i * X) * trace (Z * a i)) • b i,fun Y => ?_⟩
  obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp (he.ge (LinearMap.mem_range_self _ Y))
  rw [← remains_pair,←hr,Matrix.mul_smul,trace_smul,hz,smul_eq_mul,mul_one]

theorem remains_insert (hi : i ∉ s) (A B C : M F₃) :
    remains (Function.update a i A) (Function.update b i B)
      (Function.update c i C) (insert i s) X Y =
      remains a b c s X Y - (trace (C * X) * trace (B * Y)) • A := by
  rw [remains_apply,remains_apply,extent_sum,extent_sum]
  have hs : ∀ ht : Fintype ↑(insert i s : Set I), @Set.toFinset I (insert i s) ht = insert i s.toFinset := by intro;ext;simp
  erw [hs,Finset.sum_insert (by simpa using hi),Function.update_self,Function.update_self,
    Function.update_self,sub_sub,add_comm]
  congr 2
  refine sum_congr rfl fun j hj => ?_
  have hn : j ≠ i := fun e => hi (e ▸ Set.mem_toFinset.mp hj)
  rw [Function.update_of_ne hn,Function.update_of_ne hn,Function.update_of_ne hn]

theorem append_one (hc : Computes c a b s S) (hx : X ∉ S) (hi : i ∉ s)
    (hd : finrank F₃ (remains a b c s X).range ≤ 1) :
    ∃ a' b' c' : I → M F₃, Computes c' a' b' (insert i s) (S ⊔ F₃ ∙ X) := by
  obtain ⟨B,D,he⟩ := remains_one hd
  obtain ⟨C,hC,hc'⟩ := separator_one hx
  refine ⟨Function.update a i B,Function.update b i D,Function.update c i C,?_⟩
  intro Z hz
  obtain ⟨U,hU,V,hV,rfl⟩ := Submodule.mem_sup.mp hz
  obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp hV
  refine gives_remains.mpr fun Y => ?_
  rw [remains_insert hi,remains_add,remains_smul,gives_remains.mp (hc hU) Y,
    zero_add,he,Matrix.mul_add,trace_add,mem_perp.mp hC _ hU,zero_add,Matrix.mul_smul,trace_smul,
    hc',smul_eq_mul,mul_one,smul_smul,sub_self]

namespace Pivot

variable {κ η : V F₃} {o : I} {τ : I → F₃}
    (h : Pivot a b c s P Q κ η o τ)
include h

theorem square_complete (hx : X ∈ rectangle Q (normal P)) (hh : X ∉ perp (hull c s)) :
    perp (hull c s) ⊔ F₃ ∙ X = rectangle Q (normal P) := by
  apply Submodule.eq_of_le_of_finrank_eq
  · exact sup_le h.core.sub (Submodule.span_le.mpr <| Set.singleton_subset_iff.mpr hx)
  rw [Submodule.finrank_sup_span_singleton hh,h.triple,rect_dim h.core.cols,h.plane]

theorem missing_lb (hx : X ∈ rectangle Q (normal P)) (hh : X ∉ perp (hull c s)) :
    2 ≤ finrank F₃ (remains a (trimmed b τ o) c (sᶜ \ {o}) X).range := by
  by_contra! hd
  have ho : o ∉ sᶜ \ {o} := by simp
  obtain ⟨_,_,_,hc⟩ := append_one h.retained_opt hh ho (show _ ≤ 1 by omega)
  rw [h.square_complete hx hh] at hc
  have hv := square_lb I h.core.cols h.plane hc
  rw [Set.ncard_insert_of_notMem ho,h.nine] at hv
  omega

end Pivot

open Border

/-- A section of width two with nonzero restriction. -/
structure Ordinary (a b c : I → M F₃) (s : Set I) (P Q : Lines F₃)
    (κ η : V F₃) (o : I) (τ : I → F₃) (i : I) (X : M F₃) : Prop
    extends Pivot a b c s P Q κ η o τ where
  site : SectionAt a b c s P i X
  pair : width b (part a P i) = 2
  nonzero : κ ᵥ* X ≠ 0

/-- A section of width two with zero restriction. -/
structure Missing (a b c : I → M F₃) (s : Set I) (P Q : Lines F₃)
    (κ η : V F₃) (o : I) (τ : I → F₃) (i : I) (X : M F₃) : Prop
    extends Pivot a b c s P Q κ η o τ where
  site : SectionAt a b c s P i X
  pair : width b (part a P i) = 2
  vanish : κ ᵥ* X = 0

theorem dy_project' (z x y : V F₃) : z ᵥ* dy x y = (z ⬝ᵥ x) • y := vecMul_vecMulVec _ _ _

theorem dot_at_line : z ∈ normal (F₃ ∙ x) ↔ x ⬝ᵥ z = 0 := by
  constructor
  · intro h
    rw [dotProduct_comm]
    exact h _ (Submodule.mem_span_singleton_self x)
  · intro h a ha
    obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp ha
    rw [dotProduct_smul,dotProduct_comm,h,smul_zero]

end

end Lemmata.MatmulRank23.Ternary.Cp
