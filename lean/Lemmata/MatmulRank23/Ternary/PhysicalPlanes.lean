module

public import Lemmata.MatmulRank23.Ternary.PhysicalSpaces2

/-!
# Plane sections, conics and triangles
-/

@[expose] public section

namespace Lemmata.MatmulRank23.Ternary

open Matrix Module Submodule Finset
open scoped Classical

noncomputable section

variable {I : Type} [Fintype I] {a b c : I → M F₃} {X Y Z : M F₃}
    {S T : Family F₃} {P Q L : Lines F₃} {p x z q y u v r : V F₃}
    {s t w : Set I} {i j k l e : I}

/-- Three tests with three-dimensional long support, computed within
ten positions. The short labels themselves respect the short plane. -/
structure WideBlock (a b c : I → M F₃) (s : Set I) (P : Lines F₃)
    (S : Family F₃) : Prop where
  formula : Formula a b c
  count : Fintype.card I ≤ 22
  plane : finrank F₃ P = 2
  short : hull a s ≤ byRows P
  dim : finrank F₃ S = 3
  long : finrank F₃ (leftDirs S) = 3
  scope : active c S ⊆ s
  size : s.ncard ≤ 10

/-- Indices on the long side which can be deleted without rank loss. -/
def wideCore (b : I → M F₃) (s : Set I) := {i ∈ s | width b (s \ {i}) = 9}

namespace WideBlock

theorem computes (h : WideBlock a b c s P S) : Computes c a b s S :=
  h.formula.cycle.cycle.computes h.scope

theorem full (h : WideBlock a b c s P S) : width b s = 9 := by
  have he := h.computes.left_dim
  rw [h.long] at he
  exact le_antisymm (width_le_dim _ _) he

theorem ordinary (h : WideBlock a b c s P S) (hx : X ∈ S) (hi : i ∈ seen c X)
    (hi' : i ∉ wideCore b s) : a i ∈ byRows (rPart X) := by
  have his : i ∈ s := h.scope ⟨_,hx,hi⟩
  have hb : b i ∉ hull b (s \ {i}) := by
    intro hm
    have hu : hull b s ≤ hull b (s \ {i}) := hull_le.mpr fun j hj => by
      by_cases hj' : j = i
      · rwa [hj']
      exact mem_hull _ ⟨hj,hj'⟩
    exact hi' ⟨his,le_antisymm (width_le_dim _ _) (h.full.ge.trans (finrank_mono hu))⟩
  obtain ⟨Y,hY,hy⟩ := separator hb
  have he := (h.computes hx).right Y
  rw [Finset.sum_eq_single_of_mem i (Set.mem_toFinset.mpr his)] at he
  · have hm : Y * X ∈ byRows (rPart X) := by rw [← image_right]; exact ⟨Y,rfl⟩
    rw [he] at hm
    exact (smul_mem_iff _ (mul_ne_zero hi hy)).mp hm
  intro j hj hji
  rw [mem_perp_hull.mp hY j ⟨Set.mem_toFinset.mp hj,hji⟩,mul_zero,zero_smul]

theorem pair_dual (h : WideBlock a b c s P S) (hi : i ∈ wideCore b s)
    (hj : j ∈ s) (hij : i ≠ j) :
    ∃ D : M F₃, D ≠ 0 ∧ ∃ t : F₃, ∀ X ∈ S,
      D * X = trace (c j * X) • a j + (t * trace (c i * X)) • a i := by
  have he := delete_size hi.1
  have := h.size
  obtain ⟨D,hD⟩ := matrix_reads hi.2 (by omega) (Pi.single ⟨j,hj,hij.symm⟩ 1)
  have hd : trace (b j * D) = 1 :=
    (congrFun hD ⟨j,hj,hij.symm⟩).trans (Pi.single_eq_same _ _)
  refine ⟨D,?_,trace (b i * D),fun X hX => ?_⟩
  · rintro rfl;simp at hd
  rw [(h.computes hX).right,
    ← Finset.add_sum_erase _ _ (Set.mem_toFinset.mpr hi.1),
    Finset.sum_eq_single_of_mem j (Finset.mem_erase.mpr ⟨hij.symm,Set.mem_toFinset.mpr hj⟩)]
  · rw [hd,mul_one,add_comm,mul_comm]
  intro k hk hkj
  obtain ⟨hki,hks⟩ := Finset.mem_erase.mp hk
  have hh : trace (b k * D) = 0 := (congrFun hD ⟨k,Set.mem_toFinset.mp hks,hki⟩).trans
    (Pi.single_eq_of_ne (fun he => hkj (congrArg Subtype.val he)) _)
  rw [hh,mul_zero,zero_smul]

theorem dyad_overflow (h : WideBlock a b c s P S) (hx : X ∈ S)
    (hr : X.rank = 1) (hw : 5 ≤ wt c X) (hi : i ∈ wideCore b s) :
    i ∈ seen c X ∧ a i ∉ byRows (rPart X) := by
  by_contra hn
  have ha : hull a (seen c X) ≤ byRows (rPart X) := by
    refine hull_le.mpr fun j hj => ?_
    by_cases hij : i = j
    · subst j;exact Classical.byContradiction (fun he => hn ⟨hj,he⟩)
    obtain ⟨D,_,t,hd⟩ := h.pair_dual hi (h.scope ⟨_,hx,hj⟩) hij
    have hm : D * X ∈ byRows (rPart X) := by rw [← image_right];exact ⟨D,rfl⟩
    rw [hd _ hx] at hm
    have hv : (t * trace (c i * X)) • a i ∈ byRows (rPart X) := by
      by_cases he : trace (c i * X) = 0
      · rw [he,mul_zero,zero_smul];exact zero_mem _
      exact smul_mem _ _ (Classical.byContradiction (fun h => hn ⟨he,h⟩))
    exact (smul_mem_iff _ hj).mp ((Submodule.add_mem_iff_left _ hv).mp hm)
  have := h.formula.ruling_capacity h.count ((rPart_dim _).trans hr) ha
  have := ncard_parts (seen c X)
  have := h.count
  unfold wt at hw;omega

theorem one_core (h : WideBlock a b c s P S) (hx : X ∈ S)
    (hr : X.rank = 1) (hw : 5 ≤ wt c X) : (wideCore b s).Nonempty := by
  by_contra hn
  have ha : hull a (seen c X) ≤ byRows (rPart X) :=
    hull_le.mpr fun i hi => h.ordinary hx hi (fun he => hn ⟨i,he⟩)
  have := h.formula.ruling_capacity h.count ((rPart_dim _).trans hr) ha
  have := ncard_parts (seen c X)
  have := h.count
  unfold wt at hw;omega

theorem two_core (h : WideBlock a b c s P S) (hx : X ∈ S)
    (hr : X.rank = 1) (hw : 5 ≤ wt c X) : 2 ≤ (wideCore b s).ncard := by
  obtain ⟨i,hi⟩ := h.one_core hx hr hw
  by_contra! hn
  have h₀ : b i = 0 := by
    obtain ⟨hxi,hai⟩ := h.dyad_overflow hx hr hw hi
    obtain ⟨Y,hy,hyi⟩ := separator hai
    have hz : X * Y = 0 := perp_cols_mul
      (by rw [perp_cols,normal_normal];exact rPart_le.mp le_rfl) (by rwa [perp_rows] at hy)
    have he := (h.computes hx).out Y
    rw [hz,Finset.sum_eq_single_of_mem i (Set.mem_toFinset.mpr hi.1)] at he
    · exact (smul_eq_zero.mp he.symm).resolve_left (mul_ne_zero hxi hyi)
    intro j _ hji
    by_cases hj : trace (c j * X) = 0
    · rw [hj,zero_mul,zero_smul]
    have hm := h.ordinary hx hj (fun he => hji
      ((Set.ncard_le_one (s := wideCore b s)).mp (by omega) j he i hi))
    rw [mem_perp'.mp hy _ hm,mul_zero,zero_smul]
  have hf := h.formula.erase_zero h₀
  have ha : hull (fun k => if k = i then 0 else a k) (seen c X) ≤ byRows (rPart X) := by
    refine hull_le.mpr fun j hj => ?_
    by_cases hji : j = i
    · rw [ite_eq_left hji];exact zero_mem _
    rw [ite_eq_right hji]
    exact h.ordinary hx hj (fun he => hji
      ((Set.ncard_le_one (s := wideCore b s)).mp (by omega) j he i hi))
  have := hf.ruling_capacity h.count ((rPart_dim _).trans hr) ha
  have := ncard_parts (seen c X)
  have := h.count
  unfold wt at hw;omega

end WideBlock

omit [Fintype I] in
theorem different_rulings (hx : X.rank = 1) (hy : Y.rank = 1)
    (hne : rPart X ≠ rPart Y) (hz : Z ∈ byRows (rPart X)) (hz' : Z ∈ byRows (rPart Y)) :
    Z = 0 := by
  by_contra hn
  have he (W : M F₃) (hr : W.rank = 1) (hm : Z ∈ byRows (rPart W)) :
      rPart Z = rPart W := by
    refine Submodule.eq_of_le_of_finrank_eq (rPart_le.mpr hm) ?_
    have hl := finrank_mono (rPart_le.mpr hm)
    rw [rPart_dim,rPart_dim,hr] at hl ⊢
    have := rank_nonzero hn
    omega
  exact hne ((he X hx hz).symm.trans (he Y hy hz'))

namespace WideBlock

theorem long_faithful (h : WideBlock a b c s P S) {D : M F₃}
    (hd : ∀ X ∈ S, D * X = 0) : D = 0 := by
  have he : leftDirs S ≤ D.mulVecLin.ker := by
    refine left_min.mpr fun X hx => ?_
    exact cPart_le.mp (columns_killed.mp (hd X hx))
  have hl := h.long.ge.trans (finrank_mono he)
  have := D.mulVecLin.finrank_range_add_finrank_ker
  rw [dimV] at this
  by_contra hn
  have hr := rank_nonzero hn
  change 0 < finrank F₃ D.mulVecLin.range at hr
  omega

theorem pair_proportional (h : WideBlock a b c s P S) (hx : X ∈ S) (hr : X.rank = 1)
    (hw : 5 ≤ wt c X) (hy : Y ∈ S) (hr' : Y.rank = 1) (hw' : 5 ≤ wt c Y)
    (hne : rPart X ≠ rPart Y) (hi : i ∈ wideCore b s) (hj : j ∈ wideCore b s)
    (hij : i ≠ j) (hij' : trace (c j * X) / trace (c i * X) =
      trace (c j * Y) / trace (c i * Y)) :
    ∃ D : M F₃, D ≠ 0 ∧ ∀ Z ∈ S, D * Z ∈ F₃ ∙ a j := by
  obtain ⟨D,hD,t,hd⟩ := h.pair_dual hi hj.1 hij
  have hxi := (h.dyad_overflow hx hr hw hi).1
  have hyi := (h.dyad_overflow hy hr' hw' hi).1
  have hmem (W : M F₃) (hW : W ∈ S) (hiW : i ∈ seen c W) :
      (trace (c j * W) / trace (c i * W)) • a j + t • a i ∈ byRows (rPart W) := by
    apply (smul_mem_iff _ hiW).mp
    rw [smul_add,smul_smul,smul_smul,mul_div_cancel₀ _ hiW,
      mul_comm (trace (c i * W)),← hd _ hW,← image_right]
    exact ⟨D,rfl⟩
  have hm := different_rulings hr hr' hne (hmem X hx hxi) (by rw [hij'];exact hmem Y hy hyi)
  have hv := eq_neg_of_add_eq_zero_right hm
  refine ⟨D,hD,fun Z hz => ?_⟩
  rw [hd _ hz,mul_comm,← smul_smul,hv]
  exact add_mem (smul_mem _ _ (mem_span_singleton_self _))
    (smul_mem _ _ (neg_mem (smul_mem _ _ (mem_span_singleton_self _))))

theorem dyad_faithful (h : WideBlock a b c s P S) {D : M F₃}
    (hd : ∀ X ∈ S, X.rank = 1 → D * X = 0) : D = 0 := by
  obtain ⟨X,Y,Z,hx,hy,hz,he⟩ :=
    h.computes.dyadic_triple h.size h.full h.plane h.short h.dim
  have hh : S ≤ (LinearMap.mulLeft F₃ D).ker := by
    have hu : F₃ ∙ X ⊔ F₃ ∙ Y ⊔ F₃ ∙ Z ≤ S := he.ge
    rw [he]
    refine sup_le (sup_le ((span_singleton_le_iff_mem _ _).mpr (hd X ?_ hx))
      ((span_singleton_le_iff_mem _ _).mpr (hd Y ?_ hy)))
      ((span_singleton_le_iff_mem _ _).mpr (hd Z ?_ hz))
    · exact (span_singleton_le_iff_mem _ _).mp (le_sup_left.trans (le_sup_left.trans hu))
    · exact (span_singleton_le_iff_mem _ _).mp (le_sup_right.trans (le_sup_left.trans hu))
    exact (span_singleton_le_iff_mem _ _).mp (le_sup_right.trans hu)
  exact h.long_faithful (fun _ hx => hh hx)

theorem ratio_injective (h : WideBlock a b c s P S)
    (hw : ∀ Z ∈ S, Z.rank = 1 → 5 ≤ wt c Z)
    (hx : X ∈ S) (hr : X.rank = 1) (hy : Y ∈ S) (hr' : Y.rank = 1)
    (hne : rPart X ≠ rPart Y) (hi : i ∈ wideCore b s) (hj : j ∈ wideCore b s)
    (hij : i ≠ j) : trace (c j * X) / trace (c i * X) ≠
      trace (c j * Y) / trace (c i * Y) := by
  intro he
  obtain ⟨D,hD,hd⟩ := h.pair_proportional hx hr (hw _ hx hr) hy hr' (hw _ hy hr')
    hne hi hj hij he
  apply hD;refine h.dyad_faithful fun Z hz hZ => ?_
  obtain ⟨r,hr⟩ := mem_span_singleton.mp (hd Z hz)
  by_cases h₀ : r = 0
  · rw [← hr,h₀,zero_smul]
  apply False.elim
  apply (h.dyad_overflow hz hZ (hw _ hz hZ) hj).2
  apply (smul_mem_iff _ h₀).mp
  rw [hr,← image_right];exact ⟨D,rfl⟩

theorem two_ratios (h : WideBlock a b c s P S)
    (hw : ∀ Z ∈ S, Z.rank = 1 → 5 ≤ wt c Z)
    (hx : X ∈ S) (hr : X.rank = 1) (hy : Y ∈ S) (hr' : Y.rank = 1)
    (hne : rPart X ≠ rPart Y) : (wideCore b s).ncard ≤ 2 := by
  let f := fun i : I => trace (c i * X) / trace (c i * Y)
  let t : Set F₃ := {x | x ≠ 0}
  have ht : t.ncard = 2 := by
    rw [← Set.fintypeCard_eq_ncard]; decide
  rw [← ht]
  apply Set.ncard_le_ncard_of_injOn f
  · exact fun i hi => div_ne_zero (h.dyad_overflow hx hr (hw _ hx hr) hi).1
      (h.dyad_overflow hy hr' (hw _ hy hr') hi).1
  intro i hi j hj he
  by_contra hij
  apply h.ratio_injective hw hx hr hy hr' hne hi hj hij
  rw [div_eq_div_iff (h.dyad_overflow hx hr (hw _ hx hr) hi).1
    (h.dyad_overflow hy hr' (hw _ hy hr') hi).1]
  rw [mul_comm _ (trace (c i * X))]
  exact ((div_eq_div_iff (h.dyad_overflow hy hr' (hw _ hy hr') hi).1
    (h.dyad_overflow hy hr' (hw _ hy hr') hj).1).mp he).symm

theorem two_lines (h : WideBlock a b c s P S) :
    ∃ X ∈ S, ∃ Y ∈ S, X.rank = 1 ∧ Y.rank = 1 ∧ rPart X ≠ rPart Y := by
  obtain ⟨X,Y,Z,hx,hy,hz,he⟩ :=
    h.computes.dyadic_triple h.size h.full h.plane h.short h.dim
  have hu : F₃ ∙ X ⊔ F₃ ∙ Y ⊔ F₃ ∙ Z ≤ S := he.ge
  have hX := (span_singleton_le_iff_mem _ _).mp (le_sup_left.trans (le_sup_left.trans hu))
  by_cases hxy : rPart X = rPart Y
  · by_cases hxz : rPart X = rPart Z
    · have hl : S ≤ byRows (rPart X) := by
        rw [he]
        exact sup_le (sup_le ((span_singleton_le_iff_mem _ _).mpr (rPart_le.mp le_rfl))
          ((span_singleton_le_iff_mem _ _).mpr (rPart_le.mp hxy.ge)))
          ((span_singleton_le_iff_mem _ _).mpr (rPart_le.mp hxz.ge))
      have he := Submodule.eq_of_le_of_finrank_eq hl (by rw [h.dim,rows_dim,rPart_dim,hx])
      have hh := h.formula.cycle.cycle.ruling_support' h.count ((rPart_dim _).trans hx)
        ((active_mono _ he.ge).trans h.scope)
      have := h.size;omega
    exact ⟨X,hX,Z,(span_singleton_le_iff_mem _ _).mp (le_sup_right.trans hu),hx,hz,hxz⟩
  exact ⟨X,hX,Y,(span_singleton_le_iff_mem _ _).mp
    (le_sup_right.trans (le_sup_left.trans hu)),hx,hy,hxy⟩

theorem distinct_dyads (h : WideBlock a b c s P S)
    (hc : (wideCore b s).ncard ≤ 2)
    (hx : X ∈ S) (hr : X.rank = 1) (hy : Y ∈ S) (hxy : Apart F₃ X Y) :
    rPart X ≠ rPart Y := by
  intro he
  let T := F₃ ∙ X ⊔ F₃ ∙ Y
  have ht : T ≤ S := sup_le ((span_singleton_le_iff_mem _ _).mpr hx)
    ((span_singleton_le_iff_mem _ _).mpr hy)
  have hl : T ≤ byRows (rPart X) :=
    sup_le ((span_singleton_le_iff_mem _ _).mpr (rPart_le.mp le_rfl))
      ((span_singleton_le_iff_mem _ _).mpr (rPart_le.mp he.ge))
  have hh := h.formula.cycle.cycle.pencil_seven h.count ((rPart_dim _).trans hr)
    hl hxy.dim.ge (.refl _)
  let t := active c T \ wideCore b s
  have ha : hull a t ≤ byRows (rPart X) := by
    refine hull_le.mpr ?_
    rintro i ⟨⟨U,hu,hui⟩,hi⟩
    exact rows_sub (rPart_le.mpr (hl hu)) (h.ordinary (ht hu) hui hi)
  have := h.formula.ruling_capacity h.count ((rPart_dim _).trans hr) ha
  have := ncard_parts t
  have := h.count
  have hs : (active c T).ncard ≤ t.ncard + (wideCore b s).ncard := by
    have hu : active c T ⊆ t ∪ wideCore b s := by
      intro i hi; by_cases h : i ∈ wideCore b s
      · exact Or.inr h
      exact Or.inl ⟨hi,h⟩
    exact (Set.ncard_mono hu).trans (Set.ncard_union_le _ _)
  change 7 ≤ (active c T).ncard at hh
  omega

end WideBlock

private theorem three_ratios (x y z : F₃) :
    x ≠ 0 → y ≠ 0 → z ≠ 0 → x ≠ y → x ≠ z → y ≠ z → False := by
  revert x y z;decide

/-- At full width a dyad has weight at most four. Each heavy dyad
reads every position on the one long relation. The ratios at any
two such positions distinguish the short lines of the dyads. -/
theorem WideBlock.light (h : WideBlock a b c s P S) :
    ∃ Z ∈ S, Z.rank = 1 ∧ wt c Z ≤ 4 := by
  by_contra! hw
  change ∀ Z ∈ S, Z.rank = 1 → 5 ≤ wt c Z at hw
  obtain ⟨X,hx,Y,hy,hr,hr',hne⟩ := h.two_lines
  have hc := h.two_ratios hw hx hr hy hr' hne
  have hx0 : X ≠ 0 := by rintro rfl;simp at hr
  have hy0 : Y ≠ 0 := by rintro rfl;simp at hr'
  have ha : Apart F₃ X Y := by
    refine ⟨hx0,fun h => hy0 (different_rulings hr hr' hne ?_ (rPart_le.mp le_rfl))⟩
    exact (span_singleton_le_iff_mem _ _).mpr (rPart_le.mp le_rfl) h
  have ht := sup_le ((span_singleton_le_iff_mem _ _).mpr hx)
    ((span_singleton_le_iff_mem _ _).mpr hy)
  obtain ⟨Z,hz,hz',hr''⟩ := h.computes.projected_dyad h.size h.full h.plane
    h.short h.dim ht ha.dim
  have hxz := h.distinct_dyads hc hx hr hz ⟨hx0,fun he =>
    hz' ((show F₃ ∙ X ≤ F₃ ∙ X ⊔ F₃ ∙ Y from le_sup_left) he)⟩
  have hyz := h.distinct_dyads hc hy hr' hz ⟨hy0,fun he =>
    hz' ((show F₃ ∙ Y ≤ F₃ ∙ X ⊔ F₃ ∙ Y from le_sup_right) he)⟩
  obtain ⟨i,hi,j,hj,hij⟩ := (Set.one_lt_ncard (s := wideCore b s)).mp (h.two_core hx hr (hw _ hx hr))
  exact three_ratios _ _ _
    (div_ne_zero (h.dyad_overflow hx hr (hw _ hx hr) hj).1
      (h.dyad_overflow hx hr (hw _ hx hr) hi).1)
    (div_ne_zero (h.dyad_overflow hy hr' (hw _ hy hr') hj).1
      (h.dyad_overflow hy hr' (hw _ hy hr') hi).1)
    (div_ne_zero (h.dyad_overflow hz hr'' (hw _ hz hr'') hj).1
      (h.dyad_overflow hz hr'' (hw _ hz hr'') hi).1)
    (h.ratio_injective hw hx hr hy hr' hne hi hj hij)
    (h.ratio_injective hw hx hr hz hr'' hxz hi hj hij)
    (h.ratio_injective hw hy hr' hz hr'' hyz hi hj hij)

namespace TightRay

abbrev group (a : I → M F₃) (P : Lines F₃) (i : I) := cell a (byCols P) i

end TightRay

/-- Data of a ruling in the first slot and its support. The size of that
support will vary with the argument. -/
structure RulingFrame (a b c : I → M F₃) (s : Set I) (P : Lines F₃) : Prop where
  formula : Formula a b c
  line : finrank F₃ P = 1
  scope : active a (byCols P) = s

namespace RulingFrame

open TightRay

theorem plane (h : RulingFrame a b c s P) : finrank F₃ (normal P) = 2 := plane_normal h.line

theorem physical (h : RulingFrame a b c s P) : hull a sᶜ ≤ byRows (normal P) := by
  rw [← perp_cols]
  exact hull_le.mpr fun _ hi => inactive.mp fun he => hi (h.scope.le he)

theorem exterior (h : RulingFrame a b c s P) : Computes a b c s (byCols P) :=
  h.formula.computes h.scope.le

theorem common (h : RulingFrame a b c s P) : byCols P ≤ hull c s :=
  (h.exterior.ruling_width h.line).1

theorem full (h : RulingFrame a b c s P) : width b s = 9 := (h.exterior.ruling_width h.line).2.1

theorem block (h : RulingFrame a b c s P) : perp (hull c s) ≤ byRows (normal P) :=
  perp_hull_le_rows h.common

theorem interior (h : RulingFrame a b c s P) : Computes c a b sᶜ (perp (hull c s)) :=
  h.formula.cycle.cycle.opposite_computes s

theorem sub (h : RulingFrame a b c s P) (i : I) : group a P i ⊆ s := cell_sub_active.trans h.scope.le

theorem rest (h : RulingFrame a b c s P) (i : I) :
    active a (cut a (byCols P) i) = s \ group a P i := by
  have ht := active_mono a (cut_le (a := a) (S := byCols P) (i := i))
  rw [← h.scope,group,cell,Set.sdiff_sdiff_cancel_left ht]

theorem cut_dim (h : RulingFrame a b c s P) (hi : i ∈ s) :
    finrank F₃ (cut a (byCols P) i) = 2 := by
  have := dim_cut a (byCols P) (h.scope.ge hi)
  rw [cols_dim,h.line] at this
  unfold cut;omega

theorem column (h : RulingFrame a b c s P) (hi : i ∈ s) (hp : p ∈ P) (hp0 : p ≠ 0) :
    a i *ᵥ p ≠ 0 ∧
    perp (hull b (s \ group a P i)) ≤ byCols (F₃ ∙ (a i *ᵥ p)) := by
  let L : Lines F₃ := F₃ ∙ (a i *ᵥ p)
  have he : F₃ ∙ p = P := Submodule.eq_of_le_of_finrank_eq
    ((span_singleton_le_iff_mem _ _).mpr hp) ((finrank_span_singleton hp0).trans h.line.symm)
  refine ⟨fun h0 => hidden_line h0 (by rw [he,h.scope];exact hi),?_⟩
  have hr : byRows (normal L) ≤ hull b (s \ group a P i) := by
    refine rows_le_iff.mpr fun r hr v => ?_
    have ht : dy p r ∈ cut a (byCols P) i := by
      refine ⟨dy_cols hp _,?_⟩
      change trace (a i * dy p r) = 0
      rw [dy,mul_vecMulVec,trace_vecMulVec,dotProduct_comm]
      exact normal_mem.mp hr _ (mem_span_singleton_self _)
    have hv := (h.formula.computes (h.rest i).le ht).right_space
    rw [rPart_dy hp0] at hv
    exact rows_ray.mp hv v
  have hh := perp_hull_le_cols hr
  rwa [normal_normal] at hh

end RulingFrame

/-- A ruling of minimal length twelve in a formula of length at most twenty-two. -/
structure Border (a b c : I → M F₃) (s : Set I) (P : Lines F₃) : Prop
    extends RulingFrame a b c s P where
  count : Fintype.card I ≤ 22
  size : s.ncard = 12

namespace Border

theorem sizes (h : Border a b c s P) : sᶜ.ncard ≤ 10 := by
  have := ncard_parts s
  have := h.size
  have := h.count
  omega

theorem width_b (h : Border a b c s P) : width b s = 9 := h.full
theorem true_common (h : Border a b c s P) : byCols P ≤ hull c s := h.common
theorem row_block (h : Border a b c s P) : perp (hull c s) ≤ byRows (normal P) := h.block
theorem inside (h : Border a b c s P) : hull a sᶜ ≤ byRows (normal P) := h.physical

theorem width_c (h : Border a b c s P) : width c s = 6 := by
  have := (h.exterior.ruling_width h.line).2.2
  have := h.size
  have := h.sizes
  have := dim_perp_hull c s
  have h₀ : 4 ≤ finrank F₃ (perp (hull c s)) → 11 ≤ sᶜ.ncard := by
    intro hd
    exact four_lb I h.plane (flip_subset h.row_block) (by rwa [turn_dim]) h.interior.flip
  omega

theorem triple (h : Border a b c s P) : finrank F₃ (perp (hull c s)) = 3 := by
  have := dim_perp_hull c s
  have := h.width_c
  omega

theorem excess (h : Border a b c s P) : readWidth c (perp (byCols P)) s = 3 := by
  have hh : readWidth c (perp (byCols P)) s + 3 * finrank F₃ P = width c s :=
    exteriorTests_dim h.true_common
  rw [h.line,h.width_c] at hh
  omega

theorem private_section (h : Border a b c s P)
    (hi : i ∈ s ∩ active c (perp (byCols P))) :
    width b (cell a (byCols P) i) + 1 ≤ (cell a (byCols P) i).ncard ∧
    ∃ Z ∈ byRows (normal P), Z ∉ perp (hull c s) ∧ s ∩ seen c Z ⊆ cell a (byCols P) i := by
  let T := byCols P
  let t := active a (cut a T i)
  have ht : cell a T i = s \ t := by rw [cell,show active a T = s from h.scope]
  have hi' : i ∈ active a T := h.scope.ge hi.1
  obtain ⟨X,hX,hx⟩ := hi'
  have he : width b s + readWidth c (perp T) s = s.ncard := by
    rw [h.width_b,h.size,show T = _ from rfl,h.excess]
  obtain ⟨hm,_,_,hl⟩ := h.formula.split_count (cols_sends le_rfl) h.scope
    (show active a (cut a T i) = t from rfl) cut_le he hX (ht ▸ cell_seen hX hx)
  have hr : 0 < readWidth c (perp T) (s \ t) := by
    by_contra! hn
    exact (read_zero _ _ _).mp (Nat.eq_zero_of_le_zero hn)
      (ht.le (in_cell (show i ∈ active a T from ⟨X,hX,hx⟩))) hi.2
  rw [← ht] at hm hl hr
  refine ⟨by simp only [T] at *;omega,?_⟩
  have := read_sum c (perp T) s
  have := read_sum c (perp T) t
  obtain ⟨Z,hZ,hz⟩ := outside (A := perp T ⊓ perp (hull c t))
    (B := perp T ⊓ perp (hull c s)) (by simp only [T] at *;omega)
  refine ⟨Z,?_,fun he => hz ⟨hZ.1,he⟩,?_⟩
  · rw [← perp_cols];exact hZ.1
  rw [show cell a (byCols P) i = s \ t from ht]
  exact fun _ hj => ⟨hj.1,fun h => hj.2 (mem_perp_hull.mp hZ.2 _ h)⟩

theorem low_section (h : Border a b c s P) (hQ : finrank F₃ Q = 2)
    (hb : hull b sᶜ ≤ byCols Q) (hi : i ∈ s ∩ active c (perp (byCols P)))
    (hm : (cell a (byCols P) i).ncard ≤ 3) :
    ∃ Z ∈ rectangle Q (normal P), Z ∉ perp (hull c s) ∧ s ∩ seen c Z ⊆ cell a (byCols P) i := by
  obtain ⟨hl,Z,hz,hz',ht⟩ := h.private_section hi
  refine ⟨Z,⟨?_,hz⟩,hz',ht⟩
  by_contra hn
  have hd := Defect.outside_columns (a := a) hb hQ hn
  have := (h.formula.defect_width hd ht).1
  omega

theorem one_low (h : Border a b c s P) (hQ : finrank F₃ Q = 2)
    (hb : hull b sᶜ ≤ byCols Q) (hl : perp (hull c s) ≤ byCols Q)
    (hi : i ∈ s ∩ active c (perp (byCols P))) (hj : j ∈ s ∩ active c (perp (byCols P)))
    (hij : j ∉ cell a (byCols P) i) (hm : (cell a (byCols P) i).ncard ≤ 3)
    (hn : (cell a (byCols P) j).ncard ≤ 3) : False := by
  obtain ⟨X,hX,hx,hxi⟩ := h.low_section hQ hb hi hm
  obtain ⟨Y,hY,hy,hyj⟩ := h.low_section hQ hb hj hn
  have he := Submodule.eq_of_le_of_finrank_eq
    (sup_le (le_inf hl h.row_block) ((span_singleton_le_iff_mem _ _).mpr hX))
    (by rw [finrank_sup_span_singleton hx,h.triple,rect_dim hQ,h.plane])
  obtain ⟨Z,hz,_,hw,rfl⟩ := mem_sup.mp (he.ge hY)
  obtain ⟨d,rfl⟩ := mem_span_singleton.mp hw
  apply hy;refine mem_perp_hull.mpr fun k hk => ?_
  by_contra hk'
  have hu := hyj (show k ∈ s ∩ seen c (Z + d • X) from ⟨hk,hk'⟩)
  have hv : k ∈ seen c X := by
    intro he'
    apply hk'
    rw [Matrix.mul_add,trace_add,Matrix.mul_smul,trace_smul,he',
      mem_perp_hull.mp hz _ hk,smul_zero,add_zero]
  exact Set.disjoint_left.mp (distinct_cells hij) (hxi ⟨hk,hv⟩) hu

end Border

/-- The remaining option for the interior block at a short ruling.
The first slot is c. Its test space is a hyperplane of a two by two
rectangle. The last slot has one dimension beyond the true six. -/
structure NarrowBlock (c a b : I → M F₃) (s : Set I) (Q P : Lines F₃)
    (S : Family F₃) : Prop where
  formula : Formula c a b
  count : Fintype.card I ≤ 22
  rows : finrank F₃ P = 2
  cols : finrank F₃ Q = 2
  sub : S ≤ rectangle Q P
  dim : finrank F₃ S = 3
  scope : active c S ⊆ s
  size : s.ncard = 10
  wide : width b s = 7

namespace NarrowBlock

theorem rank_two_part (h : NarrowBlock c a b s Q P S) (hx : X ∈ S)
    (hr : X.rank = 2) : cPart X = Q :=
  Submodule.eq_of_le_of_finrank_eq (cPart_le.mpr (h.sub hx).1)
    ((cPart_dim _).trans (hr.trans h.cols.symm))

theorem rank_two_six (h : NarrowBlock c a b s Q P S) (hx : X ∈ S)
    (hr : X.rank = 2) (hw : wt c X = 6) : hull b (seen c X) = byCols Q := by
  rw [h.formula.left_at_min (X := X) (by rw [hw,hr]),h.rank_two_part hx hr]

theorem outside (h : NarrowBlock c a b s Q P S) : ∃ i ∈ s, b i ∉ byCols Q := by
  by_contra! hsmall
  have he := finrank_mono (hull_le.mpr hsmall)
  rw [cols_dim,h.cols] at he
  change width b s ≤ 3 * 2 at he
  rw [h.wide] at he
  omega

theorem no_singleton (h : NarrowBlock c a b s Q P S) (hi : i ∈ active c S)
    (hi' : a i ≠ 0) : ¬ hull b (s \ {i}) ≤ byCols Q := by
  intro hl
  obtain ⟨j,hj,hj'⟩ := h.outside
  have he : j = i := Classical.byContradiction fun h => hj' (hl (mem_hull _ ⟨hj,h⟩))
  subst j
  obtain ⟨X,hx,hxi⟩ := hi
  obtain ⟨Y,hy,hyi⟩ := separator hj'
  have hm := (h.formula.computes h.scope hx).right Y
  rw [perp_cols_mul hy (h.sub hx).1,
    Finset.sum_eq_single_of_mem i (Set.mem_toFinset.mpr hj)] at hm
  · exact smul_ne_zero (mul_ne_zero hxi hyi) hi' hm.symm
  intro k hk hki
  rw [mem_perp'.mp hy _ (hl (mem_hull _ ⟨Set.mem_toFinset.mp hk,hki⟩)),mul_zero,zero_smul]

theorem cut_pair (h : NarrowBlock c a b s Q P S)
    (hi : i ∈ active c S) (hi' : a i ≠ 0) :
    ∃ X ∈ cut c S i, ∃ Y ∈ cut c S i, X.rank = 1 ∧ Y.rank = 1 ∧ Apart F₃ X Y := by
  by_contra! hn
  let T := cut c S i
  have ht : T ≤ rectangle Q P := cut_le.trans h.sub
  have hd : finrank F₃ T = 2 := by
    have := dim_cut c S hi
    have := h.dim
    unfold T cut;omega
  have hc := nonsecant_cost I h.cols h.rows ht hd (by
    intro X hx hr Y hy hr'
    by_contra hn'
    exact hn X hx Y hy hr hr' ⟨by rintro rfl;simp at hr,hn'⟩)
  have he : active c T ⊆ s \ {i} := by
    rintro j ⟨X,hX,hx⟩
    refine ⟨h.scope ⟨_,hX.1,hx⟩,fun h => hx ?_⟩
    rw [show j = i from h];exact hX.2
  have hv := h.formula.computes he
  have hm := hc.output hv (cols_sends (ht.trans inf_le_left))
  rw [cols_dim,h.cols] at hm
  have hh := delete_size (h.scope hi)
  rw [h.size] at hh
  obtain ⟨X,hx,hx'⟩ : ∃ X ∈ T, X.rank = 2 := by
    by_contra! h'
    have h₁ (X) (hx : X ∈ T) (hx' : X ≠ 0) : X.rank = 1 := by
      have := rank_nonzero hx'
      have := rank_le_cols (ht hx).1
      have := h.cols
      have := h' _ hx
      omega
    obtain ⟨X,hx,Y,hy,hxy⟩ := some_pair hd.ge
    exact hn X hx Y hy (h₁ _ hx hxy.1) (h₁ _ hy hxy.symm.1) hxy
  have hu := (hv hx).left_space
  rw [h.rank_two_part hx.1 hx'] at hu
  exact h.no_singleton hi hi' (Submodule.eq_of_le_of_finrank_le hu
    (by rw [cols_dim,h.cols];change width b (s \ {i}) ≤ 3 * 2;omega)).ge

end NarrowBlock

/-- The projective dyads in a nonsingular plane section of the
two by two determinant quadric over the ternary field. -/
structure FourVertices (S : Family F₃) (X Y Z W : M F₃) : Prop where
  inside : X ∈ S ∧ Y ∈ S ∧ Z ∈ S ∧ W ∈ S
  ranks : X.rank = 1 ∧ Y.rank = 1 ∧ Z.rank = 1 ∧ W.rank = 1
  pairs : (X + Y).rank = 2 ∧ (X + Z).rank = 2 ∧ (X + W).rank = 2
  total : X + Y + Z + W = 0
  covers : ∀ U ∈ S, U.rank = 1 →
    U ∈ F₃ ∙ X ∨ U ∈ F₃ ∙ Y ∨ U ∈ F₃ ∙ Z ∨ U ∈ F₃ ∙ W

/-- A singular plane section consists of two ruling pencils. -/
structure TriangleFrame (S : Family F₃) (p x q y : V F₃) : Prop where
  px : Apart F₃ p x
  qy : Apart F₃ q y
  center : dy p q ∈ S
  hor : dy x q ∈ S
  ver : dy p y ∈ S

omit [Fintype I] in
theorem pair_dyads_rank (hp : Apart F₃ p x) (hq : Apart F₃ q y) :
    (dy p q + dy x y).rank = 2 := by
  obtain ⟨u,hqu,hyu⟩ := hq.dual_first
  obtain ⟨v,hyv,hqv⟩ := hq.symm.dual_first
  have he : cPart (dy p q + dy x y) = F₃ ∙ p ⊔ F₃ ∙ x := by
    refine le_antisymm (cPart_le.mpr (add_mem (dy_cols ?_ q) (dy_cols ?_ y))) ?_
    · exact (show F₃ ∙ p ≤ F₃ ∙ p ⊔ F₃ ∙ x from le_sup_left) (mem_span_singleton_self _)
    · exact (show F₃ ∙ x ≤ F₃ ∙ p ⊔ F₃ ∙ x from le_sup_right) (mem_span_singleton_self _)
    refine sup_le ((span_singleton_le_iff_mem _ _).mpr ⟨u,?_⟩)
      ((span_singleton_le_iff_mem _ _).mpr ⟨v,?_⟩)
    · simp [dy,vecMulVec_mulVec,hqu,hyu]
    simp [dy,vecMulVec_mulVec,hqv,hyv]
  rw [← cPart_dim,he,hp.dim]

omit [Fintype I] in
theorem Apart.vertex_plus (hp : Apart F₃ p x) : Apart F₃ p (p + x) := by
  refine ⟨hp.1,fun hz => hp.2 ?_⟩
  simpa using sub_mem hz (mem_span_singleton_self p)

omit [Fintype I] in
theorem Apart.vertex_minus (hp : Apart F₃ p x) : Apart F₃ p (p - x) := by
  refine ⟨hp.1,fun hz => hp.2 ?_⟩
  simpa using sub_mem (mem_span_singleton_self p) hz

omit [Fintype I] in
theorem four_vertices_total (p x q y : V F₃) :
    dy p q + dy x y + dy (p+x) (q+y) + dy (p-x) (q-y) = 0 := by
  have ht : (3 : F₃) = 0 := by decide
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.add_apply,dy,vecMulVec_apply,Pi.add_apply,Pi.sub_apply,Matrix.zero_apply]
  linear_combination (p i * q j + x i * y j) * ht

omit [Fintype I] in
theorem ternary_coefficients (a b c d : F₃) (h : a * d = b * c) :
    dy (a • p + b • x) (c • q + d • y) ∈ F₃ ∙ dy p q ∨
    dy (a • p + b • x) (c • q + d • y) ∈ F₃ ∙ dy x y ∨
    dy (a • p + b • x) (c • q + d • y) ∈ F₃ ∙ dy (p+x) (q+y) ∨
    dy (a • p + b • x) (c • q + d • y) ∈ F₃ ∙ dy (p-x) (q-y) := by
  have hh : b = 0 ∧ d = 0 ∨ a = 0 ∧ c = 0 ∨ b = a ∧ d = c ∨ b = -a ∧ d = -c ∨
      a = 0 ∧ b = 0 ∨ c = 0 ∧ d = 0 := by
    revert a b c d;decide
  rcases hh with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Or.inl (mem_span_singleton.mpr ⟨a*c,by simp [dy,smul_vecMulVec,vecMulVec_smul,smul_smul,mul_comm]⟩)
  · exact Or.inr (Or.inl (mem_span_singleton.mpr
      ⟨b*d,by simp [dy,smul_vecMulVec,vecMulVec_smul,smul_smul,mul_comm]⟩))
  · exact Or.inr (Or.inr (Or.inl (mem_span_singleton.mpr
      ⟨b*d,by rw [← smul_add,← smul_add,dy,dy,smul_vecMulVec,vecMulVec_smul,smul_smul]⟩)))
  · exact Or.inr (Or.inr (Or.inr (mem_span_singleton.mpr
      ⟨a*c,by rw [neg_smul,neg_smul,← sub_eq_add_neg,← sub_eq_add_neg,← smul_sub,← smul_sub,
        dy,dy,smul_vecMulVec,vecMulVec_smul,smul_smul]⟩)))
  · simp [dy]
  simp [dy]

omit [Fintype I] in
theorem rectangle_vertices {f : M F₃ →ₗ[F₃] F₃}
    (hQ : finrank F₃ Q = 2) (hP : finrank F₃ P = 2)
    (hp : p ∈ Q) (hx : x ∈ Q) (hq : q ∈ P) (hy : y ∈ P)
    (hp' : Apart F₃ p x) (hq' : Apart F₃ q y)
    (hpq : f (dy p q) = 0) (hxy : f (dy x y) = 0)
    (hpy : f (dy p y) ≠ 0) (hxq : f (dy x q) = - f (dy p y)) :
    FourVertices (rectangle Q P ⊓ f.ker) (dy p q) (dy x y)
      (dy (p+x) (q+y)) (dy (p-x) (q-y)) := by
  refine ⟨⟨⟨dy_rect hp hq,hpq⟩,⟨dy_rect hx hy,hxy⟩,
      ⟨dy_rect (add_mem hp hx) (add_mem hq hy),?_⟩,
      ⟨dy_rect (sub_mem hp hx) (sub_mem hq hy),?_⟩⟩,
    ⟨dy_rank hp'.1 hq'.1,dy_rank hp'.symm.1 hq'.symm.1,
      dy_rank hp'.vertex_plus.symm.1 hq'.vertex_plus.symm.1,
      dy_rank hp'.vertex_minus.symm.1 hq'.vertex_minus.symm.1⟩,
    ⟨pair_dyads_rank hp' hq',pair_dyads_rank hp'.vertex_plus hq'.vertex_plus,
      pair_dyads_rank hp'.vertex_minus hq'.vertex_minus⟩,four_vertices_total _ _ _ _,?_⟩
  · have hh : dy (p+x) (q+y) = (dy p q + dy p y) + (dy x q + dy x y) := by
      rw [dy,add_vecMulVec,vecMulVec_add,vecMulVec_add]
    change f (dy (p+x) (q+y)) = 0
    rw [hh,map_add,map_add,map_add,hpq,hxy,hxq];simp
  · have hh : dy (p-x) (q-y) = (dy p q - dy p y) - (dy x q - dy x y) := by
      rw [dy,sub_vecMulVec,vecMulVec_sub,vecMulVec_sub]
    change f (dy (p-x) (q-y)) = 0
    rw [hh,map_sub,map_sub,map_sub,hpq,hxy,hxq];simp
  intro U hu hr
  obtain ⟨u,v,hu0,hv0,rfl⟩ := as_dy hr
  obtain ⟨a,b,rfl⟩ := hp'.expand hQ hp hx ((dy_cols_iff hv0).mp hu.1.1)
  obtain ⟨c,d,rfl⟩ := hq'.expand hP hq hy ((dy_rows_iff hu0).mp hu.1.2)
  have he : dy (a • p + b • x) (c • q + d • y) =
      a • (c • dy p q + d • dy p y) + b • (c • dy x q + d • dy x y) := by
    rw [dy,add_vecMulVec,smul_vecMulVec,smul_vecMulVec,vecMulVec_add,vecMulVec_add,
      vecMulVec_smul,vecMulVec_smul,vecMulVec_smul,vecMulVec_smul]
  have hh := LinearMap.mem_ker.mp hu.2
  rw [he,map_add,map_smul,map_smul,map_add,map_add,map_smul,map_smul,map_smul,map_smul,
    hpq,hxy,hxq] at hh
  simp only [smul_eq_mul,mul_zero,zero_add,add_zero,mul_neg,← mul_assoc,← sub_eq_add_neg] at hh
  exact ternary_coefficients _ _ _ _ (mul_right_cancel₀ hpy (sub_eq_zero.mp hh))

omit [Fintype I] in
theorem rectangle_section (hQ : finrank F₃ Q = 2) (hP : finrank F₃ P = 2)
    (hl : S ≤ rectangle Q P) (hd : finrank F₃ S = 3) :
    (∃ p x q y, TriangleFrame S p x q y) ∨ ∃ X Y Z W, FourVertices S X Y Z W := by
  obtain ⟨f,rfl,x,hx,y,hy,hxy⟩ := hyperplane_functional hQ hP hl hd
  obtain ⟨p,hp,q,hq,hxp,hyq,hpy,hxq⟩ := hyperplane_axes hQ hP hx hy hxy
  by_cases hpq : f (dy p q) = 0
  · exact Or.inl ⟨p,x,q,y,hxp.symm,hyq.symm,⟨dy_rect hp hq,hpq⟩,
      ⟨dy_rect hx hq,hxq⟩,⟨dy_rect hp hy,hpy⟩⟩
  let d := -f (dy p q) / f (dy x y)
  have hd0 : d ≠ 0 := div_ne_zero (neg_ne_zero.mpr hpq) hxy
  refine Or.inr ⟨_,_,_,_,rectangle_vertices hQ hP hp (smul_mem _ d hx) hy hq
    (hxp.symm.rescale hd0) hyq hpy ?_ hpq ?_⟩
  · rw [show dy (d • x) q = d • dy x q from smul_vecMulVec _ _ _,map_smul,hxq,smul_zero]
  rw [show dy (d • x) y = d • dy x y from smul_vecMulVec _ _ _,map_smul,smul_eq_mul]
  exact div_mul_cancel₀ _ hxy

section

variable {W U D : M F₃}

def twoVanish (r t u v : F₃) :=
  r = 0 ∧ (t = 0 ∨ u = 0 ∨ v = 0) ∨ t = 0 ∧ (u = 0 ∨ v = 0) ∨ u = 0 ∧ v = 0

omit [Fintype I] in
theorem ray_erase (hu : U ≠ 0) (hh : trace (D * U) = 0) (hx : U ∈ F₃ ∙ X) :
    trace (D * X) = 0 ∧ X ∈ F₃ ∙ U := by
  obtain ⟨r,rfl⟩ := mem_span_singleton.mp hx
  have hr : r ≠ 0 := by rintro rfl;exact hu (zero_smul _ _)
  rw [Matrix.mul_smul,trace_smul] at hh
  exact ⟨(smul_eq_zero.mp hh).resolve_left hr,mem_span_singleton.mpr
    ⟨r⁻¹,by rw [smul_smul,inv_mul_cancel₀ hr,one_smul]⟩⟩

omit [Fintype I] in
theorem FourVertices.choices (hv : FourVertices S X Y Z W)
    (hu : U ∈ S) (hr : U.rank = 1) (hh : trace (D * U) = 0) :
    trace (D * X) = 0 ∧ X ∈ F₃ ∙ U ∨ trace (D * Y) = 0 ∧ Y ∈ F₃ ∙ U ∨
    trace (D * Z) = 0 ∧ Z ∈ F₃ ∙ U ∨ trace (D * W) = 0 ∧ W ∈ F₃ ∙ U := by
  have hn : U ≠ 0 := by rintro rfl;simp at hr
  rcases hv.covers U hu hr with h|h|h|h
  · exact Or.inl (ray_erase hn hh h)
  · exact Or.inr (Or.inl (ray_erase hn hh h))
  · exact Or.inr (Or.inr (Or.inl (ray_erase hn hh h)))
  exact Or.inr (Or.inr (Or.inr (ray_erase hn hh h)))

omit [Fintype I] in
/-- At each active coordinate a cut spanned by two independent
dyads makes two of the four vertices vanish. -/
theorem FourVertices.two_vanish (hv : FourVertices S X Y Z W)
    (pairs : ∀ ⦃i⦄, i ∈ active c S →
      ∃ U ∈ cut c S i, ∃ V ∈ cut c S i, U.rank = 1 ∧ V.rank = 1 ∧ Apart F₃ U V)
    (i : I) :
    twoVanish (trace (c i * X)) (trace (c i * Y)) (trace (c i * Z)) (trace (c i * W)) := by
  by_cases hi : i ∈ active c S
  · obtain ⟨U,hu,V,hv',hr,hr',huv⟩ := pairs hi
    have h₁ := hv.choices hu.1 hr (show trace (c i * U) = 0 from hu.2)
    have h₂ := hv.choices hv'.1 hr' (show trace (c i * V) = 0 from hv'.2)
    have hd (D) (hd : D.rank = 1) : D ∈ F₃ ∙ U → D ∈ F₃ ∙ V → False := by
      intro h₁ h₂
      obtain ⟨r,rfl⟩ := mem_span_singleton.mp h₂
      have hr : r ≠ 0 := by rintro rfl;simp at hd
      exact huv.2 ((smul_mem_iff _ hr).mp h₁)
    obtain ⟨hX,hY,hZ,hW⟩ := hv.ranks
    rcases h₁ with h₁|h₁|h₁|h₁ <;> rcases h₂ with h₂|h₂|h₂|h₂
    · exact (hd X hX h₁.2 h₂.2).elim
    · exact Or.inl ⟨h₁.1,Or.inl h₂.1⟩
    · exact Or.inl ⟨h₁.1,Or.inr (Or.inl h₂.1)⟩
    · exact Or.inl ⟨h₁.1,Or.inr (Or.inr h₂.1)⟩
    · exact Or.inl ⟨h₂.1,Or.inl h₁.1⟩
    · exact (hd Y hY h₁.2 h₂.2).elim
    · exact Or.inr (Or.inl ⟨h₁.1,Or.inl h₂.1⟩)
    · exact Or.inr (Or.inl ⟨h₁.1,Or.inr h₂.1⟩)
    · exact Or.inl ⟨h₂.1,Or.inr (Or.inl h₁.1)⟩
    · exact Or.inr (Or.inl ⟨h₂.1,Or.inl h₁.1⟩)
    · exact (hd Z hZ h₁.2 h₂.2).elim
    · exact Or.inr (Or.inr ⟨h₁.1,h₂.1⟩)
    · exact Or.inl ⟨h₂.1,Or.inr (Or.inr h₁.1)⟩
    · exact Or.inr (Or.inl ⟨h₂.1,Or.inr h₁.1⟩)
    · exact Or.inr (Or.inr ⟨h₂.1,h₁.1⟩)
    · exact (hd W hW h₁.2 h₂.2).elim
  have he (V) (hV : V ∈ S) : trace (c i * V) = 0 :=
    Classical.byContradiction fun hh => hi ⟨_,hV,hh⟩
  exact Or.inl ⟨he _ hv.inside.1,Or.inl (he _ hv.inside.2.1)⟩

theorem NarrowBlock.two_vanish (h : NarrowBlock c a b s Q P S)
    (hv : FourVertices S X Y Z W) (hn : ∀ i ∈ active c S, a i ≠ 0) (i : I) :
    twoVanish (trace (c i * X)) (trace (c i * Y)) (trace (c i * Z)) (trace (c i * W)) :=
  hv.two_vanish (fun _ hi => h.cut_pair hi (hn _ hi)) i

def edgeBit (x : F₃) : ℕ := if x ≠ 0 then 1 else 0

def edgeDegree (x y z w : F₃) := edgeBit x + edgeBit y + edgeBit z + edgeBit w

theorem edge_numbers {x y z w : F₃}
    (h : twoVanish x y z w) (ht : x + y + z + w = 0) :
    edgeDegree x y z w ≤ 2 ∧
    edgeBit (x+y) + edgeBit (x+z) + edgeBit (x+w) = edgeDegree x y z w ∧
    edgeBit (x+y) + 2 * (edgeBit x * edgeBit y) = edgeBit x + edgeBit y ∧
    edgeBit (x+z) + 2 * (edgeBit x * edgeBit z) = edgeBit x + edgeBit z ∧
    edgeBit (x+w) + 2 * (edgeBit x * edgeBit w) = edgeBit x + edgeBit w := by
  rcases h with ⟨rfl,rfl|rfl|rfl⟩|⟨rfl,rfl|rfl⟩|⟨rfl,rfl⟩ <;>
    simp only [add_zero,zero_add] at ht <;>
    obtain rfl := eq_neg_of_add_eq_zero_left ht <;>
    simp [edgeDegree,edgeBit] <;> split <;> simp_all

theorem FourVertices.total_read (hv : FourVertices S X Y Z W) (D : M F₃) :
    trace (D * X) + trace (D * Y) + trace (D * Z) + trace (D * W) = 0 := by
  rw [← trace_add,← trace_add,← trace_add,← Matrix.mul_add,← Matrix.mul_add,← Matrix.mul_add,
    hv.total,Matrix.mul_zero,trace_zero]

end

section

variable {W : M F₃}

theorem weight_bits (c : I → M F₃) (X : M F₃) :
    wt c X = ∑ i, edgeBit (trace (c i * X)) := by
  rw [wtSum];unfold edgeBit;congr! 3

def degreeAt (c : I → M F₃) (X Y Z W : M F₃) (i : I) :=
  edgeDegree (trace (c i * X)) (trace (c i * Y)) (trace (c i * Z)) (trace (c i * W))

theorem degree_sum (c : I → M F₃) (X Y Z W : M F₃) :
    (∑ i, degreeAt c X Y Z W i) = wt c X + wt c Y + wt c Z + wt c W := by
  simp only [degreeAt,edgeDegree,weight_bits,sum_add_distrib]

omit [Fintype I] in
theorem FourVertices.degree_bound (hv : FourVertices S X Y Z W)
    (hs : active c S ⊆ s)
    (hi : ∀ i, twoVanish (trace (c i * X)) (trace (c i * Y)) (trace (c i * Z)) (trace (c i * W)))
    (i : I) :
    degreeAt c X Y Z W i ≤ 2 * (if i ∈ s then 1 else 0) := by
  split
  · exact (edge_numbers (hi i) (hv.total_read (c i))).1
  next h =>
    have he (V) (ht : V ∈ S) : trace (c i * V) = 0 :=
      Classical.byContradiction fun hh => h (hs ⟨_,ht,hh⟩)
    obtain ⟨hX,hY,hZ,hW⟩ := hv.inside
    simp [degreeAt,edgeDegree,edgeBit,he X hX,he Y hY,he Z hZ,he W hW]

theorem FourVertices.sum_le (hv : FourVertices S X Y Z W)
    (hs : active c S ⊆ s)
    (hi : ∀ i, twoVanish (trace (c i * X)) (trace (c i * Y)) (trace (c i * Z)) (trace (c i * W))) :
    wt c X + wt c Y + wt c Z + wt c W ≤ 2 * s.ncard := by
  have hu := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hv.degree_bound hs hi i)
  rwa [← Finset.mul_sum,ncardSum,degree_sum] at hu

end

/-- Two ruling pencils crossing in X. -/
structure TriangleData (c a b : I → M F₃) (X Y Z : M F₃) : Prop where
  formula : Formula c a b
  count : Fintype.card I ≤ 22
  frame : ∃ p x q y, Apart F₃ p x ∧ Apart F₃ q y ∧
    X = dy p q ∧ Y = dy x q ∧ Z = dy p y

def triPair (c : I → M F₃) (X Z : M F₃) := seen c X ∪ seen c Z
def triExtra (c : I → M F₃) (X Z : M F₃) := seen c Z \ seen c X
def triSupport (c : I → M F₃) (X Y Z : M F₃) := triPair c X Y ∪ triPair c X Z
abbrev triPencil (X Z : M F₃) : Family F₃ := F₃ ∙ X ⊔ F₃ ∙ Z

namespace TriangleData

theorem flip (h : TriangleData c a b X Y Z) :
    TriangleData (flipList c) (flipList b) (flipList a) Xᵀ Zᵀ Yᵀ := by
  obtain ⟨p,x,q,y,hp,hq,rfl,rfl,rfl⟩ := h.frame
  exact ⟨h.formula.flip,h.count,q,y,p,x,hq,hp,
    transpose_vecMulVec _ _,transpose_vecMulVec _ _,transpose_vecMulVec _ _⟩

theorem center (h : TriangleData c a b X Y Z) : X.rank = 1 := by
  obtain ⟨p,x,q,y,hp,hq,rfl,_,_⟩ := h.frame
  exact dy_rank hp.1 hq.1

theorem side (h : TriangleData c a b X Y Z) :
    Apart F₃ X Z ∧ triPencil X Z ≤ byCols (cPart X) := by
  obtain ⟨p,x,q,y,hp,hq,rfl,rfl,rfl⟩ := h.frame
  have hz : dy p y ∉ F₃ ∙ dy p q := by
    intro he
    obtain ⟨r,hr⟩ := mem_span_singleton.mp he
    apply hq.2
    exact mem_span_singleton.mpr ⟨r,dy_inj hp.1 ((vecMulVec_smul _ _ _).trans hr)⟩
  rw [cPart_dy hq.1]
  exact ⟨⟨dy_ne hp.1 hq.1,hz⟩,sup_le
    ((span_singleton_le_iff_mem _ _).mpr (dy_cols (mem_span_singleton_self _) _))
    ((span_singleton_le_iff_mem _ _).mpr (dy_cols (mem_span_singleton_self _) _))⟩

end TriangleData

omit [Fintype I] in
theorem triPair_flip (c : I → M F₃) (X Z : M F₃) :
    triPair (flipList c) Xᵀ Zᵀ = triPair c X Z := by
  rw [triPair,triPair,seen_transpose,seen_transpose]

omit [Fintype I] in
theorem triExtra_flip (c : I → M F₃) (X Z : M F₃) :
    triExtra (flipList c) Xᵀ Zᵀ = triExtra c X Z := by
  rw [triExtra,triExtra,seen_transpose,seen_transpose]

omit [Fintype I] in
theorem triSupport_flip (c : I → M F₃) (X Y Z : M F₃) :
    triSupport (flipList c) Xᵀ Zᵀ Yᵀ = triSupport c X Y Z := by
  rw [triSupport,triSupport,triPair_flip,triPair_flip,Set.union_comm]

theorem triPair_size (c : I → M F₃) (X Z : M F₃) :
    (triPair c X Z).ncard = (seen c X).ncard + (triExtra c X Z).ncard := by
  rw [triPair,triExtra,Set.union_comm,← Set.ncard_sdiff_add_ncard,add_comm]

omit [Fintype I] in
theorem in_triPencil : X ∈ triPencil X Z :=
  mem_sup_left (mem_span_singleton_self _)

omit [Fintype I] in
theorem in_triPencil' : Z ∈ triPencil X Z :=
  mem_sup_right (mem_span_singleton_self _)

namespace TriangleData

theorem pair_scope (h : TriangleData c a b X Y Z) :
    active c (triPencil X Z) = triPair c X Z := by
  have ha := h.side.1
  exact Set.Subset.antisymm (union_two_seen ha ha.dim in_triPencil in_triPencil')
    (Set.union_subset (seen_active c in_triPencil) (seen_active c in_triPencil'))

theorem varying (h : TriangleData c a b X Y Z) : 6 ≤ width a (triPair c X Z) := by
  have he := (h.formula.gives (show seen c X ⊆ triPair c X Z from Set.subset_union_left)).right_space
  have hh := (h.formula.gives (show seen c Z ⊆ triPair c X Z from Set.subset_union_right)).right_space
  obtain ⟨p,x,q,y,hp,hq,rfl,rfl,rfl⟩ := h.frame
  rw [rPart_dy hp.1] at he hh
  refine plane_width' hq.dim ?_
  refine rows_le_iff.mpr fun w hw v => ?_
  obtain ⟨d,e,rfl⟩ := hq.expand hq.dim (mem_sup_left (mem_span_singleton_self _)) (mem_sup_right (mem_span_singleton_self _)) hw
  unfold dy; rw [vecMulVec_add,vecMulVec_smul,vecMulVec_smul]
  exact add_mem (smul_mem _ _ (rows_ray.mp he v)) (smul_mem _ _ (rows_ray.mp hh v))

theorem read (h : TriangleData c a b X Y Z) (ht : seen c X ⊆ t) :
    readWidth b (perp (byCols (cPart X))) t + 3 = width b t := by
  have hh : readWidth b (perp (byCols (cPart X))) t + 3 * finrank F₃ (cPart X) =
      width b t := exteriorTests_dim (h.formula.gives ht).left_space
  rw [cPart_dim,h.center] at hh
  exact hh

theorem common (h : TriangleData c a b X Y Z) :
    width a (triPair c X Z) + width b (triPair c X Z) ≤
      (triPair c X Z).ncard + 3 := by
  have he := h.formula.active_read (cols_sends h.side.2)
  rw [h.pair_scope] at he
  have := h.read (t := triPair c X Z) Set.subset_union_left
  omega

end TriangleData

def triPure (c : I → M F₃) (X Y Z : M F₃) :=
  Disjoint (triExtra c X Y) (triExtra c X Z)

omit [Fintype I] in
theorem triPure.flip (h : triPure c X Y Z) : triPure (flipList c) Xᵀ Zᵀ Yᵀ := by
  rw [triPure,triExtra_flip,triExtra_flip];exact Disjoint.symm h

omit [Fintype I] in
theorem triPure.branch (h : triPure c X Y Z) :
    triSupport c X Y Z \ triPair c X Z = triExtra c X Y := by
  ext i
  constructor
  · intro hi
    have hh : i ∈ triPair c X Y := hi.1.resolve_right hi.2
    exact ⟨hh.resolve_left (fun h => hi.2 (Or.inl h)),fun h => hi.2 (Or.inl h)⟩
  intro hi
  refine ⟨Or.inl (Or.inr hi.1),fun hh => ?_⟩
  exact Set.disjoint_left.mp h hi ⟨hh.resolve_left hi.2,hi.2⟩

theorem triPure.card (h : triPure c X Y Z) :
    (triSupport c X Y Z).ncard = (seen c X).ncard +
      (triExtra c X Z).ncard + (triExtra c X Y).ncard := by
  have he := Set.ncard_sdiff_add_ncard_of_subset
    (show triPair c X Z ⊆ triSupport c X Y Z from Set.subset_union_right)
  rw [h.branch,triPair_size] at he;omega

namespace TriangleData

theorem mixed_tangent (h : TriangleData c a b X Y Z)
    (hi : i ∈ triExtra c X Y) (hi' : i ∈ triExtra c X Z) :
    ∃ U ∈ triPencil Y Z, U.rank = 2 ∧
      seen c U ⊆ triSupport c X Y Z \ {i} ∧
      ∀ s, triSupport c X Y Z ⊆ s →
        width b (s \ {i}) + 3 ≤ (s \ {i}).ncard := by
  let d := -(trace (c i * Y)) / trace (c i * Z)
  have hd : d ≠ 0 := div_ne_zero (neg_ne_zero.mpr hi.1) hi'.1
  let U := Y + d • Z
  have he : seen c U ⊆ triSupport c X Y Z \ {i} := by
    intro j hj
    have h₀ : j ∈ seen c Y ∨ j ∈ seen c Z := by
      by_contra hn
      obtain ⟨ha,hb⟩ := not_or.mp hn
      apply hj
      rw [show U = _ from rfl,Matrix.mul_add,trace_add,Matrix.mul_smul,trace_smul,
        not_not.mp ha,not_not.mp hb,smul_zero,add_zero]
    refine ⟨h₀.imp Or.inr Or.inr,fun h => hj ?_⟩
    rw [show j = i from h,show U = _ from rfl,Matrix.mul_add,trace_add,Matrix.mul_smul,
      trace_smul,smul_eq_mul,show d = _ from rfl,div_mul_cancel₀ _ hi'.1,add_neg_cancel]
  refine ⟨U,add_mem in_triPencil (smul_mem _ _ in_triPencil'),?_,he,?_⟩
  · obtain ⟨p,x,q,y,hp,hq,rfl,rfl,rfl⟩ := h.frame
    have hh := pair_dyads_rank hp.symm (hq.rescale hd)
    rwa [show dy p (d • y) = d • dy p y from vecMulVec_smul _ _ _] at hh
  intro s hs
  have hX : seen c X ⊆ s \ {i} := by
    intro j hj
    exact ⟨hs (Or.inl (Or.inl hj)),fun hh => hi.2 ((show j = i from hh) ▸ hj)⟩
  have hU := he.trans (Set.sdiff_subset_sdiff_left hs)
  obtain ⟨p,x,q,y,hp,hq,rfl,rfl,rfl⟩ := h.frame
  obtain ⟨u,hyu,hqu⟩ := hq.symm.dual_first
  obtain ⟨v,hqv,_⟩ := hq.dual_first
  have hz : U *ᵥ u = d • p := by
    unfold U;rw [add_mulVec];simp [dy,vecMulVec_mulVec,hqu,hyu,smul_mulVec]
  have hw : dy p q *ᵥ u = 0 := by simp [dy,vecMulVec_mulVec,hqu]
  have hv : dy p q *ᵥ (d • v) = d • p := by simp [dy,vecMulVec_mulVec,hqv,mulVec_smul]
  have := corner_relations (h.formula.gives hU) (h.formula.gives hX) hz hw hv
    (smul_ne_zero hd hp.1)
  have := synth_dim b (s \ {i})
  omega

theorem pure_nine (h : TriangleData c a b X Y Z) (hs : (triSupport c X Y Z).ncard ≤ 9) :
    triPure c X Y Z := by
  refine Set.disjoint_left.mpr fun i hi hi' => ?_
  obtain ⟨U,_,hr,hu,hv⟩ := h.mixed_tangent hi hi'
  have he := (h.formula.gives hu).c_width
  rw [hr] at he
  have := hv _ (.refl _)
  have := delete_size (show i ∈ triSupport c X Y Z from Or.inl (Or.inr hi.1))
  omega

theorem pure_ten (h : TriangleData c a b X Y Z) (hb : NarrowBlock c a b s Q P S)
    (hy : Y ∈ S) (hz : Z ∈ S) (hs : triSupport c X Y Z ⊆ s)
    (hn : ∀ i ∈ triSupport c X Y Z, a i ≠ 0) : triPure c X Y Z := by
  refine Set.disjoint_left.mpr fun i hi hi' => ?_
  obtain ⟨U,ht,hr,hu,hv⟩ := h.mixed_tangent hi hi'
  have hu' := (h.formula.gives (hu.trans (Set.sdiff_subset_sdiff_left hs))).left_space
  have hU : U ∈ S := (sup_le ((span_singleton_le_iff_mem _ _).mpr hy)
    ((span_singleton_le_iff_mem _ _).mpr hz)) ht
  rw [hb.rank_two_part hU hr] at hu'
  have hi₀ : i ∈ triSupport c X Y Z := Or.inl (Or.inr hi.1)
  have := hv _ hs
  have := delete_size (hs hi₀)
  have := hb.size
  exact hb.no_singleton (seen_active c hy hi.1) (hn _ hi₀)
    (Submodule.eq_of_le_of_finrank_le hu'
      (by rw [cols_dim,hb.cols];change width b (s \ {i}) ≤ 3 * 2;omega)).ge

end TriangleData

/-- Tightness of the rank bound on the central dyad and full use of
the pure positions by both varying sides. -/
structure ExactTriangle (c a b : I → M F₃) (X Y Z : M F₃) : Prop
    extends TriangleData c a b X Y Z where
  pure : triPure c X Y Z
  tight : width a (seen c X) + width b (seen c X) = 3 + (seen c X).ncard
  gain_z : width a (triPair c X Z) = width a (seen c X) + (triExtra c X Z).ncard
  gain_y : width b (triPair c X Y) = width b (seen c X) + (triExtra c X Y).ncard

theorem TriangleData.exact_of_size (h : TriangleData c a b X Y Z) (hp : triPure c X Y Z)
    (hs : (triSupport c X Y Z).ncard + 3 ≤ width a (triPair c X Z) + width b (triPair c X Y)) :
    ExactTriangle c a b X Y Z := by
  have he := h.formula.factor_rank X
  rw [h.center,wt] at he
  have ha := width_drop a (show seen c X ⊆ triPair c X Z from Set.subset_union_left)
  have hb := width_drop b (show seen c X ⊆ triPair c X Y from Set.subset_union_left)
  rw [triPair_size] at ha hb
  have := hp.card
  exact ⟨h,hp,by omega,by omega,by omega⟩

namespace ExactTriangle

theorem dual (h : ExactTriangle c a b X Y Z) :
    ExactTriangle (flipList c) (flipList b) (flipList a) Xᵀ Zᵀ Yᵀ := by
  refine ⟨h.flip,h.pure.flip,?_,?_,?_⟩
  · rw [seen_transpose,flip_width,flip_width,add_comm,h.tight]
  · rw [triPair_flip,triExtra_flip,seen_transpose,flip_width,flip_width,h.gain_y]
  rw [triPair_flip,triExtra_flip,seen_transpose,flip_width,flip_width,h.gain_z]

theorem common_eq (h : ExactTriangle c a b X Y Z) :
    width b (triPair c X Z) = width b (seen c X) := by
  have := width_mono b (show seen c X ⊆ triPair c X Z from Set.subset_union_left)
  have := h.tight
  have := h.gain_z
  have := h.common
  have := triPair_size c X Z
  omega

theorem saturated (h : ExactTriangle c a b X Y Z) :
    width a (triPair c X Z) + readWidth b (perp (byCols (cPart X))) (triPair c X Z) =
      (triPair c X Z).ncard := by
  have := h.read (t := triPair c X Z) Set.subset_union_left
  have := h.tight
  have := h.gain_z
  have := h.common_eq
  have := triPair_size c X Z
  omega

theorem pure_b (h : ExactTriangle c a b X Y Z) (hi : i ∈ triExtra c X Z) :
    b i ∈ byCols (cPart X) := by
  have he : active c (F₃ ∙ X) = seen c X := by
    refine Set.Subset.antisymm ?_ (seen_active c (mem_span_singleton_self _))
    rintro j ⟨D,hD,hj⟩
    obtain ⟨r,rfl⟩ := mem_span_singleton.mp hD
    intro he;apply hj;rw [Matrix.mul_smul,trace_smul,he,smul_zero]
  have hsub : triPair c X Z \ seen c X ⊆ seen c Z :=
    fun _ hj => hj.1.resolve_left hj.2
  obtain ⟨h₁,_,h₂,_⟩ := h.formula.split_count (cols_sends h.side.2) h.pair_scope
    he le_sup_left h.saturated in_triPencil' hsub
  have hu : triPair c X Z \ seen c X = triExtra c X Z :=
    Set.Subset.antisymm (fun _ hj => ⟨hsub hj,hj.2⟩)
      (fun _ hj => ⟨Or.inr hj.1,hj.2⟩)
  rw [hu] at h₁ h₂
  have := h.gain_z
  have hz := (read_zero b (perp (byCols (cPart X))) (triExtra c X Z)).mp (by omega) hi
  have hh := inactive.mp hz
  rwa [perp_perp] at hh

end ExactTriangle

/-- The extra words on the common side of the X,Z pencil. -/
abbrev triProjection (b : I → M F₃) (s : Set I) (X : M F₃) : Space F₃ s :=
  (perp (byCols (cPart X))).map (words b s)

/-- Multiply the extra words by the X and Y evaluations, where Y
is the other arm of the triangle. -/
abbrev triProducts (c b : I → M F₃) (s : Set I) (X Y : M F₃) : Space F₃ s :=
  (triProjection b s X).map (scale (words c s X)) ⊔
    (triProjection b s X).map (scale (words c s Y))

theorem Formula.tri_split (h : Formula c a b) (s : Set I) (W D : M F₃) :
    D * W = synth a s (words c s W * words b s D) +
      ∑ i ∈ (seen c W \ s).toFinset, (trace (c i * W) * trace (b i * D)) • a i := by
  let t := seen c W ∪ s
  have ht := (h.gives (show seen c W ⊆ t from Set.subset_union_left)).right D
  have hs : s ⊆ t := Set.subset_union_right
  have he : t \ s = seen c W \ s := by
    exact Set.Subset.antisymm (fun _ hj => ⟨hj.1.resolve_right hj.2,hj.2⟩)
      (fun _ hj => ⟨Or.inl hj.1,hj.2⟩)
  have he' : (t \ s).toFinset = (seen c W \ s).toFinset := by
    ext;rw [Set.mem_toFinset,Set.mem_toFinset,he]
  rw [ht,← Finset.sum_sdiff (idx_sub hs),← Set.toFinset_sdiff,he',add_comm]
  congr 1
  rw [Fintype.linearCombination_apply]
  exact sum_subtype (p := (· ∈ s)) s.toFinset (fun _ => Set.mem_toFinset)
    (fun i => (trace (c i * W) * trace (b i * D)) • a i)

namespace ExactTriangle

theorem central_kernel (h : ExactTriangle c a b X Y Z) (hs : seen c X = s) :
    (triProjection b s X).map (scale (words c s X)) = (synth a s).ker := by
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro _ ⟨_,⟨D,hD,rfl⟩,rfl⟩
    change synth a s (words c s X * words b s D) = 0
    rw [mul_comm,(h.formula.gives hs.le).factor_right]
    exact perp_cols_mul hD (cPart_le.mp le_rfl)
  have he := h.read hs.le
  have hh := h.tight
  rw [hs] at hh
  have := synth_dim a s
  rw [dim_inj _ _ (scale_inj (v := words c s X) (fun i => hs.ge i.property))]
  change readWidth b (perp (byCols (cPart X))) s = _
  omega

theorem arm_kernel (h : ExactTriangle c a b X Y Z) (hs : seen c X = s)
    {w : s → F₃} (hw : w ∈ triProjection b s X) : words c s Z * w ∈ (synth a s).ker := by
  obtain ⟨D,hD,rfl⟩ := hw
  have he := h.formula.tri_split s Z D
  rw [perp_cols_mul hD (h.side.2 in_triPencil'),Finset.sum_eq_zero,add_zero] at he
  · exact he.symm
  intro i hi
  have him : i ∈ triExtra c X Z := by
    rw [triExtra,hs];exact Set.mem_toFinset.mp hi
  rw [mem_perp'.mp hD _ (h.pure_b him),mul_zero,zero_smul]

theorem quotient_product (h : ExactTriangle c a b X Y Z) (hs : seen c X = s)
    {w : s → F₃} (hw : w ∈ triProjection b s X) :
    ∃ v ∈ triProjection b s X, words c s X * v = words c s Z * w :=
  (h.central_kernel hs).ge (h.arm_kernel hs hw)

theorem reach_arm (h : ExactTriangle c a b X Y Z) (hs : seen c X = s) :
    byRows (rPart X) ≤ (triProducts c b s X Y).map (synth a s) ⊔ hull a (triExtra c X Y) := by
  obtain ⟨p,x,q,y,hp,hq,rfl,rfl,rfl⟩ := h.frame
  obtain ⟨r,hrx,hrp⟩ := hp.symm.dual_first
  rw [rPart_dy hp.1,rows_ray]
  intro v
  have hd : dy v r ∈ perp (byCols (cPart (dy p q))) := by
    rw [perp_cols,cPart_dy hq.1]
    refine dy_rows (normal_mem.mpr ?_) _
    intro w hw
    obtain ⟨t,rfl⟩ := mem_span_singleton.mp hw
    rw [dotProduct_smul,dotProduct_comm,hrp,smul_zero]
  have he := h.formula.tri_split s (dy x q) (dy v r)
  have ht : dy v r * dy x q = dy v q := by
    rw [dy,dy,vecMulVec_mul_vecMulVec,dotProduct_comm,hrx,one_smul]
  rw [← ht,he]
  refine add_mem (mem_sup_left ⟨_,mem_sup_right ⟨_,⟨_,hd,rfl⟩,rfl⟩,rfl⟩)
    (mem_sup_right (sum_mem ?_))
  intro i hi
  refine smul_mem _ _ (mem_hull _ ?_)
  rw [triExtra,hs]
  exact Set.mem_toFinset.mp hi

theorem products_lower (h : ExactTriangle c a b X Y Z) (hs : seen c X = s) :
    3 + finrank F₃ (synth a s).ker ≤ finrank F₃ (triProducts c b s X Y) +
      (triExtra c X Y).ncard := by
  have hl := (finrank_mono (h.reach_arm hs)).trans (dim_join _ _)
  rw [rows_dim,rPart_dim,h.center] at hl
  have hk : (synth a s).ker ≤ triProducts c b s X Y := by
    rw [← h.central_kernel hs];exact le_sup_left
  have hd := dim_map (synth a s) (triProducts c b s X Y)
  rw [inf_eq_right.mpr hk] at hd
  have hh : finrank F₃ (hull a (triExtra c X Y)) ≤ (triExtra c X Y).ncard :=
    width_le _ _
  omega

end ExactTriangle

theorem tri_synth_zero {v : s → F₃} (hv : v ∈ (synth a s).ker) (D : M F₃) :
    v ⬝ᵥ words a s D = 0 := by
  have he := congrArg (fun M => trace (M * D)) (LinearMap.mem_ker.mp hv)
  simp only [Fintype.linearCombination_apply,Matrix.sum_mul,trace_sum,Matrix.smul_mul,
    trace_smul,smul_eq_mul,Matrix.zero_mul,trace_zero] at he
  exact he

omit [Fintype I] in
theorem tri_words_flip (a : I → M F₃) (s : Set I) (D : M F₃) :
    words (flipList a) s D = words a s Dᵀ :=
  funext fun _ => read_flip _ _

omit [Fintype I] in
theorem tri_words_turn (a : I → M F₃) (s : Set I) (D : M F₃) :
    words (flipList a) s Dᵀ = words a s D := by rw [tri_words_flip,transpose_transpose]

omit [Fintype I] in
theorem tri_sign_cancel (c : I → M F₃) (hs : seen c X = s) (v : s → F₃) :
    words c s X * (words c s X * v) = v := by
  have ht : ∀ t : F₃, t ≠ 0 → t * t = 1 := by decide
  funext i
  rw [Pi.mul_apply,Pi.mul_apply,← mul_assoc,ht _ (show words c s X i ≠ 0 from hs.ge i.property),one_mul]

namespace ExactTriangle

theorem enlarged_orth (h : ExactTriangle c a b X Y Z) (hs : seen c X = s)
    {w v : s → F₃} (hw : w ∈ triProjection b s X)
    (hv : v ∈ triProjection (flipList a) s Xᵀ) :
    (words c s X * w) ⬝ᵥ v = 0 ∧ (words c s Z * w) ⬝ᵥ v = 0 ∧
      w ⬝ᵥ (words c s Y * v) = 0 := by
  have ha (u : s → F₃) (hu : u ∈ (synth a s).ker) : u ⬝ᵥ v = 0 := by
    obtain ⟨D,_,rfl⟩ := hv
    rw [tri_words_flip];exact tri_synth_zero hu _
  refine ⟨ha _ ((h.central_kernel hs).le ⟨w,hw,rfl⟩),ha _ (h.arm_kernel hs hw),?_⟩
  have he := h.dual.arm_kernel ((seen_transpose _ _).trans hs) hv
  rw [tri_words_turn] at he
  obtain ⟨D,_,rfl⟩ := hw
  rw [dotProduct_comm,← tri_words_turn b s D]
  exact tri_synth_zero he _

end ExactTriangle

omit [Fintype I] in
theorem tri_swap {J : Type} [Fintype J] (x y z u v : J → F₃) :
    (y * u) ⬝ᵥ (x * (z * v)) = (x * (z * u)) ⬝ᵥ (y * v) := by
  refine sum_congr rfl fun i _ => ?_
  simp only [Pi.mul_apply];ring

namespace ExactTriangle

theorem tri_orth (h : ExactTriangle c a b X Y Z) (hs : seen c X = s)
    {w v : s → F₃} (hw : w ∈ triProducts c b s X Y)
    (hvall : v ∈ triProducts (flipList c) (flipList a) s Xᵀ Zᵀ) :
    w ⬝ᵥ (words c s X * v) = 0 := by
  obtain ⟨_,⟨u,hu,rfl⟩,_,⟨u',hu',rfl⟩,rfl⟩ := mem_sup.mp hw
  obtain ⟨_,⟨v,hv,rfl⟩,_,⟨v',hv',rfl⟩,rfl⟩ := mem_sup.mp hvall
  obtain ⟨d,hd,he⟩ := h.quotient_product hs hu'
  rw [tri_words_turn,tri_words_turn]
  change ((words c s X * u + words c s Y * u') ⬝ᵥ (words c s X *
    (words c s X * v + words c s Z * v'))) = 0
  rw [mul_add,tri_sign_cancel c hs v,add_dotProduct,dotProduct_add,dotProduct_add,
    (h.enlarged_orth hs hu hv).1, dot_move,tri_sign_cancel c hs,
    ← dot_move,(h.enlarged_orth hs hu hv').2.1,dot_move _ u' v,
    (h.enlarged_orth hs hu' hv).2.2,tri_swap,← he,tri_sign_cancel c hs,
    (h.enlarged_orth hs hd hv').2.2]
  simp

/-- Count pure forms without choosing bases in the mixed cells. On
the central support, each side's projected evaluations and the
multiples by the other arm give two orthogonal enlarged codes. -/
theorem branches (h : ExactTriangle c a b X Y Z) :
    3 ≤ (triExtra c X Y).ncard + (triExtra c X Z).ncard := by
  let s := seen c X
  have hs : seen c X = s := rfl
  let B := triProducts (flipList c) (flipList a) s Xᵀ Zᵀ
  have hh := code_orth (A := triProducts c b s X Y)
    (B := B.map (scale (words c s X))) (by
      rintro w hw _ ⟨v,hv,rfl⟩
      exact h.tri_orth hs hw hv)
  rw [dim_inj _ _ (scale_inj (v := words c s X) (fun i => hs.ge i.property)),
    Set.fintypeCard_eq_ncard] at hh
  have ha := h.products_lower hs
  have hb := h.dual.products_lower ((seen_transpose _ _).trans hs)
  rw [triExtra_flip] at hb
  have he := synth_dim a s
  have he' := synth_dim (flipList b) s
  rw [flip_width] at he'
  have ht := h.tight
  rw [hs] at ht
  unfold B at hh
  omega

end ExactTriangle

end

end Lemmata.MatmulRank23.Ternary
