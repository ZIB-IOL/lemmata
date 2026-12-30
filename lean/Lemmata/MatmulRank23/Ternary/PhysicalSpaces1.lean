module

public import Lemmata.MatmulRank23.Ternary.RulingCapacity

/-!
# Weights and the spaces of opposite labels (1 of 2)
-/

@[expose] public section

namespace Lemmata.MatmulRank23.Ternary

open Matrix Module Submodule Finset
open scoped Classical

noncomputable section

section

variable {K I : Type} [Field K] {a b c : I → M K} {X Y Z : M K}
    {S T : Submodule K (M K)} {P Q L : Submodule K (V K)} {p x z q y u v r : V K}
    {s t w : Set I} {i j : I}

section

variable [Fintype I]

theorem matrix_reads (hb : width b s = 9) (hs : s.ncard ≤ 9) :
    Function.Surjective (words b s) := by
  have he : finrank K (words b s).range = 9 := (read_rank b s).trans hb
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  rw [finrank_fintype_fun_eq_card,Set.fintypeCard_eq_ncard]
  have := width_le b s
  omega

def evalColumn (x : V K) : M K →ₗ[K] V K where
  toFun Z := Z *ᵥ x
  map_add' _ _ := Matrix.add_mulVec _ _ _
  map_smul' _ _ := Matrix.smul_mulVec _ _ _

theorem evalColumn_ker (x : V K) :
    (evalColumn x).ker = byRows (normal (K ∙ x)) := by
  ext X
  change X *ᵥ x = 0 ↔ _
  constructor
  · intro hx
    refine mem_rows.mpr fun i y hy => ?_
    obtain ⟨t,rfl⟩ := mem_span_singleton.mp hy
    rw [dotProduct_smul,show X i ⬝ᵥ x = 0 from congrFun hx i,smul_zero]
  intro hx
  exact funext fun i => normal_mem.mp (mem_rows.mp hx i) _ (mem_span_singleton_self _)

end

def face (a : I → M K) (s : Set I) (p x : V K) :=
  {i ∈ s | a i *ᵥ p ∈ K ∙ x}

theorem face_subset : face a s p x ⊆ s := fun _ h => h.1

theorem hidden_line (hp : a i *ᵥ p = 0) : i ∉ active a (byCols (K ∙ p)) := by
  apply inactive.mpr
  rw [perp_cols,mem_rows]
  intro j u hu
  obtain ⟨t,rfl⟩ := mem_span_singleton.mp hu
  rw [dotProduct_smul,show a i j ⬝ᵥ p = 0 from congrFun hp j,smul_zero]

theorem mulVec_normal (h : X ∈ byRows (normal (K ∙ p))) : X *ᵥ p = 0 :=
  funext fun i => normal_mem.mp (mem_rows.mp h i) _ (mem_span_singleton_self p)

theorem face_orthogonal (hi : i ∈ face a s p x) (hq : q ∈ normal (K ∙ x)) :
    i ∉ seen a (dy p q) := by
  intro hn
  apply hn
  rw [dy,mul_vecMulVec,trace_vecMulVec,dotProduct_comm]
  exact normal_mem.mp hq _ hi.2

section

variable [Fintype I]

theorem synth_with_support (ht : t ⊆ s) (hY : Y ∈ hull b t) :
    ∃ w : s → K, synth b s w = Y ∧ ∀ i : s, i.val ∉ t → w i = 0 := by
  induction hY using Submodule.span_induction with
  | mem Y hy =>
    obtain ⟨i,hi,rfl⟩ := hy
    refine ⟨Pi.single ⟨i,ht hi⟩ 1,?_,?_⟩
    · simp [synth,Fintype.linearCombination_apply,Pi.single_apply,onSet]
    intro j hj
    exact Pi.single_eq_of_ne (by rintro rfl;exact hj hi) _
  | zero => exact ⟨0,map_zero _,fun _ _ => rfl⟩
  | add X Y _ _ hx hy =>
    obtain ⟨v,hv,hv'⟩ := hx
    obtain ⟨w,hw,hw'⟩ := hy
    exact ⟨v+w,by rw [map_add,hv,hw],fun i hi => by rw [Pi.add_apply,hv' _ hi,hw' _ hi,add_zero]⟩
  | smul r X _ hx =>
    obtain ⟨v,hv,hv'⟩ := hx
    exact ⟨r • v,by rw [map_smul,hv],fun i hi => by rw [Pi.smul_apply,hv' _ hi,smul_zero]⟩

end

/-- A rank-one projection of a test that survives after all interior
terms vanish under the same projection. -/
def Defect (a b : I → M K) (s : Set I) (Z : M K) : Prop :=
  ∃ (r y : V K), (Z *ᵥ y) ⬝ᵥ r ≠ 0 ∧
    ∀ i ∈ sᶜ, ∀ v : V K, trace (b i * dy v r) • (a i *ᵥ y) = 0

def rowFan (r : V K) : V K →ₗ[K] M K :=
  (transposeLinearEquiv Axis Axis K K).toLinearMap.comp (fan r)

theorem rowFan_apply (r v : V K) : rowFan r v = dy v r := transpose_vecMulVec r v

section

variable [Fintype I]

/-- On the exterior support of any defect the projected b labels
must span a three-dimensional space. -/
theorem Formula.defect_width (h : Formula a b c) (hd : Defect a b s Z)
    (ht : s ∩ seen c Z ⊆ t) :
    3 ≤ width b t ∧ ∀ v : V K, (∀ i ∈ t, b i *ᵥ v = 0) → v = 0 := by
  obtain ⟨r,y,hr,hkill⟩ := hd
  have he (v : V K) (hv : ∀ i ∈ t, trace (b i * dy v r) = 0) : v = 0 := by
    have hh : (dy v r * Z) *ᵥ y = 0 := by
      rw [h.cycle.output,Matrix.sum_mulVec]
      apply sum_eq_zero
      intro i _
      rw [smul_mulVec]
      by_cases hi : i ∈ s
      · by_cases hz : trace (c i * Z) = 0
        · rw [hz,mul_zero,zero_smul]
        rw [hv i (ht ⟨hi,hz⟩),zero_mul,zero_smul]
      rw [mul_comm,mul_smul,hkill i hi v,smul_zero]
    rw [← mulVec_mulVec,dy,vecMulVec_mulVec,dotProduct_comm] at hh
    exact (smul_eq_zero.mp hh).resolve_left (by simpa using hr)
  constructor
  · have hinj : Function.Injective ((words b t).comp (rowFan r)) := by
      apply LinearMap.ker_eq_bot.mp
      apply LinearMap.ker_eq_bot'.mpr
      intro v hv
      rw [LinearMap.comp_apply,rowFan_apply] at hv
      exact he v (fun i hi => congrFun hv ⟨i,hi⟩)
    have hh := finrank_mono (LinearMap.range_comp_le_range (rowFan r) (words b t))
    rw [LinearMap.finrank_range_of_inj hinj,dimV,words,read_rank] at hh
    exact hh
  intro v hv
  apply he v
  intro i hi
  rw [dy,mul_vecMulVec,hv i hi,zero_vecMulVec,trace_zero]

end

/-- The dual vector to the first of two independent directions,
annihilating the second one. -/
theorem Apart.dual_first (h : Apart K p x) :
    ∃ u : V K, p ⬝ᵥ u = 1 ∧ x ⬝ᵥ u = 0 := by
  obtain ⟨u,hu,hu'⟩ : ∃ u ∈ normal (K ∙ x), p ⬝ᵥ u ≠ 0 := by
    by_contra! h'
    have hp : p ∈ normal (normal (K ∙ x)) := normal_mem.mpr h'
    rw [normal_normal] at hp
    exact h.symm.2 hp
  refine ⟨(p ⬝ᵥ u)⁻¹ • u,?_,?_⟩
  · rw [dotProduct_smul,smul_eq_mul,inv_mul_cancel₀ hu']
  rw [dotProduct_smul,dotProduct_comm x u,normal_mem.mp hu x (mem_span_singleton_self x),smul_zero]

theorem Apart.shear (h : Apart K x p) (d : K) : Apart K x (p - d • x) := by
  refine ⟨h.1,fun hp => h.2 ?_⟩
  simpa using add_mem hp (smul_mem _ d (mem_span_singleton_self x))

theorem Apart.rescale (h : Apart K x p) {d : K} (hd : d ≠ 0) : Apart K x (d • p) :=
  ⟨h.1,fun hp => h.2 (((K ∙ x).smul_mem_iff hd).mp hp)⟩

theorem hyperplane_functional (hP : finrank K P = 2) (hQ : finrank K Q = 2)
    (hs : S ≤ rectangle P Q) (hd : finrank K S = 3) :
    ∃ f : M K →ₗ[K] K, S = rectangle P Q ⊓ f.ker ∧
      ∃ x ∈ P, ∃ y ∈ Q, f (dy x y) ≠ 0 := by
  have he : finrank K (rectangle P Q) = 4 := by rw [rect_dim hP,hQ]
  obtain ⟨X,hX,hX'⟩ := outside (A := rectangle P Q) (B := S) (by omega)
  obtain ⟨Z,hZ,hz⟩ := separator hX'
  let f := pairing Z
  have h₀ : f X ≠ 0 := by
    change trace (Z * X) ≠ 0
    rwa [trace_mul_comm]
  have h₁ : S ≤ rectangle P Q ⊓ f.ker :=
    le_inf hs fun _ hy => mem_perp.mp hZ _ hy
  have h₂ : rectangle P Q ⊓ f.ker < rectangle P Q :=
    lt_of_le_not_ge inf_le_left (fun h => h₀ (h hX).2)
  have := finrank_lt_finrank_of_lt h₂
  have := finrank_mono h₁
  refine ⟨f,Submodule.eq_of_le_of_finrank_eq h₁ (by omega),?_⟩
  by_contra! hn
  exact h₀ (rect_le hP (Q := Q) (S := f.ker) hn hX)

theorem hyperplane_axes (hP : finrank K P = 2) (hQ : finrank K Q = 2)
    {f : M K →ₗ[K] K} (hx : x ∈ P) (hy : y ∈ Q) (hxy : f (dy x y) ≠ 0) :
    ∃ p ∈ P, ∃ q ∈ Q, Apart K x p ∧ Apart K y q ∧
      f (dy p y) = 0 ∧ f (dy x q) = 0 := by
  have hx0 : x ≠ 0 := by intro h;apply hxy;rw [h,dy,zero_vecMulVec,map_zero]
  have hy0 : y ≠ 0 := by intro h;apply hxy;rw [h,dy,vecMulVec_zero,map_zero]
  obtain ⟨u,hu,hxu⟩ := pair_inside hP.ge hx hx0
  obtain ⟨v,hv,hyv⟩ := pair_inside hQ.ge hy hy0
  let d := f (dy u y) / f (dy x y)
  let e := f (dy x v) / f (dy x y)
  refine ⟨u - d • x,sub_mem hu (smul_mem _ _ hx),v - e • y,sub_mem hv (smul_mem _ _ hy),
    hxu.shear _,hyv.shear _,?_,?_⟩
  · have he : dy (u - d • x) y = dy u y - d • dy x y := by
      rw [dy,dy,dy,sub_vecMulVec,smul_vecMulVec]
    rw [he,map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ hxy,sub_self]
  have he : dy x (v - e • y) = dy x v - e • dy x y := by
    rw [dy,dy,dy,vecMulVec_sub,vecMulVec_smul]
  rw [he,map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ hxy,sub_self]

/-- Both possible normal ranks lead to the same pair of slices. -/
theorem corner_pair (hP : finrank K P = 2) (hQ : finrank K Q = 2)
    (hs : S ≤ rectangle P Q) (hd : finrank K S = 3) :
    ∃ p x q y : V K, Apart K p x ∧ Apart K q y ∧
      dy p y ∈ S ∧ dy p q + dy x y ∈ S := by
  obtain ⟨f,rfl,x,hx,y,hy,hxy⟩ := hyperplane_functional hP hQ hs hd
  obtain ⟨p,hp,q,hq,hxp,hyq,hpy,hxq⟩ := hyperplane_axes hP hQ hx hy hxy
  by_cases hpq : f (dy p q) = 0
  · exact ⟨p,x,y,q,hxp.symm,hyq,⟨dy_rect hp hq,hpq⟩,
      add_mem (show dy p y ∈ rectangle P Q ⊓ f.ker from ⟨dy_rect hp hy,hpy⟩) ⟨dy_rect hx hq,hxq⟩⟩
  let d := -f (dy p q) / f (dy x y)
  have hd0 : d ≠ 0 := div_ne_zero (neg_ne_zero.mpr hpq) hxy
  refine ⟨p,d • x,q,y,hxp.symm.rescale hd0,hyq.symm,⟨dy_rect hp hy,hpy⟩,
    ⟨add_mem (dy_rect hp hq) (dy_rect (smul_mem _ _ hx) hy),?_⟩⟩
  have he : dy (d • x) y = d • dy x y := smul_vecMulVec _ _ _
  change f (dy p q + dy (d • x) y) = 0
  rw [he,map_add,map_smul,smul_eq_mul,div_mul_cancel₀ _ hxy,add_neg_cancel]

theorem corner_values (hP : finrank K P = 2) (hQ : finrank K Q = 2)
    (hs : S ≤ rectangle P Q) (hd : finrank K S = 3) :
    ∃ X ∈ S, ∃ Y ∈ S, ∃ u v p x : V K, Apart K p x ∧
      X *ᵥ u = p ∧ X *ᵥ v = x ∧ Y *ᵥ u = 0 ∧ Y *ᵥ v = p := by
  obtain ⟨p,x,q,y,hpx,hqy,hY,hX⟩ := corner_pair hP hQ hs hd
  obtain ⟨u,hqu,hyu⟩ := hqy.dual_first
  obtain ⟨v,hyv,hqv⟩ := hqy.symm.dual_first
  exact ⟨_,hX,_,hY,u,v,p,x,hpx,by simp [dy,vecMulVec_mulVec,add_mulVec,hqu,hyu],
    by simp [dy,vecMulVec_mulVec,add_mulVec,hqv,hyv],by simp [dy,vecMulVec_mulVec,hyu],by simp [dy,vecMulVec_mulVec,hyv]⟩

section

variable {W : Type} [AddCommGroup W] [Module K W] [FiniteDimensional K W]

theorem two_relation_bound {E F : V K →ₗ[K] W} {N : Submodule K W}
    (he : E.range ≤ N) (hf : F.range ≤ N)
    (hi : ∀ r ∈ E.ker, F r ∈ E.range → r = 0) : 3 ≤ finrank K N := by
  let f := (E.range.mkQ.comp F).domRestrict E.ker
  have hh : Function.Injective f := by
    refine LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_)
    rintro ⟨r,hr⟩ h
    exact Subtype.ext (hi r hr (by rwa [← Submodule.Quotient.mk_eq_zero]))
  have hl : f.range ≤ N.map E.range.mkQ := by
    rintro _ ⟨r,rfl⟩
    exact ⟨F r.val,hf ⟨r.val,rfl⟩,rfl⟩
  have hm := finrank_mono hl
  rw [LinearMap.finrank_range_of_inj hh] at hm
  have hd := dim_map E.range.mkQ N
  rw [ker_mkQ,inf_eq_right.mpr he] at hd
  have hn := E.finrank_range_add_finrank_ker
  rw [dimV] at hn
  omega

end

def corner_words (a b : I → M K) (s : Set I) (X : M K) (u : V K) :
    V K →ₗ[K] (s → K) :=
  (scale (words a s X)).comp ((words b s).comp (fan u))

theorem corner_words_apply (a b : I → M K) (s : Set I) (X : M K) (u r : V K) :
    corner_words a b s X u r = words a s X * words b s (dy u r) := rfl

section

variable [Fintype I]

theorem Gives.corner_out (hX : Gives a b c s X) (u r : V K) :
    synth c s (corner_words a b s X u r) = dy (X *ᵥ u) r := by
  rw [corner_words_apply,hX.factor,dy,dy,mul_vecMulVec]

omit [Fintype I] in
theorem corner_vanish {x y w v u : I → K}
    (h₁ : y * u = 0) (h₂ : y * v - x * u = y * w) : x * u = 0 := by
  funext i
  have he : y i * u i = 0 := congrFun h₁ i
  have hf : y i * v i - x i * u i = y i * w i := congrFun h₂ i
  rcases mul_eq_zero.mp he with hi|hi
  · simpa [hi] using hf
  exact show x i * u i = 0 from by rw [hi,mul_zero]

/-- The two rows of the repeated nilpotent slice give three relations
in addition to the six-dimensional image of multiplication. -/
theorem corner_relations (hX : Gives a b c s X) (hY : Gives a b c s Y)
    (hu : X *ᵥ u = p) (hu' : Y *ᵥ u = 0) (hv' : Y *ᵥ v = p) (hp : p ≠ 0) :
    3 ≤ finrank K (synth c s).ker := by
  let E := corner_words a b s Y u
  let F := corner_words a b s Y v - corner_words a b s X u
  refine two_relation_bound (E := E) (F := F) ?_ ?_ ?_
  · rintro _ ⟨r,rfl⟩
    unfold E
    rw [LinearMap.mem_ker,hY.corner_out,hu',dy,zero_vecMulVec]
  · rintro _ ⟨r,rfl⟩
    unfold F
    rw [LinearMap.mem_ker,LinearMap.sub_apply,map_sub,hY.corner_out,hX.corner_out,
      hv',hu,sub_self]
  rintro r hr ⟨t,ht⟩
  have he : corner_words a b s X u r = 0 :=
    corner_vanish (show words a s Y * words b s (dy u r) = 0 from hr)
      (show words a s Y * words b s (dy v r) - words a s X * words b s (dy u r) =
        words a s Y * words b s (dy u t) from ht.symm)
  have hh := hX.corner_out u r
  rw [he,map_zero,hu] at hh
  exact dy_inj hp (hh.symm.trans (vecMulVec_zero p).symm)

theorem Computes.square_hyperplane (h : Computes a b c s S)
    (hP : finrank K P = 2) (hQ : finrank K Q = 2)
    (hs : S ≤ rectangle P Q) (hd : finrank K S = 3) : 9 ≤ s.ncard := by
  obtain ⟨X,hX,Y,hY,u,v,p,x,hpx,hu,hv,hu',hv'⟩ := corner_values hP hQ hs hd
  have he := corner_relations (h hX) (h hY) hu hu' hv' hpx.1
  have hm : K ∙ p ⊔ K ∙ x ≤ cPart X := sup_le
    ((span_singleton_le_iff_mem _ _).mpr ⟨u,hu⟩)
    ((span_singleton_le_iff_mem _ _).mpr ⟨v,hv⟩)
  have hw := finrank_mono
    ((cols_sub hm).trans (h hX).left_space)
  rw [cols_dim,hpx.dim] at hw
  have := synth_dim c s
  change 3 * 2 ≤ width c s at hw
  omega

variable (I) in
theorem square_hyperplane_lb (hP : finrank K P = 2) (hQ : finrank K Q = 2)
    (hs : S ≤ rectangle P Q) (hd : finrank K S = 3) : Cost I S 9 :=
  fun _ _ _ _ h => h.square_hyperplane hP hQ hs hd

end

theorem Defect.outside_columns (ha : hull b sᶜ ≤ byCols Q) (hQ : finrank K Q = 2)
    (hz : Z ∉ byCols Q) : Defect a b s Z := by
  obtain ⟨Y,hY,hy⟩ := separator hz
  have hr : Y.rank = 1 := by
    rw [perp_cols] at hY
    exact pure_rows (normal_line hQ) le_rfl _ hY (by intro h;apply hy;simp [h])
  obtain ⟨y,r,hy0,_,rfl⟩ := as_dy hr
  rw [dy,mul_vecMulVec,trace_vecMulVec] at hy
  rw [perp_cols,dy_rows_iff hy0] at hY
  refine ⟨r,y,hy,fun i hi v => ?_⟩
  have hv : dy v r ∈ perp (byCols Q) := by rw [perp_cols];exact dy_rows hY v
  rw [mem_perp'.mp hv _ (ha (mem_hull b hi)),zero_smul]

variable [Fintype I]

variable (I) in
theorem three_lb (hp : finrank K P = 2) (hl : S ≤ byCols P)
    (hd : 3 ≤ finrank K S) : Cost I S 9 := by
  intro a b c s h
  by_cases hh : 4 ≤ finrank K S
  · exact (show 9 ≤ 11 by decide).trans (four_lb I hp hl hh h)
  by_cases hr : finrank K (rightDirs S) = 3
  · rw [← h.right_full hr]; exact width_le _ _
  have he := rect_bound hp hl
  have ht := (rightDirs S).finrank_le
  rw [dimV] at ht
  exact h.square_hyperplane hp (show finrank K (rightDirs S) = 2 by omega)
    (le_inf hl (right_min.mp le_rfl)) (by omega)

end

section

variable {K I : Type} [Field K] [Fintype I] {a b c : I → M K} {X Y Z : M K}
    {S T L : Family K} {P Q : Lines K} {p q r : V K}
    {s t u : Set I} {i j : I}

theorem Formula.side_cut (h : Formula a b c) (hn : Fintype.card I ≤ 22)
    (hx : X.rank = 1) (hw : width b (seen a X) ≤ 3) : wt a X + 18 ≤ Fintype.card I := by
  have he := (h.gives (Set.Subset.refl (seen a X))).right_space
  have hp := (rPart_dim X).trans hx
  have hh : hull b (seen a X) ≤ byRows (rPart X) :=
    (Submodule.eq_of_le_of_finrank_eq he
      (le_antisymm (finrank_mono he) (by rw [rows_dim,hp];exact hw))).ge
  have := h.cycle.ruling_capacity hn hp hh
  have := ncard_parts (seen a X)
  unfold wt;omega

theorem Formula.side_five (h : Formula a b c) (hn : Fintype.card I ≤ 21)
    (hx : X.rank = 1) (hw : width b (seen a X) ≤ 4) : wt a X ≤ 5 := by
  have := h.cycle.four_cut (by omega) ((rPart_dim X).trans hx)
    (h.gives (Set.Subset.refl (seen a X))).right_space hw
  have := ncard_parts (seen a X)
  unfold wt;omega

theorem Formula.small_twenty_one (h : Formula a b c) (hn : Fintype.card I ≤ 21)
    (hx : X.rank = 1) :
    wt a X = 3 ∨ (wt a X = 5 ∧ width b (seen a X) = 4 ∧ width c (seen a X) = 4) ∨
      (7 ≤ wt a X ∧ 5 ≤ width b (seen a X) ∧ 5 ≤ width c (seen a X)) := by
  have hn' : Fintype.card I ≤ 22 := by omega
  have hp := h.flip.side_cut hn' (X := Xᵀ) (by rwa [rank_transpose])
  have hq := h.flip.side_five hn (X := Xᵀ) (by rwa [rank_transpose])
  rw [seen_transpose,flip_width,wt_transpose] at hp hq
  have := h.side_cut hn' hx
  have := h.side_five hn hx
  have := h.initial X hx
  have he := h.factor_rank X
  rw [hx] at he
  omega

variable {a b c : I → M F₃} {X : M F₃}

theorem MinBound.nine_width (h : MinBound a b c 9) (hn : Fintype.card I ≤ 22)
    (hx : X.rank = 1) : 6 ≤ width b (seen a X) ∧ 6 ≤ width c (seen a X) := by
  have ht : 3 * Fintype.card I < 33 + 4*9 := by omega
  have hh : Fintype.card F₃ = 3 := by decide
  have hp := h.flip.small_of_five hh (X := Xᵀ) (by rwa [rank_transpose]) ht
  rw [seen_transpose,flip_width,wt_transpose] at hp
  have := h.small_of_five hh hx ht
  have := h.fst X hx
  omega

end

section

variable {K I : Type} [Field K] {a b c : I → M K} {X Y Z : M K}
    {S T : Family K} {P Q L : Lines K} {p x z q y u v r : V K}
    {s t w : Set I} {i j : I}

theorem pencil_dim_rows (hQ : finrank K Q = 1) (hP : finrank K P = 2) :
    finrank K (rectangle Q P) = 2 := by
  obtain ⟨q,hq,rfl⟩ := line_shape hQ
  rw [ray_rectangle _ hq,dim_inj _ _ (dy_inj hq),hP]

variable [Fintype I]

variable (I) in
theorem pencil_cost_rows (hQ : finrank K Q = 1) (hP : finrank K P = 2) :
    Cost I (rectangle Q P) 6 := by
  intro a b c s h
  have he := h.on_ruling hQ inf_le_left
  rwa [pencil_dim_rows hQ hP] at he

end

section

variable {K I : Type} [Field K] {a b c : I → M K} {X Y Z : M K}
    {S T : Submodule K (M K)} {P Q L : Submodule K (V K)} {p x z q y u v r : V K}
    {s t w : Set I} {i j : I}

theorem Apart.plus (h : Apart K X Y) : Apart K X (X + Y) := by
  refine ⟨h.1,fun hz => h.2 ?_⟩
  simpa using sub_mem hz (mem_span_singleton_self X)

theorem Apart.minus (h : Apart K X Y) : Apart K X (X - Y) := by
  refine ⟨h.1,fun hz => h.2 ?_⟩
  simpa using sub_mem (mem_span_singleton_self X) hz

theorem Apart.seen_union (h : Apart K X Y) (hd : finrank K S = 2)
    (hx : X ∈ S) (hy : Y ∈ S) (a : I → M K) :
    seen a X ∪ seen a Y = active a S := by
  refine Set.Subset.antisymm (Set.union_subset (seen_active a hx) (seen_active a hy)) ?_
  rintro i ⟨Z,hZ,hi⟩
  by_contra hn
  obtain ⟨r,t,rfl⟩ := h.expand hd hx hy hZ
  have he : trace (a i * X) = 0 := by_contra fun h => hn (Or.inl h)
  have hf : trace (a i * Y) = 0 := by_contra fun h => hn (Or.inr h)
  exact hi (by simp [Matrix.mul_add,he,hf])

theorem Apart.add_nonzero (h : Apart K X Y) : X + Y ≠ 0 := h.plus.ne

theorem Apart.sub_nonzero (h : Apart K X Y) : X - Y ≠ 0 := h.minus.ne

variable [Fintype I]

variable {a b c : I → M F₃} {X Y Z : M F₃} {p : V F₃} {Q : Lines F₃}

private theorem ternary_four_weights (r t : F₃) :
    (if r ≠ 0 then 1 else 0 : ℕ) + (if t ≠ 0 then 1 else 0) +
    (if r+t ≠ 0 then 1 else 0) + (if r-t ≠ 0 then 1 else 0) =
    3 * (if r ≠ 0 ∨ t ≠ 0 then 1 else 0) := by
  revert r t
  decide

theorem four_weights (a : I → M F₃) (X Y : M F₃) :
    wt a X + wt a Y + wt a (X+Y) + wt a (X-Y) = 3 * (seen a X ∪ seen a Y).ncard := by
  rw [wtSum,wtSum,wtSum,wtSum,← ncardSum,Finset.mul_sum,
    ← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_add,Matrix.mul_sub,trace_add,trace_sub]
  convert ternary_four_weights (trace (a i * X)) (trace (a i * Y)) using 1 <;> congr!

end

variable {K I : Type} [Field K] [Fintype I] {a b c : I → M K} {X Y Z : M K}
    {S T L : Family K} {P Q : Lines K} {p q r : V K}
    {s t u : Set I} {i j : I}

omit [Fintype I] in
theorem dim_shortened (b : I → M K) (s t : Set I) :
    width b s ≤ finrank K ((perp (hull b t)).map (words b (s \ t))) + width b t := by
  have he : perp (hull b t) ⊓ (words b (s \ t)).ker ≤ perp (hull b s) := by
    rw [words,read_ker]
    rintro X ⟨ht,hu⟩
    refine mem_perp_hull.mpr fun i hi => ?_
    by_cases h : i ∈ t
    · exact mem_perp_hull.mp ht _ h
    exact mem_perp_hull.mp hu _ ⟨hi,h⟩
  have := finrank_mono he
  have := dim_perp_hull b t
  have := dim_perp_hull b s
  have := dim_map (words b (s \ t)) (perp (hull b t))
  omega

theorem sublist_sum (s t : Set I) (g : I → K) (h : ∀ i ∈ t, g i = 0) :
    (∑ i : ↥(s \ t), g i.val) = ∑ i : s, g i.val := by
  refine Eq.trans (sum_subtype (p := (· ∈ s \ t)) (s \ t).toFinset (fun _ => Set.mem_toFinset) g).symm ?_
  refine Eq.trans ?_ (sum_subtype (p := (· ∈ s)) s.toFinset (fun _ => Set.mem_toFinset) g)
  apply Finset.sum_subset
  · intro j hj
    exact Set.mem_toFinset.mpr (Set.mem_toFinset.mp hj).1
  intro j hj hn
  apply h
  by_contra ht
  exact hn (Set.mem_toFinset.mpr ⟨Set.mem_toFinset.mp hj,ht⟩)

theorem Formula.local_zero (h : Formula a b c) (hx : X ∈ byCols P)
    (hs : seen a X ⊆ s) (hy : Y ∈ perp (hull b t)) (hz : Z ∈ perp (byCols P)) :
    words b (s \ t) Y ⬝ᵥ (words a (s \ t) X * words c (s \ t) Z) = 0 := by
  have he := (h.gives hs).words_dot Y Z
  rw [mem_perp'.mp hz _ (cols_sends le_rfl hx Y)] at he
  rw [← he,dotProduct,dotProduct]
  let g := fun i => trace (b i * Y) * (trace (a i * X) * trace (c i * Z))
  change (∑ i : ↥(s \ t), g i.val) = ∑ i : s, g i.val
  apply sublist_sum
  intro i ht
  dsimp only [g]
  rw [mem_perp_hull.mp hy i ht,zero_mul]

theorem two_orthogonal {A : Space K I} {x y : I → K}
    (hx : ∀ w ∈ A, w ⬝ᵥ x = 0) (hy : ∀ w ∈ A, w ⬝ᵥ y = 0)
    (hi : x i ≠ 0) (hj : x j = 0) (hj' : y j ≠ 0) :
    finrank K A + 2 ≤ Fintype.card I := by
  have ha : Apart K x y := by
    refine ⟨fun he => hi (congrFun he _),fun h => ?_⟩
    obtain ⟨t,rfl⟩ := mem_span_singleton.mp h
    exact hj' (by rw [Pi.smul_apply,hj,smul_zero])
  rw [← ha.dim]
  refine code_orth (fun w hw z hz => ?_)
  have he : K ∙ x ⊔ K ∙ y ≤ (dotProductBilin K K w).ker :=
    sup_le ((span_singleton_le_iff_mem _ _).mpr (hx _ hw))
      ((span_singleton_le_iff_mem _ _).mpr (hy _ hw))
  exact he hz

theorem Formula.lost_pair (h : Formula a b c) (hs : active a (byCols P) ⊆ s)
    (hi : i ∈ s \ t) (hj : j ∈ s \ t) (hci : c i ∉ byCols P) (hcj : c j ∉ byCols P)
    (hx : X ∈ byCols P) (hxi : i ∈ seen a X) (hxj : j ∉ seen a X)
    (hy : Y ∈ byCols P) (hyj : j ∈ seen a Y) :
    width b s + 2 ≤ (s \ t).ncard + width b t := by
  obtain ⟨U,hu,hui⟩ := separator hci
  obtain ⟨V,hv,hvj⟩ := separator hcj
  let A := (perp (hull b t)).map (words b (s \ t))
  have ho (Z : M K) (hz : Z ∈ byCols P) (D : M K) (hd : D ∈ perp (byCols P)) :
      ∀ w ∈ A, w ⬝ᵥ (words a (s \ t) Z * words c (s \ t) D) = 0 := by
    rintro _ ⟨W,hw,rfl⟩
    exact h.local_zero hz ((seen_active _ hz).trans hs) hw hd
  have hh := two_orthogonal (I := ↥(s \ t)) (i := ⟨i,hi⟩) (j := ⟨j,hj⟩) (ho X hx U hu) (ho Y hy V hv)
    (mul_ne_zero hxi hui) (show trace (a j * X) * trace (c j * U) = 0 by
       rw [not_not.mp hxj,zero_mul]) (mul_ne_zero hyj hvj)
  rw [Set.fintypeCard_eq_ncard] at hh
  have := dim_shortened b s t
  unfold A at hh
  omega

end

end Lemmata.MatmulRank23.Ternary
