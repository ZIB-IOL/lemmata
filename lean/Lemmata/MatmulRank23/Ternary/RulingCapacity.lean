module

public import Lemmata.MatmulRank23.Ternary.BlockCosts

/-!
# Bounds for a ruling and a pencil
-/

@[expose] public section

namespace Lemmata.MatmulRank23.Ternary.High

open Matrix Module Submodule Finset
open scoped Classical

noncomputable section

variable {K E I : Type} [Field K] [AddCommGroup E] [Module K E]
    [FiniteDimensional K E] [Fintype I]

def dotDual : (I → K) ≃ₗ[K] Dual K (I → K) :=
  LinearEquiv.ofInjectiveOfFinrankEq (dotProductBilin K K)
    (LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr
      (fun _ hx => zero_of_dot fun y => DFunLike.congr_fun hx y)))
    Subspace.dual_finrank_eq.symm

def ann (R : Space K I) := R.dualAnnihilator.comap dotDual.toLinearMap

variable {N R U : Space K I} {x : I → K}

theorem mem_ann : x ∈ ann R ↔ ∀ y ∈ R, x ⬝ᵥ y = 0 := mem_dualAnnihilator _

theorem ann_dim (R : Space K I) : finrank K R + finrank K (ann R) = Fintype.card I := by
  rw [ann,comap_equiv_eq_map_symm,dim_inj _ _ dotDual.symm.injective,
    Subspace.finrank_add_finrank_dualAnnihilator_eq,finrank_fintype_fun_eq_card]

theorem ann_le : R ≤ ann U ↔ U ≤ ann R := by
  have hh (A B : Space K I) (h : A ≤ ann B) : B ≤ ann A :=
    fun _ hx => mem_ann.mpr fun _ hy => (dotProduct_comm _ _).trans (mem_ann.mp (h hy) _ hx)
  exact ⟨hh _ _,hh _ _⟩

@[simp] theorem ann_ann (R : Space K I) : ann (ann R) = R := by
  apply (Submodule.eq_of_le_of_finrank_eq (ann_le.mpr le_rfl) _).symm
  have := ann_dim R
  have := ann_dim (ann R)
  omega

/-- Rank-nullity after restriction on the source and reduction modulo N in
the target, stated in ambient subspaces. -/
theorem mod_dim (N : Space K I) (f : E →ₗ[K] (I → K)) (C : Submodule K E) :
    finrank K (C.map f ⊔ N : Space K I) + finrank K (C ⊓ N.comap f : Submodule K E) =
      finrank K C + finrank K N := by
  have he := dim_map f C
  have hl := dim_map f (C ⊓ N.comap f)
  have hh := finrank_sup_add_finrank_inf_eq (C.map f) N
  have hk : f.ker ≤ N.comap f :=
    fun _ hx => Submodule.mem_comap.mpr ((LinearMap.mem_ker.mp hx).symm ▸ zero_mem N)
  rw [inf_assoc,inf_eq_right.mpr hk,← map_inf_eq_map_inf_comap] at hl
  omega

theorem mod_dim_full (N : Space K I) (f : E →ₗ[K] (I → K)) :
    finrank K (f.range ⊔ N : Space K I) + finrank K (N.comap f) =
      finrank K E + finrank K N := by
  have h := mod_dim N f ⊤
  rwa [Submodule.map_top,top_inf_eq,finrank_top] at h

theorem span_dim (h : N ≤ U) (hd : finrank K U ≤ finrank K N + 1)
    (hx : x ∈ U) (hn : x ∉ N) : U = N ⊔ K ∙ x := by
  have hl := sup_le h ((span_singleton_le_iff_mem _ _).mpr hx)
  have he := finrank_mono hl
  exact (Submodule.eq_of_le_of_finrank_eq hl (le_antisymm he
    (by rw [dim_extend hn];exact hd))).symm

end

end Lemmata.MatmulRank23.Ternary.High

namespace Lemmata.MatmulRank23.Ternary.QCount

open Matrix Module Submodule
open scoped Classical

noncomputable section

variable {K I : Type} [Field K] {a : I → M K} {p q : V K}
    {m : V K →ₗ[K] (I → K)} {Q : Space K I} {x : I → K} {i j : I}

/-- Recorded zero positions of one word, ignoring positions inactive on the code. -/
def missed {E : Type} [Zero E] (J : Set I) (x : I → E) := {i | i ∈ J ∧ x i = 0}

theorem proportional (hm : ∀ i v, m v i = (a i *ᵥ p) ⬝ᵥ v) (hq : ∀ i, m q i ≠ 0)
    (h : ∀ v, m v j * m q i = m v i * m q j) :
    a j *ᵥ p ∈ K ∙ (a i *ᵥ p) := by
  refine mem_span_singleton.mpr ⟨m q j / m q i,?_⟩
  funext k
  let v : V K := Pi.single k 1
  have hv (l : I) : m v l = (a l *ᵥ p) k := (hm l v).trans (dotProduct_single_one _ k)
  rw [Pi.smul_apply,smul_eq_mul,← hv i,← hv j,div_mul_eq_mul_div,div_eq_iff (hq i),
    mul_comm,h]

theorem direction_dim (hm : ∀ i v, m v i = (a i *ᵥ p) ⬝ᵥ v) (hq : ∀ i, m q i ≠ 0)
    (i : I) : finrank K (K ∙ (a i *ᵥ p)) = 1 := by
  apply finrank_span_singleton
  intro hn
  exact hq i (by rw [hm,hn,zero_dotProduct])

end

end Lemmata.MatmulRank23.Ternary.QCount

namespace Lemmata.MatmulRank23.Ternary

open Matrix Module Submodule Finset
open scoped Classical

noncomputable section

section

variable {K I : Type} [Field K] {a b c : I → M K} {X Y Z : M K}
    {S T : Submodule K (M K)} {P Q L : Submodule K (V K)} {p x z : V K}
    {s t u : Set I} {i j : I}

/- A projective group on a generic column of a block consists either of
forms proportional on the block or of forms with one common image line.
Three short directions suffice to make that distinction. -/

theorem direction_multiple (hL : finrank K L = 1) (hx : x ∈ L) (hx0 : x ≠ 0) (hp : p ∈ L) :
    ∃ d : K, d • x = p := by
  have he := Submodule.eq_of_le_of_finrank_eq ((span_singleton_le_iff_mem _ _).mpr hx)
    ((finrank_span_singleton hx0).trans hL.symm)
  exact mem_span_singleton.mp (he.symm ▸ hp)

theorem agree_on_plane (hP : finrank K P = 2) (hp : p ∈ P) (hx : x ∈ P) (hx' : Apart K p x)
    {d : K} (ha : d • (X *ᵥ p) = Y *ᵥ p) (hb : d • (X *ᵥ x) = Y *ᵥ x) :
    ∀ v ∈ P, d • (X *ᵥ v) = Y *ᵥ v := by
  intro v hv
  obtain ⟨r,t,rfl⟩ := hx'.expand hP hp hx hv
  rw [mulVec_add,mulVec_add,mulVec_smul,mulVec_smul,mulVec_smul,mulVec_smul,
    smul_add,smul_comm d r,smul_comm d t,ha,hb]

theorem agree_three_lines (hP : finrank K P = 2) (hp : p ∈ P) (hx : x ∈ P) (hz : z ∈ P)
    (hpx : Apart K p x) (hpz : Apart K p z) (hxz : Apart K x z)
    (hn : Apart K (X *ᵥ p) (X *ᵥ x)) {d e f : K}
    (hd : d • (X *ᵥ p) = Y *ᵥ p) (he : e • (X *ᵥ x) = Y *ᵥ x)
    (hf : f • (X *ᵥ z) = Y *ᵥ z) : d = e := by
  obtain ⟨r,t,rfl⟩ := hpx.expand hP hp hx hz
  have hr : r ≠ 0 := by
    intro h
    exact hxz.2 (mem_span_singleton.mpr ⟨t,by rw [h,zero_smul,zero_add]⟩)
  have ht : t ≠ 0 := by
    intro h
    exact hpz.2 (mem_span_singleton.mpr ⟨r,by rw [h,zero_smul,add_zero]⟩)
  rw [mulVec_add,mulVec_add,mulVec_smul,mulVec_smul,mulVec_smul,mulVec_smul,
    ← hd,← he,smul_add,smul_comm f r,smul_comm f t] at hf
  have hh := hn.cancel (r * (f - d)) (t * (f - e)) (by
    simp only [mul_smul,sub_smul,smul_sub]
    rw [← add_sub_add_comm,hf,sub_self])
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hh.1).resolve_left hr)).symm.trans
    (sub_eq_zero.mp ((mul_eq_zero.mp hh.2).resolve_left ht))

def oneImage (a : I → M K) (P : Lines K) (t : Set I) :=
  ∃ L : Lines K, finrank K L = 1 ∧ ∀ i ∈ t, ∀ v ∈ P, a i *ᵥ v ∈ L

def oneForm (a : I → M K) (P : Lines K) (t : Set I) :=
  ∃ X : M K, ∀ j ∈ t, ∃ d : K, ∀ v ∈ P, d • (X *ᵥ v) = a j *ᵥ v

def atLine (a : I → M K) (p : V K) (t : Set I) :=
  ∃ L : Lines K, finrank K L = 1 ∧ ∀ i ∈ t, a i *ᵥ p ∈ L

theorem direction_shape (hP : finrank K P = 2) (hp : p ∈ P) (hx : x ∈ P) (hz : z ∈ P)
    (hpx : Apart K p x) (hpz : Apart K p z) (hxz : Apart K x z)
    (ha : ∀ i ∈ t, a i *ᵥ p ≠ 0 ∧ a i *ᵥ x ≠ 0 ∧ a i *ᵥ z ≠ 0)
    (he : atLine a p t) (hf : atLine a x t) (hg : atLine a z t) :
    oneImage a P t ∨ oneForm a P t := by
  obtain ⟨L,hL,hpl⟩ := he
  obtain ⟨U,hU,hxu⟩ := hf
  obtain ⟨W,hW,hzw⟩ := hg
  by_cases hh : ∀ i ∈ t, a i *ᵥ x ∈ L
  · left
    refine ⟨L,hL,fun i hi v hv => ?_⟩
    obtain ⟨r,t,rfl⟩ := hpx.expand hP hp hx hv
    rw [mulVec_add,mulVec_smul,mulVec_smul]
    exact add_mem (smul_mem _ _ (hpl _ hi)) (smul_mem _ _ (hh _ hi))
  right
  push Not at hh
  obtain ⟨i,hi,h⟩ := hh
  have hn := ha _ hi
  have hn' : Apart K (a i *ᵥ p) (a i *ᵥ x) :=
    ⟨hn.1,fun hl => h (((span_singleton_le_iff_mem _ _).mpr (hpl i hi)) hl)⟩
  refine ⟨a i,fun j hj => ?_⟩
  obtain ⟨d,hd⟩ := direction_multiple hL (hpl i hi) hn.1 (hpl j hj)
  obtain ⟨e,he⟩ := direction_multiple hU (hxu i hi) hn.2.1 (hxu j hj)
  obtain ⟨f,hf⟩ := direction_multiple hW (hzw i hi) hn.2.2 (hzw j hj)
  have hh := agree_three_lines hP hp hx hz hpx hpz hxz hn' hd he hf
  subst e
  exact ⟨d,agree_on_plane hP hp hx hpx hd he⟩

/-- Record vanishing positions, sets mapped into one line, and sets of outputs
spanning a chosen ruling. All three are finite pieces of information. -/
def directionColor (a c : I → M K) (p : V K) : Set I × Set (Set I) × Set (Set I) :=
  ({i | a i *ᵥ p = 0}, {t | atLine a p t}, {t | byCols (K ∙ p) ≤ hull c t})

theorem common_directions [Infinite K] [Fintype I] (a c : I → M K) (hP : finrank K P = 2) :
    ∃ p ∈ P, ∃ x ∈ P, ∃ z ∈ P, Apart K p x ∧ Apart K p z ∧ Apart K x z ∧
      directionColor a c p = directionColor a c x ∧
      directionColor a c p = directionColor a c z := by
  obtain ⟨p,hp,x,hx,h⟩ := some_pair hP.ge
  obtain ⟨r,u,v,hru,hrv,huv,he,hf⟩ := three_colors fun t : K =>
    directionColor a c (p + t • x)
  exact ⟨_,add_mem hp (smul_mem _ r hx),_,add_mem hp (smul_mem _ u hx),_,
    add_mem hp (smul_mem _ v hx),slope_apart h hru,slope_apart h hrv,
    slope_apart h huv,he,hf⟩

theorem visible_at_pair (hP : finrank K P = 2) (hp : p ∈ P) (hx : x ∈ P) (hpx : Apart K p x)
    (hi : i ∈ active a (byCols P)) (he : a i *ᵥ p = 0 → a i *ᵥ x = 0) : a i *ᵥ p ≠ 0 := by
  intro hn
  have hh (u : V K) (hu : a i *ᵥ u = 0) : byCols (K ∙ u) ≤ (pairing (a i)).ker := by
    refine cols_ray.mpr fun q => ?_
    change trace (a i * dy u q) = 0
    rw [dy,mul_vecMulVec,hu,zero_vecMulVec,trace_zero]
  have h := sup_le (hh p hn) (hh x (he hn))
  rw [← cols_sup,hpx.basis hP hp hx] at h
  obtain ⟨X,hX,hX'⟩ := hi
  exact hX' (h hX)

theorem generic_direction [Infinite K] [Fintype I] (a c : I → M K)
    (hP : finrank K P = 2) (hs : s ⊆ active a (byCols P)) :
    ∃ p ∈ P, p ≠ 0 ∧ (∀ i ∈ s, a i *ᵥ p ≠ 0) ∧
      (∀ t ⊆ s, byCols (K ∙ p) ≤ hull c t → byCols P ≤ hull c t) ∧
      (∀ t ⊆ s, atLine a p t → oneImage a P t ∨ oneForm a P t) := by
  obtain ⟨p,hp,x,hx,z,hz,hpx,hpz,hxz,he,hf⟩ := common_directions a c hP
  simp only [directionColor,Prod.mk.injEq] at he hf
  have he' (i : I) : a i *ᵥ p = 0 ↔ a i *ᵥ x = 0 := Set.ext_iff.mp he.1 i
  have hf' (i : I) : a i *ᵥ p = 0 ↔ a i *ᵥ z = 0 := Set.ext_iff.mp hf.1 i
  have hv : ∀ i ∈ s, a i *ᵥ p ≠ 0 :=
    fun i hi => visible_at_pair hP hp hx hpx (hs hi) (he' i).mp
  refine ⟨p,hp,hpx.1,hv,?_,?_⟩
  · intro t _ hl
    have hh : byCols (K ∙ x) ≤ hull c t := (Set.ext_iff.mp he.2.2 t).mp hl
    rw [← hpx.basis hP hp hx,cols_sup]
    exact sup_le hl hh
  intro t ht hl
  refine direction_shape hP hp hx hz hpx hpz hxz (fun i hi => ?_) hl
    ((Set.ext_iff.mp he.2.1 t).mp hl) ((Set.ext_iff.mp hf.2.1 t).mp hl)
  exact ⟨hv _ (ht hi),mt (he' i).mpr (hv _ (ht hi)),mt (hf' i).mpr (hv _ (ht hi))⟩

/-- A rectangle with two-dimensional column space is generated by its dyads. -/
theorem rect_le (hP : finrank K P = 2)
    (h : ∀ p ∈ P, ∀ q ∈ Q, dy p q ∈ S) : rectangle P Q ≤ S := by
  obtain ⟨p,hp,x,hx,hpx⟩ := some_pair hP.ge
  have he (u : V K) (hu : u ∈ P) : Q.map (fan u) ≤ rectangle P Q ⊓ S := by
    rintro _ ⟨q,hq,rfl⟩
    exact ⟨dy_rect hu hq,h u hu q hq⟩
  have hd : Q.map (fan p) ⊓ Q.map (fan x) = ⊥ := by
    refine eq_bot_iff.mpr (le_trans (inf_le_inf_right _ ?_) (ray_disjoint Q hpx.2).le)
    rw [← ray_rectangle Q hpx.1]
    exact inf_le_left
  have hh := finrank_sup_add_finrank_inf_eq (Q.map (fan p)) (Q.map (fan x))
  rw [hd,finrank_bot,dim_inj _ _ (dy_inj hpx.1),dim_inj _ _ (dy_inj hpx.ne)] at hh
  have hl := sup_le (he p hp) (he x hx)
  have heq := Submodule.eq_of_le_of_finrank_eq (hl.trans inf_le_left) (by rw [rect_dim hP];omega)
  exact heq ▸ hl.trans inf_le_right

theorem form_pairing (h : ∀ v ∈ P, X *ᵥ v = 0) : byCols P ≤ (pairing X).ker := by
  refine cols_le_iff.mpr fun p hp q => ?_
  change trace (X * dy p q) = 0
  rw [dy,mul_vecMulVec,h _ hp,zero_vecMulVec,trace_zero]

section

variable [Fintype I]

/-- A class of proportional block evaluations disappears at a single cut. -/
theorem Computes.one_form (h : Computes a b c s (byCols P)) (hP : finrank K P = 2)
    (ht : t ⊆ s) (hf : oneForm a P t) : t.ncard + 14 ≤ s.ncard := by
  obtain ⟨X,hX⟩ := hf
  let U := byCols P ⊓ (pairing X).ker
  have hd : 5 ≤ finrank K U := by
    have hh := dim_map (pairing X) (byCols P)
    rw [cols_dim,hP] at hh
    have := ((byCols P).map (pairing X)).finrank_le
    rw [finrank_self] at this
    unfold U
    omega
  have hn : Computes a b c (s \ t) U := by
    apply (h.restrict (show U ≤ byCols P from inf_le_left)).shrink Set.sdiff_subset
    rintro i ⟨hi,Y,hY,hY'⟩
    refine ⟨hi,fun hi' => hY' ?_⟩
    obtain ⟨d,hd⟩ := hX i hi'
    have hZ : ∀ v ∈ P, (a i - d • X) *ᵥ v = 0 := by
      intro v hv
      rw [sub_mulVec,smul_mulVec,hd v hv,sub_self]
    have he : pairing (a i - d • X) Y = 0 := form_pairing hZ hY.1
    rw [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,
      show pairing X Y = 0 from hY.2,smul_zero,sub_zero] at he
    exact he
  have := five_lb I hP inf_le_left hd hn
  have := Set.ncard_sdiff_add_ncard_of_subset ht
  omega

/-- Terms whose first matrices take P into L are zero on the
rectangle with row space normal to L. -/
theorem Computes.common_cut (h : Computes a b c s (byCols P))
    (hP : finrank K P = 2) (ha : ∀ i ∈ t, ∀ v ∈ P, a i *ᵥ v ∈ L) :
    Computes a b c (s \ t) (rectangle P (normal L)) := by
  apply (h.restrict (show rectangle P (normal L) ≤ byCols P from inf_le_left)).shrink
    Set.sdiff_subset
  rintro i ⟨hi,X,hX,hX'⟩
  refine ⟨hi,fun hi' => hX' ?_⟩
  have he : rectangle P (normal L) ≤ (pairing (a i)).ker := by
    refine rect_le hP fun p hp q hq => ?_
    change trace (a i * dy p q) = 0
    rw [dy,mul_vecMulVec,trace_vecMulVec,dotProduct_comm]
    exact normal_mem.mp hq _ (ha i hi' p hp)
  exact he hX

theorem Computes.rect_rows (h : Computes a b c s (rectangle P Q))
    (hP : finrank K P = 2) : byRows Q ≤ hull b s := by
  obtain ⟨p,hp,hp0⟩ := nonzero_of_dim (A := P) (by omega)
  refine rows_le_iff.mpr fun q hq u => ?_
  have he := (h (dy_rect hp hq)).right_space
  rw [rPart_dy hp0] at he
  exact rows_ray.mp he u

theorem Computes.restricted_product (h : Computes a b c s (byCols P))
    (hX : X ∈ byCols P) (hY : Y ∈ perp (hull b (s \ t))) :
    X * Y ∈ hull c t := by
  rw [(h hX).out Y]
  apply sum_mem
  intro i hi
  by_cases hit : i ∈ t
  · exact smul_mem _ _ (mem_hull c hit)
  rw [mem_perp_hull.mp hY i ⟨Set.mem_toFinset.mp hi,hit⟩,mul_zero,zero_smul]
  exact zero_mem _

/-- Long tests confined to a face force the corresponding full rectangle of
true output directions on the face. -/
theorem Computes.supported_rect (h : Computes a b c s (byCols P))
    (hP : finrank K P = 2) (t : Set I) :
    rectangle P (rightDirs (perp (hull b (s \ t)))) ≤ hull c t := by
  apply rect_le hP
  intro p hp q hq
  have he : rightDirs (perp (hull b (s \ t))) ≤ (hull c t).comap (fan p) := by
    refine iSup_le fun Y => ?_
    rintro _ ⟨r,rfl⟩
    change dy p (r ᵥ* Y.val) ∈ hull c t
    rw [dy,← vecMulVec_mul]
    exact h.restricted_product (dy_cols hp r) Y.property
  exact he hq

/-- A common image line forces the square bound with all the missing
long directions charged at two positions each. -/
theorem Computes.one_image (h : Computes a b c s (byCols P)) (hP : finrank K P = 2)
    (ht : t ⊆ s) (hf : oneImage a P t) : t.ncard + 28 ≤ 2 * s.ncard := by
  obtain ⟨L,hL,h₀⟩ := hf
  have hs := h.common_cut hP h₀
  have hn := plane_normal hL
  have hc := (square_lb I hP hn).input hs inf_le_right
  rw [hn] at hc
  have he := perp_hull_le_cols (hs.rect_rows hP)
  rw [normal_normal] at he
  have hh := column_ruling_dim hL he
  have hw := finrank_mono (h.supported_rect hP t)
  rw [rect_dim hP] at hw
  have hw' := (Nat.mul_le_mul_left 2 hh).trans hw
  have := perp_dim (hull b (s \ t))
  have := width_le c t
  have := Set.ncard_sdiff_add_ncard_of_subset ht
  unfold width at *
  omega

end

/-- If the discarded output directions can be found outside a protected
subset, projection need never discard a position of that subset. -/
theorem along_protected (h : hull c s ≤ T ⊔ hull c (s \ t))
    (hz : Z ∈ perp T) (hi : trace (c i * Z) ≠ 0) :
    hull (along (c i) Z ∘ c) (s \ {i}) ≤
      T ⊔ hull (along (c i) Z ∘ c) ((s \ {i}) \ t) := by
  let L := hull (along (c i) Z ∘ c) ((s \ {i}) \ t)
  have he : T ⊔ hull c (s \ t) ≤ (T ⊔ L : Family K).comap (along (c i) Z) := by
    refine sup_le ?_ (hull_le.mpr ?_)
    · intro X hX
      rw [mem_comap,along_fixed hz hX]
      exact mem_sup_left hX
    intro j hj
    rw [mem_comap]
    by_cases hji : j = i
    · subst j
      rw [along_self hi]
      exact zero_mem _
    exact mem_sup_right (mem_hull (along (c i) Z ∘ c)
      (show j ∈ (s \ {i}) \ t from ⟨⟨hj.1,hji⟩,hj.2⟩))
  exact hull_le.mpr fun j hj => he (h (mem_hull c hj.1))

variable [Fintype I]

theorem Computes.project_off (h : Computes a b c s S) (hl : SendsTo S T)
    (ht : t ⊆ s) (hc : hull c s ≤ T ⊔ hull c (s \ t)) :
    ∃ (u : Set I) (c' : I → M K), t ⊆ u ∧ u ⊆ s ∧ Computes a b c' u S ∧
       hull c' u ≤ T ∧ u.ncard + width c s ≤ s.ncard + finrank K T := by
  induction s using WellFounded.induction (measure (fun s : Set I => s.ncard)).wf generalizing c with
  | h s ih =>
    by_cases he : hull c (s \ t) ≤ T
    · have hle : hull c s ≤ T := hc.trans (sup_le le_rfl he)
      exact ⟨s,c,ht,.refl _,h,hle,Nat.add_le_add_left (finrank_mono hle) _⟩
    rw [hull_le] at he
    push Not at he
    obtain ⟨i,hi,hci⟩ := he
    obtain ⟨Z,hz,hiZ⟩ := separator hci
    have hs := delete_size hi.1
    have hts : t ⊆ s \ {i} := by
      intro j hj
      exact ⟨ht hj,fun h => hi.2 (show i ∈ t from (show j = i from h) ▸ hj)⟩
    obtain ⟨u,c',hu,hu',h',hc',hsize⟩ := ih (s \ {i}) (show (s \ {i}).ncard < s.ncard by omega)
      (h.move hl hz hiZ) hts (along_protected hc hz hiZ)
    refine ⟨u,c',hu,hu'.trans Set.sdiff_subset,h',hc',?_⟩
    have := along_width c s i Z (by intro h0;exact hci (h0 ▸ zero_mem T))
    omega

/-- After projecting to the true output of a block, at most
`s.ncard - (width c s - 6)` positions remain. -/
theorem Computes.block_retain (h : Computes a b c s (byCols P)) (hP : finrank K P = 2)
    (ht : t ⊆ s) (hc : hull c s ≤ byCols P ⊔ hull c (s \ t)) :
    ∃ (u : Set I) (c' : I → M K), t ⊆ u ∧ u ⊆ s ∧ Computes a b c' u (byCols P) ∧
       u.ncard + width c s ≤ s.ncard + 6 := by
  obtain ⟨u,c',htu,hus,hh,_,hn⟩ := h.project_off (cols_sends le_rfl) ht hc
  rw [cols_dim,hP] at hn
  exact ⟨u,c',htu,hus,hh,hn⟩

theorem Computes.direction_small (h : Computes a b c s (byCols P)) (hP : finrank K P = 2)
    (ht : t ⊆ s) (hf : oneImage a P t ∨ oneForm a P t) : t.ncard + 28 ≤ 2 * s.ncard := by
  rcases hf with hf|hf
  · exact h.one_image hP ht hf
  have := h.one_form hP ht hf
  omega

end

variable {K I : Type} [Field K] [Fintype I] {a b c : I → M K} {X Y Z : M K}
    {S T L : Family K} {P Q : Lines K} {p q r : V K}
    {s t u : Set I} {i j : I}

section

variable {m : V K →ₗ[K] (I → K)} {A : Space K I}

def MultStable (A : Space K I) (m : V K →ₗ[K] (I → K)) (q : V K) : Prop :=
  ∀ v, ∀ y ∈ A, ∃ z ∈ A, m q * z = m v * y

theorem stable_of_dim (hq : ∀ i, m q i ≠ 0)
    (hd : finrank K (multiplied A m) ≤ finrank K A) : MultStable A m q := by
  have he : A.map (scale (m q)) ≤ multiplied A m :=
    by rintro _ ⟨x,hx,rfl⟩;exact mult_mem _ _ hx
  have hh := Submodule.eq_of_le_of_finrank_eq he
    (le_antisymm (finrank_mono he) (by rwa [dim_inj _ _ (scale_inj hq)]))
  exact fun v y hy => show m v * y ∈ A.map (scale (m q)) from hh.ge (mult_mem _ _ hy)

omit [Fintype I] in
theorem MultStable.at_zero (h : MultStable A m q) (hq : ∀ i, m q i ≠ 0) (i : I) :
    MultStable (A ⊓ silent i) m q := by
  rintro v y ⟨hy,hi⟩
  obtain ⟨z,hz,he⟩ := h v y hy
  have hh : m q i * z i = m v i * y i := congrFun he i
  rw [show y i = 0 from hi,mul_zero] at hh
  exact ⟨z,⟨hz,(mul_eq_zero.mp hh).resolve_left (hq i)⟩,he⟩

omit [Fintype I] in
theorem MultStable.at_other (h : MultStable A m q) (hq : ∀ i, m q i ≠ 0)
    (hm : ∀ i v, m v i = (a i *ᵥ p) ⬝ᵥ v) (hn : a j *ᵥ p ∉ K ∙ (a i *ᵥ p))
    (hj : ∃ w ∈ A, w j ≠ 0) : ∃ w ∈ A ⊓ silent i, w j ≠ 0 := by
  obtain ⟨x,hx,hxj⟩ := hj
  by_contra! hh
  refine hn (QCount.proportional hm hq ?_)
  intro v
  obtain ⟨y,hy,he⟩ := h v x hx
  let z := m q i • y - m v i • x
  have hz : z ∈ A ⊓ silent i := ⟨sub_mem (smul_mem _ _ hy) (smul_mem _ _ hx),
    sub_eq_zero.mpr (congrFun he i)⟩
  have hj' : m q i * y j = m v i * x j := sub_eq_zero.mp (hh _ hz)
  have he' : m q j * y j = m v j * x j := congrFun he j
  apply mul_right_cancel₀ hxj
  linear_combination m q j * hj' - m q i * he'

/-- On any set of positions meeting each multiplier direction at most k
times the support of a stable code has size at most k times its dimension. -/
theorem MultStable.support_bound (h : MultStable A m q) (hq : ∀ i, m q i ≠ 0)
    (hm : ∀ i v, m v i = (a i *ᵥ p) ⬝ᵥ v)
    (ht : ∀ i ∈ t, ∃ w ∈ A, w i ≠ 0) {k : ℕ}
    (hcap : ∀ u ⊆ t, atLine a p u → u.ncard ≤ k) :
    t.ncard ≤ k * finrank K A := by
  induction A using WellFounded.induction (measure (fun A : Space K I => finrank K A)).wf
      generalizing t with
  | h A ih =>
    rcases t.eq_empty_or_nonempty with h0 | ⟨i,hi⟩
    · simp [h0]
    obtain ⟨w,hw,hwi⟩ := ht i hi
    have he : A ⊓ silent i < A :=
      lt_of_le_not_ge inf_le_left (fun h => hwi (h hw).2)
    have hd := finrank_lt_finrank_of_lt he
    let u := {j ∈ t | a j *ᵥ p ∈ K ∙ (a i *ᵥ p)}
    have hu : u ⊆ t := fun _ h => h.1
    have hl := hcap u hu ⟨_,QCount.direction_dim hm hq i,fun _ h => h.2⟩
    have hsub : t \ u ⊆ t := Set.sdiff_subset
    have hh := ih _ hd (h.at_zero hq i) (t := t \ u)
      (fun j hj => h.at_other hq hm (fun h' => hj.2 ⟨hj.1,h'⟩) (ht j hj.1))
      (fun r hr => hcap r (hr.trans hsub))
    have hmul := Nat.mul_le_mul_left k (Nat.succ_le_of_lt hd)
    rw [Nat.mul_succ] at hmul
    have := Set.ncard_sdiff_add_ncard_of_subset hu
    omega

end

theorem supported_count (a : I → M K) (S : Family K) (t : Set I) :
    (active a S).ncard + t.ncard ≤ (t ∩ active a S).ncard + Fintype.card I := by
  have hh := Set.ncard_union_add_ncard_inter t (active a S)
  have := Set.ncard_mono (Set.subset_univ (t ∪ active a S))
  rw [Set.ncard_univ,Nat.card_eq_fintype_card] at this
  omega

theorem Computes.stable_count (h : Computes a b c s (byCols P))
    (hP : finrank K P = 2) (hn : s.ncard = 9 + width c s)
    (hu : ∀ i, exteriorFan a s p q i ≠ 0)
    (hg : ∀ t ⊆ s, atLine a p t → oneImage a P t ∨ oneForm a P t)
    (hd : finrank K (multiplied (exteriorTests c s P) (exteriorFan a s p)) =
      finrank K (exteriorTests c s P)) :
    (active c (perp (byCols P))).ncard + 27 ≤ Fintype.card I + 2 * width c s := by
  obtain ⟨u,c',_,hus,h',hu'⟩ := h.block_retain hP (Set.empty_subset s) (by simp)
  have hn' := block_lb I hP h'
  let J := active c (perp (byCols P))
  let t : Set s := Subtype.val ⁻¹' (u ∩ J)
  have ht : ∀ i ∈ t, ∃ w ∈ exteriorTests c s P, w i ≠ 0 := by
    rintro i ⟨_,X,hx,hi⟩
    exact ⟨_,⟨X,hx,rfl⟩,hi⟩
  have hcap (r : Set s) (hr : r ⊆ t) (ha : atLine (onSet a s) p r) : r.ncard ≤ 2 := by
    obtain ⟨L,hL,hav⟩ := ha
    let T := Subtype.val '' r
    have hl : T ⊆ u := by rintro _ ⟨i,hi,rfl⟩;exact (hr hi).1
    have he := h'.direction_small hP hl (hg T (hl.trans hus)
      ⟨L,hL,by rintro _ ⟨i,hi,rfl⟩;exact hav i hi⟩)
    have hcard : T.ncard = r.ncard := Set.ncard_image_of_injective _ Subtype.val_injective
    omega
  have hb := (stable_of_dim hu hd.le).support_bound hu
    (a := onSet a s) (p := p) (fun i v => exteriorFan_at _ _ _ _ _) ht hcap
  have ht' : Subtype.val '' t = u ∩ J := by
    rw [Set.image_preimage_eq_inter_range,Subtype.range_coe,Set.inter_eq_self_of_subset_left
      (Set.inter_subset_left.trans hus)]
  have he := Set.ncard_image_of_injective t Subtype.val_injective
  rw [ht'] at he
  have hc := supported_count c (perp (byCols P)) u
  have := h.exterior_dim hP
  unfold J at he
  omega

omit [Fintype I] in
theorem active_on (a : I → M K) (s : Set I) (S : Family K) :
    (Subtype.val '' active (onSet a s) S) = s ∩ active a S := by
  ext i
  constructor
  · rintro ⟨i,⟨X,hx,hi⟩,rfl⟩
    exact ⟨i.property,X,hx,hi⟩
  rintro ⟨hi,X,hx,hi'⟩
  exact ⟨⟨i,hi⟩,⟨X,hx,hi'⟩,rfl⟩

omit [Fintype I] in
theorem width_on (a : I → M K) (s : Set I) (t : Set s) :
    width (onSet a s) t = width a (Subtype.val '' t) := by
  rw [width,width,hull,hull,Set.image_image]

theorem width_delete (a : I → M K) (s t : Set I) :
    width a t ≤ width (onSet a s) (Subtype.val ⁻¹' t) + sᶜ.ncard := by
  rw [width_on,Set.image_preimage_eq_inter_range,Subtype.range_coe]
  have h : t ⊆ t ∩ s ∪ sᶜ := by
    intro i hi
    by_cases hs : i ∈ s
    · exact Or.inl ⟨hi,hs⟩
    exact Or.inr hs
  exact (width_mono a h).trans ((width_union _ _ _).trans (Nat.add_le_add_left (width_le _ _) _))

omit [Fintype I] in
theorem full_rows_dim (hp : finrank K P = 1) (hs : S ≤ byRows P) :
    finrank K S ≤ finrank K (leftDirs S) := by
  have hh := column_ruling_dim hp (flip_subset hs)
  have he : rightDirs (turn S) ≤ leftDirs S := by
    rw [right_min,← turn_cols]
    exact flip_subset (left_min.mp le_rfl)
  rw [turn_dim] at hh
  exact hh.trans (finrank_mono he)

theorem Formula.width_row_outside (h : Formula a b c) (hp : finrank K P = 1)
    (hs : S ≤ byRows P) (s : Set I) :
    3 * finrank K S ≤ width (onSet c s) (active (onSet a s) S) + sᶜ.ncard := by
  have hc := h.computes (Set.Subset.refl (active a S))
  exact (Nat.mul_le_mul_left 3 (full_rows_dim hp hs)).trans
    (hc.left_dim.trans (width_delete c s (active a S)))

end

end Lemmata.MatmulRank23.Ternary

namespace Lemmata.MatmulRank23.Ternary.QCount

open Matrix Module Submodule Finset
open scoped Classical

noncomputable section

variable {K I : Type} [Field K] [Fintype I]

/-- Every position misses one of four projective words on a ternary pencil. -/
theorem four_words {Q : Space F₃ I} {J : Set I} {k : ℕ}
    (hd : 2 ≤ finrank F₃ Q)
    (h : ∀ x ∈ Q, x ≠ 0 → (missed J x).ncard ≤ k) :
    J.ncard ≤ 4 * k := by
  obtain ⟨x,hx,y,hy,ha⟩ := some_pair hd
  have hp : x + y ≠ 0 := fun he => ha.2 (mem_span_singleton.mpr
    ⟨-1,by rw [neg_one_smul,← eq_neg_of_add_eq_zero_right he]⟩)
  have hn : x - y ≠ 0 := fun he => ha.2 (mem_span_singleton.mpr
    ⟨1,by rw [one_smul,sub_eq_zero.mp he]⟩)
  have hu : J ⊆ (missed J x ∪ missed J y) ∪ (missed J (x+y) ∪ missed J (x-y)) := by
    intro i hi
    have hc : ∀ a b : F₃, a = 0 ∨ b = 0 ∨ a + b = 0 ∨ a - b = 0 := by decide
    rcases hc (x i) (y i) with h|h|h|h
    · exact Or.inl (Or.inl ⟨hi,h⟩)
    · exact Or.inl (Or.inr ⟨hi,h⟩)
    · exact Or.inr (Or.inl ⟨hi,h⟩)
    exact Or.inr (Or.inr ⟨hi,h⟩)
  have he := (Set.ncard_mono hu).trans (Set.ncard_union_le _ _)
  have := Set.ncard_union_le (missed J x) (missed J y)
  have := Set.ncard_union_le (missed J (x+y)) (missed J (x-y))
  have := h _ hx ha.1
  have := h _ hy ha.ne
  have := h _ (add_mem hx hy) hp
  have := h _ (sub_mem hx hy) hn
  omega

/-- Count the orthogonal dimensions on the union of supports. -/
theorem local_orth {b : I → M K} {H : Space K I} {J : Set I}
    (ho : ∀ Y w, w ∈ H → readout b Y ⬝ᵥ w = 0)
    (hs : ∀ w ∈ H, ∀ i ∉ J, w i = 0) :
    width b J + finrank K H ≤ J.ncard := by
  let r := (LinearMap.funLeft K K (Subtype.val : J → I)).domRestrict H
  have hr : Function.Injective r := by
    intro x y he
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ J
    · exact congrFun he ⟨i,hi⟩
    rw [hs _ x.property i hi,hs _ y.property i hi]
  rw [← read_rank,← LinearMap.finrank_range_of_inj hr,← Set.fintypeCard_eq_ncard]
  apply code_orth
  rintro _ ⟨Y,rfl⟩ _ ⟨w,rfl⟩
  let f := fun i => readout b Y i * w.val i
  calc
    _ = ∑ i ∈ J.toFinset, f i :=
      (Finset.sum_subtype (p := (· ∈ J)) J.toFinset (fun _ => Set.mem_toFinset) f).symm
    _ = ∑ i, f i := by
      apply Fintype.sum_subset
      intro i hi
      apply Set.mem_toFinset.mpr
      by_contra hn
      exact hi (by simp [f,hs _ w.property i hn])
    _ = 0 := ho _ _ w.property

end

end Lemmata.MatmulRank23.Ternary.QCount

namespace Lemmata.MatmulRank23.Ternary

open Matrix Module Submodule Finset
open scoped Classical

noncomputable section

section

variable {K I : Type} [Field K] [Fintype I] {a b c : I → M K} {X Y Z : M K}
    {S T L : Family K} {P Q : Lines K} {p q r : V K}
    {s t u : Set I} {i j : I}

omit [Fintype I] in
theorem active_up {E : Type} [Field E] (f : K →+* E) (a : I → M K) (S : Family K) :
    active (upList f a) (spread f S) = active a S := by
  ext i
  rw [← not_iff_not,inactive,inactive,← spread_ann]
  exact up_mem f

end

section

variable {K I : Type} [Field K] {a b c : I → M K} {X Y Z : M K}
    {S T : Submodule K (M K)} {P Q L : Submodule K (V K)} {p x z : V K}
    {s t u : Set I} {i j : I}
variable [Fintype I]

variable (I) in
theorem ruling_lb (hp : finrank K P = 1) : Cost I (byCols P) 9 := by
  intro a b c s h
  have hh := h.on_ruling hp le_rfl
  rwa [cols_dim,hp] at hh

/-- A column ruling uses at least nine positions and the entire
excess of its common output over the three true dimensions. -/
theorem Computes.ruling_width (h : Computes a b c s (byCols P)) (hp : finrank K P = 1) :
    byCols P ≤ hull c s ∧ width b s = 9 ∧ width c s + 6 ≤ s.ncard := by
  obtain ⟨p,hp',hp0⟩ := nonzero_of_dim (A := P) (by omega)
  have he : (⊤ : Family K) ≤ hull b s := by
    have hh : byRows (⊤ : Lines K) ≤ hull b s := by
      refine rows_le_iff.mpr fun q _ u => ?_
      have hl := (h (dy_cols hp' q)).right_space
      rw [rPart_dy hp0] at hl
      exact rows_ray.mp hl u
    exact fun _ _ => hh (mem_rows.mpr fun _ => mem_top)
  have hw : width b s = 9 := by
    rw [width,top_unique he,finrank_top,dimM]
  have hl : byCols P ≤ hull c s := by
    refine cols_le_iff.mpr fun q hq u => ?_
    have ht := (h (dy_cols hq p)).left_space
    rw [cPart_dy hp0] at ht
    exact cols_ray.mp ht u
  have hh := (ruling_lb I hp).output h (cols_sends le_rfl)
  rw [cols_dim,hp] at hh
  exact ⟨hl,hw,by omega⟩

/-- With eleven positions a block restriction of dimension at least
four is a whole square with no output excess. -/
theorem Computes.eleven_square (h : Computes a b c s S) (hp : finrank K P = 2)
    (hS : S ≤ byRows P) (hd : 4 ≤ finrank K S) (hn : s.ncard ≤ 11) :
    ∃ Q : Lines K, finrank K Q = 2 ∧ S = rectangle Q P ∧ hull c s = byCols Q := by
  have hl : turn S ≤ byCols P := flip_subset hS
  have hd' : 4 ≤ finrank K (turn S) := by rwa [turn_dim]
  let Q := rightDirs (turn S)
  have hQ : finrank K Q = 2 := by
    have h₀ := rect_bound hp hl
    have h₀' : 4 ≤ 2 * finrank K Q := hd'.trans h₀
    have h₁ := Q.finrank_le
    rw [dimV] at h₁
    have h₂ : finrank K Q ≠ 3 := by
      intro he
      have := wide_four_lb I hp hl hd' he h.flip
      omega
    unfold Q at *
    omega
  have hq : S ≤ byCols Q := by
    have hr : turn S ≤ byRows Q := right_min.mp le_rfl
    intro X hX
    exact flip_rows.mp (hr (turn_mem.mpr (by simpa)))
  have he := Submodule.eq_of_le_of_finrank_eq (le_inf hq hS) (le_antisymm (finrank_mono (le_inf hq hS))
    (by change finrank K (rectangle Q P) ≤ _;rw [rect_dim hQ,hp];exact hd))
  refine ⟨Q,hQ,he,?_⟩
  have hv := h.has_plane hQ hq hd
  have hh := (four_lb I hQ hq hd).output h (cols_sends hq)
  exact (Submodule.eq_of_le_of_finrank_eq hv (le_antisymm (finrank_mono hv)
    (show width c s ≤ finrank K (byCols Q) by omega))).symm

theorem Formula.active_cols (h : Formula a b c) (hp : finrank K P = 1)
    (ha : active a (byCols P) ⊆ s) (hn : Fintype.card I ≤ 22) :
    11 ≤ s.ncard ∧ (s.ncard ≤ 11 →
      ∃ Q : Lines K, finrank K Q = 1 ∧ active b (byRows Q) ⊆ s) := by
  obtain ⟨hl,_,hw⟩ := (h.computes ha).ruling_width hp
  have hd : width c s + finrank K (perp (hull c s)) = 9 := perp_dim _
  have hx := h.cycle.cycle.opposite_computes s
  have ht := perp_hull_le_rows hl
  have hs := ncard_parts s
  have h9 := ruling_lb I hp (h.computes ha)
  have hm : 11 ≤ s.ncard := by
    by_contra! hh
    have := five_lb I (plane_normal hp) (flip_subset ht)
      (by rw [turn_dim];omega) hx.flip
    omega
  refine ⟨hm,fun h11 => ?_⟩
  obtain ⟨Q,hQ,_,hb⟩ := hx.eleven_square (plane_normal hp) ht (by omega) (by omega)
  refine ⟨normal Q,normal_line hQ,?_⟩
  have he := perp_scope b sᶜ
  rwa [hb,perp_cols,compl_compl] at he

theorem Gives.factor_right (h : Gives a b c s X) (Z : M K) :
    synth b s (words c s Z * words a s X) = Z * X := by
  rw [mul_comm,h.right,Fintype.linearCombination_apply]
  symm
  exact sum_subtype (p := (· ∈ s)) s.toFinset (fun i => Set.mem_toFinset)
    (fun i => (trace (a i * X) * trace (c i * Z)) • b i)

omit [Fintype I] in
theorem perp_cols_mul (hZ : Z ∈ perp (byCols P)) (hX : X ∈ byCols P) : Z * X = 0 := by
  apply Matrix.ext_iff_trace_mul_right.mpr
  intro Y
  rw [Matrix.zero_mul,trace_zero,Matrix.mul_assoc]
  exact mem_perp.mp hZ _ (cols_sends le_rfl hX Y)

theorem Formula.words_on (h : Formula a b c) (hs : active a S ⊆ s) :
    Function.Injective ((words a s).domRestrict S) := by
  intro X Y he
  apply Subtype.ext
  apply h.detect
  funext i
  by_cases hi : i ∈ s
  · exact congrFun he ⟨i,hi⟩
  have hz (U : S) : trace (a i * U.val) = 0 :=
    by_contra fun h₀ => hi (hs ⟨_,U.property,h₀⟩)
  rw [readout_apply,readout_apply,hz,hz]

theorem synth_dim (b : I → M K) (s : Set I) :
    width b s + finrank K (synth b s).ker = s.ncard := by
  have hh := (synth b s).finrank_range_add_finrank_ker
  rwa [show (synth b s).range = hull b s from sum_image b s,
    finrank_fintype_fun_eq_card,Set.fintypeCard_eq_ncard] at hh

/-- On eleven positions the three ruling words meet only two possible
relations on b. A nonzero word survives after killing relation pivots.
All its products with words annihilating the true common labels vanish. -/
theorem Formula.ruling_silent (h : Formula a b c) (hp : finrank K P = 1)
    (ha : active a (byCols P) ⊆ s) (hs : s.ncard ≤ 11) :
    ∃ X ∈ byCols P, X ≠ 0 ∧ X ∈ perp (hull a (s ∩ active c (perp (byCols P)))) := by
  let A := ((words a s).domRestrict (byCols P)).range
  have he : finrank K A = 3 := by
    unfold A
    rw [LinearMap.finrank_range_of_inj (h.words_on ha),cols_dim,hp]
  have hw := (h.computes ha).ruling_width hp
  have hd := synth_dim b s
  obtain ⟨T,ht,hT,hzero⟩ := avoid_pivots A (synth b s).ker
  obtain ⟨w,hw',hw0⟩ := nonzero_of_dim (A := T) (by omega)
  obtain ⟨⟨X,hX⟩,rfl⟩ := ht hw'
  refine ⟨X,hX,?_,mem_perp_hull.mpr ?_⟩
  · intro hn
    apply hw0
    change words a s X = 0
    rw [hn,map_zero]
  rintro i ⟨hi,Z,hZ,hz⟩
  have hm : words c s Z * words a s X ∈ (synth b s).ker := by
    rw [LinearMap.mem_ker,((h.computes ha) hX).factor_right,perp_cols_mul hZ hX]
  have hc : trace (c i * Z) * trace (a i * X) = 0 :=
    congrFun (hzero _ hw' (words c s Z) hm) ⟨i,hi⟩
  exact (mul_eq_zero.mp hc).resolve_left hz

/-- All true products of two slots are supported on the intersection
of their active coordinates. -/
theorem Formula.inter_product (h : Formula a b c) (hX : seen a X ⊆ s)
    (hY : seen b Y ⊆ t) : X * Y ∈ hull c (s ∩ t) := by
  rw [(h.gives hX).out Y]
  apply sum_mem
  intro i hi
  by_cases hit : i ∈ t
  · exact smul_mem _ _ (mem_hull c ⟨Set.mem_toFinset.mp hi,hit⟩)
  have he : trace (b i * Y) = 0 := by_contra fun hn => hit (hY hn)
  rw [he,mul_zero,zero_smul]
  exact zero_mem _

omit [Fintype I] in
theorem dual_vector {q : V K} (hq : q ≠ 0) : ∃ r : V K, q ⬝ᵥ r = 1 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hq
  refine ⟨(q i)⁻¹ • Pi.single i 1,?_⟩
  rw [dotProduct_smul,dotProduct_single_one,smul_eq_mul,inv_mul_cancel₀ hi]

theorem Formula.ruling_rows_inter (h : Formula a b c) (hQ : finrank K Q = 1)
    (hb : active b (byRows Q) ⊆ s) (P : Lines K) :
    byRows P ≤ hull a (s ∩ active c (byRows P)) := by
  obtain ⟨q,hq,hq0⟩ := nonzero_of_dim (A := Q) (by omega)
  obtain ⟨r,hr⟩ := dual_vector hq0
  refine rows_le_iff.mpr fun p hp u => ?_
  have he := h.cycle.inter_product ((seen_active b (dy_rows hq u)).trans hb)
    (seen_active c (dy_rows hp r))
  rwa [dy,dy,vecMulVec_mul_vecMulVec,hr,one_smul] at he

theorem Formula.ruling_cols_inter (h : Formula a b c) (hP : finrank K P = 1)
    (ha : active a (byCols P) ⊆ s) (Q : Lines K) :
    byCols Q ≤ hull b (s ∩ active c (byCols Q)) := by
  have hh : active (flipList a) (byRows P) ⊆ s := by
    rwa [← turn_cols,flip_active]
  have he := h.cycle.flip.ruling_rows_inter hP hh Q
  rw [← turn_cols,flip_active,turn_hull] at he
  simpa only [turn_twice] using flip_subset he

/-- Two rulings on the same eleven positions would force an atom on
the first one. The remaining eight first-slot labels would be independent. -/
theorem Formula.paired_atom (h : Formula a b c) (hP : finrank K P = 1)
    (hQ : finrank K Q = 1) (ha : active a (byCols P) ⊆ s)
    (hb : active b (byRows Q) ⊆ s) (hs : s.ncard ≤ 11) :
    ∃ t ⊆ s, t.ncard = 3 ∧ (∃ L : Lines K, finrank K L = 1 ∧ hull b t = byRows L) ∧
      width a (s \ t) = (s \ t).ncard := by
  let u := s ∩ active c (perp (byCols P))
  have hu : u ⊆ s := Set.inter_subset_left
  have he : byRows (normal P) ≤ hull a u := by
    unfold u
    rw [perp_cols]
    exact h.ruling_rows_inter hQ hb _
  have hl := perp_hull_le_cols he
  rw [normal_normal] at hl
  have hr : active a (perp (hull a u)) ⊆ s \ u :=
    Set.subset_inter ((active_mono a hl).trans ha) (perp_scope a u)
  have hc := (h.computes hr).on_ruling hP hl
  obtain ⟨X,hX,hX0,hX'⟩ := h.ruling_silent hP ha hs
  have hx : X.rank = 1 := pure_cols hP le_rfl _ hX hX0
  have ht := (seen_active a (show X ∈ perp (hull a u) from hX')).trans hr
  have hw := h.weight X
  rw [hx] at hw
  unfold wt at hw
  have hn := Set.ncard_sdiff_add_ncard_of_subset hu
  have hd : width a u + finrank K (perp (hull a u)) = 9 := perp_dim _
  have := width_le a u
  have := Set.ncard_mono ht
  have hs' : wt a X = 3 := by unfold wt;omega
  have htu := Set.eq_of_subset_of_ncard_le ht (by omega)
  refine ⟨seen a X,ht.trans Set.sdiff_subset,hs',
    ⟨rPart X,(rPart_dim _).trans hx,h.right_at_min (by rw [hs',hx])⟩,?_⟩
  rw [htu,Set.sdiff_sdiff_cancel_left hu]
  omega

/-- Where the output labels are independent, a zero product requires
the two words to have disjoint support on that region. -/
theorem Formula.zero_on_independent (h : Formula a b c) (hX : seen a X ⊆ s)
    (hY : X * Y = 0) (hs : width c s = s.ncard) (hi : i ∈ seen a X) :
    i ∉ seen b Y := by
  have hh := synth_dim c s
  have hinj : Function.Injective (synth c s) :=
    LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (by omega))
  have he : words a s X * words b s Y = 0 :=
    hinj (by rw [(h.gives hX).factor,hY,map_zero])
  have he' : trace (a i * X) * trace (b i * Y) = 0 := congrFun he ⟨i,hX hi⟩
  exact fun hv => (mul_ne_zero hi hv) he'

/-- The two-dimensional pencil avoiding the atom needs six positions.
The six true directions of the other contraction require six more. -/
theorem Formula.paired_rulings (h : Formula a b c) (hP : finrank K P = 1)
    (hQ : finrank K Q = 1) (ha : active a (byCols P) ⊆ s)
    (hb : active b (byRows Q) ⊆ s) : 12 ≤ s.ncard := by
  by_contra! hsmall
  obtain ⟨t,_,_,⟨L,hL,hb'⟩,hind⟩ := h.paired_atom hP hQ ha hb (by omega)
  let v := s ∩ active c (byCols (normal Q))
  have hv : 6 ≤ v.ncard :=
    (plane_width (plane_normal hQ) (h.ruling_cols_inter hP ha (normal Q))).trans (width_le _ _)
  let D := rectangle (normal L) Q
  have hd : finrank K D = 2 := by unfold D; rw [rect_dim (plane_normal hL),hQ]
  have hs : active b D ⊆ s \ v := by
    rintro i ⟨Y,hY,hi⟩
    have hy : Y ∈ perp (hull b t) := by
      rw [hb',perp_rows]
      exact hY.1
    have hx : seen b Y ⊆ s \ t :=
      fun j hj => ⟨hb ⟨Y,hY.2,hj⟩,fun ht => hj (mem_perp_hull.mp hy j ht)⟩
    refine ⟨(hx hi).1,?_⟩
    rintro ⟨_,Z,hZ,hz⟩
    have hy' : Y ∈ perp (byCols (normal Q)) := by
      rw [perp_cols,normal_normal]
      exact hY.2
    exact h.cycle.zero_on_independent hx (perp_cols_mul hy' hZ) hind hi hz
  have hh := (h.cycle.computes hs).on_row_ruling hQ inf_le_right
  rw [hd] at hh
  have hv' : v ⊆ s := Set.inter_subset_left
  have := Set.ncard_sdiff_add_ncard_of_subset hv'
  omega

/-- Every ruling needs twelve positions in a formula of length at most
twenty-two. The proof does not require the field to be finite. -/
theorem Formula.ruling_support (h : Formula a b c) (hn : Fintype.card I ≤ 22)
    (hp : finrank K P = 1) (ha : active a (byCols P) ⊆ s) : 12 ≤ s.ncard := by
  by_contra! hsmall
  obtain ⟨Q,hQ,hb⟩ := (h.active_cols hp ha hn).2 (by omega)
  exact hsmall.not_ge (h.paired_rulings hp hQ ha hb)

theorem Formula.ruling_support' (h : Formula a b c) (hn : Fintype.card I ≤ 22)
    (hp : finrank K P = 1) (ha : active a (byRows P) ⊆ s) : 12 ≤ s.ncard := by
  apply h.flip.ruling_support hn hp
  rwa [← turn_rows,flip_active]

/-- At most ten labels can lie in any physical six-space. -/
theorem Formula.physical (h : Formula a b c) (hn : Fintype.card I ≤ 22)
    (hp : finrank K P = 2) (ha : hull a s ≤ byCols P) :
    12 ≤ sᶜ.ncard := by
  apply h.ruling_support' hn (normal_line hp)
  rw [← perp_cols]
  exact (active_mono _ (perp_anti ha)).trans (perp_scope _ _)

theorem Formula.physical' (h : Formula a b c) (hn : Fintype.card I ≤ 22)
    (hp : finrank K P = 2) (ha : hull a s ≤ byRows P) :
    12 ≤ sᶜ.ncard := by
  apply h.ruling_support hn (normal_line hp)
  rw [← perp_rows]
  exact (active_mono _ (perp_anti ha)).trans (perp_scope _ _)

theorem Formula.four_support (h : Formula a b c) (hn : Fintype.card I ≤ 22)
    (hp : finrank K P = 2) (hl : S ≤ byCols P) (hd : 4 ≤ finrank K S)
    (ha : active a S ⊆ s) : 12 ≤ s.ncard := by
  by_contra! hsmall
  obtain ⟨Q,hQ,_,hb⟩ := (h.computes ha).flip.eleven_square hp
    (by rw [← turn_cols];exact flip_subset hl) (by rwa [turn_dim]) (by omega)
  have he := h.flip.cycle.cycle.physical hn hQ hb.le
  have hh := four_lb I hp hl hd (h.computes ha)
  have := ncard_parts s
  omega

theorem Formula.four_support' (h : Formula a b c) (hn : Fintype.card I ≤ 22)
    (hp : finrank K P = 2) (hl : S ≤ byRows P) (hd : 4 ≤ finrank K S)
    (ha : active a S ⊆ s) : 12 ≤ s.ncard := by
  apply h.flip.four_support hn hp (S := turn S)
  · exact flip_subset hl
  · rwa [turn_dim]
  rwa [flip_active]

theorem Formula.square_support (h : Formula a b c) (hn : Fintype.card I ≤ 22)
    (hp : finrank K P = 2) (hq : finrank K Q = 2)
    (ha : active a (rectangle P Q) ⊆ s) : 13 ≤ s.ncard := by
  let t := active a (rectangle P Q)
  have ht : 12 ≤ t.ncard :=
    h.four_support hn hp inf_le_left (by rw [rect_dim hp,hq]) (.refl _)
  have hc := h.computes (Set.Subset.refl t)
  have he := h.cycle.cycle.physical hn hp (s := t)
  have hf := h.cycle.physical' hn hq (s := t)
  have hh := ncard_parts t
  have hb : 7 ≤ width b t := by
    have hl := hc.rect_rows hp
    have hd := finrank_mono hl
    rw [rows_dim,hq] at hd
    by_contra! hw
    have heq := Submodule.eq_of_le_of_finrank_eq hl
      (le_antisymm (finrank_mono hl) (by rw [rows_dim,hq];exact Nat.le_of_lt_succ hw))
    have := hf heq.ge
    omega
  have hw : 7 ≤ width c t := by
    have hl := hc.has_plane hp inf_le_left (by rw [rect_dim hp,hq])
    by_contra! hw
    have heq := Submodule.eq_of_le_of_finrank_eq hl
      (le_antisymm (finrank_mono hl) (by rw [cols_dim,hp];exact Nat.le_of_lt_succ hw))
    have := he heq.ge
    omega
  have hj := (square_lb I hp hq).joint hc (.refl _) inf_le_left inf_le_right
  have hts : t.ncard ≤ s.ncard := Set.ncard_mono ha
  omega

end

variable {K I : Type} [Field K] [Fintype I] {a b c : I → M K} {X Y Z : M K}
    {S T L : Family K} {P Q : Lines K} {p q r : V K}
    {s t u : Set I} {i j : I}

/-- The diagonal multipliers at equality do not increase the dimension
of the short excess. Projecting to fifteen terms bounds its support. -/
theorem Computes.saturated (h : Computes a b c s (byCols P))
    (hP : finrank K P = 2) (ha : s ⊆ active a (byCols P))
    (hs : s.ncard = 9 + width c s) :
    (active c (perp (byCols P))).ncard + 27 ≤ Fintype.card I + 2 * width c s := by
  let f := extension K
  have h' := h.extend f
  have ha' : s ⊆ active (upList f a) (spread f (byCols P)) := by rwa [active_up]
  rw [spread_cols] at h' ha'
  have hP' := (grow_dim f _).trans hP
  obtain ⟨p,hp,hp0,hv,hg,hshape⟩ := generic_direction _ (upList f c) hP' ha'
  obtain ⟨q,_,hq⟩ := h'.exterior_generic hp hp0 hv
  have hs' : s.ncard = 9 + width (upList f c) s := by rwa [up_width]
  have he := h'.exterior_equality hP' hp hp0 hv hg hs'
  have hb := h'.stable_count hP' hs' hq hshape he
  rwa [← spread_cols,← spread_ann,active_up,up_width] at hb

/-- In a formula of length at most twenty-two, every full block of tests
uses at least eighteen positions. -/
theorem Formula.block_support (h : Formula a b c) (hn : Fintype.card I ≤ 22)
    (hp : finrank K P = 2) (ha : active a (byCols P) ⊆ s) : 18 ≤ s.ncard := by
  let t := active a (byCols P)
  suffices hh : 18 ≤ t.ncard from hh.trans (Set.ncard_mono ha)
  by_contra! hsmall
  have hc := h.computes (Set.Subset.refl t)
  have he := (block_lb I hp).output hc (cols_sends le_rfl)
  rw [cols_dim,hp] at he
  have hl := h.cycle.cycle.holds_left (hc.has_plane hp le_rfl (by rw [cols_dim,hp];decide)) hp
  have := ncard_parts t
  have hs := hc.saturated hp (Set.Subset.refl t) (by omega)
  rw [perp_cols] at hs
  have := h.cycle.cycle.ruling_support' hn (normal_line hp) (Set.Subset.refl _)
  omega

theorem Formula.ruling_capacity (h : Formula a b c) (hn : Fintype.card I ≤ 22)
    (hp : finrank K P = 1) (hs : hull a s ≤ byRows P) : 18 ≤ sᶜ.ncard := by
  apply h.block_support hn (plane_normal hp)
  rw [← perp_rows]
  exact (active_mono _ (perp_anti hs)).trans (perp_scope _ _)

theorem Formula.ruling_capacity' (h : Formula a b c) (hn : Fintype.card I ≤ 22)
    (hp : finrank K P = 1) (hs : hull a s ≤ byCols P) : 18 ≤ sᶜ.ncard := by
  apply h.flip.ruling_capacity hn hp
  rw [turn_hull,← turn_cols]
  exact flip_subset hs

theorem Computes.on_pencil (h : Computes a b c s S) (hp : finrank K P = 1)
    (hl : S ≤ byRows P) (hd : 2 ≤ finrank K S) :
    byRows P ≤ hull b s ∧ width b s + 3 ≤ s.ncard ∧ 6 ≤ s.ncard := by
  have hc : Cost I S 6 := fun _ _ _ _ h' =>
    (Nat.mul_le_mul_left 3 hd).trans (h'.on_row_ruling hp hl)
  obtain ⟨X,hx,hx0⟩ := nonzero_of_dim (A := S) (by omega)
  have he := (h hx).right_space
  rw [Submodule.eq_of_le_of_finrank_eq (rPart_le.mpr (hl hx))
    ((rPart_dim X).trans ((pure_rows hp hl X hx hx0).trans hp.symm))] at he
  have := hc.input h hl
  exact ⟨he,by omega,hc h⟩

theorem Formula.pencil_seven (h : Formula a b c) (hn : Fintype.card I ≤ 22)
    (hp : finrank K P = 1) (hl : S ≤ byRows P) (hd : 2 ≤ finrank K S)
    (ha : active a S ⊆ s) : 7 ≤ s.ncard := by
  obtain ⟨he,hw,hh⟩ := (h.computes ha).on_pencil hp hl hd
  by_contra! hsmall
  have hu : hull b s ≤ byRows P := (Submodule.eq_of_le_of_finrank_eq he
    (le_antisymm (finrank_mono he) (by change width b s ≤ _;rw [rows_dim,hp];omega))).ge
  have := h.cycle.ruling_capacity hn hp hu
  have := ncard_parts s
  omega

/-- Count a four-space through a ruling. When its complement uses at
most fifteen positions, a ruling pencil is supported on the inside. -/
theorem Formula.four_cut (h : Formula a b c) (hn : Fintype.card I ≤ 22)
    (hp : finrank K P = 1) (hs : byRows P ≤ hull a s)
    (hw : width a s ≤ 4) :
    16 ≤ sᶜ.ncard ∨ (s.ncard = 7 ∧ sᶜ.ncard = 15) := by
  have hq := plane_normal hp
  have hl := perp_hull_le_cols hs
  have he := dim_perp_hull a s
  have hd : 5 ≤ finrank K (perp (hull a s)) := by omega
  have hx := h.opposite_computes s
  have ht := (five_lb I hq hl hd).output hx (cols_sends hl)
  rw [cols_dim,hq] at ht
  have hh := hx.has_plane hq hl (by omega)
  have := dim_perp_hull c sᶜ
  by_cases hn' : 16 ≤ sᶜ.ncard
  · exact Or.inl hn'
  have hu := h.cycle.cycle.pencil_seven hn (normal_line hq) (perp_hull_le_rows hh)
    (by omega) (perp_scope _ _)
  rw [compl_compl] at hu
  have hb := h.cycle.cycle.holds_left hh hq
  rw [compl_compl] at hb
  have := ncard_parts s
  omega

theorem Formula.pencil_eight (h : Formula a b c) (hn : Fintype.card I ≤ 21)
    (hp : finrank K P = 1) (hl : S ≤ byRows P) (hd : 2 ≤ finrank K S)
    (ha : active a S ⊆ s) : 8 ≤ s.ncard := by
  obtain ⟨he,hw,_⟩ := (h.computes ha).on_pencil hp hl hd
  by_contra! hsmall
  have := h.cycle.four_cut (by omega) hp he (by omega)
  have := ncard_parts s
  omega

theorem Formula.pencil_eight_cols (h : Formula a b c) (hn : Fintype.card I ≤ 21)
    (hp : finrank K P = 1) (hl : S ≤ byCols P) (hd : 2 ≤ finrank K S)
    (ha : active a S ⊆ s) : 8 ≤ s.ncard := by
  apply h.flip.pencil_eight hn hp (S := turn S)
  · exact flip_subset hl
  · rwa [turn_dim]
  rwa [flip_active]

theorem Formula.five_support (h : Formula a b c) (hn : Fintype.card I ≤ 21)
    (hp : finrank K P = 2) (hl : S ≤ byCols P) (hd : 5 ≤ finrank K S)
    (ha : active a S ⊆ s) : 16 ≤ s.ncard := by
  have hx := h.computes ha
  have ht := (five_lb I hp hl hd).output hx (cols_sends hl)
  rw [cols_dim,hp] at ht
  have hb := h.cycle.cycle.holds_left (hx.has_plane hp hl (by omega)) hp
  have hu := perp_hull_le_rows (hx.has_plane hp hl (by omega))
  have := dim_perp_hull c s
  by_contra! hsmall
  have := h.cycle.cycle.pencil_eight hn (normal_line hp) hu (by omega) (perp_scope _ _)
  have := ncard_parts s
  omega

end

end Lemmata.MatmulRank23.Ternary
