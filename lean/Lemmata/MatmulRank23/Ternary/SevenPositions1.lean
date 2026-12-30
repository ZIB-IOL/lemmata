module

public import Lemmata.MatmulRank23.Ternary.SupportedDirections1

/-!
# Seven remaining positions (1 of 2)
-/

@[expose] public section

namespace Lemmata.MatmulRank23.Ternary.Splice

open Matrix Module Submodule Finset
open scoped Classical

noncomputable section

section

variable {K I : Type} [Field K] [Fintype I] {A Z B C D : Space K I}
    {x y z w u v : I → K} {i j : I}
variable {a b c : I → M K} {X Y Z : M K}
    {P Q L : Lines K} {S T : Family K} {p q r x y z : V K} {s t u : Set I}

open Side

variable {a b c : I → M F₃} {P Q L : Lines F₃} {X Y Z : M F₃}
    {f x y z v w d e p q r g h : V F₃} {m n o k : I}

/-- Seven regular positions. We select a marked direction and
a coordinate on its nonzero label. -/
structure Loom (a b c : I → M F₃) (P : Lines F₃) (s : Set I) (m : I)
    (f z : V F₃) : Prop extends FiveLeaves a b c P s where
  sizeO : toFiveLeaves.regular.ncard = 7
  hm : m ∈ toFiveLeaves.painted
  hseen : m ∈ active b (leaves a b P s)
  hf : normal P = F₃ ∙ f
  hz : toFiveLeaves.flag f m ⬝ᵥ z = 1

namespace Loom

variable (B : Loom a b c P s m f z)

abbrev net (B : Loom a b c P s m f z) := hull (B.joint f) B.planePart
abbrev host (B : Loom a b c P s m f z) := hull b B.regular
abbrev stem (B : Loom a b c P s m f z) := B.lead m
abbrev tip (B : Loom a b c P s m f z) := B.joint f m
def ratio (B : Loom a b c P s m f z) (i : I) := B.flag f i ⬝ᵥ z
def fresh (B : Loom a b c P s m f z) (i : I) := c i - B.ratio i • c m

theorem host_dim : finrank F₃ B.host = 4 := B.regular_width

theorem net_dim : finrank F₃ B.net ≤ 1 := by
  have hh := B.joint_width (B.hf.ge (mem_span_singleton_self f))
  rw [B.sizeO] at hh
  change width _ _ ≤ 1
  omega

theorem stem_ne : B.stem ≠ 0 := (B.point B.hm.1.1).2
theorem stem_source : B.source m = F₃ ∙ B.stem := B.generated B.hm.1
theorem flag_ne : B.flag f m ≠ 0 := (B.flag_live B.hf B.hm.1.1).mpr B.hm.2
theorem tip_ne : B.tip ≠ 0 := dy_ne B.stem_ne B.flag_ne

theorem net_line {T : M F₃} (ht : T ∈ B.net) : T ∈ F₃ ∙ B.tip :=
  Twin.line_of_mem B.net_dim (mem_hull _ B.hm.1) B.tip_ne ht

theorem transit_in (hi : i ∈ B.planePart) (hx : x ∈ P) : B.transit f i x ∈ B.net := by
  obtain ⟨d,hd⟩ := B.read_lead hi hx
  rw [FiveLeaves.transit,← hd,dy,smul_vecMulVec]
  exact smul_mem _ _ (mem_hull (B.joint f) hi)

theorem fresh_zero (hX : X ∈ B.host) (hi : i ∈ B.planePart) (hx : x ∈ P) :
    B.fresh i *ᵥ X *ᵥ a i *ᵥ x = 0 := by
  obtain ⟨F,hF⟩ := B.interpolate B.hf hX
  obtain ⟨d,hd⟩ := mem_span_singleton.mp (B.net_line (B.transit_in hi hx))
  have he := congrArg (fun u => u *ᵥ z) hd
  simp only [tip,FiveLeaves.transit,FiveLeaves.joint,smul_mulVec,dy_project,B.hz,one_smul] at he
  rw [fresh,sub_mulVec,smul_mulVec,← hF.pass hi hx,← hd,map_smul,hF _ B.hm.1]
  rw [← mulVec_smul,← mulVec_smul,← mulVec_smul,← mulVec_smul,ratio,he,sub_self]

theorem fresh_identity (hX : X ∈ B.host) (hx : x ∈ P) (Y : M F₃) :
    (∑ i ∈ B.regular.toFinset, trace (b i*Y) • (B.fresh i *ᵥ X *ᵥ a i *ᵥ x)) =
      trace (X*Y) • x := by
  have ht : B.regular.toFinset ⊆ s.toFinset :=
    fun _ hi => Set.mem_toFinset.mpr (Set.mem_toFinset.mp hi).1
  rw [sum_subset ht]
  · have hh := congrArg (fun U => c m *ᵥ X *ᵥ U *ᵥ z) (B.sum_label B.hf hx Y)
    simp only [sum_mulVec,smul_mulVec,FiveLeaves.transit,dy_project,zero_mulVec,mulVec_sum,
      mulVec_smul] at hh
    simp only [fresh,sub_mulVec,smul_mulVec,smul_sub,sum_sub_distrib,B.sum_value hx X Y,
      ratio,hh,mulVec_zero,sub_zero]
  intro i hi he
  have hh : i ∈ B.planePart := by_contra fun hn =>
    he (Set.mem_toFinset.mpr ⟨Set.mem_toFinset.mp hi,hn⟩)
  rw [B.fresh_zero hX hh hx,smul_zero]

abbrev crown (B : Loom a b c P s m f z) := Side.face a P s (B.source m)
abbrev ground (B : Loom a b c P s m f z) := B.planePart \ B.crown

theorem at_crown : m ∈ B.crown := B.on_source B.hm.1.1 le_rfl
theorem stem_dim : finrank F₃ (B.source m) = 1 := B.one_source B.hm.1
theorem crown_sub : B.crown ⊆ B.planePart := covers_linear B.stem_dim

theorem rest (hi : i ∈ B.ground) : i ∉ labels c P s := by
  intro h
  have hh : (B.rays B.painted).ncard ≤ 1 :=
    (B.rays_le B.hf (.refl _)).trans ((width_mono _ Set.inter_subset_left).trans B.net_dim)
  have he := ((Set.ncard_le_one (Set.toFinite _)).mp hh) _ (Set.mem_image_of_mem B.source
    (show i ∈ B.painted from ⟨hi.1,h⟩)) _ (Set.mem_image_of_mem B.source B.hm)
  exact hi.2 (B.on_source hi.1.1 he.le)

theorem low (hi : i ∈ B.ground) : B.fresh i = c i ∧ c i ∈ byCols P := by
  have he := not_not.mp (mt (B.flag_live B.hf hi.1.1).mp (B.rest hi))
  constructor
  · rw [fresh,ratio,he,zero_dotProduct,zero_smul,sub_zero]
  rw [← scan_ker B.hf,LinearMap.mem_ker]
  exact he

theorem marked :
    ∃ Y ∈ missing b s B.crown, trace (b m*Y) ≠ 0 := by
  by_contra! h
  have he : leaves a b P s ≤ (pairing (b m)).ker := by
    refine leaves_le.mpr fun L hl Y hy => ?_
    change trace (b m*Y) = 0
    by_contra ht
    have hu := leaf_mem.mp hy ⟨B.hm.1.1,ht⟩
    exact ht (h Y (by rw [crown,B.same_face hl hu];exact hy))
  obtain ⟨Y,hy,hz⟩ := B.hseen
  exact hz (he hy)

theorem supported_stem :
    ∃ x ≠ 0, dy B.stem x ∈ perp B.host := by
  obtain ⟨Y,hy,ht⟩ := B.marked
  have hy' : Y ≠ 0 := fun h => ht (by rw [h,mul_zero,trace_zero])
  obtain ⟨u,v,_,hv,rfl⟩ := as_dy (pure_cols B.stem_dim (B.long_block B.stem_dim rfl) _ hy hy')
  have hu := (dy_cols_iff hv).mp (B.long_block B.stem_dim rfl hy)
  rw [B.stem_source] at hu
  obtain ⟨d,rfl⟩ := mem_span_singleton.mp hu
  rw [dy,smul_vecMulVec,← vecMulVec_smul] at hy hy'
  refine ⟨d • v,fun h => hy' (by rw [h,vecMulVec_zero]),?_⟩
  exact leaf_mono B.crown_sub hy

theorem crown_three : 3 ≤ B.crown.ncard := by
  by_contra! hn
  obtain ⟨Y,hy,hY⟩ := B.marked
  have hy' : Y ≠ 0 := fun h => hY (by rw [h,mul_zero,trace_zero])
  have hw := (at_column B.computes B.plane (leaf_mem.mp hy) hy'
    ((read_le _ _ _).trans (show B.crown.ncard ≤ 2 by omega)) P.zero_mem).1
  let Z := dy z f
  have hz : Z ∈ perp (byCols P) := by
    rw [perp_cols,B.hf]
    exact dy_rows (mem_span_singleton_self _) _
  let u := B.crown ∩ seen c Z
  have hu : u ⊆ B.crown := Set.inter_subset_left
  have hm : m ∈ u := by
    refine ⟨B.at_crown,?_⟩
    change trace (c m * dy z f) ≠ 0
    rw [dy,mul_vecMulVec,trace_vecMulVec,dotProduct_comm,dotProduct_mulVec]
    exact B.hz ▸ one_ne_zero
  have h0 : readWidth b (missing b s B.crown) u ≠ 0 :=
    fun ht => (read_zero _ _ _).mp ht hm ⟨Y,hy,hY⟩
  have hh : readWidth b (missing b s B.crown) u + readWidth a (byCols P) u ≤ u.ncard :=
    B.formula.projected_relations (cols_sends le_rfl) B.active_eq.le hz Set.inter_subset_right
      (by grind) (hu.trans Side.face_subset)
  have h' := (read_mono a (byCols P) (show B.crown ⊆ u ∪ (B.crown \ u) by grind)).trans
    (read_union _ _ _ _)
  have := read_le a (byCols P) (B.crown \ u)
  have := Set.ncard_sdiff_add_ncard_of_subset hu
  omega

theorem ground_eight : B.ground.ncard ≤ 8 := by
  have := Set.ncard_sdiff_add_ncard_of_subset B.crown_sub
  have hh : B.regular.ncard + B.planePart.ncard = s.ncard :=
    Set.ncard_sdiff_add_ncard_of_subset (show B.planePart ⊆ s from fun _ hi => hi.1)
  have := B.size
  have := B.sizeO
  have := B.crown_three
  unfold ground
  omega

end Loom

end

variable {K I : Type} [Field K] [Fintype I] {A Z C D : Space K I}
    {x y z w u v : I → K} {i j : I}
variable {a b c : I → M K} {X Y Z : M K}
    {P Q L : Lines K} {S T : Family K} {p q r x y z : V K} {s t u : Set I}

open Side

variable {a b c : I → M F₃} {P Q L : Lines F₃} {X Y Z : M F₃}
    {f x y z v w d e p q r g h : V F₃} {m n o k : I}

namespace Loom

variable (B : Loom a b c P s m f z)
variable {r l n : Dual F₃ P} {u u' : P}

def raw (_ : Loom a b c P s m f z) (i : I) := (a i).mulVecLin.domRestrict P
def shaft (B : Loom a b c P s m f z) := Submodule.span F₃ (B.raw '' B.regular)

theorem position (hi : i ∈ B.regular) : B.raw i ∈ B.shaft := subset_span ⟨_,hi,rfl⟩

include B in
theorem pair : ∃ u v : P, Apart F₃ (u : V F₃) (v : V F₃) := by
  obtain ⟨x,hx,hx'⟩ := nonzero_of_dim (A := P) (by rw [B.plane];decide)
  obtain ⟨y,hy,hy'⟩ : ∃ y ∈ P, y ∉ F₃ ∙ x := by
    by_contra! h
    have := finrank_mono (show P ≤ F₃ ∙ x from fun y hy => h y hy)
    rw [B.plane,finrank_span_singleton hx'] at this
    omega
  exact ⟨⟨_,hx⟩,⟨_,hy⟩,hx',hy'⟩

def twine (B : Loom a b c P s m f z) (u u' : P) :
    (B.host × B.host) →ₗ[F₃] (B.shaft →ₗ[F₃] V F₃) where
  toFun H := {
    toFun := fun A => H.1.val *ᵥ A.val u + H.2.val *ᵥ A.val u'
    map_add' := by intros;simp only [Submodule.coe_add,LinearMap.add_apply,mulVec_add];abel
    map_smul' := by intros;simp [mulVec_smul,smul_add] }
  map_add' := by intro H G;apply LinearMap.ext;intro A;simp only [Prod.fst_add,Prod.snd_add,Submodule.coe_add,
    add_mulVec,LinearMap.add_apply,LinearMap.coe_mk,AddHom.coe_mk];abel
  map_smul' := by intro d H;apply LinearMap.ext;intro A;simp [smul_mulVec,smul_add]

theorem twine_inj (hp : Apart F₃ (u : V F₃) (u' : V F₃)) :
    Function.Injective (B.twine u u') := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  rintro ⟨X,Y⟩ h
  have hh (T : M F₃) : trace (X.val*T) = 0 ∧ trace (Y.val*T) = 0 := by
    apply hp.cancel
    rw [← B.fresh_identity X.property u.property,← B.fresh_identity Y.property u'.property,
      ← sum_add_distrib]
    apply sum_eq_zero
    intro i hi
    have he := DFunLike.congr_fun h ⟨B.raw i,B.position (Set.mem_toFinset.mp hi)⟩
    change X.val *ᵥ a i *ᵥ u.val + Y.val *ᵥ a i *ᵥ u'.val = 0 at he
    rw [← smul_add,← mulVec_add,he,mulVec_zero,smul_zero]
  apply Prod.ext
  · apply Subtype.ext
    apply Matrix.ext_iff_trace_mul_right.mpr
    intro T
    exact (hh T).1.trans (by change 0 = trace (0*T);simp)
  · apply Subtype.ext
    apply Matrix.ext_iff_trace_mul_right.mpr
    intro T
    exact (hh T).2.trans (by change 0 = trace (0*T);simp)

theorem twine_dim (hp : Apart F₃ (u : V F₃) (u' : V F₃)) :
    finrank F₃ (B.twine u u').range = 8 := by
  rw [LinearMap.finrank_range_of_inj (B.twine_inj hp),finrank_prod,B.host_dim]

theorem shape_dim : finrank F₃ (B.shaft →ₗ[F₃] V F₃) = finrank F₃ B.shaft * 3 := by
  let _ : Module.Free F₃ B.shaft := Module.Free.of_divisionRing F₃ B.shaft
  rw [finrank_linearMap F₃ F₃ B.shaft (V F₃),dimV]

theorem shaft_low : 3 ≤ finrank F₃ B.shaft := by
  obtain ⟨u,v,h⟩ := B.pair
  have ht := Submodule.finrank_le (B.twine u v).range
  rw [B.twine_dim h,B.shape_dim] at ht
  omega

end Loom

section

variable {r l n : Dual F₃ P} {u u' : P}

theorem choose_form {E : Type} [AddCommGroup E] [Module K E]
    {T : Submodule K E} {x : E} (hx : x ∉ T) :
    ∃ r : Dual K E, r x = 1 ∧ ∀ z ∈ T, r z = 0 := by
  rw [← Subspace.dualAnnihilator_dualCoannihilator_eq (W := T),mem_dualCoannihilator] at hx
  push Not at hx
  obtain ⟨r,hr,hx⟩ := hx
  refine ⟨(r x)⁻¹ • r,by simp [hx],?_⟩
  exact (mem_dualAnnihilator _).mp (smul_mem _ _ hr)

theorem form_live {E : Type} [AddCommGroup E] [Module K E]
    {x : E} (hx : x ≠ 0) : ∃ r : Dual K E, r x = 1 := by
  obtain ⟨r,h,_⟩ := choose_form (K := K) (T := ⊥) hx
  exact ⟨r,h⟩

theorem form_point {E : Type} [AddCommGroup E] [Module K E]
    {r : Dual K E} (hr : r ≠ 0) : ∃ x, r x = 1 := by
  obtain ⟨x,hx⟩ : ∃ x, r x ≠ 0 := by
    by_contra! h
    exact hr (LinearMap.ext h)
  exact ⟨(r x)⁻¹ • x,by simp [hx]⟩

/-- The regular coefficient matrices span at most a three-dimensional
space, which also contains a rank-one map on the marked direction. -/
structure Compact (a b c : I → M F₃) (P : Lines F₃) (s : Set I) (m : I)
    (f z y : V F₃) (l : Dual F₃ P) : Prop extends Loom a b c P s m f z where
  upper : finrank F₃ toLoom.shaft ≤ 3
  live : y ≠ 0
  marked : dy toLoom.stem y ∈ perp toLoom.host
  base : l.smulRight toLoom.stem ∈ toLoom.shaft
  base_ne : l ≠ 0

namespace Compact

variable (B : Compact a b c P s m f z y l)

abbrev tick (B : Compact a b c P s m f z y l) : B.shaft := ⟨_,B.base⟩

theorem tick_ne : B.tick ≠ 0 := by
  intro h
  obtain ⟨v,hv⟩ := form_point B.base_ne
  have ht := DFunLike.congr_fun (congrArg Subtype.val h) v
  apply B.stem_ne
  simpa [tick,hv] using ht

theorem stem_zero (hX : X ∈ B.host) : y ⬝ᵥ X *ᵥ B.stem = 0 := by
  have ht := mem_perp'.mp B.marked X hX
  rwa [dy,mul_vecMulVec,trace_vecMulVec,dotProduct_comm] at ht

def readStem (B : Compact a b c P s m f z y l) : Dual F₃ (B.shaft →ₗ[F₃] V F₃) where
  toFun := fun F => y ⬝ᵥ F B.tick
  map_add' := by intros;simp [dotProduct_add]
  map_smul' := by intros;simp [dotProduct_smul]

theorem tick_full :
    finrank F₃ B.readStem.ker ≤ 8 := by
  have hn : B.readStem.ker ≠ ⊤ := by
    obtain ⟨g,hg⟩ := form_live (K := F₃) (E := B.shaft) B.tick_ne
    obtain ⟨x,hx⟩ := dual_vector B.live
    intro he
    have hh : B.readStem (g.smulRight x) = 0 :=
      LinearMap.mem_ker.mp (he.ge Submodule.mem_top)
    change y ⬝ᵥ (g B.tick • x) = 0 at hh
    rw [hg,one_smul,hx] at hh
    contradiction
  have hd := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hn)
  rw [finrank_top,B.shape_dim] at hd
  have := B.upper
  omega

theorem twine_full (hp : Apart F₃ (u : V F₃) (u' : V F₃)) :
    (B.twine u u').range = B.readStem.ker := by
  apply Submodule.eq_of_le_of_finrank_le _ (by rw [B.twine_dim hp];exact B.tick_full)
  rintro _ ⟨⟨X,Y⟩,rfl⟩
  change y ⬝ᵥ (X.val *ᵥ l.smulRight B.stem u + Y.val *ᵥ l.smulRight B.stem u') = 0
  rw [LinearMap.smulRight_apply,LinearMap.smulRight_apply,mulVec_smul,mulVec_smul,
    dotProduct_add,dotProduct_smul,dotProduct_smul,B.stem_zero X.property,
    B.stem_zero Y.property,smul_zero,smul_zero,add_zero]

theorem lift {F : B.shaft →ₗ[F₃] V F₃} (hf : y ⬝ᵥ F B.tick = 0) :
    ∃ (X Y : B.host) (p q : P), ∀ A : B.shaft, X.val *ᵥ A.val p + Y.val *ᵥ A.val q = F A := by
  obtain ⟨v,w,h⟩ := B.pair
  obtain ⟨⟨X,Y⟩,he⟩ := (B.twine_full h).ge (show F ∈ B.readStem.ker from hf)
  exact ⟨X,Y,v,w,DFunLike.congr_fun he⟩

theorem reaches (hx : y ⬝ᵥ x = 0) : ∃ X ∈ B.host, X *ᵥ B.stem = x := by
  obtain ⟨g,hg⟩ := form_live (K := F₃) (E := B.shaft) B.tick_ne
  obtain ⟨X,Y,p,q,he⟩ := B.lift (F := g.smulRight x) (by rwa [LinearMap.smulRight_apply,hg,one_smul])
  have ht := he B.tick
  rw [LinearMap.smulRight_apply g,hg,one_smul] at ht
  change X.val *ᵥ l.smulRight B.stem p + Y.val *ᵥ l.smulRight B.stem q = _ at ht
  rw [LinearMap.smulRight_apply,LinearMap.smulRight_apply,mulVec_smul,mulVec_smul] at ht
  exact ⟨l p • X.val + l q • Y.val,add_mem (smul_mem _ _ X.property)
    (smul_mem _ _ Y.property),by rw [add_mulVec,smul_mulVec,smul_mulVec,ht]⟩

theorem only_tick (hr : r.smulRight B.stem ∈ B.shaft) : r ∈ F₃ ∙ l := by
  let R : B.shaft := ⟨_,hr⟩
  suffices hh : R ∈ F₃ ∙ B.tick by
    obtain ⟨a,ha⟩ := mem_span_singleton.mp hh
    refine mem_span_singleton.mpr ⟨a,LinearMap.ext fun v => ?_⟩
    have hu := DFunLike.congr_fun (congrArg Subtype.val ha) v
    change a • l.smulRight B.stem v = r.smulRight B.stem v at hu
    rw [LinearMap.smulRight_apply,LinearMap.smulRight_apply,smul_smul] at hu
    exact (smul_left_injective F₃ B.stem_ne) hu
  by_contra hn
  obtain ⟨g,hg,h0⟩ := choose_form (K := F₃) (E := B.shaft) hn
  obtain ⟨x,hx⟩ := dual_vector B.live
  obtain ⟨X,Y,p,q,he⟩ := B.lift (F := g.smulRight x)
    (by rw [LinearMap.smulRight_apply,h0 _ (mem_span_singleton_self _),zero_smul,dotProduct_zero])
  have ht := congrArg (fun z => y ⬝ᵥ z) (he R)
  rw [LinearMap.smulRight_apply g,hg,one_smul,hx] at ht
  change y ⬝ᵥ (X.val *ᵥ r.smulRight B.stem p + Y.val *ᵥ r.smulRight B.stem q) = _ at ht
  rw [LinearMap.smulRight_apply,LinearMap.smulRight_apply,mulVec_smul,mulVec_smul,
    dotProduct_add,dotProduct_smul,dotProduct_smul,B.stem_zero X.property,
    B.stem_zero Y.property,smul_zero,smul_zero,add_zero] at ht
  contradiction

theorem silent (hi : i ∈ B.crown) (hx : y ⬝ᵥ x = 0) : B.fresh i *ᵥ x = 0 := by
  obtain ⟨X,hX,rfl⟩ := B.reaches hx
  have hh : B.stem ∈ B.source i := (B.same_face B.stem_dim hi).ge (B.point B.hm.1.1).1
  obtain ⟨u,hu,he⟩ := hh
  change a i *ᵥ u = B.stem at he
  rw [← he]
  exact B.fresh_zero hX (B.crown_sub hi) hu

end Compact

def peek (x : V K) : M K →ₗ[K] V K where
  toFun X := X *ᵥ x
  map_add' _ _ := add_mulVec _ _ _
  map_smul' _ _ := smul_mulVec _ _ _

def spot (x : V K) (P : Lines K) : Dual K P where
  toFun w := w.val ⬝ᵥ x
  map_add' _ _ := add_dotProduct _ _ _
  map_smul' _ _ := smul_dotProduct _ _ _

def stick (x : V K) (P : Lines K) : Dual K P →ₗ[K] (P →ₗ[K] V K) where
  toFun r := r.smulRight x
  map_add' := by intros;apply LinearMap.ext;intro v;simp [add_smul]
  map_smul' := by intros;apply LinearMap.ext;intro v;simp [smul_smul]

theorem stick_inj (hp : p ≠ 0) : Function.Injective (stick p P) := by
  intro r t h
  apply LinearMap.ext
  intro v
  exact smul_left_injective F₃ hp (DFunLike.congr_fun h v)

theorem stick_rank (hp : p ≠ 0) :
    finrank F₃ (stick p P).range = finrank F₃ P := by
  rw [LinearMap.finrank_range_of_inj (stick_inj hp),Subspace.dual_finrank_eq]

namespace Compact

variable (B : Compact a b c P s m f z y l)

theorem no_kill (x : V F₃) : ∃ X ∈ B.host, X ≠ 0 ∧ X *ᵥ x = 0 := by
  have hh := dim_map (peek x) B.host
  have hd := Submodule.finrank_le (B.host.map (peek x))
  rw [dimV] at hd
  rw [B.host_dim] at hh
  obtain ⟨X,hX,hX'⟩ := nonzero_of_dim (A := B.host ⊓ (peek x).ker) (by omega)
  exact ⟨X,hX.1,hX',hX.2⟩

def vary (v : P) : (P →ₗ[F₃] V F₃) →ₗ[F₃] V F₃ where
  toFun A := A v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem wide (hu : u ≠ 0) : 2 ≤ finrank F₃ (B.shaft.map (vary u)) := by
  by_contra! h
  obtain ⟨t,ht,ht'⟩ : ∃ t : V F₃, (B.shaft.map (vary u)) ≤ F₃ ∙ t ∧ True := by
    by_cases hd : (B.shaft.map (vary u)) = ⊥
    · exact ⟨0,hd.le.trans bot_le,trivial⟩
    obtain ⟨x,hx,hx'⟩ := nonzero_of_dim (A := (B.shaft.map (vary u)))
      (Nat.pos_of_ne_zero (mt Submodule.finrank_eq_zero.mp hd))
    exact ⟨x,fun _ hv => Twin.line_of_mem (by omega) hx hx' hv,trivial⟩
  obtain ⟨X,hX,hX',he⟩ := B.no_kill t
  apply hX'
  apply Matrix.ext_iff_trace_mul_right.mpr
  intro Y
  rw [zero_mul,trace_zero]
  have hv := B.fresh_identity hX u.property Y
  have hh : trace (X*Y) • u.val = 0 := by
    rw [← hv]
    apply sum_eq_zero
    intro i hi
    have hm : a i *ᵥ u.val ∈ (B.shaft.map (vary u)) :=
      ⟨B.raw i,B.position (Set.mem_toFinset.mp hi),rfl⟩
    obtain ⟨d,hd⟩ := mem_span_singleton.mp (ht hm)
    rw [← hd,mulVec_smul,he,smul_zero,mulVec_zero,smul_zero]
  exact (smul_eq_zero.mp hh).resolve_right (fun h => hu (Subtype.ext h))

theorem one_ker (hu : u ≠ 0) : finrank F₃ ↥(B.shaft ⊓ (vary u).ker) ≤ 1 := by
  have := B.wide hu
  have hh : finrank F₃ (B.shaft.map (vary u)) + finrank F₃ ↥(B.shaft ⊓ (vary u).ker) =
      finrank F₃ B.shaft := dim_map (vary u) B.shaft
  have := B.upper
  omega

include B in
theorem off (r : Dual F₃ P) : ∃ u ≠ 0, r u = 0 := by
  have hh := r.finrank_range_add_finrank_ker
  have hd := Submodule.finrank_le r.range
  rw [finrank_self] at hd
  rw [B.plane] at hh
  obtain ⟨u,hu,hu'⟩ := nonzero_of_dim (A := r.ker) (by omega)
  exact ⟨u,hu',hu⟩

theorem unique (hx : x ≠ 0) (hr : r ≠ 0) (he : r.smulRight x ∈ B.shaft)
    (hy : r.smulRight v ∈ B.shaft) : v ∈ F₃ ∙ x := by
  obtain ⟨u,hu,hu'⟩ := B.off r
  obtain ⟨w,hw⟩ := form_point hr
  have hR : r.smulRight x ≠ 0 := by
    intro h
    exact hx (by simpa [hw] using DFunLike.congr_fun h w)
  have he' : r.smulRight x ∈ B.shaft ⊓ (vary u).ker :=
    ⟨he,by change r u • x = 0;rw [hu',zero_smul]⟩
  have hy' : r.smulRight v ∈ B.shaft ⊓ (vary u).ker :=
    ⟨hy,by change r u • v = 0;rw [hu',zero_smul]⟩
  obtain ⟨d,hd⟩ := mem_span_singleton.mp (Twin.line_of_mem (B.one_ker hu) he' hR hy')
  exact mem_span_singleton.mpr ⟨d,by simpa [hw] using DFunLike.congr_fun hd w⟩

theorem spot_all (r : Dual F₃ P) : ∃ h, spot h P = r := by
  obtain ⟨g,hg⟩ := r.exists_extend
  let h := fun j => g (Pi.single j 1)
  have he (v : V F₃) : v ⬝ᵥ h = g v := by
    conv_rhs => rw [show v = ∑ j : Axis, v j • (Pi.single j 1 : V F₃) by ext;simp [Pi.single_apply]]
    simp [dotProduct,h]
  exact ⟨h,by apply LinearMap.ext;intro v;exact (he v.val).trans (DFunLike.congr_fun hg v)⟩

theorem residual (h : V F₃) (x : V F₃) (Y : M F₃) :
    (spot h P).smulRight (Y *ᵥ x) =
    ∑ i ∈ s.toFinset, (trace (b i*Y) * (h ⬝ᵥ B.fresh i *ᵥ x)) • B.raw i := by
  apply LinearMap.ext
  intro v
  have he := congrArg (fun U => U *ᵥ x) (on_words B.computes v.property Y h)
  rw [forward_sum,sum_mulVec,smul_mulVec] at he
  rw [LinearMap.sum_apply,LinearMap.smulRight_apply]
  refine Eq.trans he.symm ?_
  have hh := congrArg (fun U => U *ᵥ z) (B.sum_label B.hf v.property Y)
  simp only [sum_mulVec,smul_mulVec,FiveLeaves.transit,dy_project,zero_mulVec] at hh
  rw [sum_subtype (p := (· ∈ s)) _ (fun i => Set.mem_toFinset)
    (fun i => (((trace (b i*Y) * (h ⬝ᵥ B.fresh i *ᵥ x)) • B.raw i) v))] <;> try infer_instance
  rw [sum_subtype (p := (· ∈ s)) _ (fun i => Set.mem_toFinset)
    (fun i => trace (b i*Y) • (B.flag f i ⬝ᵥ z) • a i *ᵥ v.val)] at hh <;> try infer_instance
  conv_lhs => rw [← sub_zero (∑ _ : s, _),← smul_zero (h ⬝ᵥ c m *ᵥ x),← hh,
    Finset.smul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  simp only [smul_mulVec,← mulVec_mulVec,dy_project,Loom.fresh,sub_mulVec,
    dotProduct_sub,dotProduct_smul,mulVec_smul,LinearMap.smul_apply]
  change trace (b i*Y) • _ - _ = _ • a i *ᵥ v.val
  rw [Loom.ratio,smul_eq_mul,mul_sub,sub_smul,smul_smul,smul_smul,smul_smul]
  ring_nf

theorem missing_one (hY : ∀ i ∈ B.ground, trace (b i*Y) = 0)
    (hx : y ⬝ᵥ x = 0) : Y *ᵥ x = 0 := by
  have hb (r : Dual F₃ P) : r.smulRight (Y *ᵥ x) ∈ B.shaft := by
    obtain ⟨h,rfl⟩ := spot_all r
    rw [B.residual]
    apply Submodule.sum_mem
    intro i hi
    by_cases h : i ∈ B.planePart
    · by_cases he : i ∈ B.crown
      · rw [B.silent he hx,dotProduct_zero,mul_zero,zero_smul];exact zero_mem _
      rw [hY _ ⟨h,he⟩,zero_mul,zero_smul];exact zero_mem _
    exact smul_mem _ _ (B.position ⟨Set.mem_toFinset.mp hi,h⟩)
  obtain ⟨d,hd⟩ := mem_span_singleton.mp
    (B.unique B.stem_ne B.base_ne B.base (hb l))
  by_contra hn
  have hd0 : d ≠ 0 := fun h => hn (hd.symm.trans (by rw [h,zero_smul]))
  have htop : (⊤ : Submodule F₃ (Dual F₃ P)) ≤ F₃ ∙ l := by
    intro r _
    apply B.only_tick
    have hh := hb r
    rw [← hd] at hh
    have he : r.smulRight (d • B.stem) = d • r.smulRight B.stem := by
      apply LinearMap.ext;intro v;exact smul_comm _ _ _
    rw [he] at hh
    exact (B.shaft.smul_mem_iff hd0).mp hh
  have := finrank_mono htop
  rw [finrank_top,Subspace.dual_finrank_eq,B.plane,finrank_span_singleton B.base_ne] at this
  contradiction

theorem live_ground : 6 ≤ width b B.ground := by
  have ht : perp (hull b B.ground) ≤ byRows (F₃ ∙ y) := by
    intro Y hy
    rw [← normal_normal (F₃ ∙ y),← perp_cols,← vanishes,shadow]
    intro x hx
    exact B.missing_one (mem_perp_hull.mp hy) ((dotProduct_comm _ _).trans
      (normal_mem.mp hx _ (mem_span_singleton_self _)))
  have hh := finrank_mono ht
  rw [rows_dim,finrank_span_singleton B.live] at hh
  have := dim_perp_hull b B.ground
  omega

theorem not_plane (hx : x ≠ 0) (hp : x ⬝ᵥ B.stem = 0)
    (ht : ∀ i ∈ B.regular, ∀ v ∈ P, x ⬝ᵥ a i *ᵥ v = 0) : False := by
  let R := rectangle P (F₃ ∙ x)
  have he : active a R ⊆ B.ground := by
    intro i hi
    have hu : i ∈ s := B.active_eq.le (active_mono a (show R ≤ byCols P from inf_le_left) hi)
    by_contra hn
    obtain ⟨X,hX,ht'⟩ := hi
    apply ht'
    suffices h : R ≤ (pairing (a i)).ker from h hX
    apply rect_le B.plane
    intro v hv q hq
    obtain ⟨r,rfl⟩ := mem_span_singleton.mp hq
    change trace (a i * dy v (r • x)) = 0
    rw [dy,mul_vecMulVec,trace_vecMulVec,dotProduct_comm,smul_dotProduct]
    suffices hh : x ⬝ᵥ a i *ᵥ v = 0 by rw [hh,smul_zero]
    by_cases h : i ∈ B.planePart
    · have he : i ∈ B.crown := by_contra fun hh => hn ⟨h,hh⟩
      have hh := he.2 _ hv
      rw [B.stem_source] at hh
      obtain ⟨d,hd⟩ := mem_span_singleton.mp hh
      rw [← hd,dotProduct_smul,hp,smul_zero]
    exact ht _ ⟨hu,h⟩ v hv
  have hrs : R ≤ byRows (F₃ ∙ x) := inf_le_right
  obtain ⟨u,c',_,_,hh,_,hb⟩ := (B.formula.computes he).flip.project_off (rows_sends hrs)
    (Set.empty_subset _) (by simp)
  have h' : turn R ≤ byCols (F₃ ∙ x) := (flip_subset hrs).trans (turn_rows _).le
  have hh' := hh.on_ruling (finrank_span_singleton hx) h'
  rw [turn_dim,show R = rectangle P (F₃ ∙ x) from rfl,rect_dim B.plane,
    finrank_span_singleton hx] at hh'
  rw [flip_width,cols_dim,finrank_span_singleton hx] at hb
  have := B.ground_eight
  have := B.live_ground
  omega

theorem shaft_spread (L : Lines F₃) (hL : finrank F₃ L ≤ 2) (hp : B.stem ∈ L)
    (ht : ∀ A ∈ B.shaft, ∀ v, A v ∈ L) : False := by
  obtain ⟨x,hx,hx'⟩ := nonzero_of_dim (A := normal L) (by have := normal_dim L;omega)
  exact B.not_plane hx' (normal_mem.mp hx _ hp) fun _ hi v hv =>
    normal_mem.mp hx _ (ht _ (B.position hi) ⟨v,hv⟩)

abbrev stalk (B : Compact a b c P s m f z y l) := (stick B.stem P).range

theorem stalk_rank : finrank F₃ B.stalk = 2 := (stick_rank B.stem_ne).trans B.plane

theorem lift_upper : finrank F₃ ↥(B.shaft ⊔ B.stalk) ≤ 4 := by
  have hh : 0 < finrank F₃ ↥(B.shaft ⊓ B.stalk) := by
    refine Nat.pos_of_ne_zero (mt Submodule.finrank_eq_zero.mp ?_)
    intro h
    have hu : l.smulRight B.stem ∈ B.shaft ⊓ B.stalk := ⟨B.base,⟨l,rfl⟩⟩
    rw [h] at hu
    exact B.tick_ne (Subtype.ext hu)
  have he := finrank_sup_add_finrank_inf_eq B.shaft B.stalk
  rw [B.stalk_rank] at he
  have hd : finrank F₃ B.shaft ≤ 3 := B.upper
  omega

theorem stalk_sep (hx : x ∉ F₃ ∙ B.stem) :
    Disjoint (stick x P).range B.stalk := by
  apply Submodule.disjoint_def.mpr
  rintro T ⟨r,rfl⟩ ⟨n,hn⟩
  apply LinearMap.ext
  intro u
  change r u • x = 0
  have hh : r u • x ∈ F₃ ∙ B.stem :=
    mem_span_singleton.mpr ⟨n u,DFunLike.congr_fun hn u⟩
  by_cases h : r u = 0
  · rw [h,zero_smul]
  exact (hx (((F₃ ∙ B.stem).smul_mem_iff h).mp hh)).elim

theorem stalk_large (hx : x ∉ F₃ ∙ B.stem) :
    ¬ (stick x P).range ≤ B.shaft ⊔ B.stalk := by
  intro h
  have hax : Apart F₃ B.stem x := ⟨B.stem_ne,hx⟩
  have hd := finrank_sup_add_finrank_inf_eq (stick x P).range B.stalk
  rw [(B.stalk_sep hx).eq_bot,finrank_bot,stick_rank hax.ne,B.plane,B.stalk_rank] at hd
  have he := Submodule.eq_of_le_of_finrank_le
    (show (stick x P).range ⊔ B.stalk ≤ B.shaft ⊔ B.stalk from sup_le h le_sup_right)
    (B.lift_upper.trans (by omega))
  apply B.shaft_spread _ hax.dim.le (mem_sup_left (mem_span_singleton_self _))
  intro A hA u
  have h' : A ∈ (stick x P).range ⊔ B.stalk := he.ge (mem_sup_left hA)
  obtain ⟨_,⟨r,rfl⟩,_,⟨n,rfl⟩,rfl⟩ := Submodule.mem_sup.mp h'
  exact add_mem (mem_sup_right (mem_span_singleton.mpr ⟨r u,rfl⟩))
    (mem_sup_left (mem_span_singleton.mpr ⟨n u,rfl⟩))

theorem from_stem {T : P →ₗ[F₃] V F₃} (ht : ∀ u, T u ∈ F₃ ∙ B.stem) :
    T ∈ B.stalk := by
  obtain ⟨g,hg⟩ := form_live (K := F₃) B.stem_ne
  refine ⟨g.comp T,LinearMap.ext fun u => ?_⟩
  obtain ⟨d,hd⟩ := mem_span_singleton.mp (ht u)
  change g (T u) • B.stem = T u
  rw [← hd,map_smul,hg,smul_eq_mul,mul_one]

theorem stem_only (hY : ∀ i ∈ B.ground, trace (b i*Y) = 0)
    (x : V F₃) : Y *ᵥ x ∈ F₃ ∙ B.stem := by
  by_contra hn
  apply B.stalk_large hn
  rintro _ ⟨r,rfl⟩
  obtain ⟨h,rfl⟩ := spot_all r
  change (spot h P).smulRight (Y *ᵥ x) ∈ _
  rw [B.residual]
  apply Submodule.sum_mem
  intro i hi
  by_cases h : i ∈ B.planePart
  · by_cases he : i ∈ B.crown
    · refine mem_sup_right (smul_mem _ _ (B.from_stem fun v => ?_))
      rw [← B.stem_source]
      exact he.2 _ v.property
    rw [hY _ ⟨h,he⟩,zero_mul,zero_smul];exact zero_mem _
  exact mem_sup_left (smul_mem _ _ (B.position ⟨Set.mem_toFinset.mp hi,h⟩))

theorem kernel (hY : ∀ i ∈ B.ground, trace (b i*Y) = 0) : Y ∈ F₃ ∙ (dy B.stem y) := by
  obtain ⟨x,hx⟩ := dual_vector B.live
  obtain ⟨d,hd⟩ := mem_span_singleton.mp (B.stem_only hY x)
  refine mem_span_singleton.mpr ⟨d,Matrix.ext_iff_mulVec.mpr fun w => ?_⟩
  have he := B.missing_one hY (x := w - (y ⬝ᵥ w) • x)
    (by rw [dotProduct_sub,dotProduct_smul,hx,smul_eq_mul,mul_one,sub_self])
  rw [mulVec_sub,mulVec_smul,sub_eq_zero] at he
  rw [smul_mulVec,dy_project,smul_comm d,hd,he]

theorem complete : Function.Surjective (words b B.ground) := by
  have h : (words b B.ground).ker ≤ F₃ ∙ dy B.stem y := by
    intro Y hy
    exact B.kernel fun i hi => congrFun (LinearMap.mem_ker.mp hy) ⟨i,hi⟩
  have hh := finrank_mono h
  have := dim_line_le (K := F₃) (dy B.stem y)
  have he := (words b B.ground).finrank_range_add_finrank_ker
  rw [dimM] at he
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  refine le_antisymm (Submodule.finrank_le _) ?_
  rw [finrank_pi,Set.fintypeCard_eq_ncard]
  have := B.ground_eight
  omega

def choice (B : Compact a b c P s m f z y l) (i : B.ground) :=
  Classical.choose (B.complete (Pi.single i 1))

theorem choice_spec (i : B.ground) :
    words b B.ground (B.choice i) = Pi.single i 1 := Classical.choose_spec (B.complete _)

theorem choice_spans (hx : y ⬝ᵥ x = 0) (hx0 : x ≠ 0) (L : Lines F₃)
    (h : ∀ i, B.choice i *ᵥ x ∈ L) : L = ⊤ := by
  apply top_unique
  intro u _
  obtain ⟨q,hq⟩ := dual_vector hx0
  let Y := dy u q
  let d := words b B.ground Y
  let Z := ∑ i : B.ground, d i • B.choice i
  have he : words b B.ground Z = d := by
    simp [Z,map_sum,map_smul,B.choice_spec,funext_iff,Finset.sum_apply,Pi.single_apply]
  have hh : words b B.ground (Y-Z) = 0 := by rw [map_sub,he];exact sub_self _
  have ht := B.missing_one (Y := Y-Z) (fun i hi => congrFun hh ⟨i,hi⟩) hx
  rw [sub_mulVec,sub_eq_zero,show Y = dy u q from rfl,dy_project,dotProduct_comm,hq,one_smul] at ht
  rw [ht]
  simp only [Z,sum_mulVec,smul_mulVec]
  exact Submodule.sum_mem _ (fun i _ => smul_mem _ _ (h i))

theorem choice_pin (hx : y ⬝ᵥ x = 0) (i : B.ground) :
    ∃ r : Dual F₃ P, r ≠ 0 ∧ r.smulRight (B.choice i *ᵥ x) ∈ B.shaft := by
  let L := F₃ ∙ (B.fresh i *ᵥ x)
  obtain ⟨u,hu,hu'⟩ : ∃ u ∈ P, u ∉ L := by
    by_contra! h
    have := (finrank_mono (show P ≤ L from fun u hu => h u hu)).trans (dim_line_le _)
    rw [B.plane] at this
    omega
  rw [← normal_normal L,normal_mem] at hu'
  push Not at hu'
  obtain ⟨w,hw,hw'⟩ := hu'
  refine ⟨spot w P,fun h => hw' (DFunLike.congr_fun h ⟨_,hu⟩),?_⟩
  rw [B.residual]
  apply Submodule.sum_mem
  intro j hj
  by_cases h : j ∈ B.planePart
  · by_cases he : j ∈ B.crown
    · rw [B.silent he hx,dotProduct_zero,mul_zero,zero_smul];exact zero_mem _
    let k : B.ground := ⟨j,h,he⟩
    by_cases hk : k = i
    · have h0 : w ⬝ᵥ B.fresh j *ᵥ x = 0 := by
        rw [show j = i.val from congrArg Subtype.val hk]
        exact normal_mem.mp hw _ (mem_span_singleton_self _)
      rw [h0,mul_zero,zero_smul];exact zero_mem _
    have h0 : trace (b j * B.choice i) = 0 :=
      (congrFun (B.choice_spec i) k).trans (Pi.single_eq_of_ne hk _)
    rw [h0,zero_mul,zero_smul];exact zero_mem _
  exact smul_mem _ _ (B.position ⟨Set.mem_toFinset.mp hj,h⟩)

end Compact

end

namespace Loom

variable (B : Loom a b c P s m f z)

abbrev paintedAt (B : Loom a b c P s m f z) := B.parcel f ⟨m,B.hm.1⟩ z

theorem one_ray (hi : i ∈ B.planePart) :
    B.flag f i = B.ratio i • B.flag f m := by
  by_cases h : i ∈ B.crown
  · have hh : B.stem ∈ B.source i := (B.same_face B.stem_dim h).ge (B.point B.hm.1.1).1
    obtain ⟨v,hv,he⟩ := hh
    change a i *ᵥ v = B.stem at he
    obtain ⟨d,hd⟩ := mem_span_singleton.mp (B.net_line (B.transit_in hi hv))
    change d • dy B.stem (B.flag f m) = dy (a i *ᵥ v) (B.flag f i) at hd
    rw [he] at hd
    obtain ⟨x,hx⟩ := dual_vector B.stem_ne
    have hu := congrArg (fun T => x ᵥ* T) hd
    simp only [dy,vecMul_smul,vecMul_vecMulVec,dotProduct_comm x,hx,one_smul] at hu
    rw [ratio,← hu,smul_dotProduct,B.hz,smul_eq_mul,mul_one]
  have h0 := not_not.mp (mt (B.flag_live B.hf hi.1).mp (B.rest ⟨hi,h⟩))
  rw [ratio,h0,zero_dotProduct,zero_smul]

theorem parcel_all (hi : i ∈ B.painted) : i ∈ B.paintedAt := by
  have he : i ∈ B.crown := by_contra fun h => B.rest ⟨hi.1,h⟩ hi.2
  refine ⟨hi.1,(B.same_face B.stem_dim he).symm,?_⟩
  intro h
  exact (B.flag_live B.hf hi.1.1).mpr hi.2
    ((B.one_ray hi.1).trans (by rw [ratio,h,zero_smul]))

theorem ridge_high : 4 ≤ width b B.ridge := by
  have he : B.floor ⊓ perp (hull b B.painted) ≤ perp (hull b (labels c P s)) := by
    intro Y hy
    refine mem_perp_hull.mpr fun i hi => ?_
    by_cases h : i ∈ B.planePart
    · exact mem_perp_hull.mp hy.2 i ⟨h,hi⟩
    exact mem_perp_hull.mp hy.1 i ⟨⟨hi.1,h⟩,hi⟩
  have := finrank_mono he
  have := dim_perp_hull b (labels c P s)
  have := B.label_width
  have := read_sum b B.floor B.painted
  have hb : width b B.ridge + finrank F₃ B.floor = 9 := dim_perp_hull b B.ridge
  have := (read_mono b B.floor (show B.painted ⊆ B.paintedAt from fun _ hi => B.parcel_all hi)).trans
    (B.parcel_one B.hf _ _)
  omega

theorem all_flag (hi : i ∈ B.regular) : B.flag f i ≠ 0 := by
  apply (B.flag_live B.hf hi.1).mpr
  by_contra h
  have he := Submodule.eq_of_le_of_finrank_le
    (hull_mono b (show B.ridge ⊆ B.regular from Set.inter_subset_left))
    (B.host_dim.le.trans B.ridge_high)
  exact B.without ⟨hi,h⟩ Set.inter_subset_left (fun ht => h ht.2) (he.ge (mem_hull b hi))

end Loom

variable {r l n : Dual F₃ P} {u u' : P}

namespace Compact

section

variable (B : Compact a b c P s m f z y l)

/-- Two further axes with their independent coordinates in the regular span. -/
structure Fork (d e : V F₃) (r n : Dual F₃ P)
    (j k : Dual F₃ (P →ₗ[F₃] V F₃)) : Prop where
  rd : r.smulRight d ∈ B.shaft
  ne : n.smulRight e ∈ B.shaft
  d1 : j (r.smulRight d) = 1
  d2 : k (r.smulRight d) = 0
  e1 : j (n.smulRight e) = 0
  e2 : k (n.smulRight e) = 1
  h1 : j (l.smulRight B.stem) = 0
  h2 : k (l.smulRight B.stem) = 0

theorem fork :
    ∃ d e r n j k, B.Fork d e r n j k := by
  obtain ⟨x,hx,hx'⟩ := nonzero_of_dim (A := normal (F₃ ∙ y))
    (by rw [plane_normal (finrank_span_singleton B.live)];decide)
  have he : y ⬝ᵥ x = 0 := (dotProduct_comm _ _).trans
    (normal_mem.mp hx _ (mem_span_singleton_self _))
  obtain ⟨i,hi⟩ : ∃ i, B.choice i *ᵥ x ∉ F₃ ∙ B.stem := by
    by_contra! h
    have := finrank_span_singleton (K := F₃) B.stem_ne
    rw [B.choice_spans he hx' _ h,finrank_top,dimV] at this
    contradiction
  let d := B.choice i *ᵥ x
  have ha : Apart F₃ B.stem d := ⟨B.stem_ne,hi⟩
  obtain ⟨t,ht⟩ : ∃ t, B.choice t *ᵥ x ∉ F₃ ∙ B.stem ⊔ F₃ ∙ d := by
    by_contra! h
    have := ha.dim
    rw [B.choice_spans he hx' _ h,finrank_top,dimV] at this
    contradiction
  let e := B.choice t *ᵥ x
  obtain ⟨r,hr,hr'⟩ := B.choice_pin he i
  obtain ⟨n,hn,hn'⟩ := B.choice_pin he t
  have hd : d ∉ F₃ ∙ B.stem ⊔ F₃ ∙ e := by
    intro h
    obtain ⟨v,hv,w,hw,hh⟩ := Submodule.mem_sup.mp h
    obtain ⟨a,rfl⟩ := mem_span_singleton.mp hw
    by_cases h0 : a = 0
    · rw [h0,zero_smul,add_zero] at hh
      exact hi (show d ∈ F₃ ∙ B.stem from hh ▸ hv)
    apply ht
    change e ∈ _
    rw [← (show _ ↔ e ∈ F₃ ∙ B.stem ⊔ F₃ ∙ d from Submodule.smul_mem_iff _ h0),
      eq_sub_iff_add_eq'.mpr hh]
    exact sub_mem (mem_sup_right (mem_span_singleton_self d)) (mem_sup_left hv)
  have hp (v w : V F₃) (u : Dual F₃ P) (hu : u ≠ 0) (t : Dual F₃ P)
      (hv : v ∉ F₃ ∙ B.stem ⊔ F₃ ∙ w) :
      u.smulRight v ∉ F₃ ∙ l.smulRight B.stem ⊔ F₃ ∙ t.smulRight w := by
    intro h
    obtain ⟨v',hv',w',hw',h'⟩ := Submodule.mem_sup.mp h
    obtain ⟨a,rfl⟩ := mem_span_singleton.mp hv'
    obtain ⟨b,rfl⟩ := mem_span_singleton.mp hw'
    obtain ⟨q,hq⟩ := form_point hu
    have hh := DFunLike.congr_fun h' q
    simp only [LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smulRight_apply,hq,one_smul] at hh
    apply hv
    rw [← hh]
    exact add_mem (mem_sup_left (smul_mem _ _ (smul_mem _ _
      (mem_span_singleton_self B.stem)))) (mem_sup_right (smul_mem _ _ (smul_mem _ _
      (mem_span_singleton_self w))))
  obtain ⟨j,hj,hj'⟩ := choose_form (hp d e r hr n hd)
  obtain ⟨k,hk,hk'⟩ := choose_form (hp e d n hn r ht)
  exact ⟨d,e,r,n,j,k,hr',hn',hj,hk' _ (mem_sup_right (mem_span_singleton_self _)),
    hj' _ (mem_sup_right (mem_span_singleton_self _)),hk,
    hj' _ (mem_sup_left (mem_span_singleton_self _)),hk' _ (mem_sup_left (mem_span_singleton_self _))⟩

end

section

variable {B : Compact a b c P s m f z y l} {j k : Dual F₃ (P →ₗ[F₃] V F₃)}

namespace Fork

variable (G : B.Fork d e r n j k)
include G

theorem flip : B.Fork e d n r k j := ⟨G.ne,G.rd,G.e2,G.e1,G.d2,G.d1,G.h2,G.h1⟩

theorem raw_ne : r.smulRight d ≠ 0 := by
  intro h
  have hh := G.d1
  rw [h,map_zero] at hh
  contradiction

theorem clear (hr : r u = 0) (hl : l u = 0) : u = 0 := by
  by_contra hu
  have h1 : r.smulRight d ∈ B.shaft ⊓ (vary u).ker :=
    ⟨G.rd,by change r u • d = 0;rw [hr,zero_smul]⟩
  have h2 : l.smulRight B.stem ∈ B.shaft ⊓ (vary u).ker :=
    ⟨B.base,by change l u • B.stem = 0;rw [hl,zero_smul]⟩
  obtain ⟨v,hv⟩ := mem_span_singleton.mp (Twin.line_of_mem (B.one_ker hu) h1 G.raw_ne h2)
  have he := congrArg (fun t => j t) hv
  simp only [map_smul,G.d1,G.h1,smul_eq_mul,mul_one] at he
  rw [he,zero_smul] at hv
  exact B.tick_ne (Subtype.ext hv.symm)

theorem leaves :
    B.shaft ⊓ j.ker ≤ F₃ ∙ n.smulRight e ⊔ F₃ ∙ l.smulRight B.stem := by
  have ha : Apart F₃ (n.smulRight e) (l.smulRight B.stem) := by
    refine ⟨G.flip.raw_ne,fun h => ?_⟩
    obtain ⟨v,hv⟩ := mem_span_singleton.mp h
    have he := congrArg (fun t => k t) hv
    simp only [map_smul,G.e2,G.h2,smul_eq_mul,mul_one] at he
    rw [he,zero_smul] at hv
    exact B.tick_ne (Subtype.ext hv.symm)
  have hs : B.shaft ⊓ j.ker < B.shaft := by
    apply lt_of_le_not_ge inf_le_left
    intro h
    have hh := LinearMap.mem_ker.mp (h G.rd).2
    rw [G.d1] at hh
    contradiction
  have he : finrank F₃ ↥(B.shaft ⊓ j.ker) < finrank F₃ B.shaft := Submodule.finrank_lt_finrank_of_lt hs
  have hu : finrank F₃ B.shaft ≤ 3 := B.upper
  exact (Submodule.eq_of_le_of_finrank_le
    (show F₃ ∙ n.smulRight e ⊔ F₃ ∙ l.smulRight B.stem ≤ B.shaft ⊓ j.ker from
      sup_le ((span_singleton_le_iff_mem _ _).mpr ⟨G.ne,G.e1⟩)
        ((span_singleton_le_iff_mem _ _).mpr ⟨B.base,G.h1⟩))
    (by rw [ha.dim];exact Nat.le_of_lt_succ (lt_of_lt_of_le he hu))).ge

theorem tandem (hi : i ∈ B.regular) (ha : j (B.raw i) = 0) :
    ∃ t : F₃, t ≠ 0 ∧ k (B.raw i) ≠ 0 ∧
      B.raw i = k (B.raw i) • n.smulRight e + t • l.smulRight B.stem := by
  obtain ⟨_,h₁,_,h₂,hh⟩ := Submodule.mem_sup.mp (G.leaves ⟨B.position hi,ha⟩)
  obtain ⟨v,rfl⟩ := mem_span_singleton.mp h₁
  obtain ⟨w,rfl⟩ := mem_span_singleton.mp h₂
  have hk := congrArg (fun t => k t) hh
  simp only [map_add,map_smul,G.e2,G.h2,smul_eq_mul,mul_one,mul_zero,add_zero] at hk
  rw [← hk]
  have h0 (x : V F₃) (u : Dual F₃ P) (t : F₃) (hh : t • u.smulRight x = B.raw i) : False := by
    have hs : B.source i ≤ F₃ ∙ x := by
      rintro _ ⟨v,hv,rfl⟩
      change B.raw i ⟨v,hv⟩ ∈ _
      rw [← hh]
      exact smul_mem _ _ (smul_mem _ _ (mem_span_singleton_self x))
    have ht := (finrank_mono hs).trans (dim_line_le _)
    rw [B.source_dim hi] at ht
    omega
  exact ⟨w,fun h => h0 e n v (by simpa [h] using hh),fun h => h0 B.stem l w
    (by simpa [h] using hh),hh.symm⟩

end Fork

end

section

variable (B : Compact a b c P s m f z y l)
variable (j : Dual F₃ (P →ₗ[F₃] V F₃))

abbrev channel (B : Compact a b c P s m f z y l) := words b B.regular
abbrev code (B : Compact a b c P s m f z y l) := B.channel.range

theorem code_dim : finrank F₃ B.code = 4 := by
  have hh := B.channel.finrank_range_add_finrank_ker
  have ht := words_ker b B.regular
  rw [B.regular_width] at ht
  change finrank F₃ B.channel.ker + 4 = 9 at ht
  rw [dimM] at hh
  unfold code
  omega

abbrev star (B : Compact a b c P s m f z y l) (d : V F₃) :=
  B.channel.comp (fan d)

theorem star_in (d : V F₃) : (B.star d).range ≤ B.code := LinearMap.range_comp_le_range _ _

theorem stem_lo : 2 ≤ finrank F₃ (B.star B.stem).range := by
  have hk : (B.star B.stem).ker ≤ F₃ ∙ y := by
    intro w hw
    rw [← normal_normal (F₃ ∙ y),normal_mem]
    intro x hx
    obtain ⟨X,hX,rfl⟩ := B.reaches ((dotProduct_comm _ _).trans
      (normal_mem.mp hx _ (mem_span_singleton_self _)))
    have hh : dy B.stem w ∈ perp B.host :=
      mem_perp_hull.mpr fun i hi => congrFun (LinearMap.mem_ker.mp hw) ⟨i,hi⟩
    have := mem_perp'.mp hh _ hX
    rwa [dy,mul_vecMulVec,trace_vecMulVec,dotProduct_comm] at this
  have hh := (B.star B.stem).finrank_range_add_finrank_ker
  rw [dimV] at hh
  have := (finrank_mono hk).trans (dim_line_le _)
  omega

abbrev digit (B : Compact a b c P s m f z y l) (j : Dual F₃ (P →ₗ[F₃] V F₃)) :=
  fun i : B.regular => j (B.raw i)

abbrev mix (B : Compact a b c P s m f z y l) (j : Dual F₃ (P →ₗ[F₃] V F₃)) :=
  (synth B.fresh B.regular).comp (scale (B.digit j))

theorem mix_formula (hj : j (l.smulRight B.stem) = 0) (x : V F₃) :
    ∃ (X Y : B.host) (p q : P),
      (∀ A ∈ B.shaft, X.val *ᵥ A p + Y.val *ᵥ A q = j A • x) ∧
      ∀ T, B.mix j (B.channel T) *ᵥ x =
        trace (X.val*T) • p.val + trace (Y.val*T) • q.val := by
  let F := (j.comp B.shaft.subtype).smulRight x
  have hF : y ⬝ᵥ F B.tick = 0 := by
    change y ⬝ᵥ (j (l.smulRight B.stem) • x) = 0
    rw [hj,zero_smul,dotProduct_zero]
  obtain ⟨X,Y,p,q,he⟩ := B.lift hF
  refine ⟨X,Y,p,q,fun A hA => he ⟨_,hA⟩,fun T => ?_⟩
  rw [← B.fresh_identity X.property p.property,← B.fresh_identity Y.property q.property,
    ← sum_add_distrib]
  rw [mix,LinearMap.comp_apply,synth,Fintype.linearCombination_apply,sum_mulVec,
    sum_subtype (p := (· ∈ B.regular)) (F := inferInstanceAs (Fintype B.regular)) _ (fun i => Set.mem_toFinset)
      (fun i => trace (b i*T) • (B.fresh i *ᵥ X.val *ᵥ a i *ᵥ p.val) +
        trace (b i*T) • (B.fresh i *ᵥ Y.val *ᵥ a i *ᵥ q.val))]
  refine sum_congr ?_ ?_
  · ext;simp
  intro i _
  have hh := he ⟨_,B.position i.property⟩
  change X.val *ᵥ a i *ᵥ p.val + Y.val *ᵥ a i *ᵥ q.val = j (B.raw i) • x at hh
  rw [smul_mulVec]
  change (j (B.raw i) * trace (b i*T)) • B.fresh i *ᵥ x = _
  rw [← smul_add,← mulVec_add,hh,mulVec_smul,smul_smul,mul_comm]

theorem mix_inside (hj : j (l.smulRight B.stem) = 0) {w : B.regular → F₃}
    (hw : w ∈ B.code) (x : V F₃) : B.mix j w *ᵥ x ∈ P := by
  obtain ⟨T,rfl⟩ := hw
  obtain ⟨X,Y,p,q,_,he⟩ := B.mix_formula j hj x
  rw [he]
  exact add_mem (smul_mem _ _ p.property) (smul_mem _ _ q.property)

theorem mix_at (hj : j (l.smulRight B.stem) = 0) (hr : r.smulRight d ∈ B.shaft)
    (w x : V F₃) :
    r ⟨B.mix j (B.star d w) *ᵥ x,B.mix_inside j hj (B.star_in d ⟨w,rfl⟩) x⟩ =
      j (r.smulRight d) * (w ⬝ᵥ x) := by
  obtain ⟨X,Y,p,q,he,ht⟩ := B.mix_formula j hj x
  have hh : (⟨B.mix j (B.star d w) *ᵥ x,B.mix_inside j hj (B.star_in d ⟨w,rfl⟩) x⟩ : P) =
      trace (X.val*dy d w) • p + trace (Y.val*dy d w) • q := Subtype.ext (ht _)
  rw [hh,map_add,map_smul,map_smul,dy,mul_vecMulVec,trace_vecMulVec,mul_vecMulVec,trace_vecMulVec]
  have hv := congrArg (fun z => w ⬝ᵥ z) (he _ hr)
  rw [LinearMap.smulRight_apply,LinearMap.smulRight_apply,mulVec_smul,mulVec_smul,dotProduct_add,
    dotProduct_smul,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul,smul_eq_mul] at hv
  rw [dotProduct_comm _ w,dotProduct_comm _ w,smul_eq_mul,smul_eq_mul,mul_comm _ (r p),
    mul_comm _ (r q)]
  exact hv

end

section

variable {B : Compact a b c P s m f z y l} {j k : Dual F₃ (P →ₗ[F₃] V F₃)}

namespace Fork

variable (G : B.Fork d e r n j k)
variable {w : B.regular → F₃}
include G

abbrev colors (_G : B.Fork d e r n j k) := B.code.map (B.mix j)
abbrev muted (_G : B.Fork d e r n j k) := B.code ⊓ (B.mix j).ker

theorem mark_zero (hw : w ∈ (B.star B.stem).range) (x : V F₃) :
    l ⟨B.mix j w *ᵥ x,B.mix_inside j G.h1 (B.star_in _ hw) x⟩ = 0 := by
  obtain ⟨v,rfl⟩ := hw
  rw [B.mix_at j G.h1 B.base,G.h1,zero_mul]

theorem other_zero (hw : w ∈ (B.star e).range) (x : V F₃) :
    n ⟨B.mix j w *ᵥ x,B.mix_inside j G.h1 (B.star_in _ hw) x⟩ = 0 := by
  obtain ⟨v,rfl⟩ := hw
  rw [B.mix_at j G.h1 G.ne,G.e1,zero_mul]

theorem read_self (v x : V F₃) :
    r ⟨B.mix j (B.star d v) *ᵥ x,B.mix_inside j G.h1 (B.star_in _ ⟨v,rfl⟩) x⟩ = v ⬝ᵥ x := by
  rw [B.mix_at j G.h1 G.rd,G.d1,one_mul]

theorem mix_injective : Function.Injective ((B.mix j).comp (B.star d)) := by
  intro v v' hv
  change B.mix j (B.star d v) = B.mix j (B.star d v') at hv
  apply sub_eq_zero.mp
  rw [← dotProduct_eq_zero_iff]
  intro x
  rw [sub_dotProduct,sub_eq_zero,← G.read_self v x,← G.read_self v' x]
  exact congrArg r (Subtype.ext (congrArg (fun U : M F₃ => U *ᵥ x) hv))

theorem star_dim : finrank F₃ (B.star d).range = 3 :=
  (LinearMap.finrank_range_of_inj
    (Function.Injective.of_comp (f := B.mix j) (g := B.star d) G.mix_injective)).trans dimV

theorem primary :
    ((B.mix j).comp (B.star d)).range ≤ G.colors := by
  rintro _ ⟨v,rfl⟩
  exact ⟨_,B.star_in d ⟨v,rfl⟩,rfl⟩

theorem colors_lo : 3 ≤ finrank F₃ G.colors := by
  have hh := finrank_mono G.primary
  rwa [LinearMap.finrank_range_of_inj G.mix_injective,dimV] at hh

theorem muted_lo : 1 ≤ finrank F₃ G.muted := by
  let L := (B.star e).range ⊓ (B.star B.stem).range
  have hh : L ≤ G.muted := by
    intro w hw
    refine ⟨B.star_in _ hw.1,LinearMap.mem_ker.mpr (Matrix.ext_iff_mulVec.mpr fun x => ?_)⟩
    rw [zero_mulVec]
    exact congrArg Subtype.val (G.flip.clear (G.other_zero hw.1 x) (G.mark_zero hw.2 x))
  have hd := finrank_sup_add_finrank_inf_eq (B.star e).range (B.star B.stem).range
  rw [G.flip.star_dim] at hd
  have hu := (finrank_mono (sup_le (B.star_in e) (B.star_in B.stem))).trans B.code_dim.le
  have hs := B.stem_lo
  exact le_trans (show 1 ≤ finrank F₃ L by unfold L;omega) (finrank_mono hh)

theorem sizes : finrank F₃ G.colors = 3 ∧ finrank F₃ G.muted = 1 := by
  have ht : finrank F₃ G.colors + finrank F₃ G.muted = 4 :=
    (dim_map (B.mix j) B.code).trans B.code_dim
  have := G.colors_lo
  have := G.muted_lo
  omega

theorem colors_eq : G.colors = ((B.mix j).comp (B.star d)).range :=
  (Submodule.eq_of_le_of_finrank_le G.primary
    (by rw [G.sizes.1,LinearMap.finrank_range_of_inj G.mix_injective,dimV])).symm

theorem projection (hr : spot x P = r) (v : V F₃) :
    scan x (B.mix j (B.star d v)) = v := by
  apply sub_eq_zero.mp
  rw [← dotProduct_eq_zero_iff]
  intro w
  have hh := G.read_self v w
  subst r
  change B.mix j (B.star d v) *ᵥ w ⬝ᵥ x = _ at hh
  rw [sub_dotProduct,sub_eq_zero,← hh,dotProduct_comm _ x,dotProduct_mulVec]
  rfl

theorem dries (hr : spot x P = r) (v : V F₃) :
    scan x (B.mix k (B.star d v)) = 0 := by
  rw [← dotProduct_eq_zero_iff]
  intro w
  have hh := G.flip.other_zero (w := B.star d v) ⟨v,rfl⟩ w
  subst r
  change B.mix k (B.star d v) *ᵥ w ⬝ᵥ x = _ at hh
  rw [dotProduct_comm _ x,dotProduct_mulVec] at hh
  exact hh

theorem thin (hr : spot x P = r) : finrank F₃ (G.flip.colors.map (scan x)) ≤ 1 := by
  let L := (scan x).comp (B.mix k)
  have he : (B.star d).range ≤ B.code ⊓ L.ker := by
    refine le_inf (B.star_in d) ?_
    rintro _ ⟨v,rfl⟩
    exact G.dries hr v
  have hu := finrank_mono he
  rw [G.star_dim] at hu
  have hv := dim_map L B.code
  rw [B.code_dim] at hv
  change finrank F₃ ((B.code.map (B.mix k)).map (scan x)) ≤ 1
  rw [← Submodule.map_comp]
  change finrank F₃ (B.code.map L) ≤ 1
  omega

theorem five : 5 ≤ finrank F₃ ↥(G.colors ⊔ G.flip.colors) := by
  obtain ⟨x,hx⟩ := spot_all r
  let L := G.colors ⊓ G.flip.colors
  have h0 : L ⊓ (scan x).ker = ⊥ := by
    apply eq_bot_iff.mpr
    intro X hX
    have hh := G.colors_eq.le hX.1.1
    obtain ⟨v,rfl⟩ := hh
    have hz : scan x (B.mix j (B.star d v)) = 0 := hX.2
    rw [G.projection hx] at hz
    rw [hz,map_zero]
    exact zero_mem _
  have hh := (finrank_mono (Submodule.map_mono (show L ≤ G.flip.colors from inf_le_right)
    (f := scan x))).trans (G.thin hx)
  have ht := dim_map (scan x) L
  rw [h0,finrank_bot] at ht
  have hv := finrank_sup_add_finrank_inf_eq G.colors G.flip.colors
  rw [G.sizes.1,G.flip.sizes.1] at hv
  change _ + finrank F₃ L = _ at hv
  omega

end Fork

end

section

variable (B : Compact a b c P s m f z y l)
variable (j : Dual F₃ (P →ₗ[F₃] V F₃))

abbrev paint (B : Compact a b c P s m f z y l) :=
  Fintype.linearCombination F₃ (fun i : B.regular => B.flag f i)

abbrev label (B : Compact a b c P s m f z y l) (x : V F₃) :=
  fun i : B.regular => B.flag f i ⬝ᵥ x

abbrev cross (B : Compact a b c P s m f z y l) (x : V F₃) :=
  (Fintype.linearCombination F₃ (fun i : B.regular => B.raw i)).comp (scale (B.label x))

theorem paint_width : finrank F₃ B.paint.ker ≤ 5 := by
  have hh := B.paint.finrank_range_add_finrank_ker
  rw [finrank_pi,Set.fintypeCard_eq_ncard,B.sizeO] at hh
  by_contra! h
  have hu : finrank F₃ B.paint.range ≤ 1 := Nat.add_le_add_iff_right.mp
    (show finrank F₃ B.paint.range + 6 ≤ 1 + 6 from (Nat.add_le_add_left h _).trans hh.le)
  obtain ⟨i,hi,he⟩ := B.signal B.hf (.refl _) (B.net_dim.trans (by decide)) (L := B.paint.range)
    hu
  apply he
  refine ⟨Pi.single ⟨_,hi⟩ 1,?_⟩
  simp [paint,Fintype.linearCombination_apply,Pi.single_apply]

theorem cross_in (x : V F₃) (w : B.regular → F₃) : B.cross x w ∈ B.shaft := by
  rw [cross,LinearMap.comp_apply,Fintype.linearCombination_apply]
  exact Submodule.sum_mem _ (fun i _ => smul_mem _ _ (B.position i.property))

theorem paint_sum (Y : M F₃) (x : V F₃) :
    (∑ i ∈ s.toFinset, ((B.flag f i ⬝ᵥ x) * trace (b i*Y)) • B.raw i) = 0 := by
  apply LinearMap.ext
  intro u
  have hh := congrArg (fun T => T *ᵥ x) (B.sum_label B.hf u.property Y)
  simp only [sum_mulVec,smul_mulVec,FiveLeaves.transit,dy_project,zero_mulVec] at hh
  rw [LinearMap.sum_apply]
  refine Eq.trans ?_ hh
  apply sum_congr rfl
  intro i _
  rw [LinearMap.smul_apply,mul_comm,← smul_smul]
  rfl

theorem cross_sum (Y : M F₃) (x : V F₃) :
    B.cross x (B.channel Y) +
      (∑ i ∈ B.planePart.toFinset, ((B.flag f i ⬝ᵥ x) * trace (b i*Y)) • B.raw i) = 0 := by
  rw [← B.paint_sum Y x,← sum_sdiff (s₁ := B.planePart.toFinset) (s₂ := s.toFinset)
    (fun _ hi => Set.mem_toFinset.mpr (Set.mem_toFinset.mp hi).1)]
  congr 1
  rw [show s.toFinset \ B.planePart.toFinset = B.regular.toFinset from by
    ext i;simp [FiveLeaves.regular,FiveLeaves.planePart]]
  rw [sum_subtype (p := (· ∈ B.regular)) _ (fun i => Set.mem_toFinset)
    (fun i => ((B.flag f i ⬝ᵥ x) * trace (b i*Y)) • B.raw i),
    cross,LinearMap.comp_apply,Fintype.linearCombination_apply] <;> try infer_instance
  refine sum_congr ?_ fun _ _ => rfl
  ext;simp

theorem cross_zero (hx : B.flag f m ⬝ᵥ x = 0) : B.code ≤ (B.cross x).ker := by
  rintro _ ⟨Y,rfl⟩
  have hh := B.cross_sum Y x
  have hz : (∑ i ∈ B.planePart.toFinset, ((B.flag f i ⬝ᵥ x) *
      trace (b i*Y)) • B.raw i) = 0 := by
    apply sum_eq_zero
    intro i hi
    rw [B.one_ray (Set.mem_toFinset.mp hi),smul_dotProduct,hx,smul_zero,zero_mul,zero_smul]
  rw [hz,add_zero] at hh
  exact hh

theorem cross_value (Y : M F₃) (x : V F₃) :
    B.cross x (B.channel Y) ∈ F₃ ∙ (l.smulRight B.stem) := by
  have hh : B.cross x (B.channel Y) ∈ B.stalk := by
    rw [eq_neg_of_add_eq_zero_left (B.cross_sum Y x)]
    apply neg_mem
    apply Submodule.sum_mem
    intro i hi
    by_cases h : i ∈ B.crown
    · refine smul_mem _ _ (B.from_stem fun v => ?_)
      rw [← B.stem_source]
      exact h.2 _ v.property
    have hg : i ∈ B.ground := ⟨Set.mem_toFinset.mp hi,h⟩
    rw [(B.flag_zero B.hf).mpr (B.low hg).2,zero_dotProduct,zero_mul,zero_smul]
    exact zero_mem _
  obtain ⟨r,hr⟩ := hh
  obtain ⟨v,hv⟩ := mem_span_singleton.mp
    (B.only_tick (r := r) (show stick B.stem P r ∈ B.shaft from hr.symm ▸ B.cross_in _ _))
  exact mem_span_singleton.mpr ⟨v,by rw [← hr,← hv,map_smul];rfl⟩

theorem scale_inside (hj : j (l.smulRight B.stem) = 0) : B.code.map (scale (B.digit j)) ≤ B.paint.ker := by
  rintro _ ⟨_,⟨Y,rfl⟩,rfl⟩
  apply LinearMap.mem_ker.mpr
  rw [← dotProduct_eq_zero_iff]
  intro x
  obtain ⟨u,hu⟩ := mem_span_singleton.mp (B.cross_value Y x)
  have he := congrArg (fun A => j A) hu
  rw [map_smul,hj,smul_zero,cross,LinearMap.comp_apply,Fintype.linearCombination_apply,map_sum] at he
  rw [paint,Fintype.linearCombination_apply,sum_dotProduct,he]
  refine sum_congr ?_ ?_
  · ext;simp
  intro i _
  rw [smul_dotProduct,map_smul,smul_eq_mul,smul_eq_mul]
  change ((j (B.raw i) * trace (b i*Y)) * (B.flag f i ⬝ᵥ x)) =
    (B.flag f i ⬝ᵥ x * trace (b i*Y)) * j (B.raw i)
  ring

end

variable {B : Compact a b c P s m f z y l} {j k : Dual F₃ (P →ₗ[F₃] V F₃)}

namespace Fork

variable (G : B.Fork d e r n j k)
variable {w : B.regular → F₃}
include G

theorem colored : G.colors ≤ B.paint.ker.map (synth B.fresh B.regular) := by
  rintro _ ⟨w,hw,rfl⟩
  exact ⟨_,B.scale_inside j G.h1 ⟨_,hw,rfl⟩,rfl⟩

theorem clear_color (hw : w ∈ B.paint.ker) (h0 : synth B.fresh B.regular w = 0) : w = 0 := by
  have hh := G.five.trans (finrank_mono (sup_le G.colored G.flip.colored))
  have ht := dim_map (synth B.fresh B.regular) B.paint.ker
  have he : finrank F₃ B.paint.ker ≤ 5 := B.paint_width
  have ha : finrank F₃ ↥(B.paint.ker ⊓ (synth B.fresh B.regular).ker) = 0 := by omega
  have hh' : w ∈ B.paint.ker ⊓ (synth B.fresh B.regular).ker := ⟨hw,h0⟩
  simpa only [Submodule.finrank_eq_zero.mp ha,Submodule.mem_bot] using hh'

theorem muted_eq :
    w ∈ G.muted ↔ w ∈ B.code ∧ ∀ i : B.regular, B.digit j i * w i = 0 := by
  constructor
  · intro h
    have hh := G.clear_color (B.scale_inside j G.h1 ⟨_,h.1,rfl⟩) h.2
    exact ⟨h.1,fun i => congrFun hh i⟩
  rintro ⟨h,hh⟩
  exact ⟨h,LinearMap.mem_ker.mpr ((congrArg (synth B.fresh B.regular)
    (show scale (B.digit j) w = 0 from funext hh)).trans (map_zero _))⟩

theorem active (hw : w ∈ G.muted) (i : B.regular) (hi : w i ≠ 0) :
    ∃ t : F₃, t ≠ 0 ∧ B.digit k i ≠ 0 ∧
      B.raw i = B.digit k i • n.smulRight e + t • l.smulRight B.stem :=
  G.tandem i.property ((mul_eq_zero.mp ((G.muted_eq.mp hw).2 i)).resolve_right hi)

end Fork

end Compact

def carve (P : Lines K) : M K →ₗ[K] (P →ₗ[K] V K) where
  toFun T := T.mulVecLin.domRestrict P
  map_add' := by intro X Y;apply LinearMap.ext;intro v;exact add_mulVec X Y v.val
  map_smul' := by intro d X;apply LinearMap.ext;intro v;exact smul_mulVec d X v.val

theorem carve_ker (P : Lines K) : (carve P).ker = perp (byCols P) := by
  ext T
  rw [← vanishes,shadow,LinearMap.mem_ker]
  exact ⟨fun h x hx => DFunLike.congr_fun h ⟨x,hx⟩,
    fun h => LinearMap.ext fun v => h v.val v.property⟩

omit [Fintype I] in
theorem carve_size (a : I → M K) (P : Lines K) (s : Set I) :
    finrank K ((hull a s).map (carve P)) = readWidth a (byCols P) s := by
  have hh := dim_map (carve P) (hull a s)
  rw [carve_ker] at hh
  exact Nat.add_right_cancel (hh.trans (read_defect a (byCols P) s).symm)

namespace Compact

section

variable (B : Compact a b c P s m f z y l)

theorem one_out :
    ∃ x, B.flag f m ⬝ᵥ x = 0 ∧ 4 ≤ (s ∩ seen c (dy x f)).ncard := by
  obtain ⟨i,hi,he⟩ := B.signal B.hf (.refl _) (B.net_dim.trans (by decide)) (dim_line_le (B.flag f m))
  rw [← normal_normal (F₃ ∙ B.flag f m),normal_mem] at he
  push Not at he
  obtain ⟨x,hx,hx'⟩ := he
  refine ⟨x,(dotProduct_comm _ _).trans (normal_mem.mp hx _ (mem_span_singleton_self _)),?_⟩
  have hz : dy x f ∈ perp (byCols P) := by
    rw [perp_cols,B.hf]
    exact dy_rows (mem_span_singleton_self _) _
  apply B.label_min B.toFrame.eight hz rfl
  refine ⟨i,hi.1,?_⟩
  change trace (c i * dy x f) ≠ 0
  rwa [dy,mul_vecMulVec,trace_vecMulVec,dotProduct_comm,dotProduct_mulVec]

theorem cross_unit (i : B.regular) :
    B.cross x (Pi.single i 1) = B.label x i • B.raw i := by
  simp [cross,Fintype.linearCombination_apply,scale,Pi.single_apply,ite_smul]

theorem cross_member (i : B.regular) (hi : B.label x i ≠ 0) :
    B.raw i ∈ (B.cross x).range := by
  rw [← Submodule.smul_mem_iff _ hi,← B.cross_unit]
  exact LinearMap.mem_range_self _ _

theorem cross_high (hx : B.flag f m ⬝ᵥ x = 0) (hh : 4 ≤ (s ∩ seen c (dy x f)).ncard) :
    2 ≤ finrank F₃ (B.cross x).range := by
  let t := s ∩ seen c (dy x f)
  have he : (hull a t).map (carve P) ≤ (B.cross x).range := by
    apply Submodule.map_le_iff_le_comap.mpr
    apply hull_le.mpr
    intro i hi
    have hu : B.flag f i ⬝ᵥ x ≠ 0 := by
      have hh : trace (c i * dy x f) ≠ 0 := hi.2
      rwa [dy,mul_vecMulVec,trace_vecMulVec,dotProduct_comm,dotProduct_mulVec] at hh
    have hr : i ∈ B.regular :=
      ⟨hi.1,fun h => hu (by rw [B.one_ray h,smul_dotProduct,hx,smul_zero])⟩
    exact B.cross_member ⟨i,hr⟩ hu
  exact (B.two_reads Set.inter_subset_left hh).trans
    ((carve_size _ _ _).ge.trans (finrank_mono he))

theorem cross_all (ha : ∀ i, B.label x i ≠ 0) :
    3 ≤ finrank F₃ (B.cross x).range := by
  have he : B.shaft ≤ (B.cross x).range := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    exact B.cross_member ⟨i,hi⟩ (ha _)
  exact B.shaft_low.trans (finrank_mono he)

end

variable {B : Compact a b c P s m f z y l} {j k : Dual F₃ (P →ₗ[F₃] V F₃)}

namespace Fork

variable (G : B.Fork d e r n j k)
variable {w : B.regular → F₃}

/-- Either there are no regular positions on the marked ray, or the
first coordinate sees one of those positions. -/
def Gate (_ : B.Fork d e r n j k) (x : V F₃) :=
  (∀ i, B.label x i ≠ 0) ∨ (∃ i, B.label x i = 0 ∧ B.digit j i ≠ 0)

include G

theorem gate (x : V F₃) : G.Gate x ∨ G.flip.Gate x := by
  by_cases h : ∀ i, B.label x i ≠ 0
  · exact Or.inl (Or.inl h)
  push Not at h
  obtain ⟨i,hi⟩ := h
  by_cases ht : B.digit j i = 0
  · obtain ⟨_,_,hh,_⟩ := G.tandem i.property ht
    exact Or.inr (Or.inr ⟨i,hi,hh⟩)
  exact Or.inl (Or.inr ⟨i,hi,ht⟩)

theorem lift_gate (hg : G.Gate x) (hx : B.flag f m ⬝ᵥ x = 0)
    (hh : 4 ≤ (s ∩ seen c (dy x f)).ncard)
    (hw : B.cross x w = 0) (hj : ∀ i, B.digit j i * w i = 0) : w ∈ G.muted := by
  let L := (B.cross x).ker
  let T := B.paint.comp (scale (B.digit j))
  have hs : B.code ≤ L ⊓ T.ker := le_inf (B.cross_zero hx) (fun w hw =>
    B.scale_inside j G.h1 ⟨_,hw,rfl⟩)
  have ht := (B.cross x).finrank_range_add_finrank_ker
  rw [finrank_pi,Set.fintypeCard_eq_ncard,B.sizeO] at ht
  have he : finrank F₃ ↥(L ⊓ T.ker) ≤ 4 := by
    rcases hg with h | ⟨i,hi,hi'⟩
    · have h' := B.cross_all h
      exact le_trans (finrank_mono (show L ⊓ T.ker ≤ L from inf_le_left)) (by unfold L;omega)
    have h' := B.cross_high hx hh
    have hu : L ⊓ T.ker < L := by
      apply lt_of_le_not_ge inf_le_left
      intro h
      have ha : Pi.single i 1 ∈ L := by
        change B.cross x _ = 0
        rw [B.cross_unit,hi,zero_smul]
      have hv : T (Pi.single i 1) = 0 := (h ha).2
      have hp : T (Pi.single i 1) = B.digit j i • B.flag f i := by
        simp [T,paint,Fintype.linearCombination_apply,scale,Pi.single_apply,ite_smul]
      rw [hp] at hv
      exact B.all_flag i.property ((smul_eq_zero.mp hv).resolve_left hi')
    have : finrank F₃ ↥(L ⊓ T.ker) < finrank F₃ L := Submodule.finrank_lt_finrank_of_lt hu
    unfold L at *
    omega
  have hd := Submodule.eq_of_le_of_finrank_le hs (he.trans B.code_dim.ge)
  apply G.muted_eq.mpr
  refine ⟨hd.ge ⟨hw,?_⟩,hj⟩
  exact LinearMap.mem_ker.mpr ((congrArg B.paint (show scale (B.digit j) w = 0 from funext hj)).trans
    (map_zero _))

omit G [Fintype I] in
theorem match_swap {a b : F₃} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ c : F₃, b = c * a ∧ c*b=a := by
  exact (by decide : ∀ a b : F₃, a ≠ 0 → b ≠ 0 → ∃ c : F₃, b = c * a ∧ c*b=a) a b ha hb

theorem signs (hw : w ∈ G.muted) :
    ∃ θ : B.regular → F₃, ∀ i, w i ≠ 0 →
      B.raw i = B.digit k i • n.smulRight e +
        (θ i * B.digit k i) • l.smulRight B.stem ∧
      θ i * (θ i * B.digit k i) = B.digit k i := by
  refine Classical.axiomOfChoice (β := fun _ : B.regular => F₃)
    (r := fun i v => w i ≠ 0 → B.raw i = B.digit k i • n.smulRight e +
      (v * B.digit k i) • l.smulRight B.stem ∧ v * (v * B.digit k i) = B.digit k i) ?_
  intro i
  by_cases hi : w i = 0
  · exact ⟨0,fun h => (h hi).elim⟩
  obtain ⟨v,hv,hk,he⟩ := G.active hw i hi
  obtain ⟨u,rfl,hu⟩ := match_swap hk hv
  exact ⟨u,fun _ => ⟨he,hu⟩⟩

omit G in
theorem split_sum (x : V F₃) (θ : B.regular → F₃)
    (ht : ∀ i, w i ≠ 0 → B.raw i = B.digit k i • n.smulRight e +
       (θ i * B.digit k i) • l.smulRight B.stem) :
    B.cross x w =
      (∑ i, (B.label x i * w i) * B.digit k i) • n.smulRight e +
      (∑ i, (B.label x i * w i) * (θ i * B.digit k i)) • l.smulRight B.stem := by
  rw [cross,LinearMap.comp_apply,Fintype.linearCombination_apply,sum_smul,sum_smul,
    ← sum_add_distrib]
  refine sum_congr ?_ ?_
  · ext;simp
  intro i _
  change (B.label x i * w i) • B.raw i = _
  by_cases h : w i = 0
  · simp [h]
  rw [ht i h,smul_add,smul_smul,smul_smul]

theorem exchange (hw : w ∈ G.muted) (hx : B.flag f m ⬝ᵥ x = 0) (θ : B.regular → F₃)
    (ht : ∀ i, w i ≠ 0 → B.raw i = B.digit k i • n.smulRight e +
      (θ i * B.digit k i) • l.smulRight B.stem ∧
      θ i * (θ i * B.digit k i) = B.digit k i) : B.cross x (θ*w) = 0 := by
  have he : B.cross x w = 0 := B.cross_zero hx hw.1
  rw [split_sum (k := k) (n := n) (e := e) x θ (fun _ hi => (ht _ hi).1)] at he
  have hh := congrArg (fun t => k t) he
  simp only [map_add,map_smul,G.e2,G.h2,smul_eq_mul,mul_one,mul_zero,add_zero,map_zero] at hh
  rw [hh,zero_smul,zero_add] at he
  have hp := (smul_eq_zero.mp he).resolve_right (fun h => B.tick_ne (Subtype.ext h))
  rw [split_sum (k := k) (n := n) (e := e) x θ (w := θ * w) (fun i hi => (ht i (right_ne_zero_of_mul (show θ i * w i ≠ 0 from hi))).1)]
  have he1 : (∑ i, (B.label x i * (θ*w) i) * B.digit k i) = 0 := by
    refine Eq.trans ?_ hp
    apply sum_congr rfl
    intro i _
    rw [Pi.mul_apply]
    ring
  have he2 : (∑ i, (B.label x i * (θ*w) i) * (θ i * B.digit k i)) = 0 := by
    refine Eq.trans ?_ hh
    apply sum_congr rfl
    intro i _
    rw [Pi.mul_apply]
    by_cases h : w i = 0
    · simp [h]
    rw [show B.label x i * (θ i * w i) = B.label x i * w i * θ i by ring,
      mul_assoc _ (θ i), (ht _ h).2]
  rw [he1,he2,zero_smul,zero_smul,add_zero]

theorem coupled :
    ∃ w ∈ G.muted, w ≠ 0 ∧ w ∈ (B.star B.stem).range := by
  let L := (B.star e).range ⊓ (B.star B.stem).range
  have hh : L ≤ G.muted := by
    intro w hw
    refine ⟨B.star_in _ hw.1,LinearMap.mem_ker.mpr (Matrix.ext_iff_mulVec.mpr fun x => ?_)⟩
    rw [zero_mulVec]
    exact congrArg Subtype.val (G.flip.clear (G.other_zero hw.1 x) (G.mark_zero hw.2 x))
  have hd := finrank_sup_add_finrank_inf_eq (B.star e).range (B.star B.stem).range
  rw [G.flip.star_dim] at hd
  have hu := (finrank_mono (sup_le (B.star_in e) (B.star_in B.stem))).trans B.code_dim.le
  have hs := B.stem_lo
  obtain ⟨w,hw,hw'⟩ := nonzero_of_dim (A := L) (by unfold L;omega)
  exact ⟨w,hh hw,hw',hw.2⟩

theorem frozen (hg : G.Gate x) (hx : B.flag f m ⬝ᵥ x = 0)
    (hh : 4 ≤ (s ∩ seen c (dy x f)).ncard) (hw : w ∈ G.muted) (hw' : w ≠ 0) :
    ∃ T : P →ₗ[F₃] V F₃, ∀ i, w i ≠ 0 → B.raw i = B.digit k i • T := by
  obtain ⟨θ,hθ⟩ := G.signs hw
  have hu : θ*w ∈ G.muted := by
    apply G.lift_gate hg hx hh (G.exchange hw hx θ hθ)
    intro i
    rw [Pi.mul_apply,mul_left_comm,(G.muted_eq.mp hw).2 i,mul_zero]
  obtain ⟨a,ha⟩ := mem_span_singleton.mp (Twin.line_of_mem G.sizes.2.le hw hw' hu)
  refine ⟨n.smulRight e + a • l.smulRight B.stem,fun i hi => ?_⟩
  have he : a = θ i := mul_right_cancel₀ hi (congrFun ha i)
  rw [(hθ i hi).1,smul_add,smul_smul,he,mul_comm (B.digit k i)]

omit G in
theorem resolution {T : P →ₗ[F₃] V F₃} (hw : w ∈ B.code)
    (ht : ∀ i, w i ≠ 0 → B.raw i = B.digit k i • T) (p : P) (i : B.regular) :
    B.mix k w *ᵥ b i *ᵥ T p = w i • p.val := by
  obtain ⟨Y,rfl⟩ := hw
  have he := B.fresh_identity (mem_hull b i.property) p.property Y
  rw [sum_subtype (p := (· ∈ B.regular)) _ (fun i => Set.mem_toFinset)
    (fun j => trace (b j * Y) • B.fresh j *ᵥ b i *ᵥ a j *ᵥ p.val)] at he <;> try infer_instance
  rw [mix,LinearMap.comp_apply,synth,Fintype.linearCombination_apply,sum_mulVec]
  refine Eq.trans ?_ he
  refine sum_congr ?_ ?_
  · ext;simp
  intro o _
  change ((B.digit k o * B.channel Y o) • B.fresh o) *ᵥ b i *ᵥ T p =
    B.channel Y o • B.fresh o *ᵥ b i *ᵥ B.raw o p
  by_cases ho : B.channel Y o = 0
  · rw [ho,mul_zero,zero_smul,zero_smul,zero_mulVec]
  rw [ht o ho,LinearMap.smul_apply,mulVec_smul,mulVec_smul,smul_mulVec,smul_smul,mul_comm]

theorem obstruction (hg : G.Gate x) (hx : B.flag f m ⬝ᵥ x = 0)
    (hh : 4 ≤ (s ∩ seen c (dy x f)).ncard) : False := by
  obtain ⟨w,hw,hw',hs⟩ := G.coupled
  obtain ⟨T,ht⟩ := G.frozen hg hx hh hw hw'
  obtain ⟨p,hp⟩ := form_point B.base_ne
  apply hw'
  ext i
  have he := G.flip.mark_zero hs (b i *ᵥ T p)
  have hc : (⟨B.mix k w *ᵥ b i *ᵥ T p,B.mix_inside k G.h2
      (B.star_in _ hs) _⟩ : P) = w i • p := Subtype.ext (resolution (B := B) (k := k) hw.1 ht p i)
  rw [hc,map_smul,hp,smul_eq_mul,mul_one] at he
  exact he

end Fork

include B in
theorem impossible : False := by
  obtain ⟨d,e,r,n,j,k,G⟩ := B.fork
  obtain ⟨x,hx,hh⟩ := B.one_out
  rcases G.gate x with h|h
  · exact G.obstruction h hx hh
  exact G.flip.obstruction h hx hh

end Compact

end

end Lemmata.MatmulRank23.Ternary.Splice
