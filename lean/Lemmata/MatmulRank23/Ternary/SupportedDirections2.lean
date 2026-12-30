module

public import Lemmata.MatmulRank23.Ternary.SupportedDirections1

/-!
# Directions supporting independent tests (2 of 3)
-/

@[expose] public section

namespace Lemmata.MatmulRank23.Ternary.Splice

open Matrix Module Submodule Finset
open scoped Classical

noncomputable section

section

variable {K I : Type} [Field K] [Fintype I] {A Z B C N : Space K I}
    {x y z w u v : I → K} {i j k l r : I}
variable {a b c : I → M K} {X Y Z : M K}
    {P Q L : Lines K} {S T : Family K} {p q r x y z : V K} {s t u : Set I}

open Side

section

variable {a b c : I → M F₃} {P Q L : Lines F₃} {X Y Z : M F₃}
    {f x y z v w : V F₃} {m n o : I}

namespace FiveLeaves

variable (D : FiveLeaves a b c P s)

abbrev mark (D : FiveLeaves a b c P s) (i : I) := i ∈ D.painted ∧ i ∈ active b (leaves a b P s)

theorem two_marks (hf : normal P = F₃ ∙ f) (hi : i ∈ D.spare) :
    ∃ m n, D.mark m ∧ D.mark n ∧ D.source m ≠ D.source n := by
  let t := {n | D.mark n}
  have hw : width b D.ridge < 4 := by
    rw [← D.regular_width]
    exact finrank_lt_finrank_of_lt (lt_of_le_not_ge (hull_mono b Set.inter_subset_left)
      (fun hh => D.without hi Set.inter_subset_left (fun hm => hi.2 hm.2) (hh (mem_hull b hi.1))))
  have he : D.floor ⊓ perp (hull b t) ≤ perp (hull b (labels c P s)) := by
    intro Y hy
    refine mem_perp_hull.mpr fun m hm => ?_
    by_cases h : m ∈ D.planePart
    · by_cases hh : m ∈ active b (leaves a b P s)
      · exact mem_perp_hull.mp hy.2 _ ⟨⟨h,hm⟩,hh⟩
      exact D.low hy.1 hm.1 hh h
    exact mem_perp_hull.mp hy.1 _ ⟨⟨hm.1,h⟩,hm⟩
  have hh : 2 ≤ readWidth b D.floor t := by
    have := finrank_mono he
    have := dim_perp_hull b (labels c P s)
    have := D.label_width
    have := read_sum b D.floor t
    have ht : width b D.ridge + finrank F₃ D.floor = 9 := perp_dim _
    omega
  obtain ⟨m,hm,n,hn,_,h⟩ := Side.detect_pair hh
  exact ⟨m,n,hm,hn,D.reach hf hm.1 hn.1 h⟩

theorem mark_perp (hm : D.mark m) :
    ∃ z, z ≠ 0 ∧ ∀ X ∈ hull b D.regular, z ⬝ᵥ X *ᵥ D.lead m = 0 := by
  obtain ⟨Y,hy,he⟩ : ∃ Y ∈ missing b s (Side.face a P s (D.source m)), trace (b m*Y) ≠ 0 := by
    by_contra! h
    obtain ⟨Y,hy,hn⟩ := hm.2
    have hh : leaves a b P s ≤ (pairing (b m)).ker := by
      refine leaves_le.mpr fun L hl X hx => ?_
      change trace (b m * X) = 0
      by_contra hh
      have ha := leaf_mem.mp hx (show m ∈ s ∩ seen b X from ⟨hm.1.1.1,hh⟩)
      rw [D.same_face hl ha] at h
      exact hh (h _ hx)
    exact hn (hh hy)
  have hl := D.one_source hm.1.1
  obtain ⟨x,z,hx,hz,rfl⟩ := as_dy (pure_cols hl (D.long_block hl rfl) _ hy
    (by intro h;apply he;rw [h,mul_zero,trace_zero]))
  have hv := (dy_cols_iff hz).mp (D.long_block hl rfl hy)
  obtain ⟨r,hr⟩ := mem_span_singleton.mp ((D.generated hm.1.1).le hv)
  have hr0 : r ≠ 0 := fun h => hx (hr.symm.trans (by rw [h,zero_smul]))
  have hY := leaf hl hy
  rw [D.linear_eq] at hY
  refine ⟨z,hz,fun X hX => ?_⟩
  have ht := mem_perp'.mp hY _ hX
  rw [dy,mul_vecMulVec,trace_vecMulVec,dotProduct_comm,← hr,mulVec_smul,dotProduct_smul] at ht
  exact (smul_eq_zero_iff_right hr0).mp ht

abbrev atPoint (D : FiveLeaves a b c P s) (p : V F₃) := hull b D.regular ⊓ (evalColumn p).ker

theorem two_hidden (hm : D.mark m) : 2 ≤ finrank F₃ (D.atPoint (D.lead m)) := by
  obtain ⟨z,hz,h⟩ := D.mark_perp hm
  let F := evalColumn (D.lead m)
  have he : (hull b D.regular).map F ≤ normal (F₃ ∙ z) := by
    rintro _ ⟨X,hX,rfl⟩
    rw [normal_mem]
    intro x hx
    obtain ⟨r,rfl⟩ := mem_span_singleton.mp hx
    change (X *ᵥ D.lead m) ⬝ᵥ r • z = 0
    rw [dotProduct_smul,dotProduct_comm,h _ hX,smul_zero]
  have hu := (finrank_mono he).trans (plane_normal (finrank_span_singleton hz)).le
  have hh := dim_map F (hull b D.regular)
  change _ + finrank F₃ (D.atPoint (D.lead m)) = width b D.regular at hh
  rw [D.regular_width] at hh
  omega

/-- A mark where no nonzero spare combination can kill its source. -/
def usable (D : FiveLeaves a b c P s) (m : I) := D.mark m ∧
  ∀ X ∈ hull b D.spare, X *ᵥ D.lead m = 0 → X = 0

theorem select_mark : ∃ m, D.usable m := by
  by_contra! h
  obtain ⟨m,hm,hm',hm''⟩ := D.marked
  have he (m) (ha : D.mark m) : ∃ X ∈ hull b D.spare, X *ᵥ D.lead m = 0 ∧ X ≠ 0 := by
    by_contra! hn
    exact h m ⟨ha,hn⟩
  have hu : D.spare.ncard ≠ 0 := by
    obtain ⟨X,hX,_,hne⟩ := he _ ⟨⟨hm,hm'⟩,hm''⟩
    intro ht
    rw [(Set.ncard_eq_zero (Set.toFinite _)).mp ht] at hX
    exact hne (by simpa [hull] using hX)
  obtain ⟨i,hi⟩ := Set.ncard_eq_one.mp (le_antisymm D.one_spare (Nat.one_le_iff_ne_zero.mpr hu))
  have hs : i ∈ D.spare := by simp [hi]
  have hk (m) (hm : D.mark m) : D.source m ≤ (b i).mulVecLin.ker := by
    obtain ⟨X,hX,hz,hX'⟩ := he _ hm
    rw [hi,show hull b {i} = F₃ ∙ (b i) from by simp [hull]] at hX
    obtain ⟨r,rfl⟩ := mem_span_singleton.mp hX
    rw [smul_mulVec] at hz
    have hr : r ≠ 0 := fun h => hX' (by rw [h,zero_smul])
    rw [D.generated hm.1.1,span_singleton_le_iff_mem]
    exact (smul_eq_zero_iff_right hr).mp hz
  obtain ⟨f,_,hf⟩ := line_shape (normal_line D.plane)
  obtain ⟨u,v,hu,hv,huv⟩ := D.two_marks hf hs
  have hh : finrank F₃ (b i).mulVecLin.ker ≤ 1 := by
    have ht : D.source i ⊓ (b i).mulVecLin.ker = ⊥ := by
      refine disjoint_iff.mp (disjoint_def.mpr fun x hx hx' => ?_)
      exact Eq.symm ((by rw [show b i *ᵥ x = 0 from hx',mulVec_zero,mulVec_zero] :
        a i *ᵥ c i *ᵥ b i *ᵥ x = 0) ▸ D.coordinate hs _ hx)
    have := finrank_sup_add_finrank_inf_eq (D.source i) (b i).mulVecLin.ker
    rw [ht,finrank_bot,D.source_dim hs.1] at this
    have hd := (D.source i ⊔ (b i).mulVecLin.ker : Lines F₃).finrank_le
    rw [dimV] at hd
    have ha : 2 + finrank F₃ (b i).mulVecLin.ker ≤ 3 := this.ge.trans (by rwa [add_zero])
    omega
  exact huv ((Submodule.eq_of_le_of_finrank_le (hk _ hu) (hh.trans (D.one_source hu.1.1).ge)).trans
    (Submodule.eq_of_le_of_finrank_le (hk _ hv) (hh.trans (D.one_source hv.1.1).ge)).symm)

end FiveLeaves

/-- Four independent coefficient positions. -/
structure BasisCase (a b c : I → M F₃) (P : Lines F₃) (s : Set I) (f : V F₃) : Prop
    extends FiveLeaves a b c P s where
  four : toFiveLeaves.regular.ncard = 4
  hf : normal P = F₃ ∙ f

namespace BasisCase

variable (D : BasisCase a b c P s f)

abbrev net (D : BasisCase a b c P s f) := hull (D.joint f) D.planePart
abbrev label (D : BasisCase a b c P s f) := D.flag f
abbrev fiber (D : BasisCase a b c P s f) (w : V F₃) := D.net.comap (rowFan w)
abbrev host (D : BasisCase a b c P s f) := hull b D.regular

theorem fiber_mem : x ∈ D.fiber w ↔ dy x w ∈ D.net := by
  rw [fiber,mem_comap,rowFan_apply]

theorem net_dim : finrank F₃ D.net ≤ 4 := by
  have hh := D.joint_width (D.hf.ge (mem_span_singleton_self f))
  rw [D.four] at hh
  change width _ _ ≤ 4
  omega

theorem label_live (hi : i ∈ D.ridge) : D.label i ≠ 0 :=
  (D.flag_live D.hf hi.1.1).mpr hi.2

theorem clear (hi : i ∈ D.regular) :
    ∃ Y : M F₃, trace (b i*Y) ≠ 0 ∧ ∀ n ∈ D.regular, n ≠ i → trace (b n*Y) = 0 := by
  have hh : b i ∉ hull b (D.regular \ {i}) := by
    intro hn
    have hl : D.host ≤ hull b (D.regular \ {i}) := by
      refine hull_le.mpr fun n hn' => ?_
      by_cases h : n = i
      · exact h.symm ▸ hn
      exact mem_hull _ ⟨hn',h⟩
    have ht : width b D.regular ≤ (D.regular \ {i}).ncard :=
      (finrank_mono hl).trans (width_le _ _)
    rw [D.regular_width,Set.ncard_sdiff_singleton_of_mem hi,D.four] at ht
    omega
  obtain ⟨Y,hy,hy'⟩ := separator hh
  exact ⟨_,hy',fun _ hn hn' => mem_perp_hull.mp hy _ ⟨hn,hn'⟩⟩

theorem ridge_three : 3 ≤ D.ridge.ncard := by
  have he : D.regular ⊆ D.ridge ∪ D.spare :=
    (Set.inter_union_sdiff _ _).ge
  have := (Set.ncard_mono he).trans (Set.ncard_union_le _ _)
  have := D.one_spare
  have := D.four
  omega

theorem image_mem (hi : i ∈ D.regular) (hv : v ∈ P) : D.transit f i v ∈ D.net := by
  obtain ⟨Y,hy,he⟩ := D.clear hi
  have hh := D.sum_label D.hf hv Y
  let t := D.regular
  have hs : t.toFinset ⊆ s.toFinset :=
    fun m hm => Set.mem_toFinset.mpr (Set.mem_toFinset.mp hm).1
  rw [← sum_sdiff hs] at hh
  rw [sum_eq_single_of_mem i (Set.mem_toFinset.mpr hi) (fun n hn hn' => by
    rw [he n (Set.mem_toFinset.mp hn) hn',zero_smul])] at hh
  apply (D.net.smul_mem_iff hy).mp
  rw [eq_neg_of_add_eq_zero_right hh]
  apply neg_mem
  apply sum_mem
  intro m hm
  obtain ⟨hr,he⟩ := mem_sdiff.mp hm
  have hs := Set.mem_toFinset.mp hr
  have hn : m ∈ D.planePart := by_contra fun h => he (Set.mem_toFinset.mpr ⟨hs,h⟩)
  obtain ⟨r,hr⟩ := D.read_lead hn hv
  rw [FiveLeaves.transit,← hr,dy,smul_vecMulVec]
  exact smul_mem _ _ (smul_mem _ _ (mem_hull (D.joint f) hn))

theorem inside (hi : i ∈ s) : D.source i ≤ D.fiber (D.label i) := by
  by_cases hh : i ∈ D.planePart
  · rw [D.generated hh,span_singleton_le_iff_mem,D.fiber_mem];exact mem_hull (D.joint f) hh
  rintro _ ⟨v,hv,rfl⟩
  exact D.fiber_mem.mpr (D.image_mem ⟨hi,hh⟩ hv)

theorem single (hi : i ∈ D.regular) (hv : v ∈ P) (ho : o ∈ D.regular)
    {F : M F₃ →ₗ[F₃] V F₃} (hF : D.Aligned f (b o) F) :
    c i *ᵥ b o *ᵥ a i *ᵥ v - F (D.transit f i v) = if o = i then v else 0 := by
  obtain ⟨Y,hy,he⟩ := D.clear hi
  have hh := D.aligned_sum D.hf hv hF Y
  rw [sum_eq_single_of_mem i (Set.mem_toFinset.mpr hi) (fun n hn hn' => by
    rw [he n (Set.mem_toFinset.mp hn) hn',zero_smul])] at hh
  apply (show Function.Injective (fun w : V F₃ => trace (b i*Y) • w) by
    intro r u hh;simpa [inv_smul_smul₀ hy] using congrArg (fun w : V F₃ => (trace (b i*Y))⁻¹ • w) hh)
  dsimp
  split
  next h => subst o;exact hh
  next h => rw [hh,he _ ho h,zero_smul,smul_zero]

theorem single_on (hi : i ∈ D.regular) (hv : v ∈ P) (hv' : a i *ᵥ v = x)
    (ho : o ∈ D.regular) {F : M F₃ →ₗ[F₃] V F₃} (hF : D.Aligned f (b o) F) :
    c i *ᵥ b o *ᵥ x - F (dy x (D.label i)) = if o = i then v else 0 := by
  rw [← hv']
  exact D.single hi hv ho hF

abbrev pick (y : V F₃) : M F₃ →ₗ[F₃] V F₃ := evalColumn y

abbrev slice (D : BasisCase a b c P s f) (y : V F₃) := D.net.map (pick y)

theorem slice_hi (h : x ⬝ᵥ y = 0) (hx : x ≠ 0) :
    finrank F₃ (D.slice y) + finrank F₃ (D.fiber x) ≤ 4 := by
  have he : Function.Injective (rowFan x) := by
    intro u v hh
    obtain ⟨w,hw⟩ := dual_vector hx
    simpa [rowFan_apply,dy_project,hw] using congrArg (fun X => X *ᵥ w) hh
  have hl : (D.fiber x).map (rowFan x) ≤ D.net ⊓ (pick y).ker := by
    rintro _ ⟨v,hv,rfl⟩
    refine ⟨hv,?_⟩
    change rowFan x v *ᵥ y = 0
    rw [rowFan_apply,dy_project,h,zero_smul]
  have hu := finrank_mono hl
  rw [dim_inj _ _ he] at hu
  have := D.net_dim
  have := dim_map (pick y) D.net
  unfold slice
  omega

theorem slice_in (hi : i ∈ s) (h : D.label i ⬝ᵥ y ≠ 0) :
    D.source i ≤ D.slice y := by
  intro v hv
  apply ((D.slice y).smul_mem_iff h).mp
  exact ⟨_,D.fiber_mem.mp (D.inside hi hv),dy_project _ _ _⟩

theorem slice_lo (h : ∃ i ∈ s, D.label i ⬝ᵥ y ≠ 0) : 2 ≤ finrank F₃ (D.slice y) := by
  obtain ⟨i,hi,he⟩ := h
  by_contra! hsmall
  have hu : finrank F₃ (D.slice y) ≠ 0 := by
    intro hd
    exact (D.point hi).2 ((Submodule.mem_bot _).mp
      (Submodule.finrank_eq_zero.mp hd ▸ D.slice_in hi he (D.point hi).1))
  have hl : finrank F₃ (D.slice y) = 1 := by omega
  have hz : dy y f ∈ perp (byCols P) := by
    rw [perp_cols,D.hf]
    exact dy_rows (mem_span_singleton_self _) _
  have hh (k : I) : trace (c k * dy y f) = D.label k ⬝ᵥ y := by
    rw [dy,mul_vecMulVec,trace_vecMulVec,dotProduct_comm,dotProduct_mulVec]
  apply D.unconfined _ hl _ hz ⟨i,hi,by rwa [seen,Set.mem_ofPred,hh]⟩
  intro k hk
  exact D.on_source hk.1 (D.slice_in hk.1 (by rw [← hh];exact hk.2))

theorem dual {D : BasisCase a b c P s f} (h : D.label k ∉ F₃ ∙ D.label i) :
    ∃ y, D.label i ⬝ᵥ y = 0 ∧ D.label k ⬝ᵥ y ≠ 0 := by
  rw [← normal_normal (F₃ ∙ D.label i),normal_mem] at h
  push Not at h
  obtain ⟨y,hy,he⟩ := h
  exact ⟨y,by rw [dotProduct_comm];exact normal_mem.mp hy _ (mem_span_singleton_self _),he⟩

theorem high (hi : i ∈ s) : D.label i ∈ (hull c s).map (scan f) :=
  ⟨_,mem_hull _ hi,rfl⟩

theorem sharp (hi : i ∈ D.ridge) : D.source i = D.fiber (D.label i) := by
  obtain ⟨k,hk,h⟩ : ∃ k ∈ s, D.label k ∉ F₃ ∙ D.label i := by
    by_contra! h
    have := (D.full_flag D.hf).ge.trans ((finrank_mono ((scan_le f).mpr h)).trans
      (Twin.one _ _))
    omega
  obtain ⟨y,hy,he⟩ := dual h
  have := D.slice_lo ⟨k,hk,he⟩
  have := D.slice_hi hy (D.label_live hi)
  apply Submodule.eq_of_le_of_finrank_le (D.inside hi.1.1)
  rw [D.source_dim hi.1]
  change finrank F₃ (D.fiber (D.label i)) ≤ 2
  omega

theorem share (hi : i ∈ D.ridge) (hm : m ∈ labels c P s)
    (h : D.label m ∈ F₃ ∙ D.label i) : D.source m ≤ D.source i := by
  obtain ⟨r,hr⟩ := mem_span_singleton.mp h
  have hr0 : r ≠ 0 := fun h =>
    (D.flag_live D.hf hm.1).mpr hm (hr.symm.trans (by rw [h,zero_smul]))
  intro x hx
  have hs := D.fiber_mem.mp (D.inside hm.1 hx)
  rw [← hr,dy,vecMulVec_smul] at hs
  rw [D.sharp hi,D.fiber_mem]
  exact (D.net.smul_mem_iff hr0).mp hs

theorem side (hi : i ∈ D.ridge) (hk : k ∈ D.ridge)
    (h : D.label k ∉ F₃ ∙ D.label i)
    (hm : m ∈ s) (h' : D.label m ∉ F₃ ∙ D.label i) : D.source m ≤ D.source k := by
  obtain ⟨y,hy,he⟩ := dual h
  have hh : D.slice y ≤ D.source k := by
    apply (Submodule.eq_of_le_of_finrank_le (D.slice_in hk.1.1 he) _).ge
    have ht := D.slice_hi hy (D.label_live hi)
    rw [← D.sharp hi,D.source_dim hi.1] at ht
    rw [D.source_dim hk.1]
    change finrank F₃ (D.slice y) ≤ 2
    omega
  refine (D.slice_in hm ?_).trans hh
  have ha : Apart F₃ (D.label i) (D.label k) := ⟨D.label_live hi,h⟩
  obtain ⟨r,t,hv⟩ := ha.expand (D.full_flag D.hf) (D.high hi.1.1) (D.high hk.1.1) (D.high hm)
  rw [hv,add_dotProduct,smul_dotProduct,smul_dotProduct,hy,smul_zero,zero_add]
  exact smul_ne_zero (fun hh => h' (mem_span_singleton.mpr ⟨r,by rw [hv,hh,zero_smul,add_zero]⟩)) he

theorem same_field (hi : i ∈ D.ridge) (hk : k ∈ D.ridge)
    (h : D.label k ∈ F₃ ∙ D.label i) : D.source k = D.source i :=
  Submodule.eq_of_le_of_finrank_le (D.share hi hk.2 h)
    (by rw [D.source_dim hi.1,D.source_dim hk.1])

def tall (D : BasisCase a b c P s f) (i : I) := ∀ x ∈ D.source i, x ≠ 0 → b i *ᵥ x ≠ 0

def twins (D : BasisCase a b c P s f) (i k : I) :=
  i ∈ D.ridge ∧ k ∈ D.ridge ∧ i ≠ k ∧ D.label k ∈ F₃ ∙ D.label i

theorem twins.flip {D : BasisCase a b c P s f} (h : D.twins i k) : D.twins k i :=
  ⟨h.2.1,h.1,h.2.2.1.symm,Twin.other_eq (D.label_live h.2.1) h.2.2.2⟩

theorem twins.eq {D : BasisCase a b c P s f} (h : D.twins i k) :
    D.source k = D.source i := D.same_field h.1 h.2.1 h.2.2.2

/-- A single difference of two output labels recovers the first input,
scales the second, and kills every other regular position on their
common source. -/
theorem kernel_difference (ht : D.twins i j) :
    ∃ (C : M F₃) (r : F₃), (∀ v ∈ P, C *ᵥ b i *ᵥ a i *ᵥ v = v) ∧
      (∀ v ∈ P, C *ᵥ b j *ᵥ a j *ᵥ v = r • v) ∧
      ∀ o ∈ D.regular, o ≠ i → o ≠ j → ∀ x ∈ D.source i, C *ᵥ b o *ᵥ x = 0 := by
  obtain ⟨r,hr⟩ := mem_span_singleton.mp ht.flip.2.2.2
  have hh (o) (ho : o ∈ D.regular) (v w : V F₃) (hv : v ∈ P) (hw : w ∈ P)
      (he : a j *ᵥ w = a i *ᵥ v) :
      (c i - r • c j) *ᵥ b o *ᵥ a i *ᵥ v =
        (if o = i then v else 0) - r • (if o = j then w else 0) := by
    obtain ⟨F,hF⟩ := D.interpolate D.hf (mem_hull b ho)
    have hu := D.single_on ht.1.1 hv rfl ho hF
    have hh := D.single_on ht.2.1.1 hw he ho hF
    rw [← hr,dy,vecMulVec_smul,map_smul] at hu
    rw [← hu,← hh,smul_sub,sub_mulVec,smul_mulVec]
    change _ = _ - _ - (_ - r • F (vecMulVec (a i *ᵥ v) (D.label j)))
    abel
  refine ⟨c i - r • c j, -r, ?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨w,hw,he⟩ := ht.eq.ge (show a i *ᵥ v ∈ D.source i from ⟨_,hv,rfl⟩)
    exact (hh _ ht.1.1 _ _ hv hw he).trans (by rw [ite_eq_left rfl,
      ite_eq_right ht.2.2.1,smul_zero,sub_zero])
  · intro w hw
    obtain ⟨v,hv,he⟩ := ht.eq.le (show a j *ᵥ w ∈ D.source j from ⟨_,hw,rfl⟩)
    change a i *ᵥ v = _ at he
    rw [← he]
    exact (hh _ ht.2.1.1 _ _ hv hw he.symm).trans (by rw [ite_eq_left rfl,
      ite_eq_right ht.2.2.1.symm,zero_sub,neg_smul])
  rintro o ho hoi hoj _ ⟨v,hv,rfl⟩
  obtain ⟨w,hw,he⟩ := ht.eq.ge (show a i *ᵥ v ∈ D.source i from ⟨_,hv,rfl⟩)
  exact (hh o ho v w hv hw he).trans (by rw [ite_eq_right hoi,ite_eq_right hoj,smul_zero,sub_zero])

theorem tall_of_twins (ht : D.twins i k) : D.tall i := by
  obtain ⟨C,_,hC,_⟩ := D.kernel_difference ht
  rintro _ ⟨v,hv,rfl⟩ h0 he
  have hh := hC v hv
  change b i *ᵥ a i *ᵥ v = 0 at he
  rw [he,mulVec_zero] at hh
  exact h0 (by rw [← hh,mulVecLin_apply,mulVec_zero])

theorem spare_tall (hi : i ∈ D.spare) : D.tall i := fun x hx hx0 he =>
  D.chosen hi _ hx hx0 (by rw [he];exact zero_mem _)

theorem sparse_other (ht : D.twins i k) :
    ∃ L : Lines F₃, finrank F₃ L ≤ 1 ∧ ∀ o ∈ D.regular, o ≠ i → o ≠ k →
      ∀ x ∈ D.source i, b o *ᵥ x ∈ L := by
  obtain ⟨C,_,hC,_,h⟩ := D.kernel_difference ht
  refine ⟨C.mulVecLin.ker,?_,h⟩
  have he : P ≤ C.mulVecLin.range := fun v hv => ⟨_,hC _ hv⟩
  have hm := finrank_mono he
  rw [D.plane] at hm
  have hh := C.mulVecLin.finrank_range_add_finrank_ker
  rw [dimV] at hh
  change finrank F₃ C.mulVecLin.range + finrank F₃ C.mulVecLin.ker = 3 at hh
  change finrank F₃ C.mulVecLin.range ≥ 2 at hm
  change finrank F₃ C.mulVecLin.ker ≤ 1
  omega

theorem same_other (ht : D.twins i k) (ho : o ∈ D.regular) (hoi : o ≠ i) (hok : o ≠ k)
    (ht' : D.tall o) : D.source o ≠ D.source i := by
  intro he
  obtain ⟨L,hL,h⟩ := D.sparse_other ht
  have hl : (D.source o).map (b o).mulVecLin ≤ L := by
    rintro _ ⟨x,hx,rfl⟩
    exact h _ ho hoi hok _ (he.le hx)
  have hk : D.source o ⊓ (b o).mulVecLin.ker = ⊥ :=
    disjoint_iff.mp (disjoint_def.mpr fun x hx hx' => by_contra fun hn => ht' x hx hn hx')
  have hh := dim_map (b o).mulVecLin (D.source o)
  rw [D.source_dim ho,hk,finrank_bot] at hh
  have := finrank_mono hl
  change finrank F₃ ((D.source o).map (b o).mulVecLin) ≤ finrank F₃ L at this
  omega

theorem third (ht : D.twins i k) (ho : o ∈ D.ridge) (hoi : o ≠ i) (hok : o ≠ k) :
    D.label o ∉ F₃ ∙ D.label i := fun h =>
  D.same_other ht ho.1 hoi hok (D.tall_of_twins (show D.twins i o from ⟨ht.1,ho,hoi.symm,h⟩).flip)
    (D.same_field ht.1 ho h)

theorem split_labels : ∃ i ∈ D.ridge, ∃ k ∈ D.ridge, D.label k ∉ F₃ ∙ D.label i := by
  obtain ⟨i,k,hi,hk,hik⟩ := (Set.one_lt_ncard_iff (Set.toFinite _)).mp
    (show 1 < D.ridge.ncard by have := D.ridge_three;omega)
  by_contra! h
  have hs : D.ridge ⊆ {i,k} := by
    intro o ho
    by_contra hn
    exact D.third ⟨hi,hk,hik,h i hi k hk⟩ ho (fun he => hn (Or.inl he)) (fun he => hn (Or.inr he))
      (h _ hi _ ho)
  have := (Set.ncard_mono hs).trans (Set.ncard_pair hik).le
  have := D.ridge_three
  omega

def selected (D : BasisCase a b c P s f) (m : I) (Y : M F₃) :=
    m ∈ D.regular ∧ trace (b m*Y) ≠ 0 ∧ ∀ n ∈ D.regular, n ≠ m → trace (b n*Y) = 0

theorem pivot (hi : i ∈ D.regular) : ∃ Y, D.selected i Y := by
  obtain ⟨Y,hy,he⟩ := D.clear hi
  exact ⟨Y,hi,hy,he⟩

theorem scalar (h : D.selected i Y) (hv : v ∈ P) (hv' : a i *ᵥ v = x)
    {F : M F₃ →ₗ[F₃] V F₃} (hF : D.Aligned f X F) :
    trace (b i*Y) • (c i *ᵥ X *ᵥ x - F (dy x (D.label i))) = trace (X*Y) • v := by
  have hh := D.aligned_sum D.hf hv hF Y
  rw [sum_eq_single_of_mem i (Set.mem_toFinset.mpr h.1) (fun n hn hn' => by
    rw [h.2.2 n (Set.mem_toFinset.mp hn) hn',zero_smul])] at hh
  rw [← hv']
  exact hh

theorem pin (h : D.selected i Y) (hx : x ∈ D.source i) (hx0 : x ≠ 0)
    {F : M F₃ →ₗ[F₃] V F₃} (hF : D.Aligned f X F) (he : X *ᵥ x = 0) :
    trace (X*Y) = 0 ↔ F (dy x (D.label i)) = 0 := by
  obtain ⟨v,hv,hv'⟩ := hx
  have hv0 : v ≠ 0 := by
    intro ht
    apply hx0
    rw [← hv',ht,map_zero]
  have hh := D.scalar h hv hv' hF
  rw [he,mulVec_zero,zero_sub] at hh
  rw [← smul_eq_zero_iff_left hv0,← hh,smul_eq_zero_iff_right h.2.1,neg_eq_zero]

theorem enforce
    (hX : X ∈ D.host)
    (h : ∀ i ∈ D.regular \ t, ∀ Y, D.selected i Y → trace (X*Y) = 0) :
    X ∈ hull b t := by

  obtain ⟨w,rfl⟩ := (sum_image _ _).ge hX
  rw [Fintype.linearCombination_apply]
  apply sum_mem
  intro i _
  by_cases hh : i.val ∈ t
  · exact smul_mem _ _ (mem_hull _ hh)
  obtain ⟨Y,hY⟩ := D.pivot i.property
  have he := h _ ⟨i.property,hh⟩ _ hY
  rw [Fintype.linearCombination_apply,sum_mul,trace_sum] at he
  have he' : (∑ j : D.regular, trace (w j • onSet b D.regular j * Y)) = 0 := by
    refine Eq.trans ?_ he
    exact sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) (fun _ _ => rfl)
  rw [
    sum_eq_single i (fun j _ hj => by
      rw [smul_mul_assoc,trace_smul,show trace (onSet b D.regular j * Y) = 0 from
        hY.2.2 _ j.property (fun e => hj (Subtype.ext e)),smul_zero])
      (fun he => (he (mem_univ i)).elim),smul_mul_assoc,trace_smul] at he'
  rw [(smul_eq_zero_iff_left hY.2.1).mp he',zero_smul]
  exact zero_mem _

theorem blank (hm : D.mark m) (Y : M F₃) :
    ∃ X ∈ D.host, X ≠ 0 ∧ X *ᵥ D.lead m = 0 ∧ trace (X*Y) = 0 := by
  let L := D.atPoint (D.lead m)
  have hl : 2 ≤ finrank F₃ L := D.two_hidden hm
  have ht := dim_map (pairing Y) L
  have hd := (L.map (pairing Y)).finrank_le
  rw [finrank_self] at hd
  obtain ⟨X,hX,hX'⟩ := nonzero_of_dim (A := L ⊓ (pairing Y).ker) (by omega)
  exact ⟨X,hX.1.1,hX',hX.1.2,by rw [trace_mul_comm];exact hX.2⟩

theorem hit_cross (_hm : D.mark m) :
    ∃ k ∈ D.ridge, D.label k ∉ F₃ ∙ D.label m := by
  obtain ⟨i,hi,k,hk,h⟩ := D.split_labels
  by_cases hh : D.label i ∈ F₃ ∙ D.label m
  · exact ⟨k,hk,fun he => h (mem_span_singleton_trans he (Twin.other_eq (D.label_live hi) hh))⟩
  exact ⟨i,hi,hh⟩

theorem erase (hm : D.mark m) (h : ∀ i ∈ D.ridge, D.lead m ∈ D.source i) :
    ∃ X ∈ hull b D.spare, X ≠ 0 ∧ X *ᵥ D.lead m = 0 := by
  obtain ⟨k,hk,he⟩ := D.hit_cross hm
  obtain ⟨Y,hY⟩ := D.pivot hk.1
  obtain ⟨X,hX,hX',hz,hy⟩ := D.blank hm Y
  obtain ⟨F,hF⟩ := D.interpolate D.hf hX
  have hm0 := (D.flag_live D.hf hm.1.1.1).mpr hm.1.2
  have ha : Apart F₃ (D.label m) (D.label k) := ⟨hm0,he⟩
  have hm' := (D.point hm.1.1.1).2
  have hs : F (dy (D.lead m) (D.label k)) = 0 := (D.pin hY (h _ hk) hm' hF hz).mp hy
  have hu : F (dy (D.lead m) (D.label m)) = 0 := by
    rw [show F (dy (D.lead m) (D.label m)) = _ from hF _ hm.1.1,FiveLeaves.response,hz,mulVec_zero]
  refine ⟨X,D.enforce hX ?_,hX',hz⟩
  intro i hi W hw
  have ht : i ∈ D.ridge := ⟨hi.1,by_contra fun hn => hi.2 ⟨hi.1,hn⟩⟩
  obtain ⟨r,t,he⟩ := ha.expand (D.full_flag D.hf) (D.high hm.1.1.1) (D.high hk.1.1)
    (D.high ht.1.1)
  apply (D.pin hw (h _ ht) hm' hF hz).mpr
  rw [he,dy,vecMulVec_add,vecMulVec_smul,vecMulVec_smul,map_add,map_smul,map_smul]
  change r • F (dy (D.lead m) (D.label m)) + t • F (dy (D.lead m) (D.label k)) = 0
  rw [hu,hs,smul_zero,smul_zero,add_zero]

theorem single_plane (h : ∀ i ∈ D.painted, ∀ j ∈ D.ridge, D.lead i ∈ D.source j) : False := by
  obtain ⟨m,hm,hk⟩ := D.select_mark
  obtain ⟨X,hX,hn,he⟩ := D.erase hm (h _ hm.1)
  exact hn (hk _ hX he)

theorem partition (hi : i ∈ D.ridge) (hk : k ∈ D.ridge)
    (h : D.label k ∉ F₃ ∙ D.label i) (hn : D.source i ≠ D.source k)
    (hm : m ∈ D.ridge) :
    D.label m ∈ F₃ ∙ D.label i ∨ D.label m ∈ F₃ ∙ D.label k := by
  by_contra! hh
  have he : D.label i ∉ F₃ ∙ D.label k := fun he => h (Twin.other_eq (D.label_live hi) he)
  exact hn ((Submodule.eq_of_le_of_finrank_le (D.side hk hi he hm.1.1 hh.2)
    (by rw [D.source_dim hi.1,D.source_dim hm.1])).symm.trans
      (Submodule.eq_of_le_of_finrank_le (D.side hi hk h hm.1.1 hh.1)
        (by rw [D.source_dim hk.1,D.source_dim hm.1])))

theorem fields :
    ∃ i ∈ D.ridge, ∃ k ∈ D.ridge, D.label k ∉ F₃ ∙ D.label i ∧ D.source i ≠ D.source k := by
  obtain ⟨i,hi,k,hk,h⟩ := D.split_labels
  by_cases hn : D.source i = D.source k
  · have he (m : I) (hm : m ∈ labels c P s) : D.source m ≤ D.source i := by
      by_cases hh : D.label m ∈ F₃ ∙ D.label i
      · exact D.share hi hm hh
      exact (D.side hi hk h hm.1 hh).trans hn.ge
    exfalso
    refine D.single_plane fun m hm n hn => ?_
    have hl := Submodule.eq_of_le_of_finrank_le (he n hn.2)
      (by rw [D.source_dim hi.1,D.source_dim hn.1])
    exact hl.ge (he m hm.2 (D.point hm.1.1).1)
  exact ⟨_,hi,_,hk,h,hn⟩

theorem contains_pair : ∃ i k, D.twins i k := by
  obtain ⟨i,hi,k,hk,h,hn⟩ := D.fields
  obtain ⟨m,hm⟩ := Set.not_subset.mp (show ¬ D.ridge ⊆ {i,k} from
    fun hu => by
      have := (Set.ncard_mono hu).trans (Set.ncard_pair (show i ≠ k from fun he =>
        hn (congrArg D.source he))).le
      have := D.ridge_three
      omega)
  rcases D.partition hi hk h hn hm.1 with h|h
  · exact ⟨i,m,hi,hm.1,fun e => hm.2 (Or.inl e.symm),h⟩
  exact ⟨k,m,hk,hm.1,fun e => hm.2 (Or.inr e.symm),h⟩

theorem other_source (ht : D.twins i k) (hm : m ∈ D.ridge) (hmi : m ≠ i) (hmk : m ≠ k) :
    D.source i ≠ D.source m := by
  intro he
  have hh := D.third ht hm hmi hmk
  have hu (n : I) (hn : n ∈ labels c P s) : D.source n ≤ D.source i := by
    by_cases h : D.label n ∈ F₃ ∙ D.label i
    · exact D.share ht.1 hn h
    exact (D.side ht.1 hm hh hn.1 h).trans he.ge
  refine D.single_plane fun n hn l hl => ?_
  have hi := Submodule.eq_of_le_of_finrank_le (hu l hl.2)
    (by rw [D.source_dim ht.1.1,D.source_dim hl.1])
  exact hi.ge (hu n hn.2 (D.point hn.1.1).1)

theorem blocks :
    ∃ i j k l, D.twins i j ∧ k ∈ D.ridge ∧ D.label k ∉ F₃ ∙ D.label i ∧
      D.source i ≠ D.source k ∧ (D.twins k l ∨ l ∈ D.spare) ∧ D.regular = {i,j,k,l} := by
  obtain ⟨i,j,ht⟩ := D.contains_pair
  obtain ⟨k,hk⟩ := Set.not_subset.mp (show ¬ D.ridge ⊆ {i,j} from
    fun hu => by
      have := (Set.ncard_mono hu).trans (Set.ncard_pair ht.2.2.1).le
      have := D.ridge_three
      omega)
  have hki : k ≠ i := fun h => hk.2 (Or.inl h)
  have hkj : k ≠ j := fun h => hk.2 (Or.inr h)
  have hh := D.third ht hk.1 hki hkj
  have hn := D.other_source ht hk.1 hki hkj
  have hi : i ∉ ({j,k} : Set I) := fun h => h.elim ht.2.2.1 hki.symm
  have hc : ({i,j,k} : Set I).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem hi,Set.ncard_pair hkj.symm]
  obtain ⟨l,hl⟩ := Set.not_subset.mp (show ¬ D.regular ⊆ {i,j,k} from
    fun hu => by have := Set.ncard_mono hu;have := D.four;omega)
  have he : l ≠ k := fun h => hl.2 (Or.inr (Or.inr h))
  have hd : D.regular = {i,j,k,l} := by
    rw [show ({i,j,k,l} : Set I) = insert l {i,j,k} by ext; simp;tauto]
    symm
    refine Set.eq_of_subset_of_ncard_le (Set.insert_subset hl.1 (Set.insert_subset ht.1.1
      (Set.insert_subset ht.2.1.1 (Set.singleton_subset_iff.mpr hk.1.1)))) ?_
    rw [Set.ncard_insert_of_notMem hl.2,hc,D.four]
  refine ⟨i,j,k,l,ht,hk.1,hh,hn,?_,hd⟩
  by_cases hu : l ∈ labels c P s
  · have hm : l ∈ D.ridge := ⟨hl.1,hu⟩
    exact Or.inl ⟨hk.1,hm,he.symm,(D.partition ht.1 hk.1 hh hn hm).resolve_left
      (D.third ht hm (fun h => hl.2 (Or.inl h)) (fun h => hl.2 (Or.inr (Or.inl h))))⟩
  exact Or.inr ⟨hl.1,hu⟩

end BasisCase

end

section

open High

namespace FiveLeaves

variable {a b c : I → M F₃} {P : Lines F₃} {X Y Z : M F₃}
    (j : F₃ →+* K) (H : View (upList j a) (upList j b) (upList j c) (grow j P) s p q)
    (D : FiveLeaves a b c P s)
variable {L : Lines F₃}

include H D in
theorem face_full (hl : finrank F₃ L = 1) (ht : t ⊆ Side.face a P s L) :
    t.ncard ≤ width c t := by
  let i : t → s := fun i => ⟨_,(ht i.property).1⟩
  let proj : (s → K) →ₗ[K] (t → K) :=
    ⟨⟨fun x => x ∘ i,fun _ _ => rfl⟩,fun _ _ => rfl⟩
  let R := (words (upList j c) t).range.map (scale (H.fan' q ∘ i))
  have he : crossed H.A (H.tests ⊥) ≤ R.comap proj := by
    refine cross_le.mpr ?_
    rintro x hx _ ⟨_,⟨Z,hZ,rfl⟩,rfl⟩
    have hh : ∃ r : K, ∀ k : t, x (i k) = r := by
      by_cases ht' : Nonempty t
      · obtain ⟨m⟩ := ht'
        refine ⟨x (i m),fun k => ?_⟩
        have hL (k : t) : upList j a (i k) *ᵥ p ∈ grow j L :=
          grow_act j _ (ht k.property).2 _ H.hp
        by_contra hn
        apply H.one (grow j L) ((grow_dim _ _).trans hl) (i m) (i k) (hL _) (hL _)
        refine ⟨⟨_,⟨_,H.unit⟩,one_ne_zero⟩,x - x (i m) • (1 : s → K),
          ⟨sub_mem hx (smul_mem _ _ ⟨_,H.unit⟩),?_⟩,?_⟩
        · change x (i m) - x (i m) * 1 = 0
          ring
        change x (i k) - x (i m) * 1 ≠ 0
        rwa [mul_one,sub_ne_zero]
      exact ⟨0,fun m => (ht' ⟨m⟩).elim⟩
    obtain ⟨r,hr⟩ := hh
    refine ⟨_,smul_mem _ r (LinearMap.mem_range_self (words (upList j c) t) Z),?_⟩
    funext k
    change H.fan' q (i k) * (r * trace (up j (c k) * Z)) =
      x (i k) * (H.fan' q (i k) * trace (up j (c k) * Z))
    rw [hr,mul_left_comm]
  rw [H.top_product (D.rigid j H).2.2.2,map_le_iff_le_comap.symm,Submodule.map_top] at he
  have hs : Function.Surjective proj :=
    fun w => ⟨fun m => if h : m.val ∈ t then w ⟨_,h⟩ else 0,
      funext fun k => by change (if h : k.val ∈ t then w ⟨_,h⟩ else 0) = _;simp⟩
  rw [LinearMap.range_eq_top.mpr hs] at he
  have hh := (finrank_mono he).trans (Submodule.finrank_map_le _ _)
  rw [finrank_top,finrank_fintype_fun_eq_card,Set.fintypeCard_eq_ncard,read_rank,up_width] at hh
  exact hh

end FiveLeaves

end

variable {a b c : I → M F₃} {P Q L : Lines F₃} {X Y Z : M F₃}
    {f x y z v w : V F₃} {m n o : I}

namespace BasisCase

variable (D : BasisCase a b c P s f)

abbrev domain (D : BasisCase a b c P s f) (x : V F₃) := D.host.map (pick x)

theorem belongs (hi : i ∈ D.regular) (x : V F₃) : b i *ᵥ x ∈ D.domain x :=
  ⟨_,mem_hull b hi,rfl⟩

theorem on_column {F : M F₃ →ₗ[F₃] V F₃} (hF : D.Aligned f X F) (hm : m ∈ D.planePart)
    (hx : x ∈ D.source m) : F (dy x (D.label m)) = c m *ᵥ X *ᵥ x := by
  obtain ⟨v,hv,rfl⟩ := hx
  exact hF.pass hm hv

theorem erases (hm : m ∈ D.planePart) (he : D.label m = 0)
    (hx : x ∈ D.source m) (hz : z ∈ D.domain x) : c m *ᵥ z = 0 := by
  obtain ⟨X,hX,rfl⟩ := hz
  obtain ⟨F,hF⟩ := D.interpolate D.hf hX
  rw [show pick x X = X *ᵥ x from rfl,← D.on_column hF hm hx,he,dy,vecMulVec_zero,map_zero]

include D in
theorem full (hl : finrank F₃ L = 1) (ht : t ⊆ Side.face a P s L) : t.ncard ≤ width c t := by
  let j := extension F₃
  obtain ⟨p,q,H⟩ := view (extend j D.toFrame)
  exact D.face_full j H hl ht

theorem empty_two (hx : x ≠ 0) (hd : 2 ≤ finrank F₃ (D.domain x))
    (ht : t ⊆ Side.face a P s (F₃ ∙ x)) (he : ∀ i ∈ t, D.label i = 0) : t.ncard ≤ 2 := by
  have hh : hull c t ≤ rectangle P (normal (D.domain x)) := by
    refine hull_le.mpr fun i hi => ⟨(D.flag_zero D.hf).mp (he i hi),?_⟩
    change c i ∈ byRows (normal (D.domain x))
    rw [← perp_cols,← vanishes,shadow]
    intro z hz
    exact D.erases (covers_linear (finrank_span_singleton hx) (ht hi)) (he _ hi)
      ((D.same_face (finrank_span_singleton hx) (ht hi)).ge (mem_span_singleton_self x)) hz
  have hu := (D.full (finrank_span_singleton hx) ht).trans (finrank_mono hh)
  rw [rect_dim D.plane] at hu
  have := normal_dim (D.domain x)
  omega

theorem exact_flag (hm : m ∈ D.planePart) (hn : n ∈ D.planePart)
    (hx : x ∈ D.source m) (hx' : x ∈ D.source n) (hd : D.domain x = ⊤)
    {r : F₃} (hr : D.label m = r • D.label n) : c m = r • c n := by
  ext i j
  obtain ⟨X,hX,he⟩ := hd.ge (show (Pi.single j 1 : V F₃) ∈ (⊤ : Lines F₃) from mem_top)
  change X *ᵥ x = _ at he
  obtain ⟨F,hF⟩ := D.interpolate D.hf hX
  have hh := D.on_column hF hm hx
  rw [hr,dy,vecMulVec_smul,map_smul,show F (vecMulVec x (D.label n)) = _
    from D.on_column hF hn hx',he] at hh
  simpa using congrFun hh.symm i

end BasisCase

end

section

variable {K I : Type} [Field K] [Fintype I]
    {x y z w u v : I → K} {i j k l r : I}
variable {a b c : I → M K}
    {P Q L : Lines K} {S T : Family K} {p q r x y z : V K} {s t u : Set I}

open Side

variable {a b c : I → M F₃} {P Q L : Lines F₃}
    {f x y z v w : V F₃} {m n o : I}
variable {e p q r : V F₃}

/-- Two pairs with their common direction. -/
structure PairGrid (a b c : I → M F₃) (P : Lines F₃) (s : Set I) (f : V F₃)
    (i j k l : I) (e : V F₃) : Prop extends BasisCase a b c P s f where
  left : toBasisCase.twins i j
  right : toBasisCase.twins k l
  labels : toBasisCase.label k ∉ F₃ ∙ toBasisCase.label i
  sep : toBasisCase.toFiveLeaves.source i ≠ toBasisCase.toFiveLeaves.source k
  where_at : toBasisCase.toFiveLeaves.regular = {i,j,k,l}
  eA : e ∈ toBasisCase.toFiveLeaves.source i
  eB : e ∈ toBasisCase.toFiveLeaves.source k
  ez : e ≠ 0

namespace PairGrid

variable (G : PairGrid a b c P s f i j k l e)
include G

abbrev A (G : PairGrid a b c P s f i j k l e) := G.source i
abbrev B (G : PairGrid a b c P s f i j k l e) := G.source k
abbrev W (_ : PairGrid a b c P s f i j k l e) := b i *ᵥ e
abbrev Z (_ : PairGrid a b c P s f i j k l e) := b k *ᵥ e

theorem dimA : finrank F₃ G.A = 2 := G.source_dim G.left.1.1
theorem dimB : finrank F₃ G.B = 2 := G.source_dim G.right.1.1

theorem swap : PairGrid a b c P s f k l i j e :=
  ⟨G.toBasisCase,G.right,G.left,fun h => G.labels (Twin.other_eq (G.label_live G.left.1) h),
    G.sep.symm,by rw [G.where_at];ext;simp;tauto,G.eB,G.eA,G.ez⟩

theorem transposed : PairGrid a b c P s f j i k l e :=
  ⟨G.toBasisCase,G.left.flip,G.right,fun h => G.labels (mem_span_singleton_trans h G.left.2.2.2),
    fun h => G.sep (G.left.eq.symm.trans h),by rw [G.where_at];ext;simp;tauto,
    G.left.eq.ge G.eA,G.eB,G.ez⟩

theorem cross_ne : i ≠ k := fun h => G.sep (congrArg G.source h)
theorem cross_ne' : i ≠ l := G.swap.transposed.cross_ne.symm

theorem W0 : G.W ≠ 0 := G.tall_of_twins G.left e G.eA G.ez
theorem Z0 : G.Z ≠ 0 := G.swap.W0

theorem other (hx : x ∈ G.B) : b j *ᵥ x ∈ F₃ ∙ G.W := by
  obtain ⟨L,hL,h⟩ := G.sparse_other G.right
  have hh := h _ G.left.1.1 G.cross_ne G.cross_ne'
  exact Twin.line_of_mem hL (hh e G.eB) G.W0
    (h _ G.left.2.1.1 G.transposed.cross_ne G.transposed.cross_ne' x hx)

theorem touching : G.A ⊓ G.B = F₃ ∙ e := by
  have hh := finrank_sup_add_finrank_inf_eq G.A G.B
  rw [G.dimA,G.dimB] at hh
  have he : finrank F₃ G.A < finrank F₃ (G.A ⊔ G.B : Lines F₃) := by
    refine finrank_lt_finrank_of_lt (lt_of_le_not_ge le_sup_left (fun h => G.sep ?_))
    exact (Submodule.eq_of_le_of_finrank_le (le_sup_right.trans h) (by rw [G.dimA,G.dimB])).symm
  have := G.dimA
  symm
  exact Submodule.eq_of_le_of_finrank_le
    ((span_singleton_le_iff_mem _ _).mpr (show e ∈ G.A ⊓ G.B from ⟨G.eA,G.eB⟩))
    (by rw [finrank_span_singleton G.ez];change finrank F₃ (G.A ⊓ G.B : Lines F₃) ≤ 1;exact show _ from (Nat.le_of_add_le_add_left (show 3 + _ ≤ 3+1 from le_trans (Nat.add_le_add_right ((show 2 < _ from this.ge.trans_lt he)) _) hh.le)))

end PairGrid

end

section

variable {K I : Type} [Field K] [Fintype I] {A Z B C N : Space K I}
    {x y z w u v : I → K} {i j k l r : I}
variable {a b c : I → M K} {X Y Z : M K}
    {P Q L : Lines K} {S T : Family K} {p q r x y z : V K} {s t u : Set I}

open Side

variable {a b c : I → M F₃} {P Q L : Lines F₃} {X Y Z : M F₃}
    {f x y z v w : V F₃} {m n o : I}

section

variable {e p q r : V F₃}

namespace PairGrid

variable (G : PairGrid a b c P s f i j k l e)
include G

theorem image_e : ∃ t : F₃, t ≠ 0 ∧ b j *ᵥ e = t • G.W := by
  obtain ⟨t,ht⟩ := mem_span_singleton.mp (G.other G.eB)
  exact ⟨t,fun h => G.transposed.W0 (ht.symm.trans (by rw [h,zero_smul])),ht.symm⟩

theorem independent : Apart F₃ G.W G.Z := by
  obtain ⟨C,_,hC,_,h⟩ := G.kernel_difference G.left
  have he := h _ G.right.1.1 G.cross_ne.symm G.transposed.cross_ne.symm _ G.eA
  refine ⟨G.W0,fun h => ?_⟩
  obtain ⟨r,hr⟩ := mem_span_singleton.mp (Twin.other_eq G.Z0 h)
  obtain ⟨v,hv,hv'⟩ := G.eA
  have hh : C *ᵥ G.W = v := by rw [W,← hv'];exact hC _ hv
  rw [← hr,mulVec_smul,show C *ᵥ G.Z = 0 from he,smul_zero] at hh
  exact G.ez (hv'.symm.trans (by rw [← hh,map_zero]))

theorem cancel :
    ∃ (X : M F₃) (F : M F₃ →ₗ[F₃] V F₃), G.Aligned f X F ∧ X *ᵥ e = 0 ∧
      F (dy e (G.label i)) ≠ 0 ∧ F (dy e (G.label k)) = 0 := by
  obtain ⟨t,ht,he⟩ := G.image_e
  obtain ⟨F,hF⟩ := G.interpolate G.hf (mem_hull b G.left.1.1)
  obtain ⟨R,hR⟩ := G.interpolate G.hf (mem_hull b G.left.2.1.1)
  refine ⟨b j - t • b i,R - t • F,?_,by rw [sub_mulVec,smul_mulVec,he];exact sub_self _,?_,?_⟩
  · intro m hm
    rw [LinearMap.sub_apply,LinearMap.smul_apply,hF _ hm,hR _ hm]
    simp [FiveLeaves.response,sub_mulVec,smul_mulVec,mulVec_sub,mulVec_smul]
  · obtain ⟨v,hv,hv'⟩ := G.eA
    have hu := G.single_on G.left.1.1 hv hv' G.left.1.1 hF
    have hh := G.single_on G.left.1.1 hv hv' G.left.2.1.1 hR
    rw [ite_eq_right G.left.2.2.1.symm,he,mulVec_smul,sub_eq_zero] at hh
    rw [ite_eq_left rfl] at hu
    rw [LinearMap.sub_apply,LinearMap.smul_apply,← hh,← smul_sub,show c i *ᵥ G.W - _ = v from hu]
    exact smul_ne_zero ht (fun h => G.ez (hv'.symm.trans (by rw [h,map_zero])))
  obtain ⟨v,hv,hv'⟩ := G.eB
  have hu := G.single_on G.right.1.1 hv hv' G.left.1.1 hF
  have hh := G.single_on G.right.1.1 hv hv' G.left.2.1.1 hR
  rw [ite_eq_right G.transposed.cross_ne,he,mulVec_smul,sub_eq_zero] at hh
  rw [ite_eq_right G.cross_ne,sub_eq_zero] at hu
  rw [LinearMap.sub_apply,LinearMap.smul_apply,← hh,← hu];exact sub_self _

theorem tag_split (hm : m ∈ s) : ∃ t u : F₃, G.label m = t • G.label i + u • G.label k :=
  (show Apart F₃ (G.label i) (G.label k) from ⟨G.label_live G.left.1,G.labels⟩).expand
    (G.full_flag G.hf) (G.high G.left.1.1.1) (G.high G.right.1.1.1) (G.high hm)

theorem no_first (hm : m ∈ G.planePart) (he : e ∈ G.source m) :
    G.label m ∈ F₃ ∙ G.label k := by
  obtain ⟨X,F,hF,hX,hu,hv⟩ := G.cancel
  obtain ⟨t,u,ht⟩ := G.tag_split hm.1
  have hh := G.on_column hF hm he
  rw [hX,mulVec_zero,ht,dy,vecMulVec_add,vecMulVec_smul,vecMulVec_smul,map_add,
    map_smul,map_smul,show F (vecMulVec e (G.label k)) = 0 from hv,smul_zero,add_zero] at hh
  exact mem_span_singleton.mpr ⟨u,by rw [ht,(smul_eq_zero_iff_left hu).mp hh,zero_smul,zero_add]⟩

theorem no_common (hm : m ∈ G.planePart) (he : e ∈ G.source m) : G.label m = 0 := by
  by_contra hn
  exact G.labels (mem_span_singleton_trans (Twin.other_eq hn (G.no_first hm he))
    (G.swap.no_first hm he))

abbrev wing (G : PairGrid a b c P s f i j k l e) :=
    {m ∈ G.painted | G.label m ∈ F₃ ∙ G.label i}

theorem left_of_wing (hm : m ∈ G.wing) : G.source m ≤ G.A := G.share G.left.1 hm.1.2 hm.2

theorem off (hm : m ∈ G.wing) : e ∉ G.source m := fun h =>
  (G.flag_live G.hf hm.1.1.1).mpr hm.1.2 (G.no_common hm.1.1 h)

theorem apart_e (hm : m ∈ G.wing) : Apart F₃ (G.lead m) e :=
  ⟨(G.point hm.1.1.1).2,fun h => G.off hm ((G.generated hm.1.1).ge h)⟩

theorem sides (hm : m ∈ G.painted) : m ∈ G.wing ∪ G.swap.wing := by
  by_cases h : G.label m ∈ F₃ ∙ G.label i
  · exact Or.inl ⟨hm,h⟩
  have hl := G.side G.left.1 G.right.1 G.labels hm.1.1 h
  refine Or.inr ⟨hm,by_contra fun hn => ?_⟩
  have hu := G.swap.side G.right.1 G.left.1 G.swap.labels hm.1.1 hn
  have ht := (le_inf hu hl).trans G.touching.le
  have he := Submodule.eq_of_le_of_finrank_le ht
    ((finrank_span_singleton G.ez).le.trans (G.one_source hm.1).ge)
  exact (G.flag_live G.hf hm.1.1).mpr hm.2
    (G.no_common hm.1 (he.ge (mem_span_singleton_self e)))

abbrev mark (G : PairGrid a b c P s f i j k l e) := G.rays G.wing

theorem protect (hm : m ∈ G.wing) (hn : n ∈ G.swap.wing) :
    G.source m ≠ G.source n := by
  intro h
  have hh : G.source m ≤ F₃ ∙ e := (le_inf (G.left_of_wing hm)
    (h.le.trans (G.swap.left_of_wing hn))).trans G.touching.le
  exact G.off hm ((Submodule.eq_of_le_of_finrank_le hh
    ((finrank_span_singleton G.ez).le.trans (G.one_source hm.1.1).ge)).ge (mem_span_singleton_self e))

theorem mark_low : 2 ≤ G.mark.ncard := by
  obtain ⟨y,hy,he⟩ := BasisCase.dual G.swap.labels
  have hs := G.slice_in G.left.1.1.1 he
  have hh (L : Lines F₃) (h : ∀ i ∈ G.wing, G.source i ≤ L) : 2 ≤ finrank F₃ L := by
    refine G.dimA.ge.trans (finrank_mono (hs.trans ?_))
    rw [BasisCase.slice,Submodule.map_le_iff_le_comap,hull_le]
    intro m hm
    change G.joint f m *ᵥ y ∈ L
    rw [FiveLeaves.joint,dy_project]
    by_cases hz : G.label m ⬝ᵥ y = 0
    · rw [show G.flag f m ⬝ᵥ y = 0 from hz,zero_smul];exact zero_mem _
    have ht : m ∈ G.painted := ⟨hm,(G.flag_live G.hf hm.1).mp
      (fun hh => hz (by rw [BasisCase.label,hh,zero_dotProduct]))⟩
    rcases G.sides ht with hw|hw
    · exact smul_mem _ _ (h _ hw (G.point hm.1).1)
    obtain ⟨r,hr⟩ := mem_span_singleton.mp hw.2
    exact (hz (by rw [← hr,smul_dotProduct,hy,smul_zero])).elim
  by_contra! h
  rcases Nat.eq_zero_or_pos G.mark.ncard with h0|h1
  · have := hh ⊥ (fun m hm => by
      have hm' : G.source m ∈ G.mark := ⟨_,hm,rfl⟩
      rw [(Set.ncard_eq_zero (Set.toFinite _)).mp h0] at hm'
      exact hm'.elim)
    rw [finrank_bot] at this
    omega
  obtain ⟨L,hL⟩ := Set.ncard_eq_one.mp (show G.mark.ncard = 1 by omega)
  obtain ⟨m,hm,rfl⟩ := hL.ge (Set.mem_singleton L)
  have := hh _ (fun n hn => (show G.source n = G.source m from hL.le ⟨n,hn,rfl⟩).le)
  rw [G.one_source hm.1.1] at this
  omega

theorem axes : G.mark.ncard = 2 := by
  have hd : Disjoint G.mark G.swap.mark := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨m,hm,rfl⟩ ⟨n,hn,he⟩
    exact G.protect hm hn he.symm
  have he : G.mark ∪ G.swap.mark ⊆ G.rays G.painted :=
    Set.union_subset (Set.image_mono Set.inter_subset_left) (Set.image_mono Set.inter_subset_left)
  have hh := (Set.ncard_mono he).trans ((G.rays_le G.hf (Set.Subset.refl _)).trans
    ((width_mono _ (show G.painted ⊆ G.planePart from Set.inter_subset_left)).trans G.net_dim))
  rw [Set.ncard_union_eq hd] at hh
  have := G.mark_low
  have := G.swap.mark_low
  omega

theorem ratio (hm : m ∈ G.wing) : G.label i ∈ F₃ ∙ G.label m :=
  Twin.other_eq ((G.flag_live G.hf hm.1.1.1).mpr hm.1.2) hm.2

def adjusted (G : PairGrid a b c P s f i j k l e) (m : I) (hm : m ∈ G.wing) :=
    c i - (mem_span_singleton.mp (G.ratio hm)).choose • c m

theorem point_in (hm : m ∈ G.wing) : G.lead m ∈ G.A :=
  G.left_of_wing hm (G.point hm.1.1.1).1

theorem identify (hm : m ∈ G.wing) (hx : x ∈ G.source m) (hv : v ∈ P) (h : a i *ᵥ v = x)
    (ho : o ∈ G.regular) :
    G.adjusted m hm *ᵥ b o *ᵥ x = if o = i then v else 0 := by
  obtain ⟨F,hF⟩ := G.interpolate G.hf (mem_hull b ho)
  have he := G.single_on G.left.1.1 hv h ho hF
  rw [← (mem_span_singleton.mp (G.ratio hm)).choose_spec,dy,vecMulVec_smul,map_smul] at he
  rw [adjusted,sub_mulVec,smul_mulVec,← G.on_column hF hm.1.1 hx]
  exact he

theorem win (hm : m ∈ G.wing) : ∃ v ∈ P, a i *ᵥ v = G.lead m ∧
    G.adjusted m hm *ᵥ b i *ᵥ G.lead m = v ∧ v ≠ 0 := by
  obtain ⟨v,hv,he⟩ := G.point_in hm
  exact ⟨v,hv,he,(G.identify hm (G.point hm.1.1.1).1 hv he G.left.1.1).trans
    (ite_eq_left rfl),fun h => (G.point hm.1.1.1).2 (he.symm.trans (by rw [h,map_zero]))⟩

theorem trans_wing (hm : m ∈ G.wing) : m ∈ G.transposed.wing :=
  ⟨hm.1,mem_span_singleton_trans hm.2 G.left.flip.2.2.2⟩

theorem loses (hm : m ∈ G.wing) (ho : o ∈ G.regular) (hoi : o ≠ i) :
    G.adjusted m hm *ᵥ b o *ᵥ G.lead m = 0 := by
  obtain ⟨v,hv,he,_⟩ := G.win hm
  exact (G.identify hm (G.point hm.1.1.1).1 hv he ho).trans (ite_eq_right hoi)

theorem wins (hm : m ∈ G.wing) : G.adjusted m hm *ᵥ b i *ᵥ G.lead m ≠ 0 := by
  obtain ⟨v,hv,_,he,hv0⟩ := G.win hm
  exact he.symm ▸ hv0

theorem apart (hm : m ∈ G.wing) :
    Apart F₃ (b i *ᵥ G.lead m) (b j *ᵥ G.lead m) := by
  refine ⟨fun h => G.wins hm (by rw [h,mulVec_zero]),fun h => ?_⟩
  obtain ⟨r,hr⟩ := mem_span_singleton.mp h
  apply G.transposed.wins (G.trans_wing hm)
  rw [← hr,mulVec_smul,G.transposed.loses _ G.left.1.1 G.left.2.2.1,smul_zero]

theorem full_at (hm : m ∈ G.wing) (ho : o ∈ G.regular) (hoi : o ≠ i) (hoj : o ≠ j)
    (hu : b o *ᵥ G.lead m ≠ 0) : G.domain (G.lead m) = ⊤ := by
  let R := G.domain (G.lead m)
  have he : finrank F₃ R ≥ 3 := by
    have hh := G.apart hm
    have hl := sup_le
      ((span_singleton_le_iff_mem _ _).mpr (G.belongs G.left.1.1 (G.lead m)))
      ((span_singleton_le_iff_mem _ _).mpr (G.belongs G.left.2.1.1 (G.lead m)))
    by_contra! hsmall
    have ht := Submodule.eq_of_le_of_finrank_le hl (le_trans
      (show finrank F₃ R ≤ 2 by omega) hh.dim.ge)
    obtain ⟨r,t,he⟩ := hh.expand hh.dim (mem_sup_left (mem_span_singleton_self _))
      (mem_sup_right (mem_span_singleton_self _)) (ht.ge (G.belongs ho (G.lead m)))
    have hr := G.loses hm ho hoi
    rw [he,mulVec_add,mulVec_smul,mulVec_smul,G.loses hm G.left.2.1.1 G.left.2.2.1.symm,
      smul_zero,add_zero] at hr
    have hs := G.transposed.loses (G.trans_wing hm) ho hoj
    rw [he,(smul_eq_zero_iff_left (G.wins hm)).mp hr,zero_smul,zero_add,mulVec_smul] at hs
    exact hu (by rw [he,(smul_eq_zero_iff_left (G.wins hm)).mp hr,
      (smul_eq_zero_iff_left (G.transposed.wins (G.trans_wing hm))).mp hs,zero_smul,zero_smul,zero_add])
  apply Submodule.eq_top_of_finrank_eq
  exact le_antisymm (Submodule.finrank_le _) (by rw [dimV];exact he)

theorem fixed_at (hm : m ∈ G.wing) (hd : G.domain (G.lead m) = ⊤) :
    Side.face a P s (G.source m) = {m} := by
  let t := Side.face a P s (G.source m)
  have hl : hull c t ≤ F₃ ∙ (c m) := by
    refine hull_le.mpr fun n hn => ?_
    have he := G.same_face (G.one_source hm.1.1) hn
    have ht := covers_linear (G.one_source hm.1.1) hn
    have hu : G.label n ∈ F₃ ∙ G.label m := by
      by_cases hh : G.label n = 0
      · rw [hh];exact zero_mem _
      rcases G.sides ⟨ht,(G.flag_live G.hf hn.1).mp hh⟩ with hn|hn
      · exact mem_span_singleton_trans hn.2 (G.ratio hm)
      exact (G.protect hm hn he.symm).elim
    obtain ⟨r,hr⟩ := mem_span_singleton.mp hu
    exact mem_span_singleton.mpr ⟨r,(G.exact_flag ht hm.1.1
      (he.ge (G.point hm.1.1.1).1) (G.point hm.1.1.1).1 hd hr.symm).symm⟩
  have hh : t.ncard ≤ 1 := (G.full (G.one_source hm.1.1) (Set.Subset.refl _)).trans
    ((finrank_mono hl).trans (Twin.one _ _))
  exact (Set.eq_of_subset_of_ncard_le (Set.singleton_subset_iff.mpr (G.on_source hm.1.1.1
    le_rfl)) (by rw [Set.ncard_singleton];exact hh)).symm

theorem duo (hm : m ∈ G.wing) (hn : n ∈ G.wing) (he : G.source m ≠ G.source n)
    (ho : o ∈ G.wing) : G.source o = G.source m ∨ G.source o = G.source n := by
  have hh : {G.source m,G.source n} ⊆ G.mark := Set.insert_subset
    ⟨_,hm,rfl⟩ (Set.singleton_subset_iff.mpr ⟨_,hn,rfl⟩)
  have := Set.eq_of_subset_of_ncard_le hh (G.axes.le.trans (Set.ncard_pair he).ge)
  exact this.ge ⟨_,ho,rfl⟩

theorem fixed_transfer (hm : m ∈ G.wing) (hn : n ∈ G.wing) (he : G.source m ≠ G.source n)
    (hd : G.domain (G.lead m) = ⊤)
    (hv : v ∈ P) (hV : a m *ᵥ v = 0) : a i *ᵥ v ∈ G.source n := by
  obtain ⟨Y,hy,hy'⟩ := G.clear G.left.1.1
  obtain ⟨y,hy0,hye⟩ := BasisCase.dual G.swap.labels
  have h := congrArg (BasisCase.pick y) (G.sum_label G.hf hv Y)
  rw [map_sum,map_zero] at h
  have hh (o) (ho : o ∈ s) (hoi : o ≠ i) :
      BasisCase.pick y (trace (b o * Y) • G.transit f o v) ∈ G.source n := by
    rw [map_smul]
    by_cases hw : o ∈ G.planePart
    · apply smul_mem
      change dy (a o *ᵥ v) (G.label o) *ᵥ y ∈ _
      rw [dy_project]
      by_cases hz : G.label o ⬝ᵥ y = 0
      · rw [hz,zero_smul];exact zero_mem _
      rcases G.sides ⟨hw,(G.flag_live G.hf ho).mp
        (fun h => hz (by rw [BasisCase.label,h,zero_dotProduct]))⟩ with hu|hu
      · apply smul_mem
        rcases G.duo hm hn he hu with h|h
        · have ht : o = m := (G.fixed_at hm hd).le (G.on_source ho h.le)
          rw [ht,hV];exact zero_mem _
        exact h.le (show a o *ᵥ v ∈ G.source o from ⟨_,hv,rfl⟩)
      obtain ⟨r,hr⟩ := mem_span_singleton.mp hu.2
      exact (hz (by rw [← hr,smul_dotProduct,hy0,smul_zero])).elim
    rw [hy' o ⟨ho,hw⟩ hoi,zero_smul];exact zero_mem _
  rw [← add_sum_erase _ _ (Set.mem_toFinset.mpr G.left.1.1.1)] at h
  apply ((G.source n).smul_mem_iff hye).mp
  apply ((G.source n).smul_mem_iff hy).mp
  rw [← dy_project,← show BasisCase.pick y (G.transit f i v) = dy (a i *ᵥ v) (G.label i) *ᵥ y from rfl,← map_smul,
    eq_neg_of_add_eq_zero_left h]
  exact neg_mem (sum_mem fun o ho =>
    hh o (Set.mem_toFinset.mp (mem_erase.mp ho).2) (mem_erase.mp ho).1)

theorem linked (hm : m ∈ G.wing) (hn : n ∈ G.wing) (he : G.source m ≠ G.source n)
    (hd : G.domain (G.lead m) = ⊤) :
    ∃ v ∈ P, v ≠ 0 ∧ G.adjusted n hn *ᵥ b i *ᵥ G.lead n ∈ F₃ ∙ v ∧
        G.transposed.adjusted n (G.trans_wing hn) *ᵥ b j *ᵥ G.lead n ∈ F₃ ∙ v := by
  have hh := dim_map (a m).mulVecLin P
  rw [G.plane,show finrank F₃ (P.map (a m).mulVecLin) = 1 from G.one_source hm.1.1] at hh
  change 1 + finrank F₃ (P ⊓ (a m).mulVecLin.ker : Lines F₃) = 2 at hh
  obtain ⟨v,hv,hv0⟩ := nonzero_of_dim (A := P ⊓ (a m).mulVecLin.ker) (by omega)
  have ht := G.fixed_transfer hm hn he hd hv.1 hv.2
  have hu := G.transposed.fixed_transfer (G.trans_wing hm) (G.trans_wing hn) he hd hv.1 hv.2
  have hi := G.identify hn ht hv.1 rfl G.left.1.1
  have hj := G.transposed.identify (G.trans_wing hn) hu hv.1 rfl G.left.2.1.1
  rw [G.generated hn.1.1] at ht hu
  obtain ⟨r,hr⟩ := mem_span_singleton.mp ht
  obtain ⟨s,hs⟩ := mem_span_singleton.mp hu
  rw [ite_eq_left rfl,← hr,mulVec_smul,mulVec_smul] at hi
  rw [ite_eq_left rfl,← hs,mulVec_smul,mulVec_smul] at hj
  exact ⟨v,hv.1,hv0,Twin.other_eq hv0 (mem_span_singleton.mpr ⟨_,hi⟩),
    Twin.other_eq hv0 (mem_span_singleton.mpr ⟨_,hj⟩)⟩

theorem light (hn : n ∈ G.wing)
    (h : G.adjusted n hn *ᵥ b i *ᵥ G.lead n ∈ F₃ ∙
      (G.transposed.adjusted n (G.trans_wing hn) *ᵥ b j *ᵥ G.lead n)) :
    G.domain (G.lead n) ≠ ⊤ := by
  intro hd
  have he := G.transposed.wins (G.trans_wing hn)
  obtain ⟨F,hF⟩ := G.interpolate G.hf (mem_hull b G.left.1.1)
  obtain ⟨r,hr⟩ := mem_span_singleton.mp G.left.flip.2.2.2
  let C := G.adjusted n hn - r • G.transposed.adjusted n (G.trans_wing hn)
  have hc : P ≤ C.mulVecLin.range := by
    intro v hv
    refine ⟨b i *ᵥ a i *ᵥ v,?_⟩
    obtain ⟨w,hw,hw'⟩ := G.left.eq.ge (show a i *ᵥ v ∈ G.A from ⟨_,hv,rfl⟩)
    have hu := G.single_on G.left.2.1.1 hw hw' G.left.1.1 hF
    rw [ite_eq_right G.left.2.2.1,sub_eq_zero] at hu
    have hh := G.single_on G.left.1.1 hv rfl G.left.1.1 hF
    rw [← hr,dy,vecMulVec_smul,map_smul,ite_eq_left rfl] at hh
    let d := (mem_span_singleton.mp (G.ratio hn)).choose
    let u := (mem_span_singleton.mp (G.transposed.ratio (G.trans_wing hn))).choose
    have hdu : d = r*u := by
      apply smul_left_injective F₃ ((G.flag_live G.hf hn.1.1.1).mpr hn.1.2)
      change d • G.label n = (r*u) • G.label n
      rw [mul_smul,show d • G.label n = _ from (mem_span_singleton.mp (G.ratio hn)).choose_spec,
        show u • G.label n = _ from (mem_span_singleton.mp
          (G.transposed.ratio (G.trans_wing hn))).choose_spec,hr]
    have he : C = c i - r • c j := by
      change c i - d • c n - r • (c j - u • c n) = _
      rw [hdu,mul_smul,smul_sub]
      abel
    rw [he,mulVecLin_apply,sub_mulVec,smul_mulVec,hu]
    exact hh
  have hl : C.mulVecLin.range ≤ F₃ ∙
      (G.transposed.adjusted n (G.trans_wing hn) *ᵥ b j *ᵥ G.lead n) := by
    rintro _ ⟨x,rfl⟩
    obtain ⟨X,hX,hx⟩ := hd.ge (show x ∈ (⊤ : Lines F₃) from mem_top)
    rw [← hx]
    clear hx
    induction hX using span_induction with
    | mem _ hX =>
      obtain ⟨o,ho,rfl⟩ := hX
      change C *ᵥ b o *ᵥ G.lead n ∈ _
      rw [show C = _ - _ from rfl,sub_mulVec,smul_mulVec]
      apply sub_mem
      · by_cases hoi : o = i
        · rwa [hoi]
        rw [G.loses hn ho hoi];exact zero_mem _
      apply smul_mem
      by_cases hoj : o = j
      · rw [hoj];exact mem_span_singleton_self _
      rw [G.transposed.loses _ ho hoj];exact zero_mem _
    | zero => rw [map_zero,map_zero];exact zero_mem _
    | add _ _ _ _ h1 h2 => rw [map_add,map_add];exact add_mem h1 h2
    | smul _ _ _ h1 => rw [map_smul,map_smul];exact smul_mem _ _ h1
  have hh := (finrank_mono (hc.trans hl)).trans (Twin.one _ _)
  rw [G.plane] at hh;omega

theorem flip_at (hm : m ∈ G.wing) (hn : n ∈ G.wing) (he : G.source m ≠ G.source n)
    (hd : G.domain (G.lead m) = ⊤) : G.domain (G.lead n) ≠ ⊤ := by
  obtain ⟨v,_,_,hv,hv'⟩ := G.linked hm hn he hd
  exact G.light hn (mem_span_singleton_trans hv
    (Twin.other_eq (G.transposed.wins (G.trans_wing hn)) hv'))

theorem thin_at (hm : m ∈ G.wing) (hd : G.domain (G.lead m) ≠ ⊤)
    (ho : o ∈ G.regular) (hoi : o ≠ i) (hoj : o ≠ j) : b o *ᵥ G.lead m = 0 :=
  by_contra fun h => hd (G.full_at hm ho hoi hoj h)

theorem split :
    ∃ m ∈ G.wing, ∃ n ∈ G.wing,
      G.domain (G.lead m) = ⊤ ∧ G.domain (G.lead n) ≠ ⊤ := by
  obtain ⟨L,Q,hne,he⟩ := Set.ncard_eq_two.mp G.axes
  obtain ⟨m,hm,rfl⟩ := he.ge (Set.mem_insert _ _)
  obtain ⟨n,hn,rfl⟩ := he.ge (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  by_cases hd : G.domain (G.lead m) = ⊤
  · exact ⟨m,hm,n,hn,hd,G.flip_at hm hn hne hd⟩
  refine ⟨n,hn,m,hm,by_contra fun h => ?_,hd⟩
  have ha : Apart F₃ (G.lead m) (G.lead n) := by
    refine ⟨(G.point hm.1.1.1).2,fun hh => hne ?_⟩
    symm
    refine Submodule.eq_of_le_of_finrank_le ?_
      (by rw [G.one_source hm.1.1,G.one_source hn.1.1])
    rw [G.generated hm.1.1,G.generated hn.1.1,span_singleton_le_iff_mem]
    exact hh
  obtain ⟨u,v,he⟩ := ha.expand G.dimA (G.point_in hm) (G.point_in hn) G.eA
  apply G.Z0
  rw [Z,he,mulVec_add,mulVec_smul,mulVec_smul,
    G.thin_at hm hd G.right.1.1 G.cross_ne.symm G.transposed.cross_ne.symm,
    G.thin_at hn h G.right.1.1 G.cross_ne.symm G.transposed.cross_ne.symm,
    smul_zero,smul_zero,zero_add]

end PairGrid

structure GridPin (a b c : I → M F₃) (P : Lines F₃) (s : Set I) (f : V F₃)
    (i j k l : I) (e : V F₃) (m n : I) : Prop extends PairGrid a b c P s f i j k l e where
  hm : m ∈ toPairGrid.wing
  hn : n ∈ toPairGrid.wing
  full_at_m : toPairGrid.toBasisCase.domain (toPairGrid.toBasisCase.toFiveLeaves.lead m) = ⊤
  thin_at_n : toPairGrid.toBasisCase.domain (toPairGrid.toBasisCase.toFiveLeaves.lead n) ≠ ⊤

namespace GridPin

variable (G : GridPin a b c P s f i j k l e m n)
include G

abbrev heavy (G : GridPin a b c P s f i j k l e m n) := G.lead m
abbrev lightPt (G : GridPin a b c P s f i j k l e m n) := G.lead n

theorem rev : GridPin a b c P s f j i k l e m n :=
  ⟨G.transposed,G.trans_wing G.hm,G.trans_wing G.hn,G.full_at_m,G.thin_at_n⟩

theorem reverse : GridPin a b c P s f i j l k e m n :=
  ⟨G.swap.transposed.swap,G.hm,G.hn,G.full_at_m,G.thin_at_n⟩

theorem at_axis : G.lightPt ∈ G.A := G.point_in G.hn

theorem at_other : G.heavy ∈ G.A := G.point_in G.hm

theorem axis_ne : G.lightPt ≠ 0 := (G.point G.hn.1.1.1).2

theorem common_kill : b k *ᵥ G.lightPt = 0 :=
  G.thin_at G.hn G.thin_at_n G.right.1.1 G.cross_ne.symm G.transposed.cross_ne.symm

theorem apart_axis : Apart F₃ G.lightPt e := G.apart_e G.hn

theorem apart_other : Apart F₃ G.heavy e := G.apart_e G.hm

theorem line_ne : G.source m ≠ G.source n := by
  intro h
  obtain ⟨r,hr⟩ := mem_span_singleton.mp
    ((G.generated G.hn.1.1).le (h.le (G.point G.hm.1.1.1).1))
  apply G.thin_at_n
  apply eq_top_iff.mpr
  rw [← G.full_at_m]
  rintro _ ⟨X,hX,rfl⟩
  refine ⟨r • X,smul_mem _ _ hX,?_⟩
  change (r • X) *ᵥ G.lead n = X *ᵥ G.lead m
  rw [smul_mulVec]
  change r • X *ᵥ G.lead n = X *ᵥ G.lead m
  rw [← hr,mulVec_smul]

theorem coords :
    ∃ r t : F₃, r ≠ 0 ∧ t ≠ 0 ∧ G.heavy = r • G.lightPt + t • e := by
  obtain ⟨r,t,h⟩ := G.apart_axis.expand G.dimA G.at_axis G.eA G.at_other
  refine ⟨r,t,fun hr => ?_,fun ht => ?_,h⟩
  · rw [hr,zero_smul,zero_add] at h
    exact G.apart_other.symm.2 (mem_span_singleton.mpr ⟨t,h.symm⟩)
  rw [ht,zero_smul,add_zero] at h
  apply G.line_ne
  apply Submodule.eq_of_le_of_finrank_le _ (by rw [G.one_source G.hm.1.1,G.one_source G.hn.1.1])
  rw [G.generated G.hm.1.1,G.generated G.hn.1.1,span_singleton_le_iff_mem]
  exact mem_span_singleton.mpr ⟨r,h.symm⟩

end GridPin

end

section

variable {e p q r : V F₃} {o u : I}

namespace GridPin

variable (G : GridPin a b c P s f i j k l e m n)
include G

def ratio (G : GridPin a b c P s f i j k l e m n) : F₃ := G.image_e.choose
def shear (G : GridPin a b c P s f i j k l e m n) := b j - G.ratio • b i
abbrev track (G : GridPin a b c P s f i j k l e m n) := G.shear *ᵥ G.lightPt
abbrev ask (G : GridPin a b c P s f i j k l e m n) := G.adjusted m G.hm

theorem ratio_ne : G.ratio ≠ 0 := G.image_e.choose_spec.1
theorem line : b j *ᵥ e = G.ratio • G.W := G.image_e.choose_spec.2

theorem shear_e : G.shear *ᵥ e = 0 := by
  rw [shear,sub_mulVec,smul_mulVec,G.line];exact sub_self _

theorem shear_m :
    ∃ r : F₃, r ≠ 0 ∧ b j *ᵥ G.heavy - G.ratio • (b i *ᵥ G.heavy) = r • G.track := by
  obtain ⟨r,t,hr,_,he⟩ := G.coords
  refine ⟨r,hr,?_⟩
  rw [← smul_mulVec,← sub_mulVec,show b j - _ = G.shear from rfl,he,
    mulVec_add,mulVec_smul,mulVec_smul,G.shear_e,smul_zero,add_zero]

theorem LZ : G.ask *ᵥ G.Z = 0 := by
  obtain ⟨r,t,_,ht,he⟩ := G.coords
  have hh : G.ask *ᵥ b k *ᵥ G.heavy = 0 := G.loses G.hm G.right.1.1 G.cross_ne.symm
  rw [he,mulVec_add,mulVec_smul,mulVec_smul,G.common_kill,smul_zero,zero_add,mulVec_smul] at hh
  exact (smul_eq_zero_iff_right ht).mp hh

theorem track_left : G.ask *ᵥ G.track ≠ 0 := by
  obtain ⟨r,_,he⟩ := G.shear_m
  intro h
  have ht := congrArg (fun z => G.ask *ᵥ z) he
  rw [mulVec_sub,mulVec_smul,mulVec_smul,h,
    show G.ask *ᵥ b j *ᵥ G.heavy = 0 from G.loses G.hm G.left.2.1.1 G.left.2.2.1.symm,smul_zero,
    sub_eq_zero] at ht
  exact smul_ne_zero G.ratio_ne (G.wins G.hm) ht.symm

theorem track_right : G.rev.ask *ᵥ G.track ≠ 0 := by
  obtain ⟨r,_,he⟩ := G.shear_m
  intro h
  have ht := congrArg (fun z => G.rev.ask *ᵥ z) he
  rw [mulVec_sub,mulVec_smul,mulVec_smul,h,
    show G.rev.ask *ᵥ b i *ᵥ G.heavy = 0 from G.rev.loses G.rev.hm G.left.1.1 G.left.2.2.1,
    smul_zero,sub_zero,smul_zero] at ht
  exact G.rev.wins G.rev.hm ht

theorem track_mutual : Apart F₃ (G.ask *ᵥ G.track) (G.rev.ask *ᵥ G.track) := by
  obtain ⟨r,hr,he⟩ := G.shear_m
  have hh := congrArg (fun z => G.ask *ᵥ z) he
  rw [mulVec_sub,mulVec_smul,mulVec_smul,
    show G.ask *ᵥ b j *ᵥ G.heavy = 0 from G.loses G.hm G.left.2.1.1 G.left.2.2.1.symm,
    zero_sub] at hh
  have ht := congrArg (fun z => G.rev.ask *ᵥ z) he
  rw [mulVec_sub,mulVec_smul,mulVec_smul,
    show G.rev.ask *ᵥ b i *ᵥ G.heavy = 0 from G.rev.loses G.rev.hm G.left.1.1 G.left.2.2.1,
    smul_zero,sub_zero] at ht
  refine ⟨G.track_left,fun hn => G.light G.hm ?_ G.full_at_m⟩
  have hl : G.ask *ᵥ G.track ∈ F₃ ∙ (G.rev.ask *ᵥ G.track) :=
    Twin.other_eq G.track_right hn
  change G.ask *ᵥ b i *ᵥ G.heavy ∈ F₃ ∙ (G.rev.ask *ᵥ b j *ᵥ G.heavy)
  apply (smul_mem_iff _ G.ratio_ne).mp
  apply neg_mem_iff.mp
  rw [hh]
  exact smul_mem _ _ (mem_span_singleton_trans hl
    (Twin.other_eq (G.rev.wins G.rev.hm) (mem_span_singleton.mpr ⟨_,ht.symm⟩)))

theorem align_axis : ∃ v ∈ P, v ≠ 0 ∧ a i *ᵥ v ∈ F₃ ∙ G.lightPt ∧ a j *ᵥ v ∈ F₃ ∙ G.lightPt := by
  obtain ⟨v,hv,hv0,hi,hj⟩ := G.linked G.hm G.hn G.line_ne G.full_at_m
  obtain ⟨r,hr⟩ := mem_span_singleton.mp (Twin.other_eq (G.wins G.hn) hi)
  obtain ⟨t,ht⟩ := mem_span_singleton.mp (Twin.other_eq (G.rev.wins G.rev.hn) hj)
  obtain ⟨u,_,hu,hu',_⟩ := G.win G.hn
  obtain ⟨w,_,hw,hw',_⟩ := G.rev.win G.rev.hn
  rw [hu'] at hr
  rw [show G.transposed.adjusted n (G.trans_wing G.hn) *ᵥ b j *ᵥ G.lead n = w from hw'] at ht
  exact ⟨v,hv,hv0,mem_span_singleton.mpr ⟨r,by rw [← hr,mulVec_smul,hu]⟩,
    mem_span_singleton.mpr ⟨t,by rw [← ht,mulVec_smul,hw]⟩⟩

theorem difference :
    ∃ (C : M F₃) (r : F₃), (∀ v ∈ P, C *ᵥ b i *ᵥ a i *ᵥ v = v) ∧
      (∀ v ∈ P, C *ᵥ b j *ᵥ a j *ᵥ v = r • v) ∧ C *ᵥ G.Z = 0 := by
  obtain ⟨C,r,hi,hj,he⟩ := G.kernel_difference G.left
  exact ⟨C,r,hi,hj,he _ G.right.1.1 G.cross_ne.symm G.transposed.cross_ne.symm _ G.eA⟩

theorem redirect :
    ∃ r : F₃, b j *ᵥ G.lightPt - r • (b i *ᵥ G.lightPt) ∈ F₃ ∙ G.Z := by
  obtain ⟨C,d,hi,hj,hz⟩ := G.difference
  obtain ⟨v,hv,_,hv1,hv2⟩ := G.linked G.hm G.hn G.line_ne G.full_at_m
  obtain ⟨u,hu,hu',he,_⟩ := G.win G.hn
  obtain ⟨w,hw,hw',he',_⟩ := G.rev.win G.rev.hn
  obtain ⟨r,hr⟩ := mem_span_singleton.mp (mem_span_singleton_trans hv2
    (Twin.other_eq (G.wins G.hn) hv1))
  have hrw : r • u = w := he ▸ he' ▸ hr
  have hc : P ≤ C.mulVecLin.range := fun _ h => ⟨_,hi _ h⟩
  have hk : finrank F₃ C.mulVecLin.ker ≤ 1 := by
    have := finrank_mono hc
    rw [G.plane] at this
    have hh := C.mulVecLin.finrank_range_add_finrank_ker
    rw [dimV] at hh
    exact Nat.le_of_add_le_add_left (show 2 + _ ≤ 3 from (Nat.add_le_add_right this _).trans hh.le)
  refine ⟨d*r,Twin.line_of_mem hk (show G.Z ∈ C.mulVecLin.ker from hz) G.Z0 ?_⟩
  change C *ᵥ _ = 0
  rw [mulVec_sub,mulVec_smul,show C *ᵥ b i *ᵥ G.lightPt = u from by rw [lightPt,← hu',hi _ hu],
    show C *ᵥ b j *ᵥ G.lightPt = d • w from by rw [lightPt,← hw',hj _ hw],
    mul_smul,hrw,sub_self]

theorem combined (R : Lines F₃) (hz : G.Z ∈ R) (hw : G.W ∈ R)
    (hi : b i *ᵥ G.lightPt ∈ R) (hj : b j *ᵥ G.lightPt ∈ R) : R = ⊤ := by
  apply eq_top_iff.mpr
  rw [← G.full_at_m,BasisCase.domain,map_le_iff_le_comap]
  refine hull_le.mpr fun t ht => ?_
  have h : b t *ᵥ G.lightPt ∈ R ∧ b t *ᵥ e ∈ R := by
    rw [G.where_at] at ht
    rcases (show t = i ∨ t = j ∨ t = k ∨ t = l from ht) with rfl|rfl|rfl|rfl
    · exact ⟨hi,hw⟩
    · exact ⟨hj,G.line ▸ smul_mem _ _ hw⟩
    · exact ⟨by rw [G.common_kill];exact zero_mem _,hz⟩
    exact ⟨by rw [G.reverse.common_kill];exact zero_mem _,
      (span_singleton_le_iff_mem _ _).mpr hz (G.swap.other G.eA)⟩
  obtain ⟨r,d,_,_,he⟩ := G.coords
  change b t *ᵥ G.heavy ∈ R
  rw [he,mulVec_add,mulVec_smul,mulVec_smul]
  exact add_mem (smul_mem _ _ h.1) (smul_mem _ _ h.2)

theorem complete (x : V F₃) (hx : x ∈ G.A) (hx' : x ∉ F₃ ∙ G.lightPt)
    (hx'' : x ∉ F₃ ∙ e) : G.domain x = ⊤ := by
  obtain ⟨r,t,h⟩ := G.apart_axis.expand G.dimA G.at_axis G.eA hx
  have hr : r ≠ 0 := fun hh => hx'' (mem_span_singleton.mpr
    ⟨t,by rw [h,hh,zero_smul,zero_add]⟩)
  have ht : t ≠ 0 := fun hh => hx' (mem_span_singleton.mpr
    ⟨r,by rw [h,hh,zero_smul,add_zero]⟩)
  let R := G.domain x
  have hz : G.Z ∈ R := by
    apply (R.smul_mem_iff ht).mp
    have hh := G.belongs G.right.1.1 x
    change b k *ᵥ x ∈ R at hh
    rwa [h,mulVec_add,mulVec_smul,mulVec_smul,G.common_kill,smul_zero,zero_add] at hh
  have hu : G.track ∈ R := by
    have hh : G.shear *ᵥ x ∈ R := by
      rw [shear,sub_mulVec,smul_mulVec]
      exact sub_mem (G.belongs G.left.2.1.1 _) (smul_mem _ _ (G.belongs G.left.1.1 _))
    apply (R.smul_mem_iff hr).mp
    rwa [h,mulVec_add,mulVec_smul,mulVec_smul,G.shear_e,smul_zero,add_zero] at hh
  obtain ⟨d,hd⟩ := G.redirect
  have hd0 : d ≠ G.ratio := by
    intro he
    have hh : G.track ∈ F₃ ∙ G.Z := by rwa [track,shear,sub_mulVec,smul_mulVec,← he]
    obtain ⟨u,hu⟩ := mem_span_singleton.mp hh
    exact G.track_left (by rw [← hu,mulVec_smul,G.LZ,smul_zero])
  have hi : b i *ᵥ G.lightPt ∈ R := by
    apply (R.smul_mem_iff (sub_ne_zero.mpr hd0)).mp
    rw [sub_smul]
    have hh := sub_mem hu ((span_singleton_le_iff_mem _ _).mpr hz hd)
    rwa [track,shear,sub_mulVec,smul_mulVec,sub_sub_sub_cancel_left] at hh
  have hj : b j *ᵥ G.lightPt ∈ R := by
    rw [track,shear,sub_mulVec,smul_mulVec] at hu
    exact (sub_mem_iff_left _ (smul_mem _ _ hi)).mp hu
  have hw : G.W ∈ R := by
    apply (R.smul_mem_iff ht).mp
    have hh : b i *ᵥ x ∈ R := G.belongs G.left.1.1 x
    rw [h,mulVec_add,mulVec_smul,mulVec_smul] at hh
    simpa only [add_sub_cancel_left] using sub_mem hh (smul_mem _ r hi)
  exact G.combined _ hz hw hi hj

theorem arm_side : G.lightPt ∉ G.B := by
  intro he
  exact G.apart_axis.symm.2 (G.touching.le ⟨G.at_axis,he⟩)

theorem score (z : V F₃) :
    ∃ T : V F₃ →ₗ[F₃] V F₃, T (G.label m) = c m *ᵥ z ∧ ∀ u ∈ F₃ ∙ G.label k, T u = 0 := by
  have he : G.label m ∉ F₃ ∙ G.label k := fun h =>
    G.swap.labels (mem_span_singleton_trans (G.toPairGrid.ratio G.hm) h)
  obtain ⟨y,hy,hh⟩ := BasisCase.dual he
  let d := G.label m ⬝ᵥ y
  let Q : V F₃ →ₗ[F₃] V F₃ := (dy (d⁻¹ • (c m *ᵥ z)) y).mulVecLin
  refine ⟨Q,?_,?_⟩
  · rw [show Q = _ from rfl,mulVecLin_apply,dy_project,dotProduct_comm]
    exact smul_inv_smul₀ hh _
  intro u hu
  obtain ⟨r,rfl⟩ := mem_span_singleton.mp hu
  rw [map_smul,show Q = _ from rfl,mulVecLin_apply,dy_project,dotProduct_comm,hy,zero_smul,smul_zero]

theorem corrected (T : V F₃ →ₗ[F₃] V F₃) (hT : T (G.label m) = c m *ᵥ z) :
    c i *ᵥ z - T (G.label i) = G.ask *ᵥ z := by
  rw [ask,PairGrid.adjusted,sub_mulVec,smul_mulVec,← hT,← map_smul,
    (mem_span_singleton.mp (G.toPairGrid.ratio G.hm)).choose_spec]

theorem vanish_on_wing (T : V F₃ →ₗ[F₃] V F₃) (hT : T (G.label m) = c m *ᵥ z)
    (hx : x ⬝ᵥ G.lightPt = 0)
    (ho : o ∈ G.wing) (hv : v ∈ P) :
    (x ⬝ᵥ a o *ᵥ v) • (c o *ᵥ z - T (G.label o)) = 0 := by
  rcases G.duo G.hm G.hn G.line_ne ho with h|h
  · have hh : o = m := (G.fixed_at G.hm G.full_at_m).le (G.on_source ho.1.1.1 h.le)
    rw [hh,hT,sub_self,smul_zero]
  have hw : a o *ᵥ v ∈ G.source n := h.le (show _ ∈ G.source o from ⟨_,hv,rfl⟩)
  rw [G.generated G.hn.1.1] at hw
  obtain ⟨r,hr⟩ := mem_span_singleton.mp hw
  rw [← hr,dotProduct_smul,show x ⬝ᵥ G.lead n = 0 from hx,smul_zero,zero_smul]

theorem test (x z : V F₃) (T : V F₃ →ₗ[F₃] V F₃) (hv : v ∈ P) (Y : M F₃) :
    ∑ o ∈ s.toFinset, trace (b o * Y) • (x ⬝ᵥ a o *ᵥ v) •
      (c o *ᵥ z - T (G.label o)) = trace (dy z x * Y) • v := by
  have hh := congrArg (fun X => T (scan x X)) (G.sum_label G.hf hv Y)
  simp only [map_sum,map_smul,FiveLeaves.transit,scan_value,map_zero] at hh
  have he := G.sum_value hv (dy z x) Y
  simp only [dy_project,mulVec_smul] at he
  simp only [smul_sub,sum_sub_distrib,he,BasisCase.label,hh,sub_zero]

section

variable (R : GridPin a b c P s f k l i j e o u)
include R

theorem prepare :
    ∃ x : V F₃, x ⬝ᵥ G.lightPt = 0 ∧ x ⬝ᵥ R.lightPt = 0 ∧ x ⬝ᵥ e ≠ 0 := by
  let L : Lines F₃ := F₃ ∙ G.lightPt ⊔ F₃ ∙ R.lightPt
  have hh : e ∉ L := by
    intro he
    obtain ⟨v,hv,w,hw,hvw⟩ := Submodule.mem_sup.mp he
    obtain ⟨r,rfl⟩ := mem_span_singleton.mp hw
    have hu : r • R.lightPt ∈ G.A := by
      rw [eq_sub_of_add_eq' hvw]
      exact sub_mem G.eA ((span_singleton_le_iff_mem _ _).mpr G.at_axis hv)
    by_cases hr : r = 0
    · rw [hr,zero_smul,add_zero] at hvw
      exact G.apart_axis.2 ((show v ∈ F₃ ∙ G.lightPt from hv) |> fun hu => hvw ▸ hu)
    exact R.arm_side ((G.A.smul_mem_iff hr).mp hu)
  rw [← normal_normal L,normal_mem] at hh
  push Not at hh
  obtain ⟨x,hx,he⟩ := hh
  exact ⟨x,normal_mem.mp hx _ (mem_sup_left (mem_span_singleton_self _)),
    normal_mem.mp hx _ (mem_sup_right (mem_span_singleton_self _)),
    fun h => he ((dotProduct_comm _ _).trans h)⟩

omit R in
theorem write (v : V F₃) :
    ∃ r : F₃, ∃ w ∈ G.B, v = r • G.lightPt + w := by
  have he : F₃ ∙ G.lightPt ⊔ G.B = ⊤ := by
    have hh := finrank_lt_finrank_of_lt
      (show G.B < F₃ ∙ G.lightPt ⊔ G.B by
        exact lt_of_le_not_ge le_sup_right fun h =>
          G.arm_side (h (mem_sup_left (mem_span_singleton_self _))))
    rw [G.dimB] at hh
    exact Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _)
      (by rw [dimV];exact hh))
  obtain ⟨w,hw,u,hu,hw'⟩ := Submodule.mem_sup.mp
    (he.ge (show v ∈ (⊤ : Lines F₃) from mem_top))
  obtain ⟨r,hr⟩ := mem_span_singleton.mp hw
  exact ⟨r,u,hu,by rw [hr,hw']⟩

theorem shear_B (how : w ∈ G.B) : G.shear *ᵥ w = 0 := by
  obtain ⟨r,t,rfl⟩ := R.apart_axis.expand R.dimA R.at_axis R.eA how
  rw [mulVec_add,mulVec_smul,mulVec_smul,G.shear_e,shear,sub_mulVec,smul_mulVec,R.common_kill,
    R.reverse.common_kill,smul_zero,sub_zero,smul_zero,smul_zero,zero_add]

theorem outside (hw : w ∉ G.B) : G.track ∈ G.domain w := by
  obtain ⟨r,v,hv,h⟩ := G.write w
  have hr : r ≠ 0 := fun he => hw (by rw [h,he,zero_smul,zero_add];exact hv)
  have he : G.shear *ᵥ w ∈ G.domain w := by
    rw [shear,sub_mulVec,smul_mulVec]
    exact sub_mem (G.belongs G.left.2.1.1 _) (smul_mem _ _ (G.belongs G.left.1.1 _))
  apply (smul_mem_iff _ hr).mp
  change r • G.shear *ᵥ G.lightPt ∈ _
  conv at he => arg 2;rw [h,mulVec_add,mulVec_smul,G.shear_B R hv,add_zero]
  exact he

omit R in

theorem choose_y (z : V F₃) (hx : x ⬝ᵥ G.lightPt = 0) :
    ∃ Y : M F₃, G.selected i Y ∧ trace (dy z x * Y) = 0 := by
  obtain ⟨y,hy⟩ := dual_vector (G.wins G.hn)
  let Y := dy G.lightPt (y ᵥ* G.adjusted n G.hn)
  have he (t : I) : trace (b t * Y) = y ⬝ᵥ G.adjusted n G.hn *ᵥ b t *ᵥ G.lightPt := by
    unfold Y;rw [dy,mul_vecMulVec,trace_vecMulVec,dotProduct_comm,dotProduct_mulVec y]
  refine ⟨Y,⟨G.left.1.1,?_,?_⟩,?_⟩
  · rw [he,dotProduct_comm];exact hy ▸ one_ne_zero
  · intro t ht ht'
    rw [he,show G.adjusted n _ *ᵥ b t *ᵥ G.lightPt = 0 from G.loses G.hn ht ht',dotProduct_zero]
  unfold Y;unfold dy;rw [vecMulVec_mul_vecMulVec,hx,zero_smul,vecMulVec_zero,trace_zero]

omit R in
theorem vanishes_on_axis (X : M F₃) (hX : X ∈ G.host) (ht : X *ᵥ G.lightPt = 0) (t : I)
    (hto : t = i ∨ t = j) (Y : M F₃) (hY : G.selected t Y) : trace (X*Y) = 0 := by
  obtain ⟨F,hF⟩ := G.interpolate G.hf hX
  have hh := G.on_column hF G.hn.1.1 (G.point G.hn.1.1.1).1
  rw [show X *ᵥ G.lead n = 0 from ht,mulVec_zero] at hh
  have hl : G.label t ∈ F₃ ∙ G.label n := by
    rcases hto with rfl|rfl
    · exact G.toPairGrid.ratio G.hn
    exact G.transposed.ratio G.rev.hn
  have hu : G.lightPt ∈ G.source t :=
    hto.elim (fun h => h.symm ▸ G.at_axis) (fun h => h.symm ▸ (G.left.eq.ge G.at_axis))
  obtain ⟨r,hr⟩ := mem_span_singleton.mp hl
  apply (G.pin hY hu G.axis_ne hF ht).mpr
  rw [← hr,dy,vecMulVec_smul,map_smul,show F (vecMulVec G.lightPt (G.label n)) = 0 from hh,
    smul_zero]

theorem select (hx : x ⬝ᵥ G.lightPt = 0) (hy : x ⬝ᵥ R.lightPt = 0)
    (he : x ⬝ᵥ e ≠ 0) :
    ∃ Y : M F₃, trace (dy G.track x * Y) ≠ 0 ∧ ∀ t ∈ G.regular, trace (b t*Y) = 0 := by
  have hi : dy G.track x ∉ G.host := by
    intro hX
    have hh : dy G.track x ∈ hull b ∅ := by
      apply G.enforce hX
      intro t ht Y hY
      have hh := G.where_at.le ht.1
      rcases (show (t = i ∨ t = j) ∨ (t = k ∨ t = l) from by
          simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hh;tauto) with h|h
      · exact G.vanishes_on_axis _ hX (by rw [dy_project,hx,zero_smul]) _ h _ hY
      exact R.vanishes_on_axis _ hX (by rw [dy_project,hy,zero_smul]) _ h _ hY
    exact dy_ne (p := G.track) (q := x) (fun h => G.track_left (by rw [h,mulVec_zero]))
      (fun h => he (by rw [h,zero_dotProduct])) (by rw [show hull b ∅ = ⊥ by simp [hull],mem_bot] at hh;exact hh)
  obtain ⟨Y,hY,hY'⟩ := separator hi
  exact ⟨_,hY',mem_perp_hull.mp hY⟩

end

abbrev tiny (_G : GridPin a b c P s f i j k l e m n) := Side.face a P s (F₃ ∙ e)

theorem two_only : G.tiny.ncard ≤ 2 := by
  apply G.empty_two G.ez _ (Set.Subset.refl _)
  · intro t ht
    exact G.no_common (covers_linear (finrank_span_singleton G.ez) ht)
      ((G.same_face (finrank_span_singleton G.ez) ht).ge (mem_span_singleton_self e))
  exact G.independent.dim.ge.trans (finrank_mono (sup_le
    ((span_singleton_le_iff_mem _ _).mpr (G.belongs G.left.1.1 e))
    ((span_singleton_le_iff_mem _ _).mpr (G.belongs G.right.1.1 e))))

theorem match_rows (hx : x ⬝ᵥ G.lightPt = 0) (he : x ⬝ᵥ e ≠ 0) :
    ∃ v ∈ P, ∃ w ∈ P, v ≠ 0 ∧ x ⬝ᵥ a i *ᵥ v = 0 ∧ x ⬝ᵥ a j *ᵥ v = 0 ∧
      x ⬝ᵥ a i *ᵥ w ≠ 0 ∧ x ⬝ᵥ a j *ᵥ w ≠ 0 := by
  obtain ⟨v,hv,hv0,h1,h2⟩ := G.align_axis
  obtain ⟨w,hw,hw'⟩ := G.eA
  have hh (t) (ht : t ∈ F₃ ∙ G.lightPt) : x ⬝ᵥ t = 0 := by
    obtain ⟨r,rfl⟩ := mem_span_singleton.mp ht
    rw [dotProduct_smul,hx,smul_zero]
  have hi : x ⬝ᵥ a i *ᵥ w ≠ 0 := by change a i *ᵥ w = _ at hw';rwa [hw']
  refine ⟨v,hv,w,hw,hv0,hh _ h1,hh _ h2,hi,fun h => ?_⟩
  have ha : Apart F₃ v w := by
    refine ⟨hv0,fun h => hi ?_⟩
    obtain ⟨r,rfl⟩ := mem_span_singleton.mp h
    rw [mulVec_smul,dotProduct_smul,hh _ h1,smul_zero]
  obtain ⟨u,hu,hu'⟩ := G.rev.eA
  obtain ⟨r,t,rfl⟩ := ha.expand G.plane hv hw hu
  apply he
  have : x ⬝ᵥ a j *ᵥ (r • v + t • w) = 0 := by
    rw [mulVec_add,mulVec_smul,mulVec_smul,dotProduct_add,dotProduct_smul,
      dotProduct_smul,hh _ h2,h,smul_zero,smul_zero,zero_add]
  rwa [show a j *ᵥ _ = e from hu'] at this

abbrev part (G : GridPin a b c P s f i j k l e m n) (x : V F₃)
    (T : V F₃ →ₗ[F₃] V F₃) (t : I) (v : V F₃) :=
    (x ⬝ᵥ a t *ᵥ v) • (c t *ᵥ G.track - T (G.label t))

abbrev pair (G : GridPin a b c P s f i j k l e m n) (x : V F₃)
    (T : V F₃ →ₗ[F₃] V F₃) (v w : V F₃) (t : I) :=
    (G.part x T t v,G.part x T t w)

abbrev restricted (G : GridPin a b c P s f i j k l e m n) (x : V F₃)
    (T : V F₃ →ₗ[F₃] V F₃) (v w : V F₃) :=
    span F₃ (G.pair x T v w '' G.tiny)

theorem narrow (x v w : V F₃) (T : V F₃ →ₗ[F₃] V F₃) :
    finrank F₃ (G.restricted x T v w) ≤ 2 := by
  refine le_trans (finrank_span_le_card _ ) ?_
  rw [Set.toFinset_card,Set.fintypeCard_eq_ncard]
  exact (Set.ncard_image_le).trans G.two_only

theorem total (x : V F₃) (hv : v ∈ P) (hw : w ∈ P)
    (T : V F₃ →ₗ[F₃] V F₃) (Y : M F₃) :
    ∑ t ∈ s.toFinset, trace (b t * Y) • G.pair x T v w t =
      trace (dy G.track x * Y) • (v,w) := by
  apply Prod.ext
  · rw [Prod.fst_sum]
    exact G.test _ _ T hv Y
  rw [Prod.snd_sum]
  exact G.test _ _ T hw Y

variable (R : GridPin a b c P s f k l i j e o u)
include R

variable {T : V F₃ →ₗ[F₃] V F₃}

theorem clear_off (hx : x ⬝ᵥ G.lightPt = 0) (hy : x ⬝ᵥ R.lightPt = 0)
    (ht : T (G.label m) = c m *ᵥ G.track) (ht' : T (G.label o) = c o *ᵥ G.track)
    {t : I} (hm : t ∈ G.planePart) (he : t ∉ G.tiny) (hv : v ∈ P) :
    G.part x T t v = 0 := by
  by_cases hh : t ∈ labels c P s
  · rcases G.sides ⟨hm,hh⟩ with hu|hu
    · exact G.vanish_on_wing T ht hx hu hv
    exact R.vanish_on_wing T ht' hy hu hv
  have hh' : G.label t = 0 := not_not.mp fun ht => hh ((G.flag_live G.hf hm.1).mp ht)
  rw [part,hh',map_zero,sub_zero]
  by_cases hu : G.lead t ∈ F₃ ∙ R.lightPt
  · obtain ⟨d,hd⟩ := mem_span_singleton.mp hu
    obtain ⟨r,hr⟩ := G.read_lead hm hv
    rw [← hr,← hd,dotProduct_smul,dotProduct_smul,hy,smul_zero,smul_zero,zero_smul]
  have hu' : G.lead t ∉ F₃ ∙ e := fun h =>
    he (G.on_source hm.1 (by rw [G.generated hm];exact (span_singleton_le_iff_mem _ _).mpr h))
  have hs : G.track ∈ G.domain (G.lead t) := by
    by_cases hz : G.lead t ∈ G.B
    · exact (R.complete (G.lead t) hz hu hu').ge mem_top
    exact G.outside R hz
  rw [G.erases hm hh' (G.point hm.1).1 hs,smul_zero]

theorem receipt (hx : x ⬝ᵥ G.lightPt = 0) (hy : x ⬝ᵥ R.lightPt = 0)
    (ht : T (G.label m) = c m *ᵥ G.track) (ht' : T (G.label o) = c o *ᵥ G.track)
    (hv : v ∈ P) (hw : w ∈ P) (Y : M F₃) :
    trace (dy G.track x * Y) • (v,w) -
      ∑ t ∈ G.regular.toFinset, trace (b t*Y) • G.pair x T v w t ∈ G.restricted x T v w := by
  rw [← G.total x hv hw T Y]
  have hh : G.regular.toFinset ⊆ s.toFinset :=
    fun t h => Set.mem_toFinset.mpr (Set.mem_toFinset.mp h).1
  rw [← sum_sdiff_eq_sub hh]
  apply sum_mem
  intro t hh
  obtain ⟨hs,ho⟩ := mem_sdiff.mp hh
  apply smul_mem
  by_cases he : t ∈ G.tiny
  · exact subset_span ⟨_,he,rfl⟩
  have hm : t ∈ G.planePart := by_contra fun h =>
    ho (Set.mem_toFinset.mpr ⟨Set.mem_toFinset.mp hs,h⟩)
  rw [pair,G.clear_off R hx hy ht ht' hm he hv,G.clear_off R hx hy ht ht' hm he hw]
  exact zero_mem _

theorem member (hx : x ⬝ᵥ G.lightPt = 0) (hy : x ⬝ᵥ R.lightPt = 0)
    (ht : T (G.label m) = c m *ᵥ G.track) (ht' : T (G.label o) = c o *ᵥ G.track)
    (hv : v ∈ P) (hw : w ∈ P) {t : I} (hY : G.selected t Y) (hz : trace (dy G.track x*Y) = 0) :
    G.pair x T v w t ∈ G.restricted x T v w := by
  have hh := G.receipt R hx hy ht ht' hv hw Y
  rw [hz,zero_smul,zero_sub,sum_eq_single_of_mem t (Set.mem_toFinset.mpr hY.1)
    (fun n hn hn' => by rw [hY.2.2 n (Set.mem_toFinset.mp hn) hn',zero_smul])] at hh
  exact (smul_mem_iff _ hY.2.1).mp (neg_mem_iff.mp hh)

theorem impossible : False := by
  obtain ⟨x,hx,hy,he⟩ := G.prepare R
  obtain ⟨T,hT,hT'⟩ := G.score G.track
  obtain ⟨U,hU,hU'⟩ := R.score G.track
  let V' := T + U
  have ht : V' (G.label m) = c m *ᵥ G.track := by
    rw [show V' = _ from rfl,LinearMap.add_apply,hT,hU' _ G.hm.2,add_zero]
  have ht' : V' (G.label o) = c o *ᵥ G.track := by
    rw [show V' = _ from rfl,LinearMap.add_apply,hU,hT' _ R.hm.2,zero_add]
  obtain ⟨v,hv,w,hw,hv0,hi,hj,hi',hj'⟩ := G.match_rows hx he
  let L := G.restricted x V' v w
  have hz : (v,w) ∈ L := by
    obtain ⟨Y,hY,hY'⟩ := G.select R hx hy he
    have hh := G.receipt R hx hy ht ht' hv hw Y
    rw [sum_eq_zero (fun t h => by rw [hY' _ (Set.mem_toFinset.mp h),zero_smul]),sub_zero] at hh
    exact (smul_mem_iff _ hY).mp hh
  have hl : (0,G.ask *ᵥ G.track) ∈ L := by
    obtain ⟨Y,hY,hY'⟩ := G.choose_y G.track hx
    have hh := G.member R hx hy ht ht' hv hw hY hY'
    rw [pair,part,part,hi,zero_smul,G.corrected _ ht] at hh
    apply (L.smul_mem_iff hi').mp
    rw [Prod.smul_mk,smul_zero]
    exact hh
  have hr : (0,G.rev.ask *ᵥ G.track) ∈ L := by
    obtain ⟨Y,hY,hY'⟩ := G.rev.choose_y G.track hx
    have hh := G.member R hx hy ht ht' hv hw hY hY'
    rw [pair,part,part,hj,zero_smul,show c j *ᵥ G.track - V' (G.label j) =
      G.rev.ask *ᵥ G.track from G.rev.corrected _ ht] at hh
    apply (L.smul_mem_iff hj').mp
    rw [Prod.smul_mk,smul_zero]
    exact hh
  have ha : Apart F₃ ((0 : V F₃),G.ask *ᵥ G.track) ((0 : V F₃),G.rev.ask *ᵥ G.track) := by
    refine ⟨fun h => G.track_left (congrArg Prod.snd h),fun h => G.track_mutual.2 ?_⟩
    obtain ⟨u,hu⟩ := mem_span_singleton.mp h
    exact mem_span_singleton.mpr ⟨u,congrArg Prod.snd hu⟩
  obtain ⟨r,t,h⟩ := ha.expand (le_antisymm (G.narrow x v w V')
      (ha.dim.ge.trans (finrank_mono (sup_le ((span_singleton_le_iff_mem _ _).mpr hl)
        ((span_singleton_le_iff_mem _ _).mpr hr))))) hl hr hz
  exact hv0 (by simpa using congrArg Prod.fst h)

end GridPin

end

namespace BasisCase

variable (D : BasisCase a b c P s f)

theorem must_spare : D.spare.Nonempty := by
  obtain ⟨i,j,k,l,ht,hk,hl,hh,hn,he⟩ := D.blocks
  rcases hn with hr|hr
  · have hu := finrank_sup_add_finrank_inf_eq (D.source i) (D.source k)
    rw [D.source_dim ht.1.1,D.source_dim hk.1] at hu
    have hm : finrank F₃ (D.source i ⊔ D.source k : Lines F₃) ≤ 3 := by
      exact (Submodule.finrank_le _).trans dimV.le
    change finrank F₃ (D.source i ⊔ D.source k : Lines F₃) + finrank F₃ (D.source i ⊓ D.source k : Lines F₃) = 2+2 at hu
    obtain ⟨e,he',he0⟩ := nonzero_of_dim (A := D.source i ⊓ D.source k) (show 0 < finrank F₃ (D.source i ⊓ D.source k : Lines F₃) from by omega)
    have G : PairGrid a b c P s f i j k l e := ⟨D,ht,hr,hl,hh,he,he'.1,he'.2,he0⟩
    obtain ⟨m,hm,n,hn,h₁,h₂⟩ := G.split
    obtain ⟨o,ho,u,hu,h₃,h₄⟩ := G.swap.split
    exact (GridPin.impossible (show GridPin a b c P s f i j k l e m n from ⟨G,hm,hn,h₁,h₂⟩)
      (show GridPin a b c P s f k l i j e o u from ⟨G.swap,ho,hu,h₃,h₄⟩)).elim
  exact ⟨_,hr⟩

end BasisCase

end

section

variable {K I : Type} [Field K] [Fintype I]
    {x y z w u v : I → K} {i j k l r : I}
variable {a b c : I → M K}
    {P Q L : Lines K}  {p q r x y z : V K} {s t u : Set I}

open Side

variable {a b c : I → M F₃} {P Q L : Lines F₃}
    {f x y z v w : V F₃} {m n o : I}
variable {e p q r : V F₃}

/-- Two equal and one independent label plus one spare. -/
structure SpareGrid (a b c : I → M F₃) (P : Lines F₃) (s : Set I) (f : V F₃)
    (i j k l : I) (e : V F₃) : Prop extends BasisCase a b c P s f where
  left : toBasisCase.twins i j
  right : k ∈ toBasisCase.toFiveLeaves.ridge
  zero : l ∈ toBasisCase.toFiveLeaves.spare
  labels : toBasisCase.label k ∉ F₃ ∙ toBasisCase.label i
  sep : toBasisCase.toFiveLeaves.source i ≠ toBasisCase.toFiveLeaves.source k
  where_at : toBasisCase.toFiveLeaves.regular = {i,j,k,l}
  eA : e ∈ toBasisCase.toFiveLeaves.source i
  eS : e ∈ toBasisCase.toFiveLeaves.source l
  ez : e ≠ 0

namespace SpareGrid

variable (G : SpareGrid a b c P s f i j k l e)
include G

abbrev A (G : SpareGrid a b c P s f i j k l e) := G.source i
abbrev B (G : SpareGrid a b c P s f i j k l e) := G.source k
abbrev S (G : SpareGrid a b c P s f i j k l e) := G.source l
abbrev W (_ : SpareGrid a b c P s f i j k l e) := b i *ᵥ e
abbrev Z (_ : SpareGrid a b c P s f i j k l e) := b l *ᵥ e

theorem dimA : finrank F₃ G.A = 2 := G.source_dim G.left.1.1
theorem dimB : finrank F₃ G.B = 2 := G.source_dim G.right.1
theorem dimS : finrank F₃ G.S = 2 := G.source_dim G.zero.1

theorem flip : SpareGrid a b c P s f j i k l e :=
  ⟨G.toBasisCase,G.left.flip,G.right,G.zero,fun h => G.labels (mem_span_singleton_trans h G.left.2.2.2),
    fun h => G.sep (G.left.eq.symm.trans h),by rw [G.where_at];ext;simp;tauto,
    G.left.eq.ge G.eA,G.eS,G.ez⟩

theorem neik : i ≠ k := fun h => G.sep (congrArg G.source h)
theorem neil : i ≠ l := G.ridge_ne G.zero G.left.1
theorem nekl : k ≠ l := G.ridge_ne G.zero G.right

theorem W0 : G.W ≠ 0 := G.tall_of_twins G.left e G.eA G.ez
theorem Z0 : G.Z ≠ 0 := G.spare_tall G.zero _ G.eS G.ez

theorem along_W (ho : o ∈ G.ridge) (hx : x ∈ G.S) : b o *ᵥ x ∈ F₃ ∙ G.W :=
  Twin.line_of_mem (G.target_small G.zero) (G.other_spare G.zero G.left.1.1 G.neil G.eS)
    G.W0 (G.other_spare G.zero ho.1 (G.ridge_ne G.zero ho) hx)

theorem along_Z (ho : o ∈ G.regular) (hoi : o ≠ i) (hoj : o ≠ j) (hx : x ∈ G.A) :
    b o *ᵥ x ∈ F₃ ∙ G.Z := by
  obtain ⟨L,hL,h⟩ := G.sparse_other G.left
  exact Twin.line_of_mem hL (h _ G.zero.1 G.neil.symm G.flip.neil.symm e G.eA) G.Z0
    (h _ ho hoi hoj _ hx)

theorem independent : Apart F₃ G.W G.Z :=
  ⟨G.W0,fun h => G.chosen G.zero _ G.eS G.ez
    ((span_singleton_le_iff_mem _ _).mpr (G.other_spare G.zero G.left.1.1 G.neil G.eS) h)⟩

theorem crossing : b k *ᵥ e = 0 := by
  by_contra hn
  exact G.independent.2 (mem_span_singleton_trans
    (Twin.other_eq hn (G.along_Z G.right.1 G.neik.symm G.flip.neik.symm G.eA))
    (G.along_W G.right G.eS))

abbrev Lmark (G : SpareGrid a b c P s f i j k l e) :=
    {m ∈ G.painted | G.label m ∉ F₃ ∙ G.label k}

abbrev Rmark (G : SpareGrid a b c P s f i j k l e) :=
    {m ∈ G.painted | G.label m ∈ F₃ ∙ G.label k}

theorem alt : G.label i ∉ F₃ ∙ G.label k := fun he =>
  G.labels (Twin.other_eq (G.label_live G.left.1) he)

theorem left_of (hm : m ∈ G.Lmark) : G.source m ≤ G.A :=
  G.side G.right G.left.1 G.alt hm.1.1.1 hm.2

theorem right_of (hm : m ∈ G.Rmark) : G.source m ≤ G.B := G.share G.right hm.1.2 hm.2

theorem tag_split (hm : m ∈ s) : ∃ t u : F₃, G.label m = t • G.label i + u • G.label k :=
  (show Apart F₃ (G.label i) (G.label k) from ⟨G.label_live G.left.1,G.labels⟩).expand
    (G.full_flag G.hf) (G.high G.left.1.1.1) (G.high G.right.1.1) (G.high hm)

theorem print (hm : m ∈ G.planePart) (hx : x ∈ G.source m) {F : M F₃ →ₗ[F₃] V F₃}
    (hF : G.Aligned f X F) (hz : X *ᵥ x = 0)
    {r t : F₃} (ht : G.label m = r • G.label i + t • G.label k) :
    r • F (dy x (G.label i)) + t • F (dy x (G.label k)) = 0 := by
  have hh := G.on_column hF hm hx
  rw [hz,mulVec_zero,ht,dy,vecMulVec_add,vecMulVec_smul,vecMulVec_smul,map_add,
    map_smul,map_smul] at hh
  exact hh

theorem leaves_left (hm : m ∈ G.Lmark) (hx : x ∈ G.source m) (hx0 : x ≠ 0)
    {F : M F₃ →ₗ[F₃] V F₃} (hF : G.Aligned f X F) (hz : X *ᵥ x = 0)
    (he : ∀ Y, G.selected k Y → trace (X*Y) = 0) : F (dy x (G.label i)) = 0 := by
  obtain ⟨r,t,ht⟩ := G.tag_split hm.1.1.1
  have hr : r ≠ 0 := fun h => hm.2 (mem_span_singleton.mpr ⟨t,by rw [ht,h,zero_smul,zero_add]⟩)
  have hh := G.print hm.1.1 hx hF hz ht
  have hh' : t • F (dy x (G.label k)) = 0 := by
    by_cases h : G.label m ∈ F₃ ∙ G.label i
    · have h' : t = 0 := by
        by_contra hn
        apply G.labels
        apply ((F₃ ∙ G.label i).smul_mem_iff hn).mp
        rw [eq_sub_of_add_eq' ht.symm]
        exact sub_mem h (smul_mem _ _ (mem_span_singleton_self _))
      rw [h',zero_smul]
    obtain ⟨Y,hY⟩ := G.pivot G.right.1
    have hu := G.side G.left.1 G.right G.labels hm.1.1.1 h hx
    rw [(G.pin hY hu hx0 hF hz).mp (he _ hY),smul_zero]
  rw [hh',add_zero] at hh
  exact (smul_eq_zero_iff_right hr).mp hh

end SpareGrid

end

section

variable {K I : Type} [Field K] [Fintype I] {A Z B C N : Space K I}
    {x y z w u v : I → K} {i j k l r : I}
variable {a b c : I → M K} {X Y Z : M K}
    {P Q L : Lines K} {S T : Family K} {p q r x y z : V K} {s t u : Set I}

open Side

section

variable {a b c : I → M F₃} {P Q L : Lines F₃} {X Y Z : M F₃}
    {f x y z v w : V F₃} {m n o : I}
variable {e p q r : V F₃}

namespace SpareGrid

variable (G : SpareGrid a b c P s f i j k l e)
include G

theorem left_null (hm : m ∈ G.Lmark) (hx : x ∈ G.source m) (hx0 : x ≠ 0)
    {r t : F₃} (he : b i *ᵥ x = r • (b j *ᵥ x) + t • (b l *ᵥ x)) : False := by
  let X := b i - (r • b j + t • b l)
  have hz : X *ᵥ x = 0 := by rw [sub_mulVec,add_mulVec,smul_mulVec,smul_mulVec,he,sub_self]
  obtain ⟨F,hF⟩ := G.interpolate G.hf (show X ∈ G.host from sub_mem
    (mem_hull b G.left.1.1) (add_mem (smul_mem _ _ (mem_hull b G.left.2.1.1))
      (smul_mem _ _ (mem_hull b G.zero.1))))
  have hh : F (dy x (G.label i)) = 0 := by
    refine G.leaves_left hm hx hx0 hF hz fun Y hY => ?_
    rw [sub_mul,add_mul,smul_mul_assoc,smul_mul_assoc,trace_sub,trace_add,trace_smul,trace_smul,
      hY.2.2 _ G.left.1.1 G.neik,hY.2.2 _ G.left.2.1.1 G.flip.neik,
      hY.2.2 _ G.zero.1 G.nekl.symm,smul_zero,smul_zero,zero_add,sub_zero]
  obtain ⟨Y,hY⟩ := G.pivot G.left.1.1
  have ht := (G.pin hY (G.left_of hm hx) hx0 hF hz).mpr hh
  rw [sub_mul,add_mul,smul_mul_assoc,smul_mul_assoc,trace_sub,trace_add,trace_smul,trace_smul,
      hY.2.2 _ G.left.2.1.1 G.left.2.2.1.symm,
      hY.2.2 _ G.zero.1 G.neil.symm,smul_zero,smul_zero,zero_add,sub_zero] at ht
  exact hY.2.1 ht

theorem apart (hm : m ∈ G.Lmark) (hx : x ∈ G.source m) (hx0 : x ≠ 0) :
    Apart F₃ (b i *ᵥ x) (b j *ᵥ x) := by
  refine ⟨G.tall_of_twins G.left _ (G.left_of hm hx) hx0,fun h => ?_⟩
  obtain ⟨r,hr⟩ := mem_span_singleton.mp h
  exact G.flip.left_null hm hx hx0 (r := r) (t := 0) (by rw [hr,zero_smul,add_zero])

theorem off (hm : m ∈ G.Lmark) : e ∉ G.source m := fun h =>
  (G.apart hm h G.ez).2 (G.along_W G.left.2.1 G.eS)

theorem left_clear (hm : m ∈ G.Lmark) (hx : x ∈ G.source m) (hx0 : x ≠ 0)
    (hz : b l *ᵥ x ≠ 0) :
    b l *ᵥ x ∉ (F₃ ∙ (b i *ᵥ x)) ⊔ (F₃ ∙ (b j *ᵥ x) : Lines F₃) := by
  intro h
  obtain ⟨r,t,he⟩ := (G.apart hm hx hx0).expand (G.apart hm hx hx0).dim
    (mem_sup_left (mem_span_singleton_self _)) (mem_sup_right (mem_span_singleton_self _)) h
  by_cases ht : t = 0
  · have hr : r ≠ 0 := fun h => hz (by rw [he,h,ht,zero_smul,zero_smul,zero_add])
    exact G.left_null hm hx hx0 (r := 0) (t := r⁻¹) (by rw [he,ht,zero_smul,add_zero,
      inv_smul_smul₀ hr,zero_add])
  exact G.flip.left_null hm hx hx0 (r := -(t⁻¹*r)) (t := t⁻¹)
    (by rw [neg_smul,mul_smul,he,smul_add,inv_smul_smul₀ ht,neg_add_cancel_left])

theorem full_left (hm : m ∈ G.Lmark) (hx : x ∈ G.source m) (hx0 : x ≠ 0)
    (hz : b l *ᵥ x ≠ 0) : G.domain x = ⊤ := by
  have hh := G.left_clear hm hx hx0 hz
  have hl := sup_le
    ((span_singleton_le_iff_mem _ _).mpr (G.belongs G.left.1.1 x))
    ((span_singleton_le_iff_mem _ _).mpr (G.belongs G.left.2.1.1 x))
  have hu := finrank_lt_finrank_of_lt (lt_of_le_not_ge hl fun h => hh (h (G.belongs G.zero.1 x)))
  rw [(G.apart hm hx hx0).dim] at hu
  exact Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) (by rw [dimV];exact hu))

theorem pure_left (hm : m ∈ G.planePart) (hx : x ∈ G.source m) (ha : x ∈ G.A)
    (hx0 : x ≠ 0) (hz : b l *ᵥ x ≠ 0) : G.label m ∈ F₃ ∙ G.label i := by
  by_contra hn
  have hb := G.side G.left.1 G.right G.labels hm.1 hn hx
  obtain ⟨r,hr⟩ := mem_span_singleton.mp (mem_span_singleton_trans
    (G.along_Z G.right.1 G.neik.symm G.flip.neik.symm ha) (Twin.other_eq hz
      (G.along_Z G.zero.1 G.neil.symm G.flip.neil.symm ha)))
  let X := b k - r • b l
  have he : X *ᵥ x = 0 := by rw [sub_mulVec,smul_mulVec,hr,sub_self]
  obtain ⟨F,hF⟩ := G.interpolate G.hf (show X ∈ G.host from sub_mem
    (mem_hull b G.right.1) (smul_mem _ _ (mem_hull b G.zero.1)))
  obtain ⟨u,t,ht⟩ := G.tag_split hm.1
  obtain ⟨Y,hY⟩ := G.pivot G.left.1.1
  have hh := G.print hm hx hF he ht
  have hu := (G.pin hY ha hx0 hF he).mp (by rw [sub_mul,smul_mul_assoc,trace_sub,trace_smul,
    hY.2.2 _ G.right.1 G.neik.symm,hY.2.2 _ G.zero.1 G.neil.symm,smul_zero,sub_zero])
  have ht0 : t ≠ 0 := fun h => hn (mem_span_singleton.mpr ⟨u,by rw [ht,h,zero_smul,add_zero]⟩)
  rw [hu,smul_zero,zero_add,smul_eq_zero_iff_right ht0] at hh
  obtain ⟨Z,hZ⟩ := G.pivot G.right.1
  have hh' := (G.pin hZ hb hx0 hF he).mpr hh
  rw [sub_mul,smul_mul_assoc,trace_sub,trace_smul,hZ.2.2 _ G.zero.1 G.nekl.symm,
    smul_zero,sub_zero] at hh'
  exact hZ.2.1 hh'

theorem solo (hm : m ∈ G.painted) (hx : x ∈ G.source m) (hd : G.domain x = ⊤)
    (he : ∀ o ∈ G.planePart, x ∈ G.source o → G.label o ∈ F₃ ∙ G.label m) :
    Side.face a P s (G.source m) = {m} := by
  let t := Side.face a P s (G.source m)
  have hl : hull c t ≤ F₃ ∙ (c m) := by
    refine hull_le.mpr fun n hn => ?_
    have hh := G.same_face (G.one_source hm.1) hn
    have ht := covers_linear (G.one_source hm.1) hn
    obtain ⟨r,hr⟩ := mem_span_singleton.mp (he n ht (hh.ge hx))
    exact mem_span_singleton.mpr ⟨r,(G.exact_flag ht hm.1 (hh.ge hx) hx hd hr.symm).symm⟩
  have hh : t.ncard ≤ 1 := (G.full (G.one_source hm.1) (Set.Subset.refl _)).trans
    ((finrank_mono hl).trans (Twin.one _ _))
  exact (Set.eq_of_subset_of_ncard_le (Set.singleton_subset_iff.mpr (G.on_source hm.1.1
    le_rfl)) (by rw [Set.ncard_singleton];exact hh)).symm

abbrev one (G : SpareGrid a b c P s f i j k l e) (m : I) := Side.face a P s (G.source m) = {m}

abbrev power (G : SpareGrid a b c P s f i j k l e) (m : I) :=
    m ∈ G.Lmark ∧ b l *ᵥ G.lead m ≠ 0

theorem pure (hm : G.power m) : G.label i ∈ F₃ ∙ G.label m :=
  Twin.other_eq ((G.flag_live G.hf hm.1.1.1.1).mpr hm.1.1.2)
    (G.pure_left hm.1.1.1 (G.point hm.1.1.1.1).1 (G.left_of hm.1 (G.point hm.1.1.1.1).1)
      (G.point hm.1.1.1.1).2 hm.2)

theorem power_one (hm : G.power m) : G.one m := by
  have hh := G.point hm.1.1.1.1
  refine G.solo hm.1.1 hh.1 (G.full_left hm.1 hh.1 hh.2 hm.2) (fun n hn he => ?_)
  exact mem_span_singleton_trans (G.pure_left hn he (G.left_of hm.1 hh.1) hh.2 hm.2) (G.pure hm)

abbrev isolated (G : SpareGrid a b c P s f i j k l e) (m : I) (T : Dual F₃ (M F₃)) :=
  T (G.joint f m) ≠ 0 ∧ ∀ n ∈ G.planePart, n ≠ m → T (G.joint f n) = 0

theorem isolate_one (hm : m ∈ G.painted) (hs : G.one m) :
    ∃ T : Dual F₃ (M F₃), G.isolated m T := by
  have hh : G.source m ∉ G.rays (G.planePart \ {m}) := by
    rintro h
    obtain ⟨n,hn,he⟩ := h
    exact hn.2 (hs.le (G.on_source hn.1.1 he.le))
  obtain ⟨X,hX,hX'⟩ := separator (G.distinct G.hf hm Set.sdiff_subset hh)
  refine ⟨pairing X,?_,fun n hn he => ?_⟩
  · change trace (X * _) ≠ 0
    rwa [trace_mul_comm]
  change trace (X * _) = 0
  rw [trace_mul_comm]
  exact mem_perp_hull.mp hX _ ⟨hn,he⟩

theorem one_kernel (hm : m ∈ G.planePart) : ∃ v ∈ P, v ≠ 0 ∧ a m *ᵥ v = 0 := by
  have hh := dim_map (a m).mulVecLin P
  rw [G.plane,show finrank F₃ (P.map (a m).mulVecLin) = 1 from G.one_source hm] at hh
  change 1 + finrank F₃ (P ⊓ (a m).mulVecLin.ker : Lines F₃) = 2 at hh
  obtain ⟨v,hv,hv0⟩ := nonzero_of_dim (A := P ⊓ (a m).mulVecLin.ker) (by omega)
  exact ⟨v,hv.1,hv0,hv.2⟩

theorem passes {T : Dual F₃ (M F₃)} (ht : G.isolated m T) (hv : v ∈ P)
    (hz : a m *ᵥ v = 0) : T (dy (a i *ᵥ v) (G.label i)) = 0 := by
  obtain ⟨Y,hy,hy'⟩ := G.clear G.left.1.1
  have hh := congrArg T (G.sum_label G.hf hv Y)
  rw [map_sum,map_zero,sum_eq_single_of_mem i (Set.mem_toFinset.mpr G.left.1.1.1) _,
    map_smul,smul_eq_zero_iff_right hy] at hh
  · exact hh
  intro o ho hoi
  have he := Set.mem_toFinset.mp ho
  by_cases hu : o ∈ G.planePart
  · rw [map_smul]
    by_cases h : o = m
    · rw [h,FiveLeaves.transit,hz,dy,zero_vecMulVec,map_zero,smul_zero]
    obtain ⟨r,hr⟩ := G.read_lead hu hv
    rw [FiveLeaves.transit,← hr,dy,smul_vecMulVec,map_smul,
      show T (vecMulVec (G.lead o) (G.flag f o)) = 0 from ht.2 _ hu h,smul_zero,smul_zero]
  rw [hy' _ ⟨he,hu⟩ hoi,zero_smul,map_zero]

theorem difference :
    ∃ (C : M F₃) (r : F₃), (∀ v ∈ P, C *ᵥ b i *ᵥ a i *ᵥ v = v) ∧
      (∀ v ∈ P, C *ᵥ b j *ᵥ a j *ᵥ v = r • v) ∧ C *ᵥ G.Z = 0 := by
  obtain ⟨C,r,hi,hj,he⟩ := G.kernel_difference G.left
  exact ⟨C,r,hi,hj,he _ G.zero.1 G.neil.symm G.flip.neil.symm _ G.eA⟩

theorem left_live (hv : v ∈ P) (hv0 : v ≠ 0) : a i *ᵥ v ≠ 0 := by
  obtain ⟨C,d,hi,_,_⟩ := G.difference
  intro h
  have hh := hi _ hv
  rw [h,mulVec_zero,mulVec_zero] at hh
  exact hv0 hh.symm

theorem heavy_free (hm : G.power m) (hv : v ∈ P) (hv0 : v ≠ 0)
    (hi : a i *ᵥ v ∈ F₃ ∙ G.lead m) (hj : a j *ᵥ v ∈ F₃ ∙ G.lead m) : False := by
  obtain ⟨r,hr⟩ := mem_span_singleton.mp (Twin.other_eq (G.left_live hv hv0) hi)
  obtain ⟨t,ht⟩ := mem_span_singleton.mp (Twin.other_eq (G.flip.left_live hv hv0) hj)
  obtain ⟨C,d,hu,hw,hz⟩ := G.difference
  have hh := G.point hm.1.1.1.1
  have hd := G.full_left hm.1 hh.1 hh.2 hm.2
  have hs : P ≤ F₃ ∙ v := by
    intro w hw'
    obtain ⟨X,hX,hx⟩ := hd.ge (show b i *ᵥ a i *ᵥ w ∈ (⊤ : Lines F₃) from mem_top)
    rw [← hu _ hw',← hx]
    clear hx
    induction hX using span_induction with
    | mem _ hX =>
      obtain ⟨o,ho,rfl⟩ := hX
      change C *ᵥ b o *ᵥ G.lead m ∈ _
      by_cases hoi : o = i
      · rw [hoi,← hr,mulVec_smul,mulVec_smul,hu _ hv]
        exact smul_mem _ _ (mem_span_singleton_self _)
      by_cases hoj : o = j
      · rw [hoj,← ht,mulVec_smul,mulVec_smul,hw _ hv]
        exact smul_mem _ _ (smul_mem _ _ (mem_span_singleton_self _))
      obtain ⟨u,h⟩ := mem_span_singleton.mp (G.along_Z ho hoi hoj (G.left_of hm.1 hh.1))
      rw [← h,mulVec_smul,hz,smul_zero]
      exact zero_mem _
    | zero => rw [map_zero,mulVec_zero];exact zero_mem _
    | add _ _ _ _ h1 h2 => rw [map_add,mulVec_add];exact add_mem h1 h2
    | smul _ _ _ h1 => rw [map_smul,mulVec_smul];exact smul_mem _ _ h1
  have hh := (finrank_mono hs).trans (Twin.one _ _)
  rw [G.plane] at hh;omega

theorem shift {T : Dual F₃ (M F₃)} (ht : G.isolated m T) (hn : G.power n)
    (hne : n ≠ m) (hv : v ∈ P) (_hv0 : v ≠ 0) (hz : a m *ᵥ v = 0)
    (hi : a i *ᵥ v ∉ F₃ ∙ G.lead n) (hx : x ∈ G.A) : T (dy x (G.label i)) = 0 := by
  have hh : Apart F₃ (G.lead n) (a i *ᵥ v) := ⟨(G.point hn.1.1.1.1).2,hi⟩
  obtain ⟨r,t,he⟩ := hh.expand G.dimA (G.left_of hn.1 (G.point hn.1.1.1.1).1) ⟨_,hv,rfl⟩ hx
  obtain ⟨d,hd⟩ := mem_span_singleton.mp (G.pure hn)
  rw [he,dy,add_vecMulVec,smul_vecMulVec,smul_vecMulVec,map_add,map_smul,map_smul,
    show T (vecMulVec (a i *ᵥ v) (G.label i)) = 0 from G.passes ht hv hz,smul_zero,add_zero,
    ← hd,vecMulVec_smul,map_smul,show T (vecMulVec (G.lead n) (G.label n)) = 0
      from ht.2 _ hn.1.1.1 hne,smul_zero,smul_zero]

theorem dual_zero {T : Dual F₃ (M F₃)} (ht : G.isolated m T) (hm : m ∈ G.planePart)
    (hn : G.power n) (hne : n ≠ m) (hx : x ∈ G.A) : T (dy x (G.label i)) = 0 := by
  obtain ⟨v,hv,hv0,hz⟩ := G.one_kernel hm
  by_cases hi : a i *ᵥ v ∈ F₃ ∙ G.lead n
  · have hj : a j *ᵥ v ∉ F₃ ∙ G.lead n := G.heavy_free hn hv hv0 hi
    have hu := G.flip.shift ht hn hne hv hv0 hz hj (G.left.eq.ge hx)
    obtain ⟨r,hr⟩ := mem_span_singleton.mp G.left.flip.2.2.2
    rw [← hr,dy,vecMulVec_smul,map_smul,show T (vecMulVec x (G.label j)) = 0 from hu,smul_zero]
  exact G.shift ht hn hne hv hv0 hz hi hx

theorem unique (hm : G.power m) (hn : G.power n) : n = m := by
  by_contra he
  obtain ⟨T,ht⟩ := G.isolate_one hm.1.1 (G.power_one hm)
  have hh := G.point hm.1.1.1.1
  obtain ⟨r,hr⟩ := mem_span_singleton.mp (G.pure_left hm.1.1.1 hh.1
    (G.left_of hm.1 hh.1) hh.2 hm.2)
  apply ht.1
  change T (dy (G.lead m) (G.label m)) = 0
  rw [← hr,dy,vecMulVec_smul,map_smul,
    show T (vecMulVec _ _) = 0 from G.dual_zero ht hm.1.1.1 hn he (G.left_of hm.1 hh.1),smul_zero]

theorem left_span {R : Lines F₃} (h : ∀ i ∈ G.Lmark, G.lead i ∈ R) : G.A ≤ R := by
  obtain ⟨y,hy,he⟩ := BasisCase.dual G.alt
  have hs := G.slice_in G.left.1.1.1 he
  refine hs.trans ?_
  rw [BasisCase.slice,Submodule.map_le_iff_le_comap,hull_le]
  intro m hm
  change G.joint f m *ᵥ y ∈ R
  rw [FiveLeaves.joint,dy_project]
  by_cases hz : G.label m ⬝ᵥ y = 0
  · rw [show G.flag f m ⬝ᵥ y = 0 from hz,zero_smul];exact zero_mem _
  have ht : m ∈ G.painted := ⟨hm,(G.flag_live G.hf hm.1).mp
    (fun hh => hz (by rw [BasisCase.label,hh,zero_dotProduct]))⟩
  apply smul_mem
  refine h _ ⟨ht,fun ht => ?_⟩
  obtain ⟨r,hr⟩ := mem_span_singleton.mp ht
  exact hz (by rw [← hr,smul_dotProduct,hy,smul_zero])

theorem choose_pair :
    ∃ m n, G.power m ∧ n ∈ G.Lmark ∧ b l *ᵥ G.lead n = 0 := by
  obtain ⟨m,hm⟩ : ∃ m, G.power m := by
    by_contra! h
    exact G.Z0 (G.left_span (R := (b l).mulVecLin.ker) (fun n hn =>
      by_contra fun hh => h _ ⟨hn,hh⟩) G.eA)
  by_contra! h
  have ht := G.left_span (R := G.source m) fun n hn => by
    rw [G.unique hm ⟨hn,h m n hm hn⟩]
    exact (G.point hm.1.1.1.1).1
  exact G.off hm.1 (ht G.eA)

theorem line_in (hn : n ∈ G.Lmark) (hl : b l *ᵥ G.lead n = 0)
    (hx : x ∈ G.A) (hz : b l *ᵥ x = 0) : x ∈ F₃ ∙ G.lead n := by
  by_contra hh
  have ha : Apart F₃ (G.lead n) x := ⟨(G.point hn.1.1.1).2,hh⟩
  obtain ⟨r,t,he⟩ := ha.expand G.dimA (G.left_of hn (G.point hn.1.1.1).1) hx G.eA
  exact G.Z0 (by rw [SpareGrid.Z,he,mulVec_add,mulVec_smul,mulVec_smul,hz,hl,
    smul_zero,smul_zero,zero_add])

theorem linked (hm : G.power m) (hn : n ∈ G.Lmark) (hl : b l *ᵥ G.lead n = 0)
    (hv : v ∈ P) (hV : a m *ᵥ v = 0) : a i *ᵥ v ∈ F₃ ∙ G.lead n := by
  obtain ⟨Y,hy,hy'⟩ := G.clear G.left.1.1
  obtain ⟨y,hy0,hye⟩ := BasisCase.dual G.alt
  have h := congrArg (BasisCase.pick y) (G.sum_label G.hf hv Y)
  rw [map_sum,map_zero] at h
  have hh (o) (ho : o ∈ s) (hoi : o ≠ i) :
      BasisCase.pick y (trace (b o * Y) • G.transit f o v) ∈ F₃ ∙ G.lead n := by
    rw [map_smul]
    by_cases hw : o ∈ G.planePart
    · apply smul_mem
      change dy (a o *ᵥ v) (G.label o) *ᵥ y ∈ _
      rw [dy_project]
      by_cases hz : G.label o ⬝ᵥ y = 0
      · rw [hz,zero_smul];exact zero_mem _
      have hu : o ∈ G.Lmark := by
        refine ⟨⟨hw,(G.flag_live G.hf ho).mp
          (fun h => hz (by rw [BasisCase.label,h,zero_dotProduct]))⟩,fun h => ?_⟩
        obtain ⟨r,hr⟩ := mem_span_singleton.mp h
        exact hz (by rw [← hr,smul_dotProduct,hy0,smul_zero])
      apply smul_mem
      by_cases h : b l *ᵥ G.lead o = 0
      · obtain ⟨r,hr⟩ := G.read_lead hw hv
        rw [← hr]
        exact smul_mem _ _ (G.line_in hn hl (G.left_of hu (G.point ho).1) h)
      rw [G.unique hm ⟨hu,h⟩,hV];exact zero_mem _
    rw [hy' o ⟨ho,hw⟩ hoi,zero_smul];exact zero_mem _
  rw [← add_sum_erase _ _ (Set.mem_toFinset.mpr G.left.1.1.1)] at h
  apply ((F₃ ∙ G.lead n).smul_mem_iff hye).mp
  apply ((F₃ ∙ G.lead n).smul_mem_iff hy).mp
  rw [← dy_project,← show BasisCase.pick y (G.transit f i v) = dy (a i *ᵥ v) (G.label i) *ᵥ y from rfl,← map_smul,
    eq_neg_of_add_eq_zero_left h]
  exact neg_mem (sum_mem fun o ho =>
    hh o (Set.mem_toFinset.mp (mem_erase.mp ho).2) (mem_erase.mp ho).1)

end SpareGrid

structure SparePin (a b c : I → M F₃) (P : Lines F₃) (s : Set I) (f : V F₃)
    (i j k l : I) (e : V F₃) (m n : I) : Prop extends SpareGrid a b c P s f i j k l e where
  hm : toSpareGrid.power m
  hn : n ∈ toSpareGrid.Lmark
  light : b l *ᵥ toSpareGrid.toBasisCase.toFiveLeaves.lead n = 0

variable {t' : I}

namespace SparePin

variable (G : SparePin a b c P s f i j k l e m n)
include G

abbrev pt (G : SparePin a b c P s f i j k l e m n) := G.lead n
abbrev ht (G : SparePin a b c P s f i j k l e m n) := G.lead m
abbrev base (G : SparePin a b c P s f i j k l e m n) : Lines F₃ :=
  (F₃ ∙ (b i *ᵥ G.pt)) ⊔ (F₃ ∙ (b j *ᵥ G.pt))

theorem ptA : G.pt ∈ G.A := G.left_of G.hn (G.point G.hn.1.1.1).1
theorem htA : G.ht ∈ G.A := G.left_of G.hm.1 (G.point G.hm.1.1.1.1).1
theorem pt0 : G.pt ≠ 0 := (G.point G.hn.1.1.1).2
theorem full_ht : G.domain G.ht = ⊤ :=
  G.full_left G.hm.1 (G.point G.hm.1.1.1.1).1 (G.point G.hm.1.1.1.1).2 G.hm.2
theorem ptS : G.pt ∉ G.S := fun h => G.spare_tall G.zero _ h G.pt0 G.light
theorem point_apart : Apart F₃ G.pt e := ⟨G.pt0,fun h => G.off G.hn ((G.generated G.hn.1.1).ge h)⟩
theorem base_apart : Apart F₃ (b i *ᵥ G.pt) (b j *ᵥ G.pt) :=
  G.apart G.hn (G.point G.hn.1.1.1).1 G.pt0
theorem base_dim : finrank F₃ G.base = 2 := G.base_apart.dim
theorem first : b i *ᵥ G.pt ∈ G.base := mem_sup_left (mem_span_singleton_self _)
theorem second : b j *ᵥ G.pt ∈ G.base := mem_sup_right (mem_span_singleton_self _)

theorem beam : G.Z ∈ G.base := by
  obtain ⟨v,hv,hv0,hv'⟩ := G.one_kernel G.hm.1.1.1
  obtain ⟨r,hr⟩ := mem_span_singleton.mp (Twin.other_eq (G.left_live hv hv0)
    (G.linked G.hm G.hn G.light hv hv'))
  obtain ⟨t,ht⟩ := mem_span_singleton.mp (Twin.other_eq (G.flip.left_live hv hv0)
    (G.flip.linked G.hm G.hn G.light hv hv'))
  obtain ⟨C,d,hi,hj,hz⟩ := G.difference
  let R := C.mulVecLin.ker ⊔ G.base
  by_contra h
  have hh : P ≤ F₃ ∙ v := by
    have hR : R = ⊤ := by
      have hu := finrank_lt_finrank_of_lt (lt_of_le_not_ge (show G.base ≤ R from le_sup_right)
        (fun ht => h (ht (mem_sup_left (show G.Z ∈ C.mulVecLin.ker from hz)))))
      rw [G.base_dim] at hu
      exact Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) (by rw [dimV];exact hu))
    intro w hw
    obtain ⟨x,hx,y,hy,he⟩ := Submodule.mem_sup.mp
      (hR.ge (show b i *ᵥ a i *ᵥ w ∈ (⊤ : Lines F₃) from mem_top))
    obtain ⟨u,r',hy'⟩ := G.base_apart.expand G.base_dim G.first G.second hy
    change C *ᵥ x = 0 at hx
    rw [← hi _ hw,← he,mulVec_add,hx,zero_add,hy',mulVec_add,mulVec_smul,mulVec_smul,
      show C *ᵥ b i *ᵥ G.pt = r • v from by rw [pt,← hr,mulVec_smul,mulVec_smul,hi _ hv],
      show C *ᵥ b j *ᵥ G.pt = t • d • v from by rw [pt,← ht,mulVec_smul,mulVec_smul,hj _ hv]]
    exact add_mem (smul_mem _ _ (smul_mem _ _ (mem_span_singleton_self _)))
      (smul_mem _ _ (smul_mem _ _ (smul_mem _ _ (mem_span_singleton_self _))))
  have hh := (finrank_mono hh).trans (Twin.one _ _)
  rw [G.plane] at hh;omega

theorem total (R : Lines F₃) (hw : G.W ∈ R) (hi : b i *ᵥ G.pt ∈ R)
    (hj : b j *ᵥ G.pt ∈ R) : R = ⊤ := by
  apply eq_top_iff.mpr
  rw [← G.full_ht,BasisCase.domain,map_le_iff_le_comap]
  refine hull_le.mpr fun t ht => ?_
  by_cases h : t = i ∨ t = j
  · have hh : b t *ᵥ G.pt ∈ R ∧ b t *ᵥ e ∈ R := by
      rcases h with rfl|rfl
      · exact ⟨hi,hw⟩
      exact ⟨hj,(span_singleton_le_iff_mem _ _).mpr hw (G.along_W G.left.2.1 G.eS)⟩
    obtain ⟨r,d,he⟩ := G.point_apart.expand G.dimA G.ptA G.eA G.htA
    change b t *ᵥ G.ht ∈ R
    rw [he,mulVec_add,mulVec_smul,mulVec_smul]
    exact add_mem (smul_mem _ _ hh.1) (smul_mem _ _ hh.2)
  have hz : G.Z ∈ R := (show G.base ≤ R from sup_le ((span_singleton_le_iff_mem _ _).mpr hi)
    ((span_singleton_le_iff_mem _ _).mpr hj)) G.beam
  exact (span_singleton_le_iff_mem _ _).mpr hz (G.along_Z ht (fun hh => h (Or.inl hh))
    (fun hh => h (Or.inr hh)) G.htA)

omit [Fintype I] G in
theorem split_with {R : Lines F₃} (hr : finrank F₃ R = 2)
    (hz : z ∉ R) (hx : x ∉ R) : ∃ t : F₃, t ≠ 0 ∧ ∃ y ∈ R, x = t • z + y := by
  have hh : R ⊔ F₃ ∙ z = ⊤ := by
    have hu := finrank_lt_finrank_of_lt (lt_of_le_not_ge (show R ≤ R ⊔ F₃ ∙ z from le_sup_left)
      (fun h => hz (h (mem_sup_right (mem_span_singleton_self _)))))
    rw [hr] at hu
    exact Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) (by rw [dimV];exact hu))
  obtain ⟨y,hy,z',hz',he⟩ := Submodule.mem_sup.mp (hh.ge (show x ∈ (⊤ : Lines F₃) from mem_top))
  obtain ⟨r,rfl⟩ := mem_span_singleton.mp hz'
  exact ⟨r,fun h => hx (by rwa [← he,h,zero_smul,add_zero]),y,hy,he.symm.trans (add_comm _ _)⟩

theorem cover (R : Lines F₃) (hx : x ∉ G.S) (hw : G.W ∈ R) (hi : b i *ᵥ x ∈ R)
    (hj : b j *ᵥ x ∈ R) : R = ⊤ := by
  obtain ⟨r,hr,y,hy,he⟩ := split_with G.dimS G.ptS hx
  have hh (t) (ht : t ∈ G.ridge) (hu : b t *ᵥ x ∈ R) : b t *ᵥ G.pt ∈ R := by
    rw [he,mulVec_add,mulVec_smul] at hu
    apply (R.smul_mem_iff hr).mp
    simpa only [add_sub_cancel_right] using sub_mem hu
      ((span_singleton_le_iff_mem _ _).mpr hw (G.along_W ht hy))
  exact G.total _ hw (hh _ G.left.1 hi) (hh _ G.left.2.1 hj)

abbrev spanAt (_G : SparePin a b c P s f i j k l e m n) (x : V F₃) : Lines F₃ :=
  (F₃ ∙ (b i *ᵥ x)) ⊔ (F₃ ∙ (b j *ᵥ x))

theorem outside_two (hx : x ∉ G.S) : 2 ≤ finrank F₃ (G.spanAt x) := by
  let R := G.spanAt x
  have ht := G.cover (R ⊔ F₃ ∙ G.W) hx (mem_sup_right (mem_span_singleton_self _))
    (mem_sup_left (mem_sup_left (mem_span_singleton_self _)))
    (mem_sup_left (mem_sup_right (mem_span_singleton_self _)))
  have hh := finrank_sup_add_finrank_inf_eq R (F₃ ∙ G.W)
  rw [ht,finrank_top,dimV,finrank_span_singleton G.W0] at hh
  change 2 ≤ finrank F₃ R
  change 3 + _ = finrank F₃ R + 1 at hh
  omega

theorem right_clear (ho : o ∈ G.Rmark) (hx : x ∈ G.source o) (hx0 : x ≠ 0) :
    b k *ᵥ x ∉ G.spanAt x := by
  intro hh
  obtain ⟨u,hu,v,hv,he⟩ := Submodule.mem_sup.mp hh
  obtain ⟨r,rfl⟩ := mem_span_singleton.mp hu
  obtain ⟨t,rfl⟩ := mem_span_singleton.mp hv
  let X := b k - (r • b i + t • b j)
  have hz : X *ᵥ x = 0 := by rw [sub_mulVec,add_mulVec,smul_mulVec,smul_mulVec,he,sub_self]
  obtain ⟨F,hF⟩ := G.interpolate G.hf (show X ∈ G.host from sub_mem
    (mem_hull b G.right.1) (add_mem (smul_mem _ _ (mem_hull b G.left.1.1))
      (smul_mem _ _ (mem_hull b G.left.2.1.1))))
  have hh' : F (dy x (G.label k)) = 0 := by
    obtain ⟨r,hr⟩ := mem_span_singleton.mp (Twin.other_eq
      ((G.flag_live G.hf ho.1.1.1).mpr ho.1.2) ho.2)
    rw [← hr,dy,vecMulVec_smul,map_smul,show F (vecMulVec _ _) = _
      from G.on_column hF ho.1.1 hx,hz,mulVec_zero,smul_zero]
  obtain ⟨Y,hY⟩ := G.pivot G.right.1
  have ht := (G.pin hY (G.right_of ho hx) hx0 hF hz).mpr hh'
  rw [sub_mul,add_mul,smul_mul_assoc,smul_mul_assoc,trace_sub,trace_add,trace_smul,trace_smul,
      hY.2.2 _ G.left.1.1 G.neik,hY.2.2 _ G.left.2.1.1 G.flip.neik,
      smul_zero,smul_zero,zero_add,sub_zero] at ht
  exact hY.2.1 ht

theorem right_full (ho : o ∈ G.Rmark) (hx : x ∈ G.source o)
    (hxS : x ∉ G.S) : G.domain x = ⊤ := by
  have hl : G.spanAt x ≤ G.domain x := sup_le
    ((span_singleton_le_iff_mem _ _).mpr (G.belongs G.left.1.1 x))
    ((span_singleton_le_iff_mem _ _).mpr (G.belongs G.left.2.1.1 x))
  have hh := G.right_clear ho hx (fun h => hxS (h.symm ▸ zero_mem _))
  have hu := finrank_lt_finrank_of_lt (lt_of_le_not_ge hl (fun h => hh (h (G.belongs G.right.1 x))))
  exact Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) (by
    rw [dimV];exact lt_of_le_of_lt (G.outside_two hxS) hu))

theorem at_power (ho : o ∈ G.Lmark) : o = m ∨ G.lead o ∈ F₃ ∙ G.pt := by
  by_cases hh : b l *ᵥ G.lead o = 0
  · exact Or.inr (G.line_in G.hn G.light (G.left_of ho (G.point ho.1.1.1).1) hh)
  exact Or.inl (G.unique G.hm ⟨ho,hh⟩)

theorem inactive (ho : G.mark o) : G.domain (G.lead o) ≠ ⊤ := by
  obtain ⟨z,hz,h⟩ := G.mark_perp ho
  intro he
  obtain ⟨w,hw⟩ := dual_vector hz
  obtain ⟨X,hX,hh⟩ := he.ge (show w ∈ (⊤ : Lines F₃) from mem_top)
  change X *ᵥ G.lead o = w at hh
  rw [← hh,h _ hX] at hw
  exact zero_ne_one hw

theorem direct : ∃ o ∈ G.Rmark, G.lead o ∈ G.S := by
  by_contra! h
  have hh (o) (ho : G.mark o) : G.source o = F₃ ∙ G.pt := by
    by_cases hz : G.label o ∈ F₃ ∙ G.label k
    · exact (G.inactive ho (G.right_full ⟨ho.1,hz⟩ (G.point ho.1.1.1).1
        (h _ ⟨ho.1,hz⟩))).elim
    rcases G.at_power ⟨ho.1,hz⟩ with rfl|hu
    · exact (G.inactive ho G.full_ht).elim
    apply Submodule.eq_of_le_of_finrank_le
    · rw [G.generated ho.1.1,span_singleton_le_iff_mem];exact hu
    rw [finrank_span_singleton G.pt0,G.one_source ho.1.1]
  obtain ⟨u,v,hu,hv,hne⟩ := G.two_marks G.hf G.zero
  exact hne ((hh _ hu).trans (hh _ hv).symm)

theorem right_nonzero (ho : o ∈ G.Rmark) : b k *ᵥ G.lead o ≠ 0 :=
  fun h => G.right_clear ho (G.point ho.1.1.1).1 (G.point ho.1.1.1).2 (by rw [h];exact zero_mem _)

theorem right_point (ho : o ∈ G.Rmark) : G.pt ∉ G.source o := by
  intro h
  have hh := G.along_Z G.right.1 G.neik.symm G.flip.neik.symm G.ptA
  exact G.right_clear ho h G.pt0 ((span_singleton_le_iff_mem _ _).mpr G.beam hh)

theorem at_point (ho : o ∈ G.Lmark) (he : o ≠ m) : G.pt ∈ G.source o :=
  (G.generated ho.1.1).ge (Twin.other_eq (G.point ho.1.1.1).2 ((G.at_power ho).resolve_left he))

theorem solo_right (ho : o ∈ G.Rmark) (hs : G.lead o ∉ G.S) : G.one o := by
  have ht := G.point ho.1.1.1
  refine G.solo ho.1 ht.1 (G.right_full ho ht.1 hs) (fun u hu he => ?_)
  refine mem_span_singleton_trans (y := G.label k) ?_ (Twin.other_eq
    ((G.flag_live G.hf ho.1.1.1).mpr ho.1.2) ho.2)
  by_contra hn
  have hl : u ∈ G.Lmark := ⟨⟨hu,(G.flag_live G.hf hu.1).mp (fun h => hn
    (by rw [BasisCase.label,h];exact zero_mem _))⟩,hn⟩
  have he' : G.source o = G.source u := by
    refine Submodule.eq_of_le_of_finrank_le ?_ (by rw [G.one_source ho.1.1,G.one_source hu])
    rw [G.generated ho.1.1,span_singleton_le_iff_mem]
    exact he
  by_cases hh : u = m
  · have hh' : o = m := (G.power_one G.hm).le (G.on_source ho.1.1.1
      (he'.trans (congrArg G.source hh)).le)
    subst o
    exact G.hm.1.2 ho.2
  exact G.right_point ho (he'.ge (G.at_point hl hh))

theorem mixed (hk : b k *ᵥ G.pt ≠ 0) :
    ∃ (F : M F₃ →ₗ[F₃] V F₃), F (dy G.pt (G.label k)) ≠ 0 ∧ F (dy G.pt (G.label i)) ≠ 0 ∧
      ∀ o ∈ G.planePart, G.pt ∈ G.source o → F (dy G.pt (G.label o)) = 0 := by
  have hh := G.along_Z G.right.1 G.neik.symm G.flip.neik.symm G.ptA
  obtain ⟨r,t,he⟩ := G.base_apart.expand G.base_dim G.first G.second
    ((span_singleton_le_iff_mem _ _).mpr G.beam hh)
  let X := b k - (r • b i + t • b j)
  have hz : X *ᵥ G.pt = 0 := by rw [sub_mulVec,add_mulVec,smul_mulVec,smul_mulVec,← he,sub_self]
  obtain ⟨F,hF⟩ := G.interpolate G.hf (show X ∈ G.host from sub_mem
    (mem_hull b G.right.1) (add_mem (smul_mem _ _ (mem_hull b G.left.1.1))
      (smul_mem _ _ (mem_hull b G.left.2.1.1))))
  have hu (o) (ho : o ∈ G.planePart) (hx : G.pt ∈ G.source o) :
      F (dy G.pt (G.label o)) = 0 := by rw [G.on_column hF ho hx,hz,mulVec_zero]
  have hi : F (dy G.pt (G.label i)) ≠ 0 := by
    intro hi
    obtain ⟨Y,hY⟩ := G.pivot G.left.1.1
    have hr := (G.pin hY G.ptA G.pt0 hF hz).mpr hi
    rw [sub_mul,add_mul,smul_mul_assoc,smul_mul_assoc,trace_sub,trace_add,trace_smul,trace_smul,
      hY.2.2 _ G.right.1 G.neik.symm,hY.2.2 _ G.left.2.1.1 G.left.2.2.1.symm,
      smul_zero,add_zero,zero_sub,neg_eq_zero] at hr
    have hr0 := (smul_eq_zero_iff_left hY.2.1).mp hr
    obtain ⟨Z,hZ⟩ := G.pivot G.left.2.1.1
    have ht := (G.pin hZ (G.left.eq.ge G.ptA) G.pt0 hF hz).mpr (by
      obtain ⟨r,hr⟩ := mem_span_singleton.mp G.left.2.2.2
      rw [← hr,dy,vecMulVec_smul,map_smul,show F (vecMulVec _ _) = 0 from hi,smul_zero])
    rw [sub_mul,add_mul,smul_mul_assoc,smul_mul_assoc,trace_sub,trace_add,trace_smul,trace_smul,
      hZ.2.2 _ G.right.1 G.flip.neik.symm,hr0,zero_smul,zero_add,zero_sub,neg_eq_zero] at ht
    exact hk (by rw [he,hr0,(smul_eq_zero_iff_left hZ.2.1).mp ht,zero_smul,zero_smul,zero_add])
  refine ⟨F,fun hh => ?_,hi,hu⟩
  obtain ⟨u,t,ht⟩ := G.tag_split G.hn.1.1.1
  have hh' := hu _ G.hn.1.1 (G.point G.hn.1.1.1).1
  rw [ht,dy,vecMulVec_add,vecMulVec_smul,vecMulVec_smul,map_add,map_smul,map_smul,
    show F (vecMulVec _ _) = 0 from hh,smul_zero,add_zero] at hh'
  exact hi ((smul_eq_zero_iff_right (show u ≠ 0 from fun h =>
    G.hn.2 (mem_span_singleton.mpr ⟨t,by rw [ht,h,zero_smul,zero_add]⟩))).mp hh')

theorem mixed_ray (hk : b k *ᵥ G.pt ≠ 0) : G.label n ∉ F₃ ∙ G.label i := by
  obtain ⟨F,hh,hi',he⟩ := G.mixed hk
  intro h
  have hn := he _ G.hn.1.1 (G.point G.hn.1.1.1).1
  obtain ⟨r,hr⟩ := mem_span_singleton.mp (Twin.other_eq
    ((G.flag_live G.hf G.hn.1.1.1).mpr G.hn.1.2) h)
  have hi : F (dy G.pt (G.label i)) = 0 := by
    rw [← hr,dy,vecMulVec_smul,map_smul,show F (vecMulVec _ _) = 0 from hn,smul_zero]
  exact hi' hi

theorem collinear (hk : b k *ᵥ G.pt ≠ 0) (ho : o ∈ G.planePart)
    (hx : G.pt ∈ G.source o) : G.label o ∈ F₃ ∙ G.label n := by
  obtain ⟨F,hh,hi',he⟩ := G.mixed hk
  have hn := he _ G.hn.1.1 (G.point G.hn.1.1.1).1
  by_contra h
  have ha : Apart F₃ (G.label n) (G.label o) :=
    ⟨(G.flag_live G.hf G.hn.1.1.1).mpr G.hn.1.2,h⟩
  obtain ⟨r,t,ht⟩ := ha.expand (G.full_flag G.hf) (G.high G.hn.1.1.1)
    (G.high ho.1) (G.high G.right.1.1)
  apply hh
  rw [ht,dy,vecMulVec_add,vecMulVec_smul,vecMulVec_smul,map_add,map_smul,map_smul,
    show F (vecMulVec _ _) = 0 from hn,show F (vecMulVec _ _) = 0 from he _ ho hx,
    smul_zero,smul_zero,zero_add]

theorem limit_right (hk : b k *ᵥ G.pt ≠ 0) (ho : o ∈ G.Rmark) :
    G.lead o ∈ G.S := by
  by_contra hs
  obtain ⟨T,ht⟩ := G.isolate_one ho.1 (G.solo_right ho hs)
  have hmo : m ≠ o := fun h => G.hm.1.2 (h.symm ▸ ho.2)
  have hi := G.dual_zero ht ho.1.1 G.hm hmo G.ptA
  have hne : n ≠ o := fun h => G.hn.2 (h.symm ▸ ho.2)
  have ha : Apart F₃ (G.label i) (G.label n) := ⟨G.label_live G.left.1,G.mixed_ray hk⟩
  obtain ⟨r,t,he⟩ := ha.expand (G.full_flag G.hf) (G.high G.left.1.1.1) (G.high G.hn.1.1.1)
    (G.high G.right.1.1)
  have hu : T (dy G.pt (G.label k)) = 0 := by
    rw [he,dy,vecMulVec_add,vecMulVec_smul,vecMulVec_smul,map_add,map_smul,map_smul,
      show T (vecMulVec _ _) = 0 from hi,show T (vecMulVec _ _) = 0 from ht.2 _ G.hn.1.1 hne,
      smul_zero,smul_zero,zero_add]
  obtain ⟨u,hu',hs'⟩ := G.direct
  have hup : u ≠ o := fun h => hs (h ▸ hs')
  have hp := G.side G.left.1 G.right G.labels G.hn.1.1.1 (G.mixed_ray hk)
    (G.point G.hn.1.1.1).1
  have hu0 := (G.point hu'.1.1.1).2
  have hh : Apart F₃ (G.lead u) G.pt := ⟨hu0,fun h => G.ptS
    ((span_singleton_le_iff_mem _ _).mpr hs' h)⟩
  obtain ⟨d,r,he'⟩ := hh.expand G.dimB (G.right_of hu' (G.point hu'.1.1.1).1) hp
    (G.right_of ho (G.point ho.1.1.1).1)
  obtain ⟨r',hr'⟩ := mem_span_singleton.mp ho.2
  obtain ⟨t',ht'⟩ := mem_span_singleton.mp (Twin.other_eq
    ((G.flag_live G.hf hu'.1.1.1).mpr hu'.1.2) hu'.2)
  apply ht.1
  change T (dy (G.lead o) (G.label o)) = 0
  rw [he',← hr',dy,vecMulVec_smul,map_smul,add_vecMulVec,smul_vecMulVec,
    smul_vecMulVec,map_add,map_smul,map_smul,show T (vecMulVec _ _) = 0 from hu,
    ← ht',vecMulVec_smul,map_smul,show T (vecMulVec _ _) = 0 from ht.2 _ hu'.1.1 hup,
    smul_zero,smul_zero,smul_zero,zero_add,smul_zero]

theorem topline (h : x ⬝ᵥ y = 0) (hx : x ≠ 0) :
    finrank F₃ (G.slice y) + finrank F₃ (G.fiber x) ≤ finrank F₃ G.net := by
  have he : Function.Injective (rowFan x) := by
    intro u v hh
    obtain ⟨w,hw⟩ := dual_vector hx
    simpa [rowFan_apply,dy_project,hw] using congrArg (fun X => X *ᵥ w) hh
  have hl : (G.fiber x).map (rowFan x) ≤ G.net ⊓ (BasisCase.pick y).ker := by
    rintro _ ⟨v,hv,rfl⟩
    refine ⟨hv,?_⟩
    change rowFan x v *ᵥ y = 0
    rw [rowFan_apply,dy_project,h,zero_smul]
  have hu := finrank_mono hl
  rw [dim_inj _ _ he] at hu
  have := dim_map (BasisCase.pick y) G.net
  unfold BasisCase.slice
  omega

theorem budget : 4 ≤ finrank F₃ G.net := by
  obtain ⟨y,hy,he⟩ := BasisCase.dual G.labels
  have hh := G.topline hy (G.label_live G.left.1)
  rw [← G.sharp G.left.1,G.dimA] at hh
  have := G.slice_lo ⟨k,G.right.1.1,he⟩
  omega

theorem col_hit (_ho : o ∈ G.planePart) {z : I} (_hv : z ∈ G.painted) (hh : G.lead o ∈ F₃ ∙ G.lead z)
    (ht : G.label o ∈ F₃ ∙ G.label z) (hs : z ∈ t) : G.joint f o ∈ hull (G.joint f) t := by
  obtain ⟨r,hr⟩ := mem_span_singleton.mp hh
  obtain ⟨u,hu⟩ := mem_span_singleton.mp ht
  change dy (G.lead o) (G.label o) ∈ _
  rw [← hr,← hu,dy,vecMulVec_smul,smul_vecMulVec]
  exact smul_mem _ _ (smul_mem _ _ (mem_hull (G.joint f) hs))

theorem cold : b k *ᵥ G.pt = 0 := by
  by_contra hk
  obtain ⟨u,hu,hs⟩ := G.direct
  have hp := G.side G.left.1 G.right G.labels G.hn.1.1.1 (G.mixed_ray hk)
    (G.point G.hn.1.1.1).1
  let t : Set I := {m,n,u}
  have hh : G.net ≤ hull (G.joint f) t := by
    refine hull_le.mpr fun o ho => ?_
    by_cases h : G.label o = 0
    · change dy (G.lead o) (G.label o) ∈ _
      rw [h,dy,vecMulVec_zero];exact zero_mem _
    have h' : o ∈ G.painted := ⟨ho,(G.flag_live G.hf ho.1).mp h⟩
    by_cases h₁ : G.label o ∈ F₃ ∙ G.label k
    · have hr : o ∈ G.Rmark := ⟨h',h₁⟩
      have hh : Apart F₃ (G.lead u) G.pt := ⟨(G.point hu.1.1.1).2,fun h => G.ptS
        ((span_singleton_le_iff_mem _ _).mpr hs h)⟩
      obtain ⟨r,v,he⟩ := hh.expand G.dimB (G.right_of hu (G.point hu.1.1.1).1) hp
        (G.right_of hr (G.point ho.1).1)
      have hd : v = 0 := by
        by_contra h
        apply G.ptS
        apply (G.S.smul_mem_iff h).mp
        rw [eq_sub_of_add_eq' he.symm]
        exact sub_mem (G.limit_right hk hr) (smul_mem _ _ hs)
      exact G.col_hit ho hu.1 (mem_span_singleton.mpr ⟨r,by rw [he,hd,zero_smul,add_zero]⟩)
        (mem_span_singleton_trans h₁ (Twin.other_eq
          ((G.flag_live G.hf hu.1.1.1).mpr hu.1.2) hu.2)) (by simp [t])
    by_cases h₂ : o = m
    · exact mem_hull _ (by simp [t,h₂])
    have ha := G.at_point ⟨h',h₁⟩ h₂
    exact G.col_hit ho G.hn.1 (Twin.other_eq G.pt0 ((G.generated ho).le ha))
      (G.collinear hk ho ha) (by simp [t])
  have ht := G.budget.trans ((finrank_mono hh).trans (width_le _ _))
  have hu := ht.trans (Set.ncard_insert_le _ _)
  have := Set.ncard_insert_le n {u}
  rw [Set.ncard_singleton] at this
  omega

theorem finish (hx : x ∈ G.A) (hx' : x ∉ F₃ ∙ G.pt)
    (hx'' : x ∉ F₃ ∙ e) : G.domain x = ⊤ := by
  obtain ⟨r,t,h⟩ := G.point_apart.expand G.dimA G.ptA G.eA hx
  have hr : r ≠ 0 := fun hh => hx'' (mem_span_singleton.mpr
    ⟨t,by rw [h,hh,zero_smul,zero_add]⟩)
  have ht : t ≠ 0 := fun hh => hx' (mem_span_singleton.mpr
    ⟨r,by rw [h,hh,zero_smul,add_zero]⟩)
  let R := G.domain x
  have hz : G.Z ∈ R := by
    apply (R.smul_mem_iff ht).mp
    have hh := G.belongs G.zero.1 x
    change b l *ᵥ x ∈ R at hh
    rwa [h,mulVec_add,mulVec_smul,mulVec_smul,show b l *ᵥ G.pt = 0 from G.light,
      smul_zero,zero_add] at hh
  let J := G.base ⊓ R
  let D := J ⊔ F₃ ∙ (b i *ᵥ G.ht)
  have hh : G.domain G.ht ≤ D := by
    rw [BasisCase.domain,map_le_iff_le_comap]
    refine hull_le.mpr fun o ho => ?_
    change b o *ᵥ G.ht ∈ D
    by_cases h' : o = i
    · rw [h'];exact mem_sup_right (mem_span_singleton_self _)
    by_cases h'' : o = j
    · subst o
      obtain ⟨u,hu⟩ := mem_span_singleton.mp (G.along_W G.left.2.1 G.eS)
      let X := b j - u • b i
      have hx : X *ᵥ e = 0 := by rw [sub_mulVec,smul_mulVec,show _ = _ from hu,sub_self]
      have hp : X *ᵥ G.pt ∈ J := by
        refine ⟨by rw [sub_mulVec,smul_mulVec];exact sub_mem G.second (smul_mem _ _ G.first),?_⟩
        have hh : X *ᵥ x ∈ R := by
          rw [sub_mulVec,smul_mulVec]
          exact sub_mem (G.belongs G.left.2.1.1 _) (smul_mem _ _ (G.belongs G.left.1.1 _))
        rw [h,mulVec_add,mulVec_smul,mulVec_smul,hx,smul_zero,add_zero] at hh
        exact (R.smul_mem_iff hr).mp hh
      obtain ⟨v,w,he⟩ := G.point_apart.expand G.dimA G.ptA G.eA G.htA
      have he' : X *ᵥ G.ht ∈ D := by
        rw [he,mulVec_add,mulVec_smul,mulVec_smul,hx,smul_zero,add_zero]
        exact mem_sup_left (smul_mem _ _ hp)
      rw [sub_mulVec,smul_mulVec] at he'
      exact (sub_mem_iff_left _ (smul_mem _ _ (show b i *ᵥ G.ht ∈ D from
        mem_sup_right (mem_span_singleton_self _)))).mp he'
    exact mem_sup_left ((span_singleton_le_iff_mem _ _).mpr
      (show G.Z ∈ J from ⟨G.beam,hz⟩) (G.along_Z ho h' h'' G.htA))
  have hl : G.base ≤ R := by
    have hu := finrank_mono hh
    rw [G.full_ht,finrank_top,dimV] at hu
    have hh := finrank_sup_add_finrank_inf_eq J (F₃ ∙ (b i *ᵥ G.ht))
    change finrank F₃ D + _ = finrank F₃ J + finrank F₃ (F₃ ∙ (b i *ᵥ G.ht)) at hh
    have := Twin.one F₃ (b i *ᵥ G.ht)
    have hJ := Submodule.eq_of_le_of_finrank_le (show J ≤ G.base from inf_le_left)
      (by rw [G.base_dim];omega)
    exact hJ.ge.trans inf_le_right
  have hw : G.W ∈ R := by
    apply (R.smul_mem_iff ht).mp
    have hh : b i *ᵥ x ∈ R := G.belongs G.left.1.1 x
    rw [h,mulVec_add,mulVec_smul,mulVec_smul] at hh
    simpa only [add_sub_cancel_left] using sub_mem hh (smul_mem _ r (hl G.first))
  exact G.total _ hw (hl G.first) (hl G.second)

theorem inactiveA (hx : x ∈ G.A) : b k *ᵥ x = 0 := by
  obtain ⟨r,t,h⟩ := G.point_apart.expand G.dimA G.ptA G.eA hx
  rw [h,mulVec_add,mulVec_smul,mulVec_smul,G.cold,G.crossing,smul_zero,smul_zero,zero_add]

theorem outsideA (hx : x ∉ G.A) : G.W ∈ F₃ ∙ (b k *ᵥ x) := by
  obtain ⟨o,ho,hs⟩ := G.direct
  have hz : G.lead o ∉ G.A := fun h => G.right_nonzero ho (G.inactiveA h)
  obtain ⟨r,hr,y,hy,he⟩ := split_with G.dimA hz hx
  have ht := G.right_nonzero ho
  rw [he,mulVec_add,mulVec_smul,G.inactiveA hy,add_zero]
  exact mem_span_singleton_trans (Twin.other_eq ht (G.along_W G.right hs))
    (Twin.other_eq (smul_ne_zero hr ht) (mem_span_singleton.mpr ⟨r,rfl⟩))

theorem support (hd : G.domain x ≠ ⊤) : x ∈ G.S ∨ x ∈ F₃ ∙ G.pt := by
  by_cases hs : x ∈ G.S
  · exact Or.inl hs
  by_cases ha : x ∈ G.A
  · exact Or.inr (by_contra fun hp => hd (G.finish ha hp (fun h => hs
      ((span_singleton_le_iff_mem _ _).mpr G.eS h))))
  exact (hd (G.cover _ hs ((span_singleton_le_iff_mem _ _).mpr
    (G.belongs G.right.1 x) (G.outsideA ha)) (G.belongs G.left.1.1 x)
      (G.belongs G.left.2.1.1 x))).elim

abbrev down (G : SparePin a b c P s f i j k l e m n) :=
    rectangle G.S (normal (F₃ ∙ G.W)) ⊓ (pairing (b l)).ker
abbrev highPt (G : SparePin a b c P s f i j k l e m n) :=
    rectangle (F₃ ∙ G.pt) (normal G.base)

theorem low_dim : finrank F₃ G.down ≤ 3 := by
  have hh := G.independent.2
  rw [← normal_normal (F₃ ∙ G.W),normal_mem] at hh
  push Not at hh
  obtain ⟨z,hz,hz'⟩ := hh
  have ht := finrank_lt_finrank_of_lt (lt_of_le_not_ge
    (show G.down ≤ rectangle G.S (normal (F₃ ∙ G.W)) from inf_le_left)
    (fun h => hz' (by
      have hh := LinearMap.mem_ker.mp (h (dy_rect G.eS hz)).2
      change trace (b l * dy e z) = 0 at hh
      rwa [dy,mul_vecMulVec,trace_vecMulVec] at hh)))
  rw [rect_dim G.dimS,plane_normal (finrank_span_singleton G.W0)] at ht
  exact Nat.le_of_lt_succ ht

theorem upper_dim : finrank F₃ G.highPt ≤ 1 := by
  rw [highPt,ray_rectangle _ G.pt0]
  have hh := normal_dim G.base
  rw [G.base_dim] at hh
  exact (Submodule.finrank_map_le _ _).trans (by omega)

theorem in_S (hx : x ∈ G.S) (hx0 : x ≠ 0) : G.W ∈ G.domain x := by
  by_cases ha : x ∈ G.A
  · have hh : x ∈ F₃ ∙ e := by
      by_contra hn
      have h : Apart F₃ e x := ⟨G.ez,hn⟩
      obtain ⟨u,v,he⟩ := h.expand G.dimA G.eA ha G.ptA
      exact G.ptS (by rw [he];exact add_mem (smul_mem _ _ G.eS) (smul_mem _ _ hx))
    obtain ⟨r,hr⟩ := mem_span_singleton.mp (Twin.other_eq hx0 hh)
    rw [show G.W = r • (b i *ᵥ x) from by rw [← mulVec_smul,hr]]
    exact smul_mem _ _ (G.belongs G.left.1.1 _)
  exact (span_singleton_le_iff_mem _ _).mpr (G.belongs G.right.1 x) (G.outsideA ha)

theorem flat : leaves a b P s ≤ G.down ⊔ G.highPt := by
  refine leaves_le.mpr fun L hl Y hy => ?_
  by_cases hh : Y = 0
  · rw [hh];exact zero_mem _
  obtain ⟨x,z,hx,hz,rfl⟩ := as_dy (pure_cols hl (G.long_block hl rfl) _ hy hh)
  have he := leaf hl hy
  rw [G.linear_eq] at he
  have hh : z ∈ normal (G.domain x) := by
    rw [normal_mem]
    rintro _ ⟨X,hX,rfl⟩
    have hu := mem_perp'.mp he X hX
    rw [dy,mul_vecMulVec,trace_vecMulVec,dotProduct_comm] at hu
    exact hu
  have hd : G.domain x ≠ ⊤ := by
    intro ht
    obtain ⟨u,hu⟩ := dual_vector hz
    exact zero_ne_one ((normal_mem.mp hh _ (ht.ge (show u ∈ (⊤ : Lines F₃) from mem_top))).symm.trans hu)
  rcases G.support hd with hs|hp
  · refine mem_sup_left ⟨dy_rect hs (show z ∈ normal (F₃ ∙ G.W) from ?_),?_⟩
    · rw [normal_mem]
      exact fun _ h => normal_mem.mp hh _ ((span_singleton_le_iff_mem _ _).mpr (G.in_S hs hx) h)
    exact mem_perp'.mp he _ (mem_hull b G.zero.1)
  have hu : G.base ≤ G.domain x := by
    obtain ⟨r,hr⟩ := mem_span_singleton.mp (Twin.other_eq hx hp)
    rw [base,← hr,mulVec_smul,mulVec_smul]
    exact sup_le ((span_singleton_le_iff_mem _ _).mpr (smul_mem _ _ (G.belongs G.left.1.1 _)))
      ((span_singleton_le_iff_mem _ _).mpr (smul_mem _ _ (G.belongs G.left.2.1.1 _)))
  exact mem_sup_right (dy_rect hp (normal_mem.mpr fun _ h => normal_mem.mp hh _ (hu h)))

theorem impossible : False := by
  have hh := finrank_mono G.flat
  rw [G.dim] at hh
  have := G.upper_dim
  have := G.low_dim
  have hu := finrank_sup_add_finrank_inf_eq G.down G.highPt
  omega

end SparePin

end

open High

namespace FiveLeaves

variable {a b c : I → M F₃} {P : Lines F₃} {X Y Z : M F₃}
    (j : F₃ →+* K) (H : View (upList j a) (upList j b) (upList j c) (grow j P) s p q)
    (D : FiveLeaves a b c P s)

theorem regular_five : 5 ≤ D.regular.ncard := by
  by_contra! h
  have hh := D.regular_width.ge.trans (width_le _ _)
  have he : finrank F₃ (normal P) = 1 := by
    have := normal_dim P
    rw [D.plane] at this;omega
  obtain ⟨f,hf,hf0⟩ := nonzero_of_dim (A := normal P) (he.ge)
  have hf' : normal P = F₃ ∙ f := (Submodule.eq_of_le_of_finrank_le
    ((span_singleton_le_iff_mem _ _).mpr hf) (by rw [he,finrank_span_singleton hf0])).symm
  let R : BasisCase a b c P s f := ⟨D,by omega,hf'⟩
  obtain ⟨i,u,k,l,ht,hk,hl,hh,hn,he⟩ := R.blocks
  rcases hn with hr|hr
  · obtain ⟨o,ho⟩ := R.must_spare
    have hh := ho.1
    rw [he] at hh
    rcases (show o = i ∨ o = u ∨ o = k ∨ o = l from hh) with rfl|rfl|rfl|rfl
    · exact ho.2 ht.1.2
    · exact ho.2 ht.2.1.2
    · exact ho.2 hk.2
    exact ho.2 hr.2.1.2
  have hu := finrank_sup_add_finrank_inf_eq (R.source i) (R.source l)
  rw [R.source_dim ht.1.1,R.source_dim hr.1] at hu
  have hm : finrank F₃ (R.source i ⊔ R.source l : Lines F₃) ≤ 3 := by
    exact (Submodule.finrank_le _).trans dimV.le
  change finrank F₃ (R.source i ⊔ R.source l : Lines F₃) +
    finrank F₃ (R.source i ⊓ R.source l : Lines F₃) = 2+2 at hu
  obtain ⟨e,he',he0⟩ := nonzero_of_dim (A := R.source i ⊓ R.source l)
    (show 0 < finrank F₃ (R.source i ⊓ R.source l : Lines F₃) from by omega)
  have G : SpareGrid a b c P s f i u k l e := ⟨R,ht,hk,hr,hl,hh,he,he'.1,he'.2,he0⟩
  obtain ⟨m,n,hm,hn,h₁⟩ := G.choose_pair
  exact SparePin.impossible (show SparePin a b c P s f i u k l e m n from ⟨G,hm,hn,h₁⟩)

theorem remaining : D.regular.ncard = 5 ∨ D.regular.ncard = 6 ∨ D.regular.ncard = 7 := by
  have := D.ceiling
  have := D.regular_five
  omega

end FiveLeaves

end

end

end Lemmata.MatmulRank23.Ternary.Splice
