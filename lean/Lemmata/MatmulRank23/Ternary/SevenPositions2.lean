module

public import Lemmata.MatmulRank23.Ternary.SevenPositions1

/-!
# Seven remaining positions (2 of 2)
-/

@[expose] public section

namespace Lemmata.MatmulRank23.Ternary.Splice

open Matrix Module Submodule Finset
open scoped Classical

noncomputable section

variable {K I : Type} [Field K] [Fintype I] {A Z C D : Space K I}
    {x y z w u v : I → K} {i j : I}
variable {a b c : I → M K} {X Y Z : M K}
    {P Q L : Lines K} {S T : Family K} {p q r x y z : V K} {s t u : Set I}

open Side

variable {a b c : I → M F₃} {P Q L : Lines F₃} {X Y Z : M F₃}
    {f x y z v w d e p q r g h : V F₃} {m n o k : I}

theorem shorten_line (H : Frame a b c P s) (hm : m ∈ s) (t : Finset I)
    (ht : m ∉ t) (hsub : ∀ i ∈ t, i ∈ s) (hc : ∀ i ∈ t, b m ∈ F₃ ∙ b i)
    (w : I → F₃) (hw : w m ≠ 0)
    (hr : (w m • a m + ∑ i ∈ t, w i • a i) ∈ perp (byCols P)) : False := by
  induction t using Finset.induction_on generalizing a c with
  | empty =>
    rw [sum_empty,add_zero,Submodule.smul_mem_iff _ hw] at hr
    exact inactive.mpr hr (H.active_eq.ge hm)
  | @insert i t hi ih =>
    have hmi : m ≠ i := fun h => ht (h.symm ▸ mem_insert_self _ _)
    have hmt : m ∉ t := fun h => ht (mem_insert_of_mem h)
    obtain ⟨d,hd⟩ := mem_span_singleton.mp (hc i (mem_insert_self _ _))
    let r := -(w i/w m)
    let a' := fun k => if k = m then a m - r • a i else a k
    let c' := fun k => if k = i then c i + (r*d) • c m else c k
    have h' : Formula a' b c' := H.formula.pair_move hmi hd.symm r
    have hs : active a' (byCols P) ⊆ s := by
      rintro k ⟨X,hx,hk⟩
      by_cases he : k = m
      · exact he ▸ hm
      exact H.active_eq.le ⟨_,hx,by simpa [a',he,seen] using hk⟩
    have ha := Set.eq_of_subset_of_ncard_le hs
      (by rw [H.size];exact h'.block_support H.length H.plane (.refl _))
    apply ih (a := a') (c := c') ⟨h',H.length,H.plane,ha,H.size⟩ hmt
      (fun j hj => hsub _ (mem_insert_of_mem hj)) (fun j hj => hc _ (mem_insert_of_mem hj))
    have he : (∑ j ∈ t, w j • a' j) = ∑ j ∈ t, w j • a j :=
      sum_congr rfl fun j hj => by simp [a',show j ≠ m from fun h => hmt (h ▸ hj)]
    have he' : w m • a' m = w m • a m + w i • a i := by
      have hh : w m * r = -w i := by unfold r;field_simp
      simp only [a',ite_true,smul_sub,smul_smul,hh,neg_smul,sub_neg_eq_add]
    rw [he,he',add_assoc]
    rwa [sum_insert hi] at hr

namespace Loom

variable (B : Loom a b c P s m f z)

def echo (B : Loom a b c P s m f z) (Y : M F₃) :=
  ∑ i ∈ B.painted.toFinset, (trace (b i*Y) * B.ratio i) • a i

theorem loud : ∃ Y, B.echo Y ∉ perp (byCols P) := by
  by_contra! h
  have hw : width b B.painted + readWidth a (byCols P) B.painted ≤ B.painted.ncard := by
    let d := fun i : B.painted => B.ratio i
    have hh : ∀ i, d i ≠ 0 := fun i => (B.parcel_all i.property).2.2
    rw [← read_top,readWidth,← dim_inj _ (scale d) (scale_inj hh),readWidth,
      ← Set.fintypeCard_eq_ncard]
    apply code_orth
    rintro _ ⟨_,⟨Y,_,rfl⟩,rfl⟩ _ ⟨X,hX,rfl⟩
    have hm := mem_perp.mp (h Y) _ hX
    rw [echo,sum_mul,trace_sum] at hm
    rw [sum_subtype (p := (· ∈ B.painted)) _ (fun i => Set.mem_toFinset)
      (fun i => trace (((trace (b i*Y) * B.ratio i) • a i)*X))] at hm <;> try infer_instance
    rw [dotProduct]
    refine Eq.trans ?_ hm
    refine sum_congr ?_ ?_
    · ext;simp
    intro i _
    change (B.ratio i * trace (b i * Y)) * trace (a i * X) = _
    rw [smul_mul_assoc,trace_smul,smul_eq_mul,mul_comm (B.ratio i)]
  have he : B.painted ⊆ B.crown := fun i hi => by_contra fun hh => B.rest ⟨hi.1,hh⟩ hi.2
  have ht := thin_face B.toFrame B.stem_dim he Set.inter_subset_right
  have hb : width b B.painted ≤ 1 := by omega
  have hl : LeastSupport a (byCols P) := by
    intro a' b' c' h'
    rw [B.active_eq,B.size]
    exact h'.block_support B.length B.plane (.refl _)
  obtain ⟨Y,hY,hY'⟩ := B.hseen
  refine shorten_line B.toFrame B.hm.1.1 (B.painted.toFinset.erase m) (notMem_erase _ _) ?_ ?_
    (fun i => trace (b i*Y) * B.ratio i) (mul_ne_zero hY' (by rw [ratio,B.hz];decide)) ?_
  · intro i hi
    exact (Set.mem_toFinset.mp (mem_of_mem_erase hi)).1.1
  · intro i hi
    have hu := Set.mem_toFinset.mp (mem_of_mem_erase hi)
    exact Twin.line_of_mem hb (mem_hull _ hu) (hl.nonzero B.formula (B.active_eq.ge hu.1.1))
      (mem_hull _ B.hm)
  have := h Y
  rw [echo,← add_sum_erase _ _ (Set.mem_toFinset.mpr B.hm)] at this
  exact this

theorem echo_in (Y : M F₃) : carve P (B.echo Y) ∈ B.shaft := by
  have hu : carve P (B.echo Y) +
      (∑ i ∈ B.regular.toFinset, (trace (b i*Y) * B.ratio i) • B.raw i) = 0 := by
    rw [echo,map_sum]
    simp only [map_smul]
    have he : (∑ i ∈ B.painted.toFinset, (trace (b i*Y) * B.ratio i) • carve P (a i)) =
        ∑ i ∈ B.planePart.toFinset, (trace (b i*Y) * B.ratio i) • B.raw i := by
      apply sum_subset (show B.painted.toFinset ⊆ B.planePart.toFinset from
        fun _ hi => Set.mem_toFinset.mpr (Set.mem_toFinset.mp hi).1)
      intro i hi hn
      have hg := Set.mem_toFinset.mp hi
      have h0 := not_not.mp (mt (B.flag_live B.hf hg.1).mp
        (fun h => hn (Set.mem_toFinset.mpr ⟨hg,h⟩)))
      rw [ratio,h0,zero_dotProduct,mul_zero,zero_smul]
    rw [he,add_comm]
    have hd : B.planePart.toFinset ⊆ s.toFinset :=
      fun _ hi => Set.mem_toFinset.mpr (Set.mem_toFinset.mp hi).1
    rw [show B.regular.toFinset = s.toFinset \ B.planePart.toFinset from by
      ext i;simp [FiveLeaves.regular,FiveLeaves.planePart],sum_sdiff hd]
    apply LinearMap.ext
    intro v
    have hm := congrArg (fun T => T *ᵥ z) (B.sum_label B.hf v.property Y)
    simp only [sum_mulVec,smul_mulVec,FiveLeaves.transit,dy_project,zero_mulVec] at hm
    rw [LinearMap.sum_apply]
    refine Eq.trans ?_ hm
    apply sum_congr rfl
    intro i _
    rw [LinearMap.smul_apply,← smul_smul]
    rfl
  rw [eq_neg_of_add_eq_zero_left hu]
  exact neg_mem (Submodule.sum_mem _ (fun i hi =>
    smul_mem _ _ (B.position (Set.mem_toFinset.mp hi))))

theorem echo_stick (Y : M F₃) : ∃ r : Dual F₃ P, r.smulRight B.stem = carve P (B.echo Y) := by
  let T := carve P (B.echo Y)
  obtain ⟨g,hg⟩ := form_live (K := F₃) B.stem_ne
  refine ⟨g.comp T,LinearMap.ext fun u => ?_⟩
  have ht : T u ∈ F₃ ∙ B.stem := by
    change B.echo Y *ᵥ u.val ∈ _
    rw [echo,sum_mulVec,← B.stem_source]
    apply Submodule.sum_mem
    intro i hi
    have hu := Set.mem_toFinset.mp hi
    have hs : i ∈ B.crown := by_contra fun h => B.rest ⟨hu.1,h⟩ hu.2
    rw [smul_mulVec]
    exact smul_mem _ _ (hs.2 _ u.property)
  obtain ⟨d,hd⟩ := mem_span_singleton.mp ht
  change g (T u) • B.stem = T u
  rw [← hd,map_smul,hg,smul_eq_mul,mul_one]

theorem stem_in : ∃ r : Dual F₃ P, r ≠ 0 ∧ r.smulRight B.stem ∈ B.shaft := by
  obtain ⟨Y,hY⟩ := B.loud
  obtain ⟨r,hr⟩ := B.echo_stick Y
  refine ⟨r,fun h => hY ?_,hr.symm ▸ B.echo_in Y⟩
  rw [← carve_ker,LinearMap.mem_ker,← hr,h]
  apply LinearMap.ext
  intro u
  simp

theorem tall : 4 ≤ finrank F₃ B.shaft := by
  obtain ⟨y,hy,hy'⟩ := B.supported_stem
  obtain ⟨r,hr,hr'⟩ := B.stem_in
  by_contra! h
  exact Compact.impossible (B := show Compact a b c P s m f z y r from
    ⟨B,by omega,hy,hy',hr',hr⟩)

theorem read_high : 4 ≤ readWidth a (byCols P) B.regular := by
  rw [← carve_size]
  apply B.tall.trans
  apply finrank_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨i,hi,rfl⟩
  exact ⟨a i,mem_hull _ hi,rfl⟩

end Loom

namespace FiveLeaves

variable (D : FiveLeaves a b c P s)

theorem loom (hd : D.regular.ncard = 7) :
    ∃ m f z, Loom a b c P s m f z := by
  obtain ⟨m,hm,hl,ha⟩ := D.marked
  obtain ⟨f,_,hf⟩ := line_shape (normal_line D.plane)
  obtain ⟨z,hz⟩ := dual_vector ((D.flag_live hf hm.1).mpr hl)
  exact ⟨m,f,z,D,hd,⟨hm,hl⟩,ha,hf,hz⟩

end FiveLeaves

/-- The nonzero exterior word which misses the mark. -/
structure Fringe (a b c : I → M F₃) (P : Lines F₃) (s : Set I) (m : I)
    (f z x : V F₃) : Prop extends Loom a b c P s m f z where
  miss : toLoom.flag f m ⬝ᵥ x = 0
  many : 4 ≤ (s ∩ seen c (dy x f)).ncard

namespace Loom

variable (B : Loom a b c P s m f z)

include B in
theorem fringe : ∃ x, Fringe a b c P s m f z x := by
  obtain ⟨i,hi,he⟩ := B.signal B.hf (.refl _) (B.net_dim.trans (by decide)) (dim_line_le (B.flag f m))
  rw [← normal_normal (F₃ ∙ B.flag f m),normal_mem] at he
  push Not at he
  obtain ⟨x,hx,hx'⟩ := he
  refine ⟨x,B,(dotProduct_comm _ _).trans (normal_mem.mp hx _ (mem_span_singleton_self _)),?_⟩
  have hz : dy x f ∈ perp (byCols P) := by
    rw [perp_cols,B.hf]
    exact dy_rows (mem_span_singleton_self _) _
  apply B.label_min B.toFrame.eight hz rfl
  refine ⟨i,hi.1,?_⟩
  change trace (c i * dy x f) ≠ 0
  rwa [dy,mul_vecMulVec,trace_vecMulVec,dotProduct_comm,dotProduct_mulVec]

end Loom

namespace Fringe

variable (B : Fringe a b c P s m f z x)

abbrev near (_ : Fringe a b c P s m f z x) := s ∩ seen c (dy x f)
abbrev far (B : Fringe a b c P s m f z x) := B.regular \ B.near
abbrev value (B : Fringe a b c P s m f z x) (i : I) := B.flag f i ⬝ᵥ x

theorem read_x (i : I) : trace (c i * dy x f) = B.value i := by
  rw [dy,mul_vecMulVec,trace_vecMulVec,dotProduct_comm,dotProduct_mulVec]

theorem near_on (hi : i ∈ B.near) : B.value i ≠ 0 := by rw [← B.read_x];exact hi.2
theorem near_sub : B.near ⊆ B.regular := by
  intro i hi
  refine ⟨hi.1,fun h => B.near_on hi ?_⟩
  rw [value,B.one_ray h,smul_dotProduct,B.miss,smul_zero]

theorem far_on (hi : i ∈ B.far) : B.ratio i ≠ 0 := by
  let L := (hull c s).map (scan f)
  have he : B.flag f i ∈ F₃ ∙ (B.flag f m) := by
    by_contra hn
    have ha : Apart F₃ (B.flag f m) (B.flag f i) := ⟨B.flag_ne,hn⟩
    have hi0 : B.flag f i ⬝ᵥ x = 0 :=
      by_contra fun h => hi.2 ⟨hi.1.1,by rw [seen,Set.mem_ofPred,B.read_x];exact h⟩
    obtain ⟨j,hj⟩ := (Set.ncard_pos (Set.toFinite _)).mp (lt_of_lt_of_le (by decide : 0 < 4) B.many)
    obtain ⟨d,e,ha⟩ := ha.expand (B.full_flag B.hf)
      ⟨c m,mem_hull c B.hm.1.1,rfl⟩ ⟨c i,mem_hull c hi.1.1,rfl⟩
      (show B.flag f j ∈ L from ⟨_,mem_hull _ hj.1,rfl⟩)
    exact B.near_on hj (by rw [value,ha,add_dotProduct,smul_dotProduct,smul_dotProduct,B.miss,hi0,
      smul_zero,smul_zero,add_zero])
  obtain ⟨d,hd⟩ := mem_span_singleton.mp he
  rw [Loom.ratio,← hd,smul_dotProduct,B.hz,smul_eq_mul,mul_one]
  exact fun h => B.all_flag hi.1 (hd.symm.trans (by rw [h,zero_smul]))

theorem total : B.far.ncard + B.near.ncard = 7 :=
  (Set.ncard_sdiff_add_ncard_of_subset B.near_sub).trans B.sizeO

theorem charge : width b B.near + readWidth a (byCols P) B.near ≤ B.near.ncard := by
  apply B.projected _ rfl
  rw [perp_cols,B.hf]
  exact dy_rows (mem_span_singleton_self _) _

theorem cost : width b B.near + 2 ≤ B.near.ncard :=
  (Nat.add_le_add_left (B.two_reads Set.inter_subset_left B.many) _).trans B.charge

theorem decompose (Y : M F₃) (hv : v ∈ P) (q : V F₃) :
    (∑ i ∈ B.regular.toFinset, trace (b i*Y) • (B.flag f i ⬝ᵥ q) • a i *ᵥ v) =
    -(∑ i ∈ B.planePart.toFinset, trace (b i*Y) • (B.flag f i ⬝ᵥ q) • a i *ᵥ v) := by
  have hh := congrArg (fun U => U *ᵥ q) (B.sum_label B.hf hv Y)
  simp only [sum_mulVec,smul_mulVec,FiveLeaves.transit,dy_project,zero_mulVec] at hh
  have hd : B.planePart.toFinset ⊆ s.toFinset :=
    fun _ hi => Set.mem_toFinset.mpr (Set.mem_toFinset.mp hi).1
  apply eq_neg_of_add_eq_zero_left
  rw [show B.regular.toFinset = s.toFinset \ B.planePart.toFinset from by
    ext i;simp [FiveLeaves.regular,FiveLeaves.planePart],sum_sdiff hd]
  exact hh

theorem near_sum (Y : M F₃) (hv : v ∈ P) :
    (∑ i ∈ B.near.toFinset, trace (b i*Y) • B.value i • a i *ᵥ v) = 0 := by
  have hd : B.near.toFinset ⊆ B.regular.toFinset :=
    fun _ hi => Set.mem_toFinset.mpr (B.near_sub (Set.mem_toFinset.mp hi))
  rw [sum_subset hd]
  · simp only [value]
    rw [B.decompose Y hv x]
    apply neg_eq_zero.mpr
    apply sum_eq_zero
    intro i hi
    rw [B.one_ray (Set.mem_toFinset.mp hi),smul_dotProduct,B.miss,smul_zero,zero_smul,smul_zero]
  intro i hi ht
  have h0 : B.value i = 0 := by_contra fun h => ht (Set.mem_toFinset.mpr
    ⟨(Set.mem_toFinset.mp hi).1,by rw [seen,Set.mem_ofPred,B.read_x];exact h⟩)
  rw [h0,zero_smul,smul_zero]

theorem vertical (Y : M F₃) (hv : v ∈ P) :
    (∑ i ∈ B.regular.toFinset, trace (b i*Y) • B.ratio i • a i *ᵥ v) ∈ F₃ ∙ B.stem := by
  simp only [Loom.ratio]
  rw [B.decompose Y hv z]
  apply neg_mem
  apply Submodule.sum_mem
  intro i hi
  by_cases h : i ∈ B.crown
  · rw [← B.stem_source]
    exact smul_mem _ _ (smul_mem _ _ (h.2 _ hv))
  have hg : i ∈ B.ground := ⟨Set.mem_toFinset.mp hi,h⟩
  rw [(B.flag_zero B.hf).mpr (B.low hg).2,zero_dotProduct,zero_smul,smul_zero]
  exact zero_mem _

theorem out (hi : i ∈ B.regular) : ∃ v ∈ P, a i *ᵥ v ∉ F₃ ∙ B.stem := by
  by_contra! h
  have hh : B.source i ≤ F₃ ∙ B.stem := by
    rintro _ ⟨v,hv,rfl⟩
    exact h _ hv
  have he := (finrank_mono hh).trans (dim_line_le _)
  rw [B.source_dim hi] at he
  omega

theorem solo (hi : i ∈ B.far) (hY : Y ∈ perp (hull b (B.regular \ {i}))) :
    trace (b i*Y) = 0 := by
  obtain ⟨v,hv,hv'⟩ := B.out hi.1
  have hh := B.vertical Y hv
  rw [sum_eq_single_of_mem i (Set.mem_toFinset.mpr hi.1)] at hh
  · by_contra hn
    rw [Submodule.smul_mem_iff _ hn,Submodule.smul_mem_iff _ (B.far_on hi)] at hh
    exact hv' hh
  intro j hj hji
  rw [mem_perp_hull.mp hY j ⟨Set.mem_toFinset.mp hj,hji⟩,zero_smul]

theorem removed (hi : i ∈ B.far) : width b (B.regular \ {i}) = 4 := by
  have he : B.host ≤ hull b (B.regular \ {i}) := by
    apply hull_le.mpr
    intro j hj
    by_cases h : j = i
    · rw [h,← perp_perp (hull b _),mem_perp]
      exact fun _ hY => B.solo hi hY
    exact mem_hull _ ⟨hj,h⟩
  exact le_antisymm ((width_mono b Set.sdiff_subset).trans B.host_dim.le)
    (B.host_dim.ge.trans (finrank_mono he))

theorem far_nonempty : B.far.Nonempty := by
  by_contra h
  have he : B.regular = B.near := Set.Subset.antisymm
    (fun i hi => by_contra fun ht => h ⟨i,hi,ht⟩) B.near_sub
  have hc := B.charge
  rw [← he,B.regular_width,B.sizeO] at hc
  have := B.read_high
  omega

theorem sizes : width b B.near + 2 = B.near.ncard ∧ readWidth a (byCols P) B.near = 2 := by
  obtain ⟨i,hi⟩ := B.far_nonempty
  have ht : B.near ⊆ B.regular \ {i} := fun j hj =>
    ⟨B.near_sub hj,fun h => hi.2 ((show j = i from h) ▸ hj)⟩
  have hh := width_drop b ht
  rw [B.removed hi] at hh
  have := delete_size hi.1
  have := B.sizeO
  have := B.cost
  have := B.charge
  have : 2 ≤ readWidth a (byCols P) B.near := B.two_reads Set.inter_subset_left B.many
  omega

theorem cases : B.near.ncard = 4 ∨ B.near.ncard = 5 := by
  have hh := (read_mono a (byCols P) (show B.regular ⊆ B.near ∪ B.far by
    intro i hi;by_cases h : i ∈ B.near;exact Or.inl h;exact Or.inr ⟨hi,h⟩)).trans
    (read_union _ _ _ _)
  have := B.total
  have := B.sizes.2
  have := B.read_high
  have := read_le a (byCols P) B.far
  have := B.many
  unfold near at *
  omega

def isolated (B : Fringe a b c P s m f z x) (i j : I) (Y : M F₃) :=
  Y ∈ perp (hull b (B.regular \ {i,j})) ∧ trace (b i*Y) ≠ 0 ∧ trace (b j*Y) ≠ 0

theorem isolate (hi : i ∈ B.far) (hj : j ∈ B.far) (hne : i ≠ j) :
    ∃ Y, B.isolated i j Y := by
  let t := B.regular \ {i,j}
  have hw : width b t ≤ 3 := by
    have hu := width_drop b (show B.near ⊆ t from by
      intro k hk
      refine ⟨B.near_sub hk,fun h => ?_⟩
      rcases Set.mem_insert_iff.mp h with e|e
      · exact hi.2 (e ▸ hk)
      exact hj.2 ((show k = j from e) ▸ hk))
    have h₂ : t.ncard + ({i,j} : Set I).ncard = B.regular.ncard :=
      Set.ncard_sdiff_add_ncard_of_subset (show {i,j} ⊆ B.regular from
        Set.insert_subset hi.1 (Set.singleton_subset_iff.mpr hj.1))
    rw [Set.ncard_pair hne] at h₂
    have := B.sizes.1
    have := B.sizeO
    omega
  have h0 : b i ∉ hull b t := by
    intro h
    have he : hull b (B.regular \ {j}) ≤ hull b t := by
      refine hull_le.mpr fun k hk => ?_
      by_cases hh : k = i
      · exact hh ▸ h
      exact mem_hull _ ⟨hk.1,fun e => (Set.mem_insert_iff.mp e).elim hh hk.2⟩
    have := (B.removed hj).ge.trans ((finrank_mono he).trans hw)
    omega
  rw [← perp_perp (hull b t),mem_perp] at h0
  push Not at h0
  obtain ⟨Y,hY,hy⟩ := h0
  refine ⟨Y,hY,hy,fun hh => hy (B.solo hi ?_)⟩
  apply mem_perp_hull.mpr
  intro k hk
  by_cases he : k = j
  · exact he ▸ hh
  exact mem_perp_hull.mp hY _ ⟨hk.1,fun h => (Set.mem_insert_iff.mp h).elim hk.2 he⟩

abbrev bottom (B : Fringe a b c P s m f z x) := B.host ⊓ (peek B.stem).ker
def lean (B : Fringe a b c P s m f z x) (Y : M F₃) (i : I) := trace (b i*Y) • B.fresh i

theorem bottom_mem : X ∈ B.bottom ↔ X ∈ B.host ∧ X *ᵥ B.stem = 0 := Iff.rfl

theorem bottom_two : 2 ≤ finrank F₃ B.bottom := by
  obtain ⟨y,hy,hy'⟩ := B.supported_stem
  have hh : B.host.map (peek B.stem) ≤ normal (F₃ ∙ y) := by
    rintro _ ⟨X,hX,rfl⟩
    rw [normal_mem]
    intro p hp
    obtain ⟨d,rfl⟩ := mem_span_singleton.mp hp
    have hu := mem_perp'.mp hy' X hX
    rw [dy,mul_vecMulVec,trace_vecMulVec] at hu
    change X *ᵥ B.stem ⬝ᵥ (d • y) = 0
    rw [dotProduct_smul,hu,smul_zero]
  have ht := (finrank_mono hh).trans (plane_normal (finrank_span_singleton hy)).le
  have he := dim_map (peek B.stem) B.host
  rw [B.host_dim] at he
  unfold bottom
  omega

theorem few (hi : i ∈ B.far) (hj : j ∈ B.far) (hne : i ≠ j) (hy : B.isolated i j Y)
    (F : I → V F₃) :
    (∑ o ∈ B.regular.toFinset, trace (b o*Y) • F o) =
      trace (b i*Y) • F i + trace (b j*Y) • F j := by
  have hh : ({i,j} : Finset I) ⊆ B.regular.toFinset := by
    intro k hk
    simp only [mem_insert,mem_singleton] at hk
    rcases hk with rfl|rfl
    · exact Set.mem_toFinset.mpr hi.1
    exact Set.mem_toFinset.mpr hj.1
  rw [← sum_subset hh]
  · simp [hne]
  intro k hk hn
  have ht : k ∈ B.regular \ {i,j} := ⟨Set.mem_toFinset.mp hk,by simpa using hn⟩
  rw [mem_perp_hull.mp hy.1 _ ht,zero_smul]

theorem duo (hi : i ∈ B.far) (hj : j ∈ B.far) (hne : i ≠ j) (hy : B.isolated i j Y) :
    ∃ t : F₃, ∀ v ∈ P, a i *ᵥ v - t • (a j *ᵥ v) ∈ F₃ ∙ B.stem := by
  let r := trace (b i*Y) * B.ratio i
  let s := trace (b j*Y) * B.ratio j
  have hr : r ≠ 0 := mul_ne_zero hy.2.1 (B.far_on hi)
  refine ⟨-s / r,fun v hv => ?_⟩
  have hh := B.vertical Y hv
  rw [B.few hi hj hne hy,smul_smul,smul_smul] at hh
  rw [← Submodule.smul_mem_iff _ hr,smul_sub,smul_smul,
    show r * (-s/r) = -s by field_simp,neg_smul,sub_neg_eq_add]
  exact hh

theorem duality (hi : i ∈ B.far) (hj : j ∈ B.far) (hne : i ≠ j) (hy : B.isolated i j Y)
    (hX : X ∈ B.host) (hv : v ∈ P) :
    B.lean Y i *ᵥ X *ᵥ a i *ᵥ v + B.lean Y j *ᵥ X *ᵥ a j *ᵥ v = trace (X*Y) • v := by
  rw [lean,lean,smul_mulVec,smul_mulVec,← B.fresh_identity hX hv Y]
  exact (B.few hi hj hne hy (fun o => B.fresh o *ᵥ X *ᵥ a o *ᵥ v)).symm

theorem packet (hi : i ∈ B.far) (hj : j ∈ B.far) (hne : i ≠ j) (hy : B.isolated i j Y) :
    ∃ R : M F₃, ∀ X ∈ B.bottom, ∀ v ∈ P,
      R *ᵥ X *ᵥ a j *ᵥ v = trace (X*Y) • v := by
  obtain ⟨t,ht⟩ := B.duo hi hj hne hy
  refine ⟨B.lean Y j + t • B.lean Y i,fun X hX v hv => ?_⟩
  have hh := B.duality hi hj hne hy hX.1 hv
  obtain ⟨u,hu⟩ := mem_span_singleton.mp (ht v hv)
  rw [sub_eq_iff_eq_add'.mp hu.symm] at hh
  rw [mulVec_add,mulVec_smul,mulVec_smul,(B.bottom_mem.mp hX).2,smul_zero,add_zero,
    mulVec_smul] at hh
  rw [add_mulVec,smul_mulVec,add_comm]
  exact hh

def Clear (B : Fringe a b c P s m f z x) := ∀ X ∈ B.bottom, X.rank ≠ 1

theorem clear_kernel (hc : B.Clear) (hX : X ∈ B.bottom) (hX' : X ≠ 0) :
    X.mulVecLin.ker ≤ F₃ ∙ B.stem := by
  have hh := X.mulVecLin.finrank_range_add_finrank_ker
  rw [dimV] at hh
  have he : finrank F₃ X.mulVecLin.range ≠ 0 := by
    intro hz
    apply hX'
    rw [Matrix.ext_iff_mulVec]
    intro v
    rw [zero_mulVec]
    exact (Submodule.finrank_eq_zero.mp hz).le (LinearMap.mem_range_self X.mulVecLin v)
  have he' : finrank F₃ X.mulVecLin.range ≠ 1 := hc _ hX
  exact fun _ hv => Twin.line_of_mem (by omega) ((B.bottom_mem.mp hX).2 :
    B.stem ∈ X.mulVecLin.ker) B.stem_ne hv

theorem escapes (hi : i ∈ B.far) (hj : j ∈ B.far) (hne : i ≠ j) (hy : B.isolated i j Y)
    (hX : X ∈ B.bottom) (hX' : trace (X*Y) ≠ 0) :
    ∃ Z ∈ B.bottom, Z.rank = 1 ∧ trace (Z*Y) = 0 := by
  obtain ⟨R,hR⟩ := B.packet hi hj hne hy
  have hh : P ≤ R.mulVecLin.range := by
    intro v hv
    rw [← Submodule.smul_mem_iff _ hX',← hR _ hX _ hv]
    exact LinearMap.mem_range_self R.mulVecLin _
  have hk : finrank F₃ R.mulVecLin.ker ≤ 1 := by
    have hu := R.mulVecLin.finrank_range_add_finrank_ker
    rw [dimV] at hu
    have he : 2 ≤ finrank F₃ R.mulVecLin.range := B.plane.ge.trans (finrank_mono hh)
    omega
  have hp := dim_map (pairing Y) B.bottom
  have hl := Submodule.finrank_le (B.bottom.map (pairing Y))
  rw [finrank_self] at hl
  have := B.bottom_two
  obtain ⟨Z,hZ,hz⟩ := nonzero_of_dim (A := B.bottom ⊓ (pairing Y).ker) (by omega)
  have h0 : trace (Z*Y) = 0 := by rw [trace_mul_comm];exact hZ.2
  refine ⟨Z,hZ.1,?_,h0⟩
  have hg : (B.source j).map Z.mulVecLin ≤ R.mulVecLin.ker := by
    rintro _ ⟨_,⟨u,hu,rfl⟩,rfl⟩
    change R *ᵥ Z *ᵥ a j *ᵥ u = 0
    rw [hR _ hZ.1 _ hu,h0,zero_smul]
  have hv := (finrank_mono hg).trans hk
  have ha := dim_map Z.mulVecLin (B.source j)
  rw [B.source_dim hj.1] at ha
  obtain ⟨q,⟨hq,hq'⟩,hq0⟩ := nonzero_of_dim (A := B.source j ⊓ Z.mulVecLin.ker) (by omega)
  have hat : Apart F₃ B.stem q := by
    refine ⟨B.stem_ne,fun he => ?_⟩
    obtain ⟨u,hu,hu'⟩ := hq
    change a j *ᵥ u = q at hu'
    have hh := hR _ hX _ hu
    obtain ⟨d,hd⟩ := mem_span_singleton.mp he
    rw [hu',← hd,mulVec_smul,(B.bottom_mem.mp hX).2,smul_zero,mulVec_zero] at hh
    exact hq0 (hu'.symm.trans (by rw [(smul_eq_zero.mp hh.symm).resolve_left hX',mulVec_zero]))
  have hq : F₃ ∙ B.stem ⊔ F₃ ∙ q ≤ Z.mulVecLin.ker :=
    sup_le ((span_singleton_le_iff_mem _ _).mpr (B.bottom_mem.mp hZ.1).2)
      ((span_singleton_le_iff_mem _ _).mpr hq')
  have hd := Z.mulVecLin.finrank_range_add_finrank_ker
  rw [dimV] at hd
  have he : finrank F₃ Z.mulVecLin.range ≠ 0 := by
    intro he
    apply hz
    rw [Matrix.ext_iff_mulVec]
    intro v
    rw [zero_mulVec]
    exact (Submodule.finrank_eq_zero.mp he).le (LinearMap.mem_range_self Z.mulVecLin v)
  have := hat.dim.ge.trans (finrank_mono hq)
  change finrank F₃ Z.mulVecLin.range = 1
  omega

theorem couple_zero (hc : B.Clear) (hi : i ∈ B.far) (hj : j ∈ B.far)
    (hne : i ≠ j) (hy : B.isolated i j Y) (hX : X ∈ B.bottom) : trace (X*Y) = 0 := by
  by_contra hn
  obtain ⟨Z,hz,he,_⟩ := B.escapes hi hj hne hy hX hn
  exact hc _ hz he

theorem from_pair (hi : i ∈ B.far) (hX : X ∈ B.host)
    (hh : ∀ j ∈ B.far, i ≠ j → ∀ Y, B.isolated i j Y → trace (X*Y) = 0) :
    X ∈ hull b B.near := by
  let t := B.regular \ {i}
  have he : hull b t = B.host :=
    Submodule.eq_of_le_of_finrank_le (hull_mono b Set.sdiff_subset)
      (B.host_dim.le.trans (B.removed hi).ge)
  obtain ⟨w,hw,_⟩ := synth_with_support (Set.Subset.refl t) (he.ge hX)
  rw [← hw,synth,Fintype.linearCombination_apply]
  apply Submodule.sum_mem
  intro j hj
  by_cases hn : j.val ∈ B.near
  · exact smul_mem _ _ (mem_hull b hn)
  have hj : j.val ∈ B.far := ⟨j.property.1,hn⟩
  have hn : i ≠ j := (show j.val ≠ i from j.property.2).symm
  obtain ⟨Y,hY⟩ := B.isolate hi hj hn
  have ht := hh _ hj hn _ hY
  rw [← hw,synth,Fintype.linearCombination_apply,sum_mul,trace_sum,
    sum_eq_single j] at ht
  · rw [smul_mul_assoc,trace_smul,smul_eq_mul] at ht
    rw [(mul_eq_zero.mp ht).resolve_right hY.2.2,zero_smul]
    exact zero_mem _
  case h₁ => simp
  intro k _ hkj
  have hu : k.val ∈ B.regular \ {i,j.val} := by
    refine ⟨k.property.1,fun h => ?_⟩
    exact (Set.mem_insert_iff.mp h).elim k.property.2 (fun h => hkj (Subtype.ext h))
  change trace ((w k • b k) * Y) = 0
  rw [smul_mul_assoc,trace_smul,mem_perp_hull.mp hY.1 _ hu,smul_zero]

theorem restricted (hc : B.Clear) : B.bottom ≤ hull b B.near := by
  obtain ⟨i,hi⟩ := B.far_nonempty
  exact fun X hX => B.from_pair hi hX.1 fun _ hj h _ hY => B.couple_zero hc hi hj h hY hX

theorem reach (hc : B.Clear) (hw : B.near.ncard = 4) :
    finrank F₃ B.bottom = 2 ∧ finrank F₃ (B.host.map (peek B.stem)) = 2 ∧
    hull b B.near = B.bottom := by
  have hl := finrank_mono (B.restricted hc)
  have hu : finrank F₃ (hull b B.near) + 2 = 4 := B.sizes.1.trans hw
  have he : finrank F₃ B.bottom = 2 := le_antisymm (by omega) B.bottom_two
  refine ⟨he,?_,(Submodule.eq_of_le_of_finrank_le (B.restricted hc) (by omega)).symm⟩
  have hh : finrank F₃ (B.host.map (peek B.stem)) + finrank F₃ B.bottom = 4 :=
    (dim_map _ _).trans B.host_dim
  omega

theorem touches (hc : B.Clear) (hq : q ∉ F₃ ∙ B.stem) :
    2 ≤ finrank F₃ (B.bottom.map (peek q)) := by
  have ht := dim_map (peek q) B.bottom
  have he : B.bottom ⊓ (peek q).ker = ⊥ := by
    apply eq_bot_iff.mpr
    intro X hX
    by_contra hn
    exact hq (B.clear_kernel hc hX.1 hn hX.2)
  rw [he,finrank_bot,add_zero] at ht
  exact B.bottom_two.trans ht.ge

abbrev pack (B : Fringe a b c P s m f z x) (q : V F₃) :=
  perp B.host ⊓ byCols (normal (F₃ ∙ q))

theorem vanish_on (hv : v ⬝ᵥ q = 0) : v ∈ normal (F₃ ∙ q) := by
  rw [normal_mem]
  intro y hy
  obtain ⟨r,rfl⟩ := mem_span_singleton.mp hy
  rw [dotProduct_smul,hv,smul_zero]

theorem pack_dim (hc : B.Clear) (hq : q ≠ 0) (hp : B.stem ⬝ᵥ q = 0) :
    finrank F₃ (B.pack q) = 2 := by
  let L := normal (F₃ ∙ q)
  have he : perp (perp B.host ⊔ byCols L) = ⊥ := by
    apply eq_bot_iff.mpr
    intro X hX
    by_contra hn
    have hu : X ∈ B.host := (perp_perp _).le
      ((perp_anti (show perp B.host ≤ perp B.host ⊔ byCols L from le_sup_left)) hX)
    have hv : X ∈ perp (byCols L) := (perp_anti le_sup_right) hX
    have ht := (shadow.mp (vanishes.mpr hv)) _ (vanish_on hp)
    rw [perp_cols,show normal L = F₃ ∙ q from normal_normal _] at hv
    exact hc X ⟨hu,ht⟩ (pure_rows (finrank_span_singleton hq) le_rfl _ hv hn)
  have h₁ := perp_dim (perp B.host ⊔ byCols L)
  rw [he,finrank_bot] at h₁
  have h₂ := perp_dim B.host
  rw [B.host_dim] at h₂
  have ht := finrank_sup_add_finrank_inf_eq (perp B.host) (byCols L)
  rw [cols_dim,show finrank F₃ L = 2 from plane_normal (finrank_span_singleton hq)] at ht
  change finrank F₃ ↥(perp B.host ⊓ byCols L) = 2
  omega

theorem pack_sum (hc : B.Clear) {q₁ q₂ q₃ : V F₃}
    (h₁ : q₁ ≠ 0) (h₂ : q₂ ≠ 0) (h₃ : q₃ ≠ 0)
    (hp₁ : B.stem ⬝ᵥ q₁ = 0) (hp₂ : B.stem ⬝ᵥ q₂ = 0) (hp₃ : B.stem ⬝ᵥ q₃ = 0) :
    finrank F₃ ↥(B.pack q₁ ⊔ B.pack q₂ ⊔ B.pack q₃) ≤ 4 := by
  obtain ⟨y,hy,hy'⟩ := B.supported_stem
  have hor (q : V F₃) (hp : B.stem ⬝ᵥ q = 0) : dy B.stem y ∈ B.pack q :=
    ⟨hy',dy_cols (vanish_on hp) _⟩
  have hn := finrank_span_singleton (K := F₃) (dy_ne B.stem_ne hy)
  have he₁ := finrank_mono ((span_singleton_le_iff_mem _
    (B.pack q₁ ⊓ B.pack q₂ : Family F₃)).mpr ⟨hor _ hp₁,hor _ hp₂⟩)
  have he₂ := finrank_mono ((span_singleton_le_iff_mem _
    ((B.pack q₁ ⊔ B.pack q₂) ⊓ B.pack q₃ : Family F₃)).mpr
      ⟨mem_sup_left (hor _ hp₁),hor _ hp₃⟩)
  have hh := finrank_sup_add_finrank_inf_eq (B.pack q₁) (B.pack q₂)
  have ht := finrank_sup_add_finrank_inf_eq (B.pack q₁ ⊔ B.pack q₂) (B.pack q₃)
  rw [B.pack_dim hc h₁ hp₁,B.pack_dim hc h₂ hp₂] at hh
  rw [B.pack_dim hc h₃ hp₃] at ht
  omega

omit [Fintype I] in
theorem ternary_cover (a b : F₃) (h : b ≠ 0) : a = 0 ∨ a+b = 0 ∨ a-b = 0 :=
  (by decide : ∀ a b : F₃, b ≠ 0 → a = 0 ∨ a+b = 0 ∨ a-b = 0) a b h

theorem dyad_at (hc : B.Clear) (hq : q ∉ F₃ ∙ B.stem) :
    ∃ (d s' : V F₃), d ∈ F₃ ∙ B.stem ⊔ F₃ ∙ q ∧ d ∉ F₃ ∙ B.stem ∧
      s' ≠ 0 ∧ dy d s' ∈ perp B.host := by
  by_contra! h
  have ha : Apart F₃ B.stem q := ⟨B.stem_ne,hq⟩
  let L := F₃ ∙ B.stem ⊔ F₃ ∙ q
  obtain ⟨v,hv,hv'⟩ := line_shape (normal_line ha.dim)
  have he : L = normal (F₃ ∙ v) := by rw [← hv',normal_normal]
  have hp : B.stem ⬝ᵥ v = 0 :=
    normal_mem.mp (he.le (mem_sup_left (mem_span_singleton_self _))) _ (mem_span_singleton_self _)
  have hu : q ⬝ᵥ v = 0 :=
    normal_mem.mp (he.le (mem_sup_right (mem_span_singleton_self _))) _ (mem_span_singleton_self _)
  obtain ⟨u,hq',hu'⟩ := ha.symm.dual_first
  have h₁ : u ≠ 0 := fun h => one_ne_zero (hq'.symm.trans (by rw [h,dotProduct_zero]))
  have h₂ : u+v ≠ 0 := by
    intro h
    have := congrArg (fun z => q ⬝ᵥ z) h
    rw [dotProduct_add,hq',hu,dotProduct_zero,add_zero] at this
    contradiction
  have h₃ : u-v ≠ 0 := by
    intro h
    have := congrArg (fun z => q ⬝ᵥ z) h
    rw [dotProduct_sub,hq',hu,dotProduct_zero,sub_zero] at this
    contradiction
  have hw := B.pack_sum hc h₁ h₂ h₃ hu' (by rw [dotProduct_add,hu',hp,add_zero])
    (by rw [dotProduct_sub,hu',hp,sub_zero])
  have hs : leaves a b P s ≤ B.pack u ⊔ B.pack (u+v) ⊔ B.pack (u-v) := by
    refine leaves_le.mpr fun R hr X hx => ?_
    by_cases hz : X = 0
    · rw [hz];exact zero_mem _
    obtain ⟨d,y,_,hy,rfl⟩ := as_dy (pure_cols hr (B.long_block hr rfl) _ hx hz)
    have ht : dy d y ∈ leaves a b P s := leaf hr hx
    rw [B.linear_eq] at ht
    have hh : dy d y ∈ perp B.host := ht
    have hs : d ⬝ᵥ u = 0 ∨ d ⬝ᵥ (u+v) = 0 ∨ d ⬝ᵥ (u-v) = 0 := by
      by_cases hd : d ⬝ᵥ v = 0
      · have hd' : d ∈ L := he.ge (vanish_on hd)
        have hd₁ : d ∈ F₃ ∙ B.stem := by_contra fun hn => h d y hd' hn hy hh
        obtain ⟨t,rfl⟩ := mem_span_singleton.mp hd₁
        exact Or.inl (by rw [smul_dotProduct,hu',smul_zero])
      rw [dotProduct_add,dotProduct_sub]
      exact ternary_cover _ _ hd
    rcases hs with h|h|h
    · exact mem_sup_left (mem_sup_left ⟨hh,dy_cols (vanish_on h) _⟩)
    · exact mem_sup_left (mem_sup_right ⟨hh,dy_cols (vanish_on h) _⟩)
    exact mem_sup_right ⟨hh,dy_cols (vanish_on h) _⟩
  have hbad := B.dim.ge.trans ((finrank_mono hs).trans hw)
  omega

theorem bridge (hc : B.Clear) (hq : q ∉ F₃ ∙ B.stem) (hX : X ∈ B.host)
    (ht : X *ᵥ B.stem ∈ B.bottom.map (peek q)) : X *ᵥ q ∈ B.bottom.map (peek q) := by
  obtain ⟨d,y,hd,hd',hy,he⟩ := B.dyad_at hc hq
  obtain ⟨_,hu,_,hv,h⟩ := Submodule.mem_sup.mp hd
  obtain ⟨u,rfl⟩ := mem_span_singleton.mp hu
  obtain ⟨v,rfl⟩ := mem_span_singleton.mp hv
  have hv : v ≠ 0 := by
    intro hz
    rw [hz,zero_smul,add_zero] at h
    exact hd' (mem_span_singleton.mpr ⟨_,h⟩)
  have hh (Y : M F₃) (hY : Y ∈ B.host) :
      u * (Y *ᵥ B.stem ⬝ᵥ y) + v * (Y *ᵥ q ⬝ᵥ y) = 0 := by
    have := mem_perp'.mp he Y hY
    rwa [dy,mul_vecMulVec,trace_vecMulVec,← h,mulVec_add,mulVec_smul,mulVec_smul,
      add_dotProduct,smul_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul] at this
  have hL : B.bottom.map (peek q) ≤ normal (F₃ ∙ y) := by
    rintro _ ⟨Y,hY,rfl⟩
    have ht := hh Y hY.1
    rw [(B.bottom_mem.mp hY).2,zero_dotProduct,mul_zero,zero_add] at ht
    exact vanish_on ((mul_eq_zero.mp ht).resolve_left hv)
  have heq := Submodule.eq_of_le_of_finrank_le hL
    ((plane_normal (finrank_span_singleton hy)).le.trans (B.touches hc hq))
  have hu : X *ᵥ B.stem ⬝ᵥ y = 0 := normal_mem.mp (hL ht) _ (mem_span_singleton_self _)
  have hm := hh X hX
  rw [hu,mul_zero,zero_add] at hm
  exact heq.ge (vanish_on ((mul_eq_zero.mp hm).resolve_left hv))

theorem common (hc : B.Clear) (hw : B.near.ncard = 4) (hq : q ∉ F₃ ∙ B.stem) :
    ∃ X ∈ B.host, X *ᵥ B.stem ≠ 0 ∧ X *ᵥ B.stem ∈ B.bottom.map (peek q) := by
  have hh := dim_inter (B.host.map (peek B.stem)) (B.bottom.map (peek q))
  rw [(B.reach hc hw).2.1,dimV] at hh
  have := B.touches hc hq
  obtain ⟨_,⟨⟨X,hX,rfl⟩,ht⟩,hne⟩ := nonzero_of_dim
    (A := B.host.map (peek B.stem) ⊓ B.bottom.map (peek q)) (by omega)
  exact ⟨X,hX,hne,ht⟩

theorem transport (hc : B.Clear) (hq : q ∈ B.source j)
    (hX : X ∈ B.host) (ht : X *ᵥ B.stem ∈ B.bottom.map (peek q))
    {R : M F₃} (hr : ∀ Z ∈ B.bottom, ∀ v ∈ P, R *ᵥ Z *ᵥ a j *ᵥ v = 0)
    (hv : v ∈ P) : R *ᵥ X *ᵥ a j *ᵥ v = 0 := by
  have hk (w : V F₃) (hw : w ∈ B.source j) : B.bottom.map (peek w) ≤ R.mulVecLin.ker := by
    obtain ⟨u,hu,rfl⟩ := hw
    rintro _ ⟨Z,hZ,rfl⟩
    exact hr _ hZ _ hu
  let d := a j *ᵥ v
  have hd : d ∈ B.source j := ⟨v,hv,rfl⟩
  by_cases h : d ∈ F₃ ∙ B.stem
  · obtain ⟨t,he⟩ := mem_span_singleton.mp h
    have hh : X *ᵥ d ∈ B.bottom.map (peek q) := by rw [← he,mulVec_smul];exact smul_mem _ _ ht
    exact hk q hq hh
  by_cases he : R.mulVecLin.ker = ⊤
  · exact he.ge Submodule.mem_top
  have hu := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr he)
  rw [finrank_top,dimV] at hu
  have hd' := Submodule.eq_of_le_of_finrank_le (hk _ hd) (le_trans
    (show finrank F₃ R.mulVecLin.ker ≤ 2 by omega) (B.touches hc h))
  exact hk _ hd (B.bridge hc h hX (hd'.ge (hk _ hq ht)))

theorem shadow_packet (hi : i ∈ B.far) (hj : j ∈ B.far) (hne : i ≠ j)
    (hy : B.isolated i j Y) :
    ∃ R : M F₃, ∀ X ∈ B.host, ∀ v ∈ P, ∃ d : F₃,
      R *ᵥ X *ᵥ a j *ᵥ v + d • (B.lean Y i *ᵥ X *ᵥ B.stem) = trace (X*Y) • v := by
  obtain ⟨t,ht⟩ := B.duo hi hj hne hy
  refine ⟨B.lean Y j + t • B.lean Y i,fun X hX v hv => ?_⟩
  have hh := B.duality hi hj hne hy hX hv
  obtain ⟨d,hd⟩ := mem_span_singleton.mp (ht v hv)
  refine ⟨d,?_⟩
  rw [sub_eq_iff_eq_add'.mp hd.symm,mulVec_add,mulVec_smul,mulVec_smul,mulVec_add,
    mulVec_smul,mulVec_smul] at hh
  rw [add_mulVec,smul_mulVec,← hh]
  abel

theorem packet_test (hi : i ∈ B.far) (hj : j ∈ B.far) (hne : i ≠ j)
    (hy : B.isolated i j Y) (hc : B.Clear) (hq : q ∈ B.source j)
    (hX : X ∈ B.host) (ht : X *ᵥ B.stem ∈ B.bottom.map (peek q)) :
    trace (X*Y) = 0 := by
  obtain ⟨R,hR⟩ := B.shadow_packet hi hj hne hy
  have hr : ∀ Z ∈ B.bottom, ∀ v ∈ P, R *ᵥ Z *ᵥ a j *ᵥ v = 0 := by
    intro Z hZ v hv
    obtain ⟨d,hd⟩ := hR _ hZ.1 _ hv
    rw [B.couple_zero hc hi hj hne hy hZ,(B.bottom_mem.mp hZ).2,mulVec_zero,smul_zero,
      add_zero,zero_smul] at hd
    exact hd
  by_contra hn
  have he : P ≤ F₃ ∙ (B.lean Y i *ᵥ X *ᵥ B.stem) := by
    intro v hv
    obtain ⟨d,hd⟩ := hR _ hX _ hv
    rw [B.transport hc hq hX ht hr hv,zero_add] at hd
    rw [← Submodule.smul_mem_iff _ hn]
    exact mem_span_singleton.mpr ⟨d,hd⟩
  have := B.plane.ge.trans ((finrank_mono he).trans (dim_line_le _))
  omega

theorem scar (hw : B.near.ncard = 4) : ∃ X ∈ B.bottom, X.rank = 1 := by
  by_contra! h
  obtain ⟨j,hj⟩ := B.far_nonempty
  obtain ⟨v,hv,hv'⟩ := B.out hj.1
  obtain ⟨X,hX,hX',ht⟩ := B.common h hw hv'
  apply hX'
  apply (B.bottom_mem.mp ((B.reach h hw).2.2.le (B.from_pair hj hX ?_))).2
  intro i hi hne Y hY
  have hy : B.isolated i j Y := by
    rw [isolated,Set.pair_comm]
    exact ⟨hY.1,hY.2.2,hY.2.1⟩
  exact B.packet_test hi hj hne.symm hy h ⟨v,hv,rfl⟩ hX ht

def tune (B : Fringe a b c P s m f z x) (R : M F₃) (i : I) := B.fresh i - B.ratio i • R

theorem tuned (hX : X ∈ B.bottom) (R Y : M F₃) (hv : v ∈ P) :
    (∑ i ∈ B.regular.toFinset, trace (b i*Y) • B.tune R i *ᵥ X *ᵥ a i *ᵥ v) =
      trace (X*Y) • v := by
  obtain ⟨d,hd⟩ := mem_span_singleton.mp (B.vertical Y hv)
  have he := congrArg (fun z => R *ᵥ X *ᵥ z) hd
  simp only [mulVec_sum,mulVec_smul,(B.bottom_mem.mp hX).2,mulVec_zero,smul_zero] at he
  simp only [tune,sub_mulVec,smul_mulVec,smul_sub,sum_sub_distrib,
    B.fresh_identity hX.1 hv Y,← he,sub_zero]

theorem tuned_zero (hX : X ∈ B.bottom) (hr : X.rank = 1) (hj : j ∈ B.far)
    {R : M F₃} (hR : B.tune R j = 0) (hi : i ∈ B.far) (hv : v ∈ P) :
    B.tune R i *ᵥ X *ᵥ a i *ᵥ v = 0 := by
  by_cases hh : i = j
  · rw [hh,hR,zero_mulVec]
  obtain ⟨Y,hY⟩ := B.isolate hi hj hh
  have he (p : V F₃) (hp : p ∈ P) :
      trace (b i*Y) • (B.tune R i *ᵥ X *ᵥ a i *ᵥ p) = trace (X*Y) • p := by
    have hu := B.tuned hX R Y hp
    rw [B.few hi hj hh hY,hR,zero_mulVec,smul_zero,add_zero] at hu
    exact hu
  have ht : trace (X*Y) = 0 := by
    by_contra hn
    obtain ⟨d,e,_,_,h⟩ := as_dy hr
    have hm : P ≤ F₃ ∙ (B.tune R i *ᵥ d) := by
      intro p hp
      rw [← Submodule.smul_mem_iff _ hn,← he _ hp,h,dy_project,mulVec_smul]
      exact smul_mem _ _ (smul_mem _ _ (mem_span_singleton_self _))
    have := B.plane.ge.trans ((finrank_mono hm).trans (dim_line_le _))
    omega
  have hh := he _ hv
  rw [ht,zero_smul] at hh
  exact (smul_eq_zero.mp hh).resolve_left hY.2.1

def moment (B : Fringe a b c P s m f z x) (y : V F₃) (i : I) (v : V F₃) :=
  B.value i * (y ⬝ᵥ a i *ᵥ v)

theorem centered (y : V F₃) (Y : M F₃) (hv : v ∈ P) :
    (∑ i ∈ B.near.toFinset, trace (b i*Y) * B.moment y i v) = 0 := by
  have hh := congrArg (fun w => y ⬝ᵥ w) (B.near_sum Y hv)
  simpa only [dotProduct_sum,dotProduct_smul,smul_eq_mul,dotProduct_zero,moment] using hh

theorem compressed (hX : X ∈ B.bottom) (hr : X.rank = 1) (he : X = dy q y) :
    ∃ r : I → V F₃, ∀ Y : M F₃, ∀ v ∈ P,
      (∑ i ∈ B.near.toFinset, (trace (b i*Y) * B.moment y i v) • r i) =
        trace (X*Y) • v := by
  obtain ⟨j,hj⟩ := B.far_nonempty
  let R := (B.ratio j)⁻¹ • B.fresh j
  have hR : B.tune R j = 0 := by
    rw [tune,show R = _ from rfl,smul_inv_smul₀ (B.far_on hj),sub_self]
  refine ⟨fun i => (B.value i)⁻¹ • B.tune R i *ᵥ q,fun Y v hv => ?_⟩
  rw [← B.tuned hX R Y hv]
  have hs : B.near.toFinset ⊆ B.regular.toFinset :=
    fun i hi => Set.mem_toFinset.mpr (B.near_sub (Set.mem_toFinset.mp hi))
  rw [← sum_subset hs (f := fun i => trace (b i*Y) • (B.tune R i *ᵥ X *ᵥ a i *ᵥ v))]
  · apply sum_congr rfl
    intro i hi
    rw [he,dy_project,mulVec_smul,moment,smul_smul,smul_smul]
    congr 1
    have := B.near_on (Set.mem_toFinset.mp hi)
    field_simp
  intro i hi hn
  rw [B.tuned_zero hX hr hj hR (show i ∈ B.far from
    ⟨Set.mem_toFinset.mp hi,fun h => hn (Set.mem_toFinset.mpr h)⟩) hv,smul_zero]

theorem separator (hw : B.near.ncard = 4) (hi : i ∈ B.near) (hj : j ∈ B.near) (hne : i ≠ j) :
    ∃ Y : M F₃, trace (b i*Y) ≠ 0 ∧ trace (b j*Y) = 0 := by
  by_contra! h
  have he : b i ∈ F₃ ∙ (b j) := by
    rw [← perp_perp (F₃ ∙ b j),mem_perp]
    intro Y hy
    by_contra hh
    exact h Y hh (mem_perp'.mp hy _ (mem_span_singleton_self _))
  obtain ⟨_,_,H,ht⟩ := trim_one B.toFrame rfl hi hne he
  have hz : dy x f ∈ perp (byCols P) := by rw [perp_cols,B.hf];exact dy_rows (mem_span_singleton_self _) _
  have hh := H.label_min H.eight hz ht (show (B.near \ {j}).Nonempty from ⟨i,hi,hne⟩)
  change 4 ≤ (B.near \ {j}).ncard at hh
  have := delete_size hj
  omega

structure Block (i j k o : I) : Prop where
  hi : i ∈ B.near
  hj : j ∈ B.near
  hk : k ∈ B.near
  ho : o ∈ B.near
  hij : i ≠ j
  hik : i ≠ k
  hio : i ≠ o
  hjk : j ≠ k
  hjo : j ≠ o
  hko : k ≠ o
  four : B.near.ncard = 4

theorem block (hw : B.near.ncard = 4) (hi : i ∈ B.near) (hj : j ∈ B.near) (hne : i ≠ j) :
    ∃ k o, B.Block i j k o := by
  have hh := Set.ncard_sdiff_add_ncard_of_subset (show {i,j} ⊆ B.near from
    Set.insert_subset hi (Set.singleton_subset_iff.mpr hj))
  rw [Set.ncard_pair hne,hw] at hh
  obtain ⟨k,o,hko,he⟩ := Set.ncard_eq_two.mp (show (B.near \ {i,j}).ncard = 2 by omega)
  have hk := he.ge (Set.mem_insert k {o})
  have ho := he.ge (Set.mem_insert_of_mem k (Set.mem_singleton o))
  exact ⟨k,o,hi,hj,hk.1,ho.1,hne,by grind,by grind,by grind,by grind,hko,hw⟩

namespace Block

variable {B : Fringe a b c P s m f z x} (G : B.Block i j k o)
include G

theorem flip : B.Block i j o k :=
  ⟨G.hi,G.hj,G.ho,G.hk,G.hij,G.hio,G.hik,G.hjo,G.hjk,G.hko.symm,G.four⟩
theorem pivot : B.Block i o j k :=
  ⟨G.hi,G.ho,G.hj,G.hk,G.hio,G.hij,G.hik,G.hjo.symm,G.hko.symm,G.hjk,G.four⟩

theorem sum {E : Type} [AddCommMonoid E] (g : I → E) :
    (∑ i ∈ B.near.toFinset, g i) = g i + g j + g k + g o := by
  have ht : B.near = {i,j,k,o} := by
    symm
    apply Set.eq_of_subset_of_ncard_le
    · exact Set.insert_subset G.hi (Set.insert_subset G.hj (Set.insert_subset G.hk
        (Set.singleton_subset_iff.mpr G.ho)))
    rw [G.four,Set.ncard_insert_of_notMem (by simp [G.hij,G.hik,G.hio]),
      Set.ncard_insert_of_notMem (by simp [G.hjk,G.hjo]),Set.ncard_pair G.hko]
    exact Set.toFinite _
  have he : B.near.toFinset = {i,j,k,o} := by ext;simp [ht]
  rw [he]
  simp [G.hij,G.hik,G.hio,G.hjk,G.hjo,G.hko,add_assoc]

end Block

structure Beam (y : V F₃) (X : M F₃) (r : I → V F₃) : Prop where
  live : X ≠ 0
  result : ∀ Y : M F₃, ∀ v ∈ P,
      (∑ i ∈ B.near.toFinset, (trace (b i*Y) * B.moment y i v) • r i) =
        trace (X*Y) • v

variable {B : Fringe a b c P s m f z x} {r : I → V F₃}

namespace Block

variable (G : B.Block i j k o)
include G

theorem single (hv : v ∈ P) (hk : B.moment y k v = 0) (ho : B.moment y o v = 0) :
    B.moment y i v = 0 := by
  obtain ⟨Y,hi,hj⟩ := B.separator G.four G.hi G.hj G.hij
  have he := B.centered y Y hv
  rw [G.sum,hk,ho,hj,zero_mul,mul_zero,mul_zero,add_zero,add_zero,add_zero] at he
  exact (mul_eq_zero.mp he).resolve_left hi

theorem twist : B.Block j i k o :=
  ⟨G.hj,G.hi,G.hk,G.ho,G.hij.symm,G.hjk,G.hjo,G.hik,G.hio,G.hko,G.four⟩

theorem pair (H : B.Beam y X r) (hv : v ∈ P) (hk : B.moment y k v = 0)
    (ho : B.moment y o v = 0) : v = 0 := by
  by_contra hn
  apply H.live
  apply Matrix.ext_iff_trace_mul_right.mpr
  intro Y
  rw [zero_mul,trace_zero]
  have he := H.result Y v hv
  rw [G.sum,G.single hv hk ho,G.twist.single hv hk ho,hk,ho] at he
  exact (smul_eq_zero.mp (show trace (X*Y) • v = 0 by simpa using he.symm)).resolve_right hn

end Block

theorem away (B : Fringe a b c P s m f z x) (y : V F₃) (i : I) :
    ∃ v ∈ P, v ≠ 0 ∧ B.moment y i v = 0 := by
  let r := spot (y ᵥ* a i) P
  have hh := r.finrank_range_add_finrank_ker
  have hd := Submodule.finrank_le r.range
  rw [finrank_self] at hd
  rw [B.plane] at hh
  obtain ⟨u,hu,hu'⟩ := nonzero_of_dim (A := r.ker) (by omega)
  refine ⟨u.val,u.property,fun h => hu' (Subtype.ext h),?_⟩
  rw [moment,dotProduct_mulVec,dotProduct_comm,show u.val ⬝ᵥ (y ᵥ* a i) = 0 from hu,mul_zero]

namespace Block

variable (G : B.Block i j k o) (H : B.Beam y X r)
include G H

theorem bend : (r i - r j) ∈ P ∧ B.moment y k (r i - r j) = 0 := by
  obtain ⟨v,hv,hv',hk⟩ := B.away y k
  obtain ⟨Y,hi,ho⟩ := B.separator G.four G.hi G.ho G.hio
  have he := B.centered y Y hv
  rw [G.sum,hk,ho,mul_zero,zero_mul,add_zero,add_zero] at he
  have hx := H.result Y v hv
  rw [G.sum,hk,ho,mul_zero,zero_mul,zero_smul,zero_smul,add_zero,add_zero,eq_neg_of_add_eq_zero_right he,
    neg_smul,← sub_eq_add_neg,← smul_sub] at hx
  have hu : B.moment y i v ≠ 0 := fun hh => hv' (G.twist.pivot.pair H hv hh hk)
  obtain ⟨d,hd⟩ : ∃ d : F₃, d • v = r i - r j :=
    mem_span_singleton.mp (by
      rw [← Submodule.smul_mem_iff _ (mul_ne_zero hi hu),hx]
      exact smul_mem _ _ (mem_span_singleton_self _))
  refine ⟨hd ▸ P.smul_mem _ hv,?_⟩
  rw [← hd,moment,mulVec_smul,dotProduct_smul,smul_eq_mul,mul_left_comm,← moment,hk,mul_zero]

theorem bend_eq : r i = r j := by
  have he := G.bend H
  exact sub_eq_zero.mp (G.pair H he.1 he.2 (G.flip.bend H).2)

end Block

theorem Beam.constant_forces (H : B.Beam y X r) (hw : B.near.ncard = 4) : False := by
  obtain ⟨j,hj⟩ := (Set.ncard_pos (Set.toFinite _)).mp (show 0 < B.near.ncard by omega)
  have he (i : I) (hi : i ∈ B.near.toFinset) : r i = r j := by
    by_cases h : i = j
    · rw [h]
    obtain ⟨k,o,G⟩ := B.block hw (Set.mem_toFinset.mp hi) hj h
    exact G.bend_eq H
  obtain ⟨v,hv,hv',_⟩ := B.away y j
  apply H.live
  apply Matrix.ext_iff_trace_mul_right.mpr
  intro Y
  rw [zero_mul,trace_zero]
  have hz : trace (X*Y) • v = 0 := by
    rw [← H.result Y v hv,← zero_smul F₃ (r j),← B.centered y Y hv,sum_smul]
    exact sum_congr rfl fun i hi => by rw [he i hi]
  exact (smul_eq_zero.mp hz).resolve_right hv'

theorem five (B : Fringe a b c P s m f z x) : B.near.ncard = 5 := by
  refine B.cases.resolve_left fun hw => ?_
  obtain ⟨X,hX,hr⟩ := B.scar hw
  obtain ⟨q,y,_,_,he⟩ := as_dy hr
  obtain ⟨r,h⟩ := B.compressed hX hr he
  exact Beam.constant_forces (B := B) (y := y) (X := X) (r := r)
    ⟨fun h => by rw [h,Matrix.rank_zero] at hr;omega,h⟩ hw

end Fringe

namespace FiveLeaves

theorem seven_config (D : FiveLeaves a b c P s) (hd : D.regular.ncard = 7) :
    ∃ (m : I) (f z x : V F₃) (B : Fringe a b c P s m f z x),
      B.near.ncard = 5 ∧ B.far.ncard = 2 ∧ readWidth a (byCols P) B.near = 2 ∧
        width b B.near = 3 ∧ readWidth a (byCols P) D.regular = 4 := by
  obtain ⟨m,f,z,H⟩ := D.loom hd
  obtain ⟨x,B⟩ := H.fringe
  have hh := (read_mono a (byCols P) (show B.regular ⊆ B.near ∪ B.far by
    intro i hi;by_cases h : i ∈ B.near;exact Or.inl h;exact Or.inr ⟨hi,h⟩)).trans
    (read_union _ _ _ _)
  have := B.five
  have := B.total
  have := B.sizes.1
  have := B.sizes.2
  have := B.read_high
  have := read_le a (byCols P) B.far
  refine ⟨m,f,z,x,B,B.five,by omega,B.sizes.2,by omega,?_⟩
  change readWidth a (byCols P) B.regular = 4
  omega

end FiveLeaves

namespace Fringe

variable (B : Fringe a b c P s m f z x)
variable {l d' e' i' j' k' : I}

abbrev stalk (_ : Fringe a b c P s m f z x) := (hull a (s ∩ seen c (dy x f))).map (carve P)

theorem stalk_dim : finrank F₃ B.stalk = 2 := (carve_size _ _ _).trans B.sizes.2

theorem stalk_mem (hi : i ∈ B.near) : B.raw i ∈ B.stalk := ⟨_,mem_hull _ hi,rfl⟩

theorem raw_ne (hi : i ∈ B.regular) : B.raw i ≠ 0 := by
  obtain ⟨v,hv,he⟩ := B.out hi
  exact fun h => he (by rw [show a i *ᵥ v = 0 from DFunLike.congr_fun h ⟨v,hv⟩];exact zero_mem _)

structure Repeat (i j : I) : Prop where
  hi : i ∈ B.near
  hj : j ∈ B.near
  ne : i ≠ j
  eq : B.raw j ∈ F₃ ∙ B.raw i

theorem pip : ∃ i j, B.Repeat i j := by
  let g (i : B.near) : B.stalk := ⟨B.raw i,B.stalk_mem i.property⟩
  let f' (z : B.near × Bool) : B.stalk := (if z.2 then 1 else -1 : F₃) • g z.1
  have hn : ¬Function.Injective f' := by
    intro hi
    let : Finite (P →ₗ[F₃] V F₃) := Finite.of_injective _
      (show Function.Injective (fun M : P →ₗ[F₃] V F₃ => (M : P → V F₃)) from fun _ _ h => DFunLike.ext' h)
    have hc := Nat.card_le_card_of_injective f' hi
    rw [Nat.card_prod,Module.natCard_eq_pow_finrank (K := F₃) (V := B.stalk),
      B.stalk_dim,Nat.card_eq_fintype_card (α := F₃),show Fintype.card F₃ = 3 from ZMod.card 3,
      Nat.card_eq_fintype_card (α := Bool),Fintype.card_bool,Nat.card_eq_fintype_card,
      Set.fintypeCard_eq_ncard,B.five] at hc
    omega
  unfold Function.Injective at hn
  push Not at hn
  obtain ⟨⟨i,r⟩,⟨j,t⟩,he,hij⟩ := hn
  have he' : (if r then 1 else -1 : F₃) • B.raw i = (if t then 1 else -1 : F₃) • B.raw j :=
    congrArg Subtype.val he
  refine ⟨i,j,i.property,j.property,?_,?_⟩
  · intro h
    obtain rfl : i = j := Subtype.ext h
    have hu := smul_left_injective F₃ (B.raw_ne (B.near_sub i.property)) he'
    obtain rfl : r = t := (show ∀ x y : Bool, (if x then 1 else -1 : F₃) =
      (if y then 1 else -1 : F₃) → x = y by decide) r t hu
    exact hij rfl
  rw [← Submodule.smul_mem_iff _ (show (if t then 1 else -1 : F₃) ≠ 0 by cases t <;> decide),← he']
  exact smul_mem _ _ (mem_span_singleton_self _)

include B in
theorem atom_cap (ht : t ⊆ s) (h : readWidth a (byCols P) t ≤ 1) : t.ncard ≤ 2 := by
  by_contra! hh
  have := B.two_reads ht
  have : t.ncard = 3 := by omega
  obtain ⟨hl,hu⟩ := Edge.one_read B.formula B.plane B.active_eq.le ht h
  have hd : hull c s ≤ hull c (s \ t) := by
    refine hull_le.mpr fun i hi => ?_
    rw [← perp_perp (hull c _),mem_perp]
    intro Z hZ
    by_contra hn
    have hs : s ∩ seen c Z ⊆ t :=
      fun j hj => by_contra fun hj' => hj.2 (mem_perp_hull.mp hZ j ⟨hj.1,hj'⟩)
    have := (B.label_min B.toFrame.eight (perp_anti hl hZ) rfl ⟨i,hi,hn⟩).trans
      (Set.ncard_mono hs)
    omega
  have := B.short.ge.trans (finrank_mono hd)
  have := B.size
  unfold width at *
  omega

def arc (B : Fringe a b c P s m f z x) (i : I) := B.value i • B.raw i
theorem arc_mem (hi : i ∈ B.near) : B.arc i ∈ B.stalk := smul_mem _ _ (B.stalk_mem hi)
theorem arc_ne (hi : i ∈ B.near) : B.arc i ≠ 0 :=
  smul_ne_zero (B.near_on hi) (B.raw_ne (B.near_sub hi))

theorem cap (L : Submodule F₃ (P →ₗ[F₃] V F₃)) (hl : finrank F₃ L ≤ 1) (ht : t ⊆ B.near)
    (hu : ∀ i ∈ t, B.arc i ∈ L) : t.ncard ≤ 2 := by
  apply B.atom_cap (ht.trans Set.inter_subset_left)
  rw [← carve_size]
  refine (finrank_mono (Submodule.map_le_iff_le_comap.mpr (hull_le.mpr ?_))).trans hl
  intro i hi
  exact (L.smul_mem_iff (B.near_on (ht hi))).mp (hu _ hi)

theorem span_arc (hi : i ∈ B.near) : ∃ j ∈ B.near, Apart F₃ (B.arc i) (B.arc j) := by
  by_contra! h
  have := B.cap _ (dim_line_le (B.arc i)) (Set.Subset.refl B.near)
    (fun j hj => by_contra fun hh => h j hj ⟨B.arc_ne hi,hh⟩)
  have := B.five
  omega

abbrev pool (B : Fringe a b c P s m f z x) :=
  Fintype.linearCombination F₃ (fun i : B.near => B.arc i)

abbrev unit (B : Fringe a b c P s m f z x) (i : I) := fun j : B.near =>
  if j.val = i then (1 : F₃) else 0

theorem unit_raw (hi : i ∈ B.near) : B.pool (B.unit i) = B.arc i := by
  rw [pool,Fintype.linearCombination_apply,sum_eq_single (⟨i,hi⟩ : B.near)]
  · simp [unit]
  · intro j _ hj
    rw [unit,ite_eq_right (show j.val ≠ i from fun h => hj (Subtype.ext h)),zero_smul]
  simp

theorem fill : B.pool.ker ≤ (words b B.near).range := by
  have he : (words b B.near).range ≤ B.pool.ker := by
    rintro _ ⟨Y,rfl⟩
    rw [LinearMap.mem_ker,pool,Fintype.linearCombination_apply]
    apply LinearMap.ext
    intro v
    rw [LinearMap.sum_apply]
    have ht := B.near_sum Y v.property
    rw [sum_subtype (p := (· ∈ B.near)) _ (fun i => Set.mem_toFinset)
      (fun i => trace (b i*Y) • B.value i • a i *ᵥ v.val)] at ht <;> try infer_instance
    refine Eq.trans ?_ ht
    exact sum_congr (by ext;simp) fun _ _ => rfl
  refine (Submodule.eq_of_le_of_finrank_le he ?_).ge
  obtain ⟨i,hi⟩ := Set.nonempty_of_ncard_ne_zero (show B.near.ncard ≠ 0 by rw [B.five];decide)
  obtain ⟨j,hj,h⟩ := B.span_arc hi
  have hd := h.dim.ge.trans (finrank_mono (show F₃ ∙ B.arc i ⊔ F₃ ∙ B.arc j ≤ B.pool.range from
    sup_le ((span_singleton_le_iff_mem _ _).mpr ⟨_,B.unit_raw hi⟩)
      ((span_singleton_le_iff_mem _ _).mpr ⟨_,B.unit_raw hj⟩)))
  have ht := B.pool.finrank_range_add_finrank_ker
  rw [finrank_pi,Set.fintypeCard_eq_ncard,B.five] at ht
  have hu := B.sizes.1.trans B.five
  rw [read_rank]
  omega

theorem row (y : V F₃) (i : I) (hv : v ∈ P) :
    B.moment y i v = y ⬝ᵥ B.arc i ⟨v,hv⟩ := by
  rw [arc,LinearMap.smul_apply,dotProduct_smul]
  rfl

theorem pulse (hi : i ∈ B.near) (hj : j ∈ B.near) (hk : k ∈ B.near)
    (h : Apart F₃ (B.arc j) (B.arc k)) (hij : i ≠ j) (hik : i ≠ k) :
    ∃ Y : M F₃, trace (b i*Y) ≠ 0 ∧
      ∀ o ∈ B.near, o ≠ i → o ≠ j → o ≠ k → trace (b o*Y) = 0 := by
  obtain ⟨d,e,he⟩ := h.expand B.stalk_dim (B.arc_mem hj) (B.arc_mem hk) (B.arc_mem hi)
  have hw : B.unit i - (d • B.unit j + e • B.unit k) ∈ B.pool.ker := by
    rw [LinearMap.mem_ker,map_sub,map_add,map_smul,map_smul,B.unit_raw hi,B.unit_raw hj,
      B.unit_raw hk,he,sub_self]
  obtain ⟨Y,hY⟩ := B.fill hw
  have hh (o) (ho : o ∈ B.near) : trace (b o*Y) =
      B.unit i ⟨o,ho⟩ - (d * B.unit j ⟨o,ho⟩ + e * B.unit k ⟨o,ho⟩) := congrFun hY ⟨o,ho⟩
  refine ⟨Y,by rw [hh i hi];simp [unit,hij,hik],fun o ho hoi hoj hok => ?_⟩
  rw [hh o ho];simp [unit,hoi,hoj,hok]

section

variable {B : Fringe a b c P s m f z x} {r : I → V F₃}

namespace Beam

variable (H : B.Beam y X r)
include H

theorem unique (hi : i ∈ B.near) (hj : j ∈ B.near) (h : Apart F₃ (B.arc i) (B.arc j))
    (hv : v ∈ P) (h₁ : B.moment y i v = 0) (h₂ : B.moment y j v = 0) : v = 0 := by
  by_contra hn
  apply H.live
  apply Matrix.ext_iff_trace_mul_right.mpr
  intro Y
  rw [zero_mul,trace_zero]
  have he : trace (X*Y) • v = 0 := by
    rw [← H.result Y v hv]
    apply sum_eq_zero
    intro k hk
    obtain ⟨d,e,hr⟩ := h.expand B.stalk_dim (B.arc_mem hi) (B.arc_mem hj)
      (B.arc_mem (Set.mem_toFinset.mp hk))
    rw [B.row _ _ hv,hr,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smul_apply,
      dotProduct_add,dotProduct_smul,dotProduct_smul,← B.row,← B.row,h₁,h₂]
    simp
  exact (smul_eq_zero.mp he).resolve_right hn

theorem bright (hi : i ∈ B.near) : ∃ v ∈ P, y ⬝ᵥ a i *ᵥ v ≠ 0 := by
  obtain ⟨j,hj,h⟩ := B.span_arc hi
  obtain ⟨v,hv,hv',hh⟩ := B.away y j
  exact ⟨v,hv,fun he => hv' (H.unique hi hj h hv (by rw [moment,he,mul_zero]) hh)⟩

end Beam

end

theorem three_sum {E : Type} [AddCommMonoid E] {g : I → E}
    (hi : i ∈ B.near) (hj : j ∈ B.near)
    (hij : i ≠ j) (hz : ∀ k ∈ B.near, k ≠ i → k ≠ j → g k = 0) :
    (∑ k ∈ B.near.toFinset, g k) = g i + g j := by
  have hh : ({i,j} : Finset I) ⊆ B.near.toFinset := by
    rw [Finset.insert_subset_iff,Finset.singleton_subset_iff]
    exact ⟨Set.mem_toFinset.mpr hi,Set.mem_toFinset.mpr hj⟩
  rw [← sum_subset hh]
  · simp [hij]
  intro k hk hn
  simp at hn
  exact hz k (Set.mem_toFinset.mp hk) hn.1 hn.2

section

variable {B : Fringe a b c P s m f z x} {r : I → V F₃}

namespace Beam

variable (H : B.Beam y X r)
include H

theorem tint (hi : i ∈ B.near) (hj : j ∈ B.near) (hk : k ∈ B.near)
    (hij : i ≠ j) (hi' : Apart F₃ (B.arc i) (B.arc k))
    (hj' : Apart F₃ (B.arc j) (B.arc k)) :
    r i - r j ∈ P ∧ B.moment y k (r i - r j) = 0 := by
  obtain ⟨v,hv,hv',hk'⟩ := B.away y k
  obtain ⟨Y,hy,hu⟩ := B.pulse hi hj hk hj' hij (fun h => hi'.2 (h ▸ mem_span_singleton_self _))
  have hz (o) (ho : o ∈ B.near) (hoi : o ≠ i) (hoj : o ≠ j) :
      trace (b o*Y) * B.moment y o v = 0 := by
    by_cases h : o = k
    · rw [h,hk',mul_zero]
    rw [hu o ho hoi hoj h,zero_mul]
  have he := B.centered y Y hv
  rw [B.three_sum hi hj hij hz] at he
  have hx := H.result Y v hv
  rw [B.three_sum hi hj hij (fun o ho hoi hoj => by rw [hz o ho hoi hoj,zero_smul]),
    eq_neg_of_add_eq_zero_right he,neg_smul,← sub_eq_add_neg,← smul_sub] at hx
  have hu : B.moment y i v ≠ 0 := fun hh => hv' (H.unique hi hk hi' hv hh hk')
  obtain ⟨d,hd⟩ : ∃ d : F₃, d • v = r i - r j :=
    mem_span_singleton.mp (by
      rw [← Submodule.smul_mem_iff _ (mul_ne_zero hy hu),hx]
      exact smul_mem _ _ (mem_span_singleton_self _))
  refine ⟨hd ▸ P.smul_mem _ hv,?_⟩
  rw [← hd,moment,mulVec_smul,dotProduct_smul,smul_eq_mul,mul_left_comm,← moment,hk',mul_zero]

theorem same (hi : i ∈ B.near) (hj : j ∈ B.near) (hk : k ∈ B.near) (ho : o ∈ B.near)
    (hik : Apart F₃ (B.arc i) (B.arc k)) (hjk : Apart F₃ (B.arc j) (B.arc k))
    (hio : Apart F₃ (B.arc i) (B.arc o)) (hjo : Apart F₃ (B.arc j) (B.arc o))
    (hko : Apart F₃ (B.arc k) (B.arc o)) : r i = r j := by
  by_cases h : i = j
  · rw [h]
  have he := H.tint hi hj hk h hik hjk
  exact sub_eq_zero.mp (H.unique hk ho hko he.1 he.2 (H.tint hi hj ho h hio hjo).2)

end Beam

end

theorem apart_iff (hi : i ∈ B.near) : Apart F₃ (B.arc i) (B.arc j) ↔
    B.arc j ∉ F₃ ∙ B.arc i := ⟨fun h => h.2,fun h => ⟨B.arc_ne hi,h⟩⟩

theorem same_iff (hi : i ∈ B.near) (hj : j ∈ B.near) :
    B.arc j ∈ F₃ ∙ B.arc i ↔ B.raw j ∈ F₃ ∙ B.raw i := by
  rw [arc,arc,Submodule.smul_mem_iff _ (B.near_on hj),
    Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (B.near_on hi))]

section

variable {B : Fringe a b c P s m f z x}

namespace Repeat

variable (R : B.Repeat i j)
include R

theorem away (hk : k ∈ B.near \ {i,j}) : Apart F₃ (B.arc i) (B.arc k) := by
  rw [B.apart_iff R.hi]
  intro hh
  have ht := B.cap _ (dim_line_le (B.arc i)) (show {k,i,j} ⊆ B.near from
    Set.insert_subset hk.1 (Set.insert_subset R.hi (Set.singleton_subset_iff.mpr R.hj))) (by
      intro o ho
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ho
      rcases ho with rfl|rfl|rfl
      · exact hh
      · exact mem_span_singleton_self _
      exact (B.same_iff R.hi R.hj).mpr R.eq)
  rw [Set.ncard_insert_of_notMem hk.2,Set.ncard_pair R.ne] at ht
  omega

theorem swap : B.Repeat j i := by
  refine ⟨R.hj,R.hi,R.ne.symm,by_contra fun hh => ?_⟩
  exact (Apart.symm (show Apart F₃ (B.raw j) (B.raw i) from
    ⟨B.raw_ne (B.near_sub R.hj),hh⟩)).2 R.eq

theorem outside : (B.near \ {i,j}).ncard = 3 := by
  have hh := Set.ncard_sdiff_add_ncard_of_subset (show {i,j} ⊆ B.near from
    Set.insert_subset R.hi (Set.singleton_subset_iff.mpr R.hj))
  rw [Set.ncard_pair R.ne,B.five] at hh
  omega

end Repeat

variable {r : I → V F₃}

namespace Beam

variable (H : B.Beam y X r)
include H

theorem duplicate (R : B.Repeat i j) :
    ∃ k o, B.Repeat k o ∧ k ∈ B.near \ {i,j} ∧ o ∈ B.near \ {i,j} := by
  by_contra! h
  have ha (k) (hk : k ∈ B.near \ {i,j}) (o) (ho : o ∈ B.near \ {i,j}) (hne : k ≠ o) :
      Apart F₃ (B.arc k) (B.arc o) := by
    refine ⟨B.arc_ne hk.1,fun hh => ?_⟩
    exact h k o ⟨hk.1,ho.1,hne,(B.same_iff hk.1 ho.1).mp hh⟩ hk ho
  have he (l) (hl : l ∈ B.near.toFinset) : r i = r l := by
    by_cases h : i = l
    · rw [h]
    let t := (B.near \ {i,j}) \ {l}
    have ht : 1 < t.ncard := by
      have hh := Set.ncard_sdiff_add_ncard (B.near \ {i,j}) {l}
      unfold t
      have := R.outside
      have := Set.ncard_le_ncard (show B.near \ {i,j} ⊆ (B.near \ {i,j}) ∪ {l} from Set.subset_union_left)
      rw [Set.ncard_singleton] at hh
      omega
    obtain ⟨k,o,hk,ho,hko⟩ := (Set.one_lt_ncard_iff (Set.toFinite _)).mp ht
    have hu (k) (hk : k ∈ t) : Apart F₃ (B.arc l) (B.arc k) := by
      by_cases hj : l = j
      · rw [hj];exact R.swap.away (by rw [Set.pair_comm];exact hk.1)
      exact ha l ⟨Set.mem_toFinset.mp hl,by simp [Ne.symm h,hj]⟩ k hk.1
        (show k ≠ l from hk.2).symm
    exact H.same R.hi (Set.mem_toFinset.mp hl) hk.1.1 ho.1.1
      (R.away hk.1) (hu _ hk) (R.away ho.1) (hu _ ho) (ha _ hk.1 _ ho.1 hko)
  obtain ⟨v,hv,hv',_⟩ := B.away y j
  apply H.live
  apply Matrix.ext_iff_trace_mul_right.mpr
  intro Y
  rw [zero_mul,trace_zero]
  have hz : trace (X*Y) • v = 0 := by
    rw [← H.result Y v hv,← zero_smul F₃ (r i),← B.centered y Y hv,sum_smul]
    exact sum_congr rfl fun l hl => by rw [he l hl]
  exact (smul_eq_zero.mp hz).resolve_right hv'

end Beam

end

structure Duo (i j : I) (Y : M F₃) : Prop where
  hi : i ∈ B.far
  hj : j ∈ B.far
  ne : i ≠ j
  pair : B.isolated i j Y

theorem duo_exists : ∃ k o Y, B.Duo k o Y := by
  have hh : B.far.ncard = 2 := by have := B.total;have := B.five;omega
  obtain ⟨k,o,hk,ho,hko⟩ := (Set.one_lt_ncard_iff (Set.toFinite _)).mp (by omega : 1 < B.far.ncard)
  obtain ⟨Y,hY⟩ := B.isolate hk ho hko
  exact ⟨k,o,Y,hk,ho,hko,hY⟩

structure Wedge (i j k o : I) (Y : M F₃) : Prop extends B.Repeat i j where
  zero : ∀ l ∈ B.near, l ≠ i → l ≠ j → trace (b l*Y) = 0
  one : trace (b j*Y) ≠ 0
  blank : trace (b k*Y) = 0
  far₁ : k ∈ B.far
  far₂ : o ∈ B.far
  far_ne : k ≠ o

section

variable {B : Fringe a b c P s m f z x}

theorem Duo.miss (D : B.Duo k o Z) (hi : i ∈ B.near) : trace (b i*Z) = 0 :=
  mem_perp_hull.mp D.pair.1 _ ⟨B.near_sub hi,fun h => (Set.mem_insert_iff.mp h).elim
    (fun h => D.hi.2 (h ▸ hi)) (fun h => D.hj.2 ((show i = o from h) ▸ hi))⟩

theorem Repeat.lift (R : B.Repeat i j) (D : B.Duo k o Z) : ∃ Y, B.Wedge i j k o Y := by
  obtain ⟨d,hd⟩ := mem_span_singleton.mp ((B.same_iff R.hi R.hj).mpr R.eq)
  have he : B.unit j - d • B.unit i ∈ B.pool.ker := by
    rw [LinearMap.mem_ker,map_sub,map_smul,B.unit_raw R.hj,B.unit_raw R.hi,hd,sub_self]
  obtain ⟨Y,hY⟩ := B.fill he
  let e := trace (b k*Y) / trace (b k*Z)
  have hh (l) (hl : l ∈ B.near) : trace (b l*(Y - e • Z)) =
      B.unit j ⟨l,hl⟩ - d * B.unit i ⟨l,hl⟩ := by
    rw [Matrix.mul_sub,Matrix.mul_smul,trace_sub,trace_smul,D.miss hl,smul_zero,sub_zero]
    exact congrFun hY ⟨l,hl⟩
  refine ⟨Y - e • Z,R,fun l hl hli hlj => ?_,?_,?_,D.hi,D.hj,D.ne⟩
  · rw [hh _ hl];simp [unit,hli,hlj]
  · rw [hh _ R.hj];simp [unit,R.ne.symm]
  rw [Matrix.mul_sub,Matrix.mul_smul,trace_sub,trace_smul,smul_eq_mul,
    show e * _ = _ from div_mul_cancel₀ _ D.pair.2.1,sub_self]

namespace Wedge

variable (W : B.Wedge i j k o Y)
include W

theorem sum (F : I → V F₃) :
    (∑ l ∈ B.regular.toFinset, trace (b l*Y) • F l) =
      (trace (b i*Y) • F i + trace (b j*Y) • F j) + trace (b o*Y) • F o := by
  have he : B.far = {k,o} := by
    symm
    refine Set.eq_of_subset_of_ncard_le (Set.insert_subset W.far₁ (Set.singleton_subset_iff.mpr W.far₂)) ?_
    rw [Set.ncard_pair W.far_ne];have := B.total;have := B.five;omega
  have hh : B.near.toFinset ⊆ B.regular.toFinset := fun i hi =>
    Set.mem_toFinset.mpr (B.near_sub (Set.mem_toFinset.mp hi))
  rw [← sum_sdiff hh,show B.regular.toFinset \ B.near.toFinset = B.far.toFinset by ext;simp [far],
    B.three_sum W.hi W.hj W.ne (fun l hl hli hlj => by rw [W.zero l hl hli hlj,zero_smul]),
    show B.far.toFinset = {k,o} by ext;simp [he]]
  simp [W.far_ne,W.blank,add_comm]

end Wedge

end

structure Flat (i : I) (Y R : M F₃) : Prop where
  plain : ∀ X ∈ B.host, ∀ v ∈ P, R *ᵥ X *ᵥ a i *ᵥ v = trace (X*Y) • v

structure Curve (i o : I) (Y R : M F₃) (d : F₃) : Prop where
  slope : ∃ t : F₃, ∀ v ∈ P, a i *ᵥ v - t • (a o *ᵥ v) ∈ F₃ ∙ B.stem
  value : ∀ X ∈ B.host, ∀ v ∈ P,
    R *ᵥ X *ᵥ a i *ᵥ v + d • (B.fresh o *ᵥ X *ᵥ a o *ᵥ v) = trace (X*Y) • v

section

variable {B : Fringe a b c P s m f z x}

theorem Duo.curve (D : B.Duo k o Z) :
    B.Curve k o Z (B.lean Z k) (trace (b o*Z)) := by
  refine ⟨B.duo D.hi D.hj D.ne D.pair,fun X hX v hv => ?_⟩
  have he := B.duality D.hi D.hj D.ne D.pair hX hv
  conv_rhs => rw [← he]
  rw [lean,lean,smul_mulVec,smul_mulVec]

theorem Wedge.choose (W : B.Wedge i j k o Y) :
    ∃ R, B.Flat i Y R ∨ B.Curve i o Y R (trace (b o*Y)) := by
  obtain ⟨l,hl⟩ := mem_span_singleton.mp W.eq
  have hr (v : V F₃) (hv : v ∈ P) : a j *ᵥ v = l • a i *ᵥ v := DFunLike.congr_fun hl.symm ⟨v,hv⟩
  let R := B.lean Y i + l • B.lean Y j
  have he (X : M F₃) (hX : X ∈ B.host) (v) (hv : v ∈ P) :
      R *ᵥ X *ᵥ a i *ᵥ v + trace (b o*Y) • (B.fresh o *ᵥ X *ᵥ a o *ᵥ v) = trace (X*Y) • v := by
    rw [← B.fresh_identity hX hv Y,W.sum,hr _ hv]
    simp only [R,lean,add_mulVec,smul_mulVec,mulVec_smul]
    rw [smul_comm l]
  refine ⟨R,?_⟩
  by_cases hn : trace (b o*Y) = 0
  · exact Or.inl ⟨fun X hX v hv => by simpa [hn] using he _ hX _ hv⟩
  refine Or.inr ⟨?_,he⟩
  let u := trace (b i*Y) * B.ratio i + trace (b j*Y) * B.ratio j * l
  let w := trace (b o*Y) * B.ratio o
  have ht (v) (hv : v ∈ P) : u • (a i *ᵥ v) + w • (a o *ᵥ v) ∈ F₃ ∙ B.stem := by
    have hh := B.vertical Y hv
    rw [W.sum,hr _ hv] at hh
    simp only [u,w,add_smul,smul_smul,mul_assoc] at hh ⊢
    exact hh
  have hu : u ≠ 0 := by
    obtain ⟨v,hv,hv'⟩ := B.out W.far₂.1
    have hh := ht v hv
    intro h
    rw [h,zero_smul,zero_add,Submodule.smul_mem_iff _ (show w ≠ 0 from
      mul_ne_zero hn (B.far_on W.far₂))] at hh
    exact hv' hh
  refine ⟨-w/u,fun v hv => ?_⟩
  rw [← Submodule.smul_mem_iff _ hu,smul_sub,smul_smul,show u * (-w/u) = -w by field_simp,
    neg_smul,sub_neg_eq_add]
  exact ht _ hv

end

variable {R S T U D E Z' X' Y' : M F₃} {α β γ : F₃}

include B in
theorem kernel_small (h : P ≤ R.mulVecLin.range) : finrank F₃ R.mulVecLin.ker ≤ 1 := by
  have hh := R.mulVecLin.finrank_range_add_finrank_ker
  rw [dimV] at hh
  have : 2 ≤ finrank F₃ R.mulVecLin.range := B.plane.ge.trans (finrank_mono h)
  omega

theorem clear_zero (hc : B.Clear) (hi : i ∈ B.regular)
    (hR : ∀ X ∈ B.bottom, ∀ v ∈ P, R *ᵥ X *ᵥ a i *ᵥ v = trace (X*Y) • v)
    (hX : X ∈ B.bottom) : trace (X*Y) = 0 := by
  by_contra hn
  have hk := B.kernel_small (R := R) (by
    intro v hv
    rw [← Submodule.smul_mem_iff _ hn,← hR _ hX _ hv]
    exact LinearMap.mem_range_self R.mulVecLin _)
  have hp := dim_map (pairing Y) B.bottom
  have hl := Submodule.finrank_le (B.bottom.map (pairing Y))
  rw [finrank_self] at hl
  have := B.bottom_two
  obtain ⟨Z,hZ,hz⟩ := nonzero_of_dim (A := B.bottom ⊓ (pairing Y).ker) (by omega)
  have h0 : trace (Z*Y) = 0 := by rw [trace_mul_comm];exact hZ.2
  have hg : (B.source i).map Z.mulVecLin ≤ R.mulVecLin.ker := by
    rintro _ ⟨_,⟨u,hu,rfl⟩,rfl⟩
    change R *ᵥ Z *ᵥ a i *ᵥ u = 0
    rw [hR _ hZ.1 _ hu,h0,zero_smul]
  have hv := (finrank_mono hg).trans hk
  have ha := dim_map Z.mulVecLin (B.source i)
  rw [B.source_dim hi] at ha
  obtain ⟨_,⟨⟨v,hv,rfl⟩,hq⟩,hq'⟩ := nonzero_of_dim (A := B.source i ⊓ Z.mulVecLin.ker) (by omega)
  obtain ⟨d,hd⟩ := mem_span_singleton.mp (B.clear_kernel hc hZ.1 hz hq)
  change d • B.stem = a i *ᵥ v at hd
  have hh := hR _ hX v hv
  rw [← hd,mulVec_smul,(B.bottom_mem.mp hX).2,smul_zero,mulVec_zero] at hh
  exact hq' (by rw [(smul_eq_zero.mp hh.symm).resolve_left hn];exact mulVec_zero (a i))

section

variable {B : Fringe a b c P s m f z x}

theorem Flat.small (F : B.Flat i Y R) (hX : X ∈ B.host) (ht : trace (X*Y) ≠ 0) :
    finrank F₃ R.mulVecLin.ker ≤ 1 := by
  apply B.kernel_small
  intro v hv
  rw [← Submodule.smul_mem_iff _ ht,← F.plain _ hX _ hv]
  exact LinearMap.mem_range_self R.mulVecLin _

theorem Flat.no_clear (F : B.Flat i Y R) (hc : B.Clear) (hi : i ∈ B.regular)
    (hX : X ∈ B.host) (ht : trace (X*Y) ≠ 0) : False := by
  obtain ⟨v,hv,hv'⟩ := B.out hi
  have hh : B.bottom.map (peek (a i *ᵥ v)) ≤ R.mulVecLin.ker := by
    rintro _ ⟨Z,hZ,rfl⟩
    change R *ᵥ Z *ᵥ a i *ᵥ v = 0
    rw [F.plain _ hZ.1 _ hv,B.clear_zero hc hi (fun X h => F.plain X h.1) hZ,zero_smul]
  have := (B.touches hc hv').trans ((finrank_mono hh).trans (F.small hX ht))
  omega

namespace Curve

variable (G : B.Curve i o Y R α)
include G

theorem reroute {t : F₃}
    (ht : ∀ v ∈ P, a i *ᵥ v - t • (a o *ᵥ v) ∈ F₃ ∙ B.stem)
    (hX : X ∈ B.host) (hv : v ∈ P) :
    ∃ d : F₃, (t • R + α • B.fresh o) *ᵥ X *ᵥ a o *ᵥ v +
      d • (R *ᵥ X *ᵥ B.stem) = trace (X*Y) • v := by
  obtain ⟨d,hd⟩ := mem_span_singleton.mp (ht v hv)
  refine ⟨d,?_⟩
  have hh := G.value _ hX _ hv
  rw [sub_eq_iff_eq_add'.mp hd.symm,mulVec_add,mulVec_smul,mulVec_smul,mulVec_add,
    mulVec_smul,mulVec_smul] at hh
  rw [add_mulVec,smul_mulVec,smul_mulVec,← hh]
  abel

theorem deflect (hc : B.Clear) (ho : o ∈ B.regular) (hq : q ∈ B.source o)
    (hX : X ∈ B.host) (ht : X *ᵥ B.stem ∈ B.bottom.map (peek q)) : trace (X*Y) = 0 := by
  obtain ⟨t,hu⟩ := G.slope
  let M := t • R + α • B.fresh o
  have hM : ∀ Z ∈ B.bottom, ∀ v ∈ P, M *ᵥ Z *ᵥ a o *ᵥ v = trace (Z*Y) • v := by
    intro Z hZ v hv
    obtain ⟨d,hd⟩ := G.reroute hu hZ.1 hv
    rwa [(B.bottom_mem.mp hZ).2,mulVec_zero,smul_zero,add_zero] at hd
  have hr : ∀ Z ∈ B.bottom, ∀ v ∈ P, M *ᵥ Z *ᵥ a o *ᵥ v = 0 := by
    intro Z hZ v hv
    rw [hM _ hZ _ hv,B.clear_zero hc ho hM hZ,zero_smul]
  by_contra hn
  have he : P ≤ F₃ ∙ (R *ᵥ X *ᵥ B.stem) := by
    intro v hv
    obtain ⟨d,hd⟩ := G.reroute hu hX hv
    rw [B.transport hc hq hX ht hr hv,zero_add] at hd
    rw [← Submodule.smul_mem_iff _ hn]
    exact mem_span_singleton.mpr ⟨d,hd⟩
  have := B.plane.ge.trans ((finrank_mono he).trans (dim_line_le _))
  omega

end Curve

theorem Wedge.tight (W : B.Wedge i j k o Y) (D : B.Duo k o Z) :
    finrank F₃ ↥(B.host ⊓ (pairing Y).ker ⊓ (pairing Z).ker) ≤ 2 := by
  have h₁ : B.host ⊓ (pairing Y).ker < B.host := by
    refine lt_of_le_not_ge inf_le_left (fun h => W.one ?_)
    rw [trace_mul_comm]
    exact (h (mem_hull b (B.near_sub W.hj))).2
  have h₂ : B.host ⊓ (pairing Y).ker ⊓ (pairing Z).ker < B.host ⊓ (pairing Y).ker := by
    refine lt_of_le_not_ge inf_le_left (fun h => D.pair.2.1 ?_)
    rw [trace_mul_comm]
    have hk : b k ∈ (pairing Y).ker := by change trace (Y * b k) = 0;rw [trace_mul_comm,W.blank]
    exact (h ⟨mem_hull b D.hi.1,hk⟩).2
  have hu := Submodule.finrank_lt_finrank_of_lt h₁
  rw [B.host_dim] at hu
  have := Submodule.finrank_lt_finrank_of_lt h₂
  omega

end

theorem scarce : ∃ X ∈ B.bottom, X.rank = 1 := by
  by_contra! h
  obtain ⟨i,j,A⟩ := B.pip
  obtain ⟨k,o,Z,D⟩ := B.duo_exists
  obtain ⟨Y,W⟩ := A.lift D
  obtain ⟨R,H|H⟩ := W.choose
  · exact H.no_clear h (B.near_sub A.hi) (mem_hull b (B.near_sub A.hj)) W.one
  obtain ⟨v,hv,hv'⟩ := B.out D.hj.1
  let q := a o *ᵥ v
  have hq : q ∈ B.source o := ⟨_,hv,rfl⟩
  let S := B.host ⊓ (pairing Y).ker ⊓ (pairing Z).ker
  have he (X) (hX : X ∈ B.host) (ht : X *ᵥ B.stem ∈ B.bottom.map (peek q)) : X ∈ S := by
    refine ⟨⟨hX,show trace (Y * X) = 0 from ?_⟩,show trace (Z * X) = 0 from ?_⟩
    · rw [trace_mul_comm]; exact H.deflect h D.hj.1 hq hX ht
    rw [trace_mul_comm]; exact D.curve.deflect h D.hj.1 hq hX ht
  have hl : B.bottom ≤ S := by
    intro X hX
    apply he _ hX.1
    rw [(B.bottom_mem.mp hX).2];exact zero_mem _
  have hm := Submodule.eq_of_le_of_finrank_le hl ((W.tight D).trans B.bottom_two)
  have hc : finrank F₃ B.bottom = 2 := le_antisymm ((finrank_mono hl).trans (W.tight D)) B.bottom_two
  have hh : finrank F₃ (B.host.map (peek B.stem)) + finrank F₃ B.bottom = 4 :=
    (dim_map _ _).trans B.host_dim
  have ha := dim_inter (B.host.map (peek B.stem)) (B.bottom.map (peek q))
  rw [dimV] at ha
  have : 2 ≤ finrank F₃ (B.bottom.map (peek q)) := B.touches h hv'
  obtain ⟨_,⟨⟨X,hX,rfl⟩,ht⟩,hne⟩ := nonzero_of_dim
    (A := B.host.map (peek B.stem) ⊓ B.bottom.map (peek q)) (by omega)
  exact hne (B.bottom_mem.mp (hm.ge (he X hX ht))).2

theorem glows : ∃ (q y : V F₃) (r : I → V F₃), q ≠ 0 ∧ dy q y ∈ B.bottom ∧
    B.Beam y (dy q y) r := by
  obtain ⟨X,hX,hr⟩ := B.scarce
  obtain ⟨q,y,hq,hy,rfl⟩ := as_dy hr
  obtain ⟨r,h⟩ := B.compressed hX hr rfl
  exact ⟨q,y,r,hq,hX,dy_ne hq hy,h⟩

abbrev ridge (B : Fringe a b c P s m f z x) (o : I) :=
  F₃ ∙ B.raw o ⊔ (stick B.stem P).range

theorem ridge_dim (o : I) : finrank F₃ (B.ridge o) ≤ 3 := by
  have hh := finrank_sup_add_finrank_inf_eq (F₃ ∙ B.raw o) (stick B.stem P).range
  rw [stick_rank B.stem_ne,B.plane] at hh
  have := dim_line_le (K := F₃) (B.raw o)
  unfold ridge
  omega

section

variable {B : Fringe a b c P s m f z x}

theorem Curve.inside (G : B.Curve i o Y R α) : B.raw i ∈ B.ridge o := by
  obtain ⟨t,ht⟩ := G.slope
  obtain ⟨g,hg⟩ := form_live (K := F₃) B.stem_ne
  let T := B.raw i - t • B.raw o
  have he : T ∈ (stick B.stem P).range := by
    refine ⟨g.comp T,LinearMap.ext fun v => ?_⟩
    change g (T v) • B.stem = T v
    obtain ⟨d,hd⟩ := mem_span_singleton.mp (show T v ∈ F₃ ∙ B.stem from ht _ v.property)
    rw [← hd,map_smul,hg,smul_eq_mul,mul_one]
  exact Submodule.mem_sup.mpr ⟨_,smul_mem _ t (mem_span_singleton_self _),_,he,
    add_sub_cancel _ _⟩

theorem Duo.has_flat (G : B.Duo k o Z) (hi : i ∈ B.near) (hj : j ∈ B.near)
    (h : Apart F₃ (B.arc i) (B.arc j)) (A : B.Curve i o Y R α)
    (A' : B.Curve j o Y' U β) : False := by
  have hn : B.stalk ≤ B.ridge o := by
    rw [← h.basis B.stalk_dim (B.arc_mem hi) (B.arc_mem hj)]
    exact sup_le ((span_singleton_le_iff_mem _ _).mpr (smul_mem _ _ A.inside))
      ((span_singleton_le_iff_mem _ _).mpr (smul_mem _ _ A'.inside))
  have he : B.far = {k,o} := by
    symm
    refine Set.eq_of_subset_of_ncard_le (Set.insert_subset G.hi (Set.singleton_subset_iff.mpr G.hj)) ?_
    rw [Set.ncard_pair G.ne];have := B.total;have := B.five;omega
  have hs : B.shaft ≤ B.ridge o := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨l,hl,rfl⟩
    by_cases h : l ∈ B.near
    · exact hn (B.stalk_mem h)
    have hh := he.le (show l ∈ B.far from ⟨hl,h⟩)
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hh
    rcases hh with rfl|rfl
    · exact G.curve.inside
    exact mem_sup_left (mem_span_singleton_self _)
  have := B.tall.trans ((finrank_mono hs).trans (B.ridge_dim o))
  omega

end

section

variable {B : Fringe a b c P s m f z x} {r : I → V F₃}

theorem line_test (B : Fringe a b c P s m f z x) (q : V F₃)
    (ht : ∀ v ∈ P, α • v ∈ F₃ ∙ q) : α = 0 := by
  by_contra hn
  have hh : P ≤ F₃ ∙ q := fun v hv => (Submodule.smul_mem_iff _ hn).mp (ht _ hv)
  have := B.plane.ge.trans ((finrank_mono hh).trans (dim_line_le _))
  omega

theorem Flat.kill (F : B.Flat i Y R) (hi : i ∈ B.near)
    (H : B.Beam y (dy q y) r) (hx : dy q y ∈ B.bottom) : R *ᵥ q = 0 := by
  have hh (v) (hv : v ∈ P) : (y ⬝ᵥ a i *ᵥ v) • (R *ᵥ q) = trace (dy q y * Y) • v := by
    have := F.plain _ hx.1 _ hv
    rwa [dy_project,mulVec_smul] at this
  have hz : trace (dy q y * Y) = 0 := B.line_test (R *ᵥ q) fun v hv =>
    mem_span_singleton.mpr ⟨_,hh v hv⟩
  obtain ⟨v,hv,he⟩ := H.bright hi
  have := hh v hv
  rw [hz,zero_smul] at this
  exact (smul_eq_zero.mp this).resolve_left he

structure Hinge (B : Fringe a b c P s m f z x) (i : I) (Y : M F₃) (q : V F₃) : Prop where
  bend : ∀ X ∈ B.host, trace (X*Y) = 0 → ∀ v ∈ B.source i, X *ᵥ v ∈ F₃ ∙ q
  stem : B.stem ∈ B.source i → ∀ X ∈ B.bottom, trace (X*Y) = 0

theorem Wedge.hinge (W : B.Wedge i j k o Y) (F : B.Flat i Y R) (hq : q ≠ 0)
    (H : B.Beam y (dy q y) r) (hx : dy q y ∈ B.bottom) : B.Hinge i Y q := by
  have hr := F.kill W.hi H hx
  have hd := F.small (mem_hull b (B.near_sub W.hj)) W.one
  refine ⟨?_,?_⟩
  · rintro X hX he _ ⟨v,hv,rfl⟩
    refine Twin.line_of_mem hd (show q ∈ R.mulVecLin.ker from hr) hq ?_
    change R *ᵥ X *ᵥ a i *ᵥ v = 0
    rw [F.plain X hX v hv,he,zero_smul]
  rintro ⟨v,hv,he⟩ X hX
  change a i *ᵥ v = B.stem at he
  have hh := F.plain _ hX.1 _ hv
  rw [he,(B.bottom_mem.mp hX).2,mulVec_zero] at hh
  exact (smul_eq_zero.mp hh.symm).resolve_right (fun h => B.stem_ne (he.symm.trans
    (by rw [h,mulVec_zero])))

structure Splitter (B : Fringe a b c P s m f z x) (i : I) (h w : V F₃) : Prop where
  kernel : B.source i = normal (F₃ ∙ h)
  one : h ⬝ᵥ w = 1

variable (B) in
theorem split_at (hi : i ∈ B.near) : ∃ h w, B.Splitter i h w ∧
    (B.stem ∈ B.source i ∨ w = B.stem) := by
  obtain ⟨h,hh,he⟩ := line_shape (normal_line (B.source_dim (B.near_sub hi)))
  have ht : B.source i = normal (F₃ ∙ h) := by rw [← he,normal_normal]
  by_cases hp : B.stem ∈ B.source i
  · obtain ⟨w,hw⟩ := dual_vector hh
    exact ⟨h,w,⟨ht,hw⟩,Or.inl hp⟩
  have hn : h ⬝ᵥ B.stem ≠ 0 := fun h' => hp (ht.ge (vanish_on ((dotProduct_comm _ _).trans h')))
  refine ⟨(h ⬝ᵥ B.stem)⁻¹ • h,B.stem,⟨?_,?_⟩,Or.inr rfl⟩
  · rw [Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (inv_ne_zero hn)),ht]
  rw [smul_dotProduct,smul_eq_mul,inv_mul_cancel₀ hn]

namespace Splitter

variable (J : B.Splitter i h w)
include J

theorem shrink (A : B.Hinge i Y q) (hX : X ∈ B.host) (ht : trace (X*Y) = 0)
    (v : V F₃) : (X - dy (X *ᵥ w) h) *ᵥ v ∈ F₃ ∙ q := by
  rw [sub_mulVec,dy_project,← mulVec_smul,← mulVec_sub]
  apply A.bend X hX ht
  rw [J.kernel]
  apply vanish_on
  rw [sub_dotProduct,smul_dotProduct,dotProduct_comm w,J.one,smul_eq_mul,mul_one,
    dotProduct_comm v,sub_self]

theorem stem_zero (hX : X ∈ B.bottom ∧ B.stem ∈ B.source i ∨ w = B.stem) :
    (X - dy (X *ᵥ w) h) *ᵥ B.stem = 0 := by
  rw [sub_mulVec,dy_project]
  rcases hX with ⟨hx,hp⟩|rfl
  · rw [dotProduct_comm,normal_mem.mp (J.kernel.le hp) _ (mem_span_singleton_self _),
      zero_smul,(B.bottom_mem.mp hx).2,sub_self]
  rw [J.one,one_smul,sub_self]

theorem no_flat (A : B.Hinge i Y q) (G : B.Flat k Z R) (hr : R *ᵥ q = 0)
    (hX : X ∈ B.host) (ht : trace (X*Y) = 0) : trace (X*Z) = 0 := by
  apply B.line_test (R *ᵥ X *ᵥ w)
  intro v hv
  obtain ⟨d,hd⟩ := mem_span_singleton.mp (J.shrink A hX ht (a k *ᵥ v))
  rw [sub_mulVec,dy_project] at hd
  rw [← G.plain X hX v hv,sub_eq_iff_eq_add'.mp hd.symm,mulVec_add,mulVec_smul,
    mulVec_smul,hr,smul_zero,add_zero]
  exact smul_mem _ _ (mem_span_singleton_self _)

end Splitter

namespace Curve

variable (G : B.Curve k o Z R α)
include G

theorem reach (hq : q ≠ 0) (hx : dy q y ∈ B.bottom) (hk : ∃ v ∈ P, y ⬝ᵥ a k *ᵥ v ≠ 0) :
    ∃ v ∈ P, y ⬝ᵥ a o *ᵥ v ≠ 0 := by
  obtain ⟨v,hv,he⟩ := hk
  obtain ⟨t,ht⟩ := G.slope
  obtain ⟨d,hd⟩ := mem_span_singleton.mp (ht v hv)
  have hz := (B.bottom_mem.mp hx).2
  rw [dy_project] at hz
  refine ⟨v,hv,fun hh => he ?_⟩
  rw [sub_eq_iff_eq_add'.mp hd.symm,dotProduct_add,dotProduct_smul,
    dotProduct_smul,hh,(smul_eq_zero.mp hz).resolve_right hq,smul_zero,smul_zero,zero_add]

theorem kills (hx : dy q y ∈ B.bottom) (ho : ∃ v ∈ P, y ⬝ᵥ a o *ᵥ v ≠ 0)
    {t : F₃} (ht : ∀ v ∈ P, a k *ᵥ v - t • (a o *ᵥ v) ∈ F₃ ∙ B.stem) :
    (t • R + α • B.fresh o) *ᵥ q = 0 := by
  let M := t • R + α • B.fresh o
  have hh (v) (hv : v ∈ P) : (y ⬝ᵥ a o *ᵥ v) • M *ᵥ q = trace (dy q y * Z) • v := by
    obtain ⟨d,hd⟩ := G.reroute ht hx.1 hv
    rwa [(B.bottom_mem.mp hx).2,mulVec_zero,smul_zero,add_zero,dy_project,mulVec_smul] at hd
  have hz : trace (dy q y * Z) = 0 := B.line_test (M *ᵥ q) fun v hv =>
    mem_span_singleton.mpr ⟨_,hh v hv⟩
  obtain ⟨v,hv,he⟩ := ho
  have := hh v hv
  rw [hz,zero_smul] at this
  exact (smul_eq_zero.mp this).resolve_left he

theorem silent (hx : dy q y ∈ B.bottom) (ho : ∃ v ∈ P, y ⬝ᵥ a o *ᵥ v ≠ 0)
    (hu : U *ᵥ B.stem = 0) (he : ∀ v, U *ᵥ v ∈ F₃ ∙ q) (hv : v ∈ P) :
    R *ᵥ U *ᵥ a k *ᵥ v + α • (B.fresh o *ᵥ U *ᵥ a o *ᵥ v) = 0 := by
  obtain ⟨t,ht⟩ := G.slope
  obtain ⟨d,hd⟩ := mem_span_singleton.mp (ht v hv)
  obtain ⟨e,he⟩ := mem_span_singleton.mp (he (a o *ᵥ v))
  rw [sub_eq_iff_eq_add'.mp hd.symm,mulVec_add,mulVec_smul,mulVec_smul,hu,
    smul_zero,add_zero,mulVec_smul,← smul_mulVec,← smul_mulVec,← add_mulVec,← he,
    mulVec_smul,G.kills hx ho ht,smul_zero]

end Curve

namespace Splitter

variable (J : B.Splitter i h w)
include J

theorem wave (A : B.Hinge i Y q) (G : B.Curve k o Z R α)
    (hx : dy q y ∈ B.bottom) (ho : ∃ v ∈ P, y ⬝ᵥ a o *ᵥ v ≠ 0)
    (hX : X ∈ B.host) (ht : trace (X*Y) = 0)
    (hr : X ∈ B.bottom ∧ B.stem ∈ B.source i ∨ w = B.stem) (hv : v ∈ P) :
    (h ⬝ᵥ a k *ᵥ v) • (R *ᵥ X *ᵥ w) +
      (h ⬝ᵥ a o *ᵥ v) • α • (B.fresh o *ᵥ X *ᵥ w) = trace (X*Z) • v := by
  have hh := G.silent hx ho (J.stem_zero hr) (J.shrink A hX ht) hv
  simp only [sub_mulVec,dy_project,mulVec_sub,mulVec_smul,smul_sub] at hh
  rw [← G.value _ hX _ hv,smul_comm (h ⬝ᵥ a o *ᵥ v),eq_comm,← sub_eq_zero,add_sub_add_comm]
  exact hh

theorem low (A : B.Hinge i Y q) (G : B.Curve k o Z R α)
    (hx : dy q y ∈ B.bottom) (ho : ∃ v ∈ P, y ⬝ᵥ a o *ᵥ v ≠ 0)
    (hp : B.stem ∈ B.source i) (hX : X ∈ B.bottom) : trace (X*Z) = 0 := by
  obtain ⟨t,ht⟩ := G.slope
  apply B.line_test (t • (R *ᵥ X *ᵥ w) + α • (B.fresh o *ᵥ X *ᵥ w))
  intro v hv
  obtain ⟨d,hd⟩ := mem_span_singleton.mp (ht v hv)
  have he := J.wave A G hx ho hX.1 (A.stem hp X hX) (Or.inl ⟨hX,hp⟩) hv
  rw [← he,sub_eq_iff_eq_add'.mp hd.symm,dotProduct_add,dotProduct_smul,
    dotProduct_smul,show h ⬝ᵥ B.stem = 0 from (dotProduct_comm _ _).trans
      (normal_mem.mp (J.kernel.le hp) _ (mem_span_singleton_self _)),smul_zero,add_zero,
    smul_eq_mul,mul_comm,← smul_smul,← smul_add]
  exact smul_mem _ _ (mem_span_singleton_self _)

end Splitter

structure Parallel (B : Fringe a b c P s m f z x) (i j i' j' k o : I)
    (Y Y' Z : M F₃) : Prop where
  left : B.Wedge i j k o Y
  right : B.Wedge i' j' k o Y'
  far : B.Duo k o Z
  free : trace (b j'*Y) = 0
  back : trace (b j*Y') = 0

namespace Parallel

variable (G : B.Parallel i j i' j' k o Y Y' Z)
include G

theorem flip : B.Parallel i' j' i j k o Y' Y Z :=
  ⟨G.right,G.left,G.far,G.back,G.free⟩

theorem low_dim (hy : ∀ X ∈ B.bottom, trace (X*Y) = 0)
    (hz : ∀ X ∈ B.bottom, trace (X*Z) = 0)
    (hy' : ∀ X ∈ B.bottom, trace (X*Y') = 0) : False := by
  let L := B.host ⊓ (pairing Y).ker ⊓ (pairing Z).ker
  have he : B.bottom < L := by
    refine lt_of_le_not_ge (fun X hX => ⟨⟨hX.1,?_⟩,?_⟩) ?_
    · change trace (Y * X) = 0
      rw [trace_mul_comm,hy X hX]
    · change trace (Z * X) = 0
      rw [trace_mul_comm,hz X hX]
    intro h
    apply G.right.one
    apply hy' _ (h ?_)
    refine ⟨⟨mem_hull b (B.near_sub G.right.hj),?_⟩,?_⟩
    · change trace (Y * b j') = 0
      rw [trace_mul_comm,G.free]
    change trace (Z * b j') = 0
    rw [trace_mul_comm,G.far.miss G.right.hj]
  have ht := B.bottom_two.trans_lt (Submodule.finrank_lt_finrank_of_lt he)
  exact (not_lt.mpr (G.left.tight G.far)) ht

theorem high (J : B.Splitter i h w) (A : B.Hinge i Y q) (H : B.Curve i' o Y' R α)
    (hx : dy q y ∈ B.bottom) (ho : ∃ v ∈ P, y ⬝ᵥ a o *ᵥ v ≠ 0) :
    B.stem ∉ B.source i := fun hp => G.low_dim (A.stem hp)
      (fun _ => J.low A G.far.curve hx ho hp) (fun _ => J.low A H hx ho hp)

theorem no_curve (J : B.Splitter i h B.stem) (A : B.Hinge i Y q) (H : B.Curve i' o Y' R α)
    (hx : dy q y ∈ B.bottom) (ho : ∃ v ∈ P, y ⬝ᵥ a o *ᵥ v ≠ 0) : False := by
  let r := spot (h ᵥ* a k) P
  have hh := r.finrank_range_add_finrank_ker
  have hd := Submodule.finrank_le r.range
  rw [finrank_self] at hd
  rw [B.plane] at hh
  obtain ⟨u,hu,hu'⟩ := nonzero_of_dim (A := r.ker) (by omega)
  let v := u.val
  have hv : v ∈ P := u.property
  have hv' : v ≠ 0 := fun h => hu' (Subtype.ext h)
  have hk : h ⬝ᵥ a k *ᵥ v = 0 := by rw [dotProduct_mulVec,dotProduct_comm];exact hu
  have he := J.wave A G.far.curve hx ho (mem_hull b G.far.hi.1) G.left.blank (Or.inr rfl) hv
  rw [hk,zero_smul,zero_add] at he
  have hh : h ⬝ᵥ a o *ᵥ v ≠ 0 := by
    intro hn
    rw [hn,zero_smul] at he
    exact hv' ((smul_eq_zero.mp he.symm).resolve_left G.far.pair.2.1)
  have hm := mem_hull b (B.near_sub G.right.hj)
  have ht := J.wave A G.far.curve hx ho hm G.free (Or.inr rfl) hv
  rw [hk,zero_smul,zero_add,G.far.miss G.right.hj,zero_smul] at ht
  have hz := (smul_eq_zero.mp ((smul_eq_zero.mp ht).resolve_left hh)).resolve_left G.far.pair.2.2
  apply G.right.one
  apply B.line_test (R *ᵥ b j' *ᵥ B.stem)
  intro w hw
  rw [← J.wave A H hx ho hm G.free (Or.inr rfl) hw,hz,smul_zero,smul_zero,add_zero]
  exact smul_mem _ _ (mem_span_singleton_self _)

theorem no_flat (F : B.Flat i Y S) (hq : q ≠ 0)
    (H : B.Beam y (dy q y) r) (hx : dy q y ∈ B.bottom) : False := by
  have A := G.left.hinge F hq H hx
  obtain ⟨h,w,J,hw⟩ := B.split_at G.left.hi
  obtain ⟨R,H'|H'⟩ := G.right.choose
  · exact G.right.one (J.no_flat A H' (H'.kill G.right.hi H hx)
      (mem_hull b (B.near_sub G.right.hj)) G.free)
  have ho := H'.reach hq hx (H.bright G.right.hi)
  obtain rfl := hw.resolve_left (G.high J A H' hx ho)
  exact G.no_curve J A H' hx ho

end Parallel

end

include B in
theorem impossible : False := by
  obtain ⟨q,y,r,hq,hx,H⟩ := B.glows
  obtain ⟨i,j,A⟩ := B.pip
  obtain ⟨i',j',A',hi',hj'⟩ := H.duplicate A
  obtain ⟨k,o,Z,D⟩ := B.duo_exists
  obtain ⟨Y,W⟩ := A.lift D
  obtain ⟨Y',W'⟩ := A'.lift D
  have G : B.Parallel i j i' j' k o Y Y' Z :=
    ⟨W,W',D,W.zero _ A'.hj (by grind) (by grind),W'.zero _ A.hj (by grind) (by grind)⟩
  obtain ⟨R,H₁|H₁⟩ := W.choose
  · exact G.no_flat H₁ hq H hx
  obtain ⟨S,H₂|H₂⟩ := W'.choose
  · exact G.flip.no_flat H₂ hq H hx
  exact D.has_flat W.hi W'.hi (A.away hi') H₁ H₂

end Fringe

namespace FiveLeaves

/-- Exclusion of seven rank-two restricted first labels. -/
theorem no_seven (D : FiveLeaves a b c P s) : D.regular.ncard ≠ 7 := by
  intro hd
  obtain ⟨_,_,_,_,B,_⟩ := D.seven_config hd
  exact B.impossible

end FiveLeaves

end

end Lemmata.MatmulRank23.Ternary.Splice
