module

public import Lemmata.MatmulRank23.Ternary.BlockSections1
public import Lemmata.MatmulRank23.Ternary.RulingExtension3

/-!
# Relations on an eighteen-position block (2 of 2)
-/

@[expose] public section

namespace Lemmata.MatmulRank23.Ternary.Splice

open Matrix Module Submodule Finset
open scoped Classical

noncomputable section

variable {K I : Type} [Field K] [Fintype I] {A Z B C N : Space K I}
    {x y z w u v : I → K} {i j k l r : I}
variable {a b c : I → M K} {X Y Z : M K}
    {P Q L : Lines K} {S T : Family K} {p q r x y z : V K} {s t u : Set I}

open Side

def Across (a c : I → M K) (P : Lines K) (s : Set I) :=
  ∀ L : Lines K, finrank K L = 1 → ∀ Z ∈ perp (byCols P), (s ∩ seen c Z).Nonempty →
    ¬s ∩ seen c Z ⊆ Side.face a P s L

omit [Fintype I] in
theorem no_pair (U : Lines K) (hU : finrank K U ≤ 1) (a : I → M K)
    (ht : ∀ i ∈ t, ∀ v ∈ P, a i *ᵥ v ∈ U) :
    ∃ L : Lines K, finrank K L = 1 ∧ ∀ i ∈ t, ∀ v ∈ P, a i *ᵥ v ∈ L := by
  by_cases hu : finrank K U = 1
  · exact ⟨U,hu,ht⟩
  have he : U = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
  obtain ⟨x,_,hx⟩ := nonzero_of_dim (A := (⊤ : Lines K)) (by rw [finrank_top,dimV];decide)
  exact ⟨_,finrank_span_singleton hx,fun i hi v hv => (he.le.trans bot_le) (ht i hi v hv)⟩

section

variable {a b c : I → M F₃} {P : Lines F₃}
    {E : Type} [Field E] (f : F₃ →+* E) {p q : V E}
    (h : Frame a b c P s) (H : View (upList f a) (upList f b) (upList f c) (grow f P) s p q)
include h

theorem across_free (hf : Across a c P s) : Free H.A H.C := by
  intro i w hw hw0
  by_contra! hz
  obtain ⟨_,⟨Z,hZ,rfl⟩,rfl⟩ := hw
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hw0
  let t := s ∩ seen (upList f c) Z
  have hne : t.Nonempty := ⟨j,j.property,fun hn => hj (show H.fan' q j *
    trace (upList f c j*Z) = 0 by rw [hn,mul_zero])⟩
  obtain ⟨Z',hZ',hne',ht⟩ := pull_test f (t := t) (s := s) (P := P)
    (c := c) ⟨Z,hZ,hne,.refl _⟩
  have hlo : atLine (upList f a) p t := by
    refine ⟨_,H.point i,fun k hk => H.ordered i ⟨k,hk.1⟩ ?_⟩
    exact fun h => mul_ne_zero (H.live ⟨k,hk.1⟩) hk.2 (hz _ h)
  rcases H.shape t Set.inter_subset_left hlo with ⟨L,hL,himg⟩|hform
  · obtain ⟨L',hL',he⟩ := no_pair (pull f L) ((pull_dim _ _).trans hL.le) a (pull_act f himg)
    exact hf _ hL' _ hZ' hne' (fun k hk => ⟨hk.1,he k (ht hk)⟩)
  have := h.label_min (fun hp hl hd ha => h.formula.cycle.cycle.panel_pencil h.length hp hl hd ha)
    hZ' rfl hne'
  have := H.two_reads (show t ⊆ s from Set.inter_subset_left)
    (this.trans (Set.ncard_mono ht))
  have := Edge.one_read_of_one_form hform
  omega

theorem centered (L : Lines E) (hL : finrank E L ≤ 2)
    (ht : ∀ i ∈ labels (upList f c) (grow f P) s, ∀ v ∈ grow f P, upList f a i *ᵥ v ∈ L) :
    (labels (upList f c) (grow f P) s).ncard ≤ 10 := by
  let J := labels (upList f c) (grow f P) s
  have he := pull_act f ht
  have hu := normal_dim (pull f L)
  have := pull_dim f L
  obtain ⟨x,hx,hx'⟩ := nonzero_of_dim (A := normal (pull f L)) (by omega)
  have hs : active a (rectangle P (F₃ ∙ x)) ⊆ s \ J := by
    rintro i ⟨X,hX,hX'⟩
    refine ⟨h.active_eq.le ⟨X,hX.1,hX'⟩,fun hi => hX' ?_⟩
    have hh : rectangle P (F₃ ∙ x) ≤ (pairing (a i)).ker := by
      apply rect_le h.plane
      intro p hp q hq
      obtain ⟨r,rfl⟩ := mem_span_singleton.mp hq
      change trace (a i * dy p (r • x)) = 0
      rw [dy,mul_vecMulVec,trace_vecMulVec,dotProduct_comm,smul_dotProduct,
        normal_mem.mp hx _ (he _ hi _ hp),smul_zero]
    exact hh hX
  have := h.formula.panel_pencil h.length (finrank_span_singleton hx') inf_le_right
    (by rw [rect_dim h.plane,finrank_span_singleton hx']) hs
  have := Set.ncard_sdiff_add_ncard_of_subset (show J ⊆ s from Set.inter_subset_left)
  have := h.size
  unfold J at *
  omega

end

/-- Four fibers of the projective ternary line after scalar extension. -/
structure Plot (a b c : I → M K) (P : Lines K) (s : Set I) (p q : V K) : Type
    extends View a b c P s p q where
  free : Free toView.A toView.C
  centered : ∀ L : Lines K, finrank K L ≤ 2 →
    (∀ i ∈ labels c P s, ∀ v ∈ P, a i *ᵥ v ∈ L) → (labels c P s).ncard ≤ 10
  ray : I → Fin 4
  weight : I → K
  live_weight : ∀ i ∈ labels c P s, weight i ≠ 0
  first : (fun i : s => if ray i = 1 then 0 else weight i) ∈ exteriorTests c s P
  second : (fun i : s => if ray i = 0 then 0 else if ray i = 2 then -weight i else weight i)
    ∈ exteriorTests c s P
  zero : ∀ j : Fin 4, ∃ y ∈ toView.C, y ≠ 0 ∧ ∀ i : s, y i = 0 ↔ weight i = 0 ∨ ray i = j

def key (r s : F₃) : Fin 4 := if s = 0 then 0 else if r = 0 then 1 else if r+s = 0 then 2 else 3

def amount (r s : F₃) := if r = 0 then s else r

def drop (j : Fin 4) (x y : I → F₃) :=
  if j = 0 then y else if j = 1 then x else if j = 2 then x+y else x-y

omit [Fintype I] in
theorem drop_mem {A : Space F₃ I} {x y : I → F₃}
    (hx : x ∈ A) (hy : y ∈ A) (h : Apart F₃ x y) (j : Fin 4) :
    drop j x y ∈ A ∧ drop j x y ≠ 0 := by
  unfold drop
  split
  · exact ⟨hy,h.symm.1⟩
  split
  · exact ⟨hx,h.1⟩
  split
  · exact ⟨add_mem hx hy, fun he => h.2 (mem_span_singleton.mpr
      ⟨-1,by rw [neg_one_smul,← eq_neg_of_add_eq_zero_right he]⟩)⟩
  exact ⟨sub_mem hx hy,fun he => h.2 (mem_span_singleton.mpr
      ⟨1,by rw [one_smul,sub_eq_zero.mp he]⟩)⟩

omit [Fintype I] in
theorem drop_eq (x y : I → F₃) (j : Fin 4) (i : I) :
    drop j x y i = 0 ↔ amount (x i) (y i) = 0 ∨ key (x i) (y i) = j := by
  have he : ∀ j : Fin 4, ∀ r s : F₃, (if j = 0 then s else if j = 1 then r else
      if j = 2 then r+s else r-s) = 0 ↔ amount r s = 0 ∨ key r s = j := by decide
  simpa [drop,ite_apply] using he j (x i) (y i)

def byte (x : s → F₃) (i : I) := if hi : i ∈ s then x ⟨i,hi⟩ else 0

omit [Fintype I] in
@[simp] theorem byte_val (x : s → F₃) (i : s) : byte x i = x i := dite_eq_left i.property

theorem plot {a b c : I → M F₃} {P : Lines F₃}
    {E : Type} [Field E] (f : F₃ →+* E) {p q : V E}
    (h : Frame a b c P s) (H : View (upList f a) (upList f b) (upList f c) (grow f P) s p q)
    (hu : Across a c P s) :
    Nonempty (Plot (upList f a) (upList f b) (upList f c) (grow f P) s p q) := by
  have hd : finrank F₃ (exteriorTests c s P) = 2 := by
    have := h.computes.exterior_dim h.plane
    rw [h.short] at this
    omega
  obtain ⟨x,hx,y,hy,he⟩ := some_pair hd.ge
  refine ⟨H,across_free f h H hu,centered f h,
    (fun i => key (byte x i) (byte y i)),(fun i => f (amount (byte x i) (byte y i))),
    ?_,?_,?_,?_⟩
  · intro j hj
    let i : s := ⟨j,hj.1⟩
    have hm : i.val ∈ active c (perp (byCols P)) := by
      have he := hj.2
      rwa [← spread_cols,← spread_ann,active_up] at he
    obtain ⟨Z,hZ,hz⟩ := hm
    have hh : words c s Z ∈ exteriorTests c s P := ⟨Z,hZ,rfl⟩
    obtain ⟨a,b,hab⟩ := he.expand hd hx hy hh
    change f (amount (byte x i) (byte y i)) ≠ 0
    rw [byte_val,byte_val,map_ne_zero_iff f f.injective]
    intro hn
    obtain ⟨hi,hj⟩ := (show ∀ x y, amount x y = 0 → x = 0 ∧ y = 0 by decide) _ _ hn
    exact hz (show words c s Z i = 0 by rw [hab,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,hi,hj,
      smul_zero,smul_zero,add_zero])
  · convert lift_test f hx using 1
    funext i
    rw [byte_val,byte_val,Function.comp_apply]
    have hh := (show ∀ x y, (if key x y = 1 then 0 else amount x y) = x by decide) (x i) (y i)
    simpa only [apply_ite f,map_zero] using congrArg f hh
  · convert lift_test f hy using 1
    funext i
    rw [byte_val,byte_val,Function.comp_apply]
    have hh := (show ∀ x y, (if key x y = 0 then 0 else if key x y = 2 then
      -amount x y else amount x y) = y by decide) (x i) (y i)
    simpa only [apply_ite f,map_neg,map_zero] using congrArg f hh
  intro j
  obtain ⟨hd,hd'⟩ := drop_mem hx hy he j
  obtain ⟨z,hz,hz',hz''⟩ := lift_scaled f _ H.live hd hd'
  exact ⟨z,hz,hz',fun i => by rw [hz'' i,drop_eq,byte_val,byte_val,map_eq_zero_iff f f.injective]⟩

structure Tight (a b c : I → M K) (P : Lines K) (s : Set I) (p q : V K) : Type
    extends Plot a b c P s p q where
  short_cross : finrank K (crossed toView.A toView.C) ≤ 3

namespace Tight

variable (H : Tight a b c P s p q) {g d : Fin 4}

theorem close : Close H.A H.C := ⟨H.free,H.short_cross,⟨_,H.unit⟩⟩

abbrev J (_ : Tight a b c P s p q) := labels c P s

def block (g : Fin 4) := {i ∈ H.J | H.ray i = g}
def msize (g : Fin 4) := (H.block g).ncard
def count (g : Fin 4) := readWidth a (byCols P) (H.block g)

theorem sub_s (g : Fin 4) : H.block g ⊆ s := fun _ h => h.1.1

theorem member (hi : i ∈ H.J) : i ∈ H.block (H.ray i) := ⟨hi,rfl⟩

theorem hitJ (i : s) : Hit H.C i ↔ i.val ∈ H.J :=
  ⟨fun h => ⟨i.property,(H.hit_C i).mp h⟩,fun h => (H.hit_C i).mpr h.2⟩

theorem agree (hi : i ∈ H.block g) (hj : j ∈ H.block g) :
    ¬Pair H.A ⟨i,hi.1.1⟩ ⟨j,hj.1.1⟩ := by
  obtain ⟨w,hw,hw',he⟩ := H.zero g
  exact H.close.agree ((H.hitJ _).mpr hi.1) ((H.hitJ _).mpr hj.1)
    hw hw' ((he _).mpr (Or.inr hi.2)) ((he _).mpr (Or.inr hj.2))

theorem different (hi : i ∈ H.block g) (hj : j ∈ H.block d) (hne : g ≠ d) :
    Pair H.C ⟨i,hi.1.1⟩ ⟨j,hj.1.1⟩ := by
  obtain ⟨w,hw,hw',he⟩ := H.zero g
  refine ⟨(H.hitJ _).mpr hi.1,w,⟨hw,(he _).mpr (Or.inr hi.2)⟩,fun h => ?_⟩
  exact hne ((((he _).mp h).resolve_left (H.live_weight _ hj.1)).symm.trans hj.2)

theorem shape' (g : Fin 4) (h : (H.block g).Nonempty) :
    oneImage a P (H.block g) ∨ oneForm a P (H.block g) := by
  obtain ⟨i,hi⟩ := h
  exact H.shape _ (H.sub_s _) ⟨_,H.point ⟨i,hi.1.1⟩,fun j hj => H.ordered _ _ (H.agree hi hj)⟩

theorem separate (hL : finrank K L = 1)
    (hi : i ∈ H.block g) (hj : j ∈ H.block d)
    (hi' : a i *ᵥ p ∈ L) (hj' : a j *ᵥ p ∈ L) : g = d := by
  by_contra hn
  exact H.one L hL ⟨i,hi.1.1⟩ ⟨j,hj.1.1⟩ hi' hj'
    (H.close.different H.dim_C (H.different hi hj hn))

include H

theorem intact (_ht : t ⊆ s) (ha : atLine a p t) (hl : byCols P ≤ hull c (s \ t)) :
    width c (s \ t) = 8 := by
  suffices hh : hull c s ≤ hull c (s \ t) from
    (congrArg (fun T => finrank K (T : Family K))
      (le_antisymm hh (hull_mono c Set.sdiff_subset))).symm.trans H.short
  obtain ⟨L,hL,hav⟩ := ha
  apply hull_le.mpr
  intro i hi
  by_contra hn
  obtain ⟨Z,hZ,hz⟩ := separator hn
  have hit : i ∈ t := by_contra fun h => hz (mem_perp_hull.mp hZ _ ⟨hi,h⟩)
  let w := scale (H.fan' q) (words c s Z)
  have hw : w ∈ H.C := ⟨_,⟨Z,perp_anti hl hZ,rfl⟩,rfl⟩
  have hw0 : w ≠ 0 := fun h => mul_ne_zero (H.live ⟨i,hi⟩) hz (congrFun h ⟨i,hi⟩)
  obtain ⟨j,hj,hj'⟩ := H.free ⟨i,hi⟩ w hw hw0
  have hjt : j.val ∈ t := by
    by_contra h
    exact hj' (show H.fan' q j * trace (c j*Z) = 0 by
      rw [mem_perp_hull.mp hZ _ ⟨j.property,h⟩,mul_zero])
  exact H.one L hL ⟨i,hi⟩ j (hav _ hit) (hav _ hjt) hj

theorem single (hc : H.count g ≤ 1) : H.msize g ≤ 2 := by
  rcases (H.block g).eq_empty_or_nonempty with h0 | ⟨i,hi⟩
  · simp [msize,h0]
  have ha : atLine a p (H.block g) :=
    ⟨_,H.point ⟨i,hi.1.1⟩,fun j hj => H.ordered _ _ (H.agree hi hj)⟩
  obtain ⟨hl,hh⟩ := Edge.one_read H.formula H.plane H.active_eq.le (H.sub_s g) hc
  rw [H.intact (H.sub_s _) ha hl,H.size] at hh
  unfold msize
  omega

theorem image_width (_ht : t ⊆ s) (hL : finrank K L = 1)
    (hu : ∀ i ∈ t, ∀ v ∈ P, a i *ᵥ v ∈ L) :
    readWidth a (byCols P) t ≤ 2 := by
  have he : rectangle P (normal L) ≤ byCols P ⊓ perp (hull a t) := by
    refine le_inf inf_le_left (rect_le H.plane ?_)
    intro x hx y hy
    refine mem_perp_hull.mpr fun i hi => ?_
    rw [dy,mul_vecMulVec,trace_vecMulVec,dotProduct_comm]
    exact normal_mem.mp hy _ (hu i hi x hx)
  have hh := finrank_mono he
  rw [rect_dim H.plane,plane_normal hL] at hh
  have hm := read_sum a (byCols P) t
  rw [cols_dim,H.plane] at hm
  omega

theorem image_size (hi : i ∈ H.J) (hit : i ∈ t) (ht : t ⊆ s) (hL : finrank K L = 1)
    (hu : ∀ i ∈ t, ∀ v ∈ P, a i *ᵥ v ∈ L) : t.ncard ≤ 3 := by
  let u := {i ∈ s | ∀ v ∈ P, a i *ᵥ v ∈ L}
  have hus : u ⊆ s := fun _ h => h.1
  have htu : t ⊆ u := fun i hi => ⟨ht hi,hu i hi⟩
  have ha : s \ u ⊆ active a (rectangle P (normal L)) := by
    intro i hi
    apply Edge.rectangle_active
    by_contra! hno
    exact hi.2 ⟨hi.1,hno⟩
  have hc := H.computes.common_cut H.plane (t := u) (L := L) (fun _ hi => hi.2)
  have hn := plane_normal hL
  have hm := hc.has_plane H.plane inf_le_left (by rw [rect_dim H.plane,hn])
  have he := (square_lb I H.plane hn).joint hc ha inf_le_left inf_le_right
  have hwt := H.intact hus ⟨L,hL,fun _ hi => hi.2 p H.hp⟩ hm
  rw [H.plane,hn,hwt] at he
  have hd := perp_hull_le_cols (hc.rect_rows H.plane)
  rw [normal_normal] at hd
  have hh := column_ruling_dim hL hd
  have hw := finrank_lt_finrank_of_lt (lt_of_le_not_ge (H.computes.supported_rect H.plane u)
    (fun h => (inactive.mpr (by rw [perp_perp];exact (h (mem_hull c (htu hit))).1)) hi.2))
  rw [rect_dim H.plane] at hw
  have := perp_dim (hull b (s \ u))
  have := width_le c u
  have := Set.ncard_sdiff_add_ncard_of_subset hus
  have := Set.ncard_mono htu
  have := H.size
  unfold width at *
  have hw' : 2 * finrank K (perp (hull b (s \ u))) < finrank K (hull c u) := lt_of_le_of_lt (Nat.mul_le_mul_left 2 hh) hw
  omega

theorem constant (h : 2 ≤ H.count g) : oneImage a P (H.block g) := by
  rcases (H.block g).eq_empty_or_nonempty with h0 | hi
  · have := (read_zero a (byCols P) (H.block g)).mpr (by simp [h0])
    unfold count at h
    omega
  exact (H.shape' _ hi).resolve_right (fun hn => (by
    have := Edge.one_read_of_one_form hn
    unfold count at h
    omega))

theorem cost (g : Fin 4) : H.msize g ≤ H.count g + 1 ∧ H.count g ≤ 2 := by
  by_cases hn : H.count g = 0
  · have h0 : H.block g = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro i hi
      exact ((read_zero a (byCols P) (H.block g)).mp hn hi) (H.active_eq.ge hi.1.1)
    rw [hn]
    simp [msize,h0]
  by_cases hm : H.count g ≤ 1
  · have := H.single hm
    omega
  obtain ⟨L,hL,ha⟩ := H.constant (g := g) (by omega)
  have : H.count g ≤ 2 := H.image_width (H.sub_s _) hL ha
  refine ⟨?_,this⟩
  rcases (H.block g).eq_empty_or_nonempty with h0 | ⟨i,hi⟩
  · simp [msize,h0]
  exact (H.image_size hi.1 hi (H.sub_s _) hL ha).trans (by omega)

end Tight

abbrev quotient (P : Lines K) := (perp (byCols P)).mkQ

theorem vanishes : quotient P X = 0 ↔ X ∈ perp (byCols P) := Quotient.mk_eq_zero _

omit [Fintype I] in
theorem restrict_map (a : I → M K) (P : Lines K) (s : Set I) :
    finrank K ((hull a s).map (quotient P)) = readWidth a (byCols P) s := by
  have he := dim_map (quotient P) (hull a s)
  rw [quotient,ker_mkQ] at he
  have hl : perp ((hull a s) ⊔ perp (byCols P)) = byCols P ⊓ perp (hull a s) := by
    refine le_antisymm (le_inf ?_ (perp_anti le_sup_left))
      (le_perp.mpr (sup_le (le_perp.mp inf_le_right) (perp_anti inf_le_left)))
    simpa using perp_anti (show perp (byCols P) ≤ hull a s ⊔ perp (byCols P) from le_sup_right)
  have hh := perp_dim (hull a s ⊔ perp (byCols P))
  rw [hl] at hh
  have := finrank_sup_add_finrank_inf_eq (hull a s) (perp (byCols P))
  have := perp_dim (byCols P)
  have := read_sum a (byCols P) s
  unfold quotient
  omega

namespace Tight

variable (H : Tight a b c P s p q) {g d : Fin 4}

def raw (g : Fin 4) : M K →ₗ[K] M K :=
  ∑ i ∈ (H.block g).toFinset, (pairing (b i)).smulRight (H.weight i • a i)

def res (g : Fin 4) := (quotient P).comp (H.raw g)

theorem raw_mem (g : Fin 4) (Y : M K) : H.raw g Y ∈ hull a (H.block g) := by
  rw [raw,LinearMap.sum_apply]
  exact sum_mem fun i hi => smul_mem _ _ (smul_mem _ _ (mem_hull a (Set.mem_toFinset.mp hi)))

theorem raw_apply (g : Fin 4) (Y X : M K) :
    trace (H.raw g Y * X) = ∑ i ∈ (H.block g).toFinset,
      trace (b i * Y) * (trace (a i * X) * H.weight i) := by
  rw [raw,LinearMap.sum_apply,sum_mul,trace_sum]
  apply sum_congr rfl
  intro i hi
  change trace ((trace (b i * Y) • H.weight i • a i) * X) = _
  rw [smul_mul_assoc,smul_mul_assoc,trace_smul,trace_smul,smul_eq_mul,smul_eq_mul,mul_comm (H.weight i)]

include H

theorem eqn (Y : M K) (hX : X ∈ byCols P) {w : s → K} (hw : w ∈ exteriorTests c s P) :
    (∑ i : s, if i.val ∈ H.J then words b s Y i * (words a s X i * w i) else 0) = 0 := by
  obtain ⟨Z,hz,rfl⟩ := hw
  have he := (H.computes hX).words_dot Y Z
  rw [mem_perp'.mp hz _ (cols_sends le_rfl hX Y),dotProduct] at he
  refine Eq.trans ?_ he
  apply sum_congr rfl
  intro i hi
  rw [Pi.mul_apply]
  split
  · rfl
  next h =>
    have : words c s Z i = 0 := by_contra fun hn => h ⟨i.property,Z,hz,hn⟩
    simp only [this,mul_zero]

theorem sum_all (g : Fin 4) (Y X : M K) :
    trace (H.raw g Y * X) = ∑ i : s, if i.val ∈ H.J ∧ H.ray i = g then
      words b s Y i * (words a s X i * H.weight i) else 0 := by
  rw [H.raw_apply]
  let f := fun i : I => trace (b i * Y) * (trace (a i * X) * H.weight i)
  have he : (H.block g).toFinset = s.toFinset.filter (· ∈ H.block g) := by
    ext i
    simp only [Set.mem_toFinset,mem_filter]
    exact ⟨fun hi => ⟨H.sub_s g hi,hi⟩,And.right⟩
  rw [he,sum_filter,sum_subtype (p := (· ∈ s)) _ (fun i => Set.mem_toFinset)
    (fun i => if i ∈ H.block g then f i else 0)]
  apply sum_congr rfl
  intro i hi
  by_cases he : i.val ∈ H.block g
  · rw [ite_eq_left he,ite_eq_left (show i.val ∈ H.J ∧ H.ray i = g from he)]
    rfl
  rw [ite_eq_right he,ite_eq_right (show ¬(i.val ∈ H.J ∧ H.ray i = g) from he)]

theorem link_one (Y : M K) : H.res 0 Y + H.res 2 Y + H.res 3 Y = 0 := by
  unfold res
  rw [LinearMap.comp_apply,LinearMap.comp_apply,LinearMap.comp_apply,← map_add,← map_add,vanishes]
  apply mem_perp.mpr
  intro X hx
  rw [Matrix.add_mul,Matrix.add_mul,trace_add,trace_add,H.sum_all,H.sum_all,H.sum_all,
    ← sum_add_distrib,← sum_add_distrib]
  refine Eq.trans ?_ (H.eqn Y hx H.first)
  apply sum_congr rfl
  intro i hi
  generalize H.ray i.val = r
  fin_cases r <;> by_cases hj : i.val ∈ H.J <;> simp [hj]

theorem link_two (Y : M K) : H.res 1 Y - H.res 2 Y + H.res 3 Y = 0 := by
  unfold res
  rw [LinearMap.comp_apply,LinearMap.comp_apply,LinearMap.comp_apply,← map_sub,← map_add,vanishes]
  apply mem_perp.mpr
  intro X hx
  rw [Matrix.add_mul,Matrix.sub_mul,trace_add,trace_sub,H.sum_all,H.sum_all,H.sum_all,
    ← sum_sub_distrib,← sum_add_distrib]
  refine Eq.trans ?_ (H.eqn Y hx H.second)
  apply sum_congr rfl
  intro i hi
  generalize H.ray i.val = r
  fin_cases r <;> by_cases hj : i.val ∈ H.J <;> simp [hj]

end Tight

theorem shadow : quotient P X = 0 ↔ ∀ v ∈ P, X *ᵥ v = 0 := by
  rw [vanishes,perp_cols,mem_rows]
  exact ⟨fun h v hv => funext fun i => normal_mem.mp (h i) v hv,
    fun h i => normal_mem.mpr fun v hv => congrFun (h v hv) i⟩

theorem same_shadow (h : quotient P X = quotient P Y) :
    ∀ v ∈ P, X *ᵥ v = Y *ᵥ v := by
  rw [← sub_eq_zero,← map_sub,shadow] at h
  exact fun v hv => sub_eq_zero.mp (by rw [← sub_mulVec,h _ hv])

omit [Fintype I] in
theorem image_shadow (h : quotient P X ∈ (hull a t).map (quotient P)) {v : V K} (hv : v ∈ P)
    (hu : ∀ i ∈ t, a i *ᵥ v ∈ L) : X *ᵥ v ∈ L := by
  obtain ⟨Y,hy,he⟩ := h
  rw [← same_shadow he _ hv]
  clear he
  induction hy using span_induction with
  | mem i hi =>
    obtain ⟨i,hi,rfl⟩ := hi
    exact hu i hi
  | zero => rw [zero_mulVec];exact zero_mem _
  | add X Y h h' he he' => rw [add_mulVec];exact add_mem he he'
  | smul r X h he => rw [smul_mulVec];exact smul_mem _ _ he

namespace Tight

variable (H : Tight a b c P s p q) {g d : Fin 4}

def window (g : Fin 4) := (hull a (H.block g)).map (quotient P)
theorem window_dim (g : Fin 4) : finrank K (H.window g) = H.count g := restrict_map _ _ _

theorem res_in (g : Fin 4) (Y : M K) : H.res g Y ∈ H.window g :=
  ⟨_,H.raw_mem g _,rfl⟩

theorem reads_in (hi : i ∈ H.block g) : quotient P (a i) ∈ H.window g :=
  ⟨_,mem_hull _ hi,rfl⟩

theorem wide_of_silent (hi : i ∈ H.block g) (hx : quotient P X ∈ H.window g)
    (hn : quotient P X ≠ 0) (hs : X *ᵥ p = 0) : 2 ≤ H.count g := by
  by_contra ht
  have hh := Twin.line_of_mem (A := H.window g) (by rw [H.window_dim];omega) hx hn
  obtain ⟨r,hr⟩ := mem_span_singleton.mp (hh (H.reads_in hi))
  rw [← map_smul] at hr
  have := same_shadow hr _ H.hp
  rw [smul_mulVec,hs,smul_zero] at this
  exact H.nonzero ⟨_,hi.1.1⟩ this.symm

theorem inhabit {r : M K ⧸ perp (byCols P)} (hx : r ∈ H.window g)
    (hn : r ≠ 0) : (H.block g).Nonempty := by
  by_contra ht
  have hh : H.count g = 0 := (read_zero _ _ _).mpr (by simp [Set.not_nonempty_iff_eq_empty.mp ht])
  rw [← H.window_dim,Submodule.finrank_eq_zero] at hh
  rw [hh] at hx
  exact hn hx

theorem point_to (hi : i ∈ H.block g) (hx : quotient P X ∈ H.window g)
    (hn : quotient P X ≠ 0) (hy : y ∈ P) (hy' : X *ᵥ y ≠ 0)
    (hs : X *ᵥ p = 0 ∨ y = p) :
    a i *ᵥ p ∈ K ∙ (X *ᵥ y) := by
  have : ∃ L : Lines K, finrank K L = 1 ∧ a i *ᵥ p ∈ L ∧ X *ᵥ y ∈ L := by
    rcases hs with hs|rfl
    · obtain ⟨L,hL,hL'⟩ := H.constant (H.wide_of_silent hi hx hn hs)
      exact ⟨L,hL,hL' _ hi _ H.hp,image_shadow hx hy (fun j hj => hL' j hj y hy)⟩
    exact ⟨_,H.point ⟨_,hi.1.1⟩,mem_span_singleton_self _,image_shadow hx hy
      (fun j hj => H.ordered _ _ (H.agree hi hj))⟩
  obtain ⟨L,hL,hi',hy''⟩ := this
  exact mem_span_singleton.mpr (direction_multiple hL hy'' hy' hi')

theorem unique {r : M K ⧸ perp (byCols P)} (hg : r ∈ H.window g)
    (hd : r ∈ H.window d) (hn : r ≠ 0) : g = d := by
  obtain ⟨i,hi⟩ := H.inhabit hg hn
  obtain ⟨j,hj⟩ := H.inhabit hd hn
  obtain ⟨X,rfl⟩ := mkQ_surjective (perp (byCols P)) r
  have : ∃ y ∈ P, X *ᵥ y ≠ 0 ∧ (X *ᵥ p = 0 ∨ y = p) := by
    by_cases h : X *ᵥ p = 0
    · by_contra! hno
      exact hn (shadow.mpr fun v hv => by_contra fun ht => (hno v hv ht).1 h)
    exact ⟨p,H.hp,h,Or.inr rfl⟩
  obtain ⟨y,hy,hy',hs⟩ := this
  exact H.separate (finrank_span_singleton hy') hi hj
    (H.point_to hi hg hn hy hy' hs) (H.point_to hj hd hn hy hy' hs)

include H

def core := (H.res 0).ker

theorem corner (hg : H.res g Y = 0) : H.res 2 Y = 0 ∧ H.res 3 Y = 0 := by
  have he := H.link_one Y
  have hf := H.link_two Y
  fin_cases g <;> change H.res _ Y = 0 at hg
  · rw [show H.res 0 Y = 0 from hg,zero_add] at he
    have hh := eq_neg_of_add_eq_zero_left he
    have hm : H.res 2 Y ∈ H.window 3 := hh.symm ▸ neg_mem (H.res_in 3 Y)
    have h2 : H.res 2 Y = 0 := by_contra fun hn =>
      (by decide : (2 : Fin 4) ≠ 3) (H.unique (H.res_in _ _) hm hn)
    exact ⟨h2,by simpa [h2] using he⟩
  · rw [show H.res 1 Y = 0 from hg,zero_sub] at hf
    have hh := (eq_neg_of_add_eq_zero_right hf).trans (neg_neg _) |>.symm
    have hm : H.res 2 Y ∈ H.window 3 := hh.symm ▸ H.res_in 3 Y
    have h2 : H.res 2 Y = 0 := by_contra fun hn =>
      (by decide : (2 : Fin 4) ≠ 3) (H.unique (H.res_in _ _) hm hn)
    exact ⟨h2,hh.symm.trans h2⟩
  · rw [show H.res 2 Y = 0 from hg,add_zero] at he
    have hh := eq_neg_of_add_eq_zero_right he
    have hm : H.res 3 Y ∈ H.window 0 := hh.symm ▸ neg_mem (H.res_in 0 Y)
    exact ⟨hg,by_contra fun hn => (by decide : (3 : Fin 4) ≠ 0) (H.unique (H.res_in _ _) hm hn)⟩
  rw [show H.res 3 Y = 0 from hg,add_zero] at he
  have hh := eq_neg_of_add_eq_zero_right he
  have hm : H.res 2 Y ∈ H.window 0 := hh.symm ▸ neg_mem (H.res_in 0 Y)
  exact ⟨by_contra fun hn => (by decide : (2 : Fin 4) ≠ 0) (H.unique (H.res_in _ _) hm hn),hg⟩

theorem all_zero (hg : H.res g Y = 0) (d : Fin 4) : H.res d Y = 0 := by
  obtain ⟨h2,h3⟩ := H.corner hg
  have he := H.link_one Y
  have hf := H.link_two Y
  simp only [h2,h3,add_zero,sub_zero] at he hf
  fin_cases d
  · exact he
  · exact hf
  · exact h2
  exact h3

theorem mem_core_iff (g : Fin 4) : Y ∈ H.core ↔ H.res g Y = 0 :=
  ⟨fun h => H.all_zero (g := 0) h _,fun h => H.all_zero h _⟩

theorem core_dim (g : Fin 4) : 9 ≤ finrank K H.core + H.count g := by
  have he := dim_map (H.res g) ⊤
  have hl : (⊤ : Family K).map (H.res g) ≤ H.window g := by
    rintro _ ⟨Y,_,rfl⟩
    exact H.res_in _ _
  have hh := finrank_mono hl
  have hk : (H.res g).ker = H.core := by ext;exact (H.mem_core_iff g).symm
  rw [hk,top_inf_eq,finrank_top,dimM] at he
  rw [H.window_dim] at hh
  omega

theorem cost_core (g : Fin 4) :
    readWidth b H.core (H.block g) + H.count g ≤ H.msize g := by
  let t := H.block g
  let w : t → K := fun i => H.weight i
  have hw : ∀ i, w i ≠ 0 := fun i => H.live_weight _ i.property.1
  unfold readWidth count msize
  rw [readWidth,← dim_inj (((byCols P).map (words a (H.block g)))) _ (scale_inj hw),add_comm,
    ← Set.fintypeCard_eq_ncard]
  apply code_orth
  rintro _ ⟨_,⟨X,hx,rfl⟩,rfl⟩ _ ⟨Y,hy,rfl⟩
  have hz : H.raw g Y ∈ perp (byCols P) := vanishes.mp ((H.mem_core_iff g).mp hy)
  have he := mem_perp.mp hz _ hx
  rw [H.raw_apply,sum_subtype (p := (· ∈ t)) _ (fun i => Set.mem_toFinset)
    (fun i => trace (b i * Y) * (trace (a i * X) * H.weight i))] at he
  rw [dotProduct]
  refine Eq.trans ?_ he
  apply sum_congr rfl
  intro i _
  change H.weight i * trace (a i * X) * trace (b i * Y) = _
  ring

theorem partition : H.J = H.block 0 ∪ H.block 1 ∪ H.block 2 ∪ H.block 3 := by
  ext i
  simp only [Set.mem_union,block,Set.mem_ofPred_eq]
  generalize H.ray i = g
  fin_cases g <;> simp

theorem apart (hne : g ≠ d) : Disjoint (H.block g) (H.block d) :=
  Set.disjoint_left.mpr fun _ hi hj => hne (hi.2.symm.trans hj.2)

theorem mass : H.J.ncard = H.msize 0 + H.msize 1 + H.msize 2 + H.msize 3 := by
  conv => lhs;rw [H.partition]
  unfold msize
  rw [Set.ncard_union_eq,Set.ncard_union_eq,Set.ncard_union_eq]
  · exact H.apart (by decide)
  · exact disjoint_sup_left.mpr ⟨H.apart (by decide),H.apart (by decide)⟩
  exact disjoint_sup_left.mpr ⟨disjoint_sup_left.mpr ⟨H.apart (by decide),H.apart (by decide)⟩,
    H.apart (by decide)⟩

theorem account : readWidth b H.core H.J +
    (H.count 0 + H.count 1 + H.count 2 + H.count 3) ≤ H.J.ncard := by
  conv => lhs;lhs;rw [H.partition]
  rw [H.mass]
  have := read_union b H.core (H.block 0 ∪ H.block 1 ∪ H.block 2) (H.block 3)
  have := read_union b H.core (H.block 0 ∪ H.block 1) (H.block 2)
  have := read_union b H.core (H.block 0) (H.block 1)
  have := H.cost_core 0
  have := H.cost_core 1
  have := H.cost_core 2
  have := H.cost_core 3
  omega

theorem balance : finrank K H.core + (H.count 0 + H.count 1 + H.count 2 + H.count 3)
    ≤ H.J.ncard + 4 := by
  have := H.account
  have := read_sum b H.core H.J
  have := perp_dim (hull b H.J)
  have := finrank_mono (show H.core ⊓ perp (hull b H.J) ≤ perp (hull b H.J) from inf_le_right)
  have hh : 5 ≤ finrank K (hull b H.J) := H.label_width
  omega

theorem deficit : finrank K H.core ≤ 8 := by
  have := H.balance
  have := H.mass
  have := H.cost 0
  have := H.cost 1
  have := H.cost 2
  have := H.cost 3
  omega

theorem occupied (g : Fin 4) : (H.block g).Nonempty := by
  by_contra ht
  have : H.count g = 0 := (read_zero _ _ _).mpr (by simp [Set.not_nonempty_iff_eq_empty.mp ht])
  have := H.core_dim g
  have := H.deficit
  omega

theorem projected : ∃ v : V K, v ≠ 0 ∧ ∀ i ∈ H.J, a i *ᵥ p ⬝ᵥ v = 0 := by
  obtain ⟨i,hi⟩ := H.occupied 0
  obtain ⟨j,hj⟩ := H.occupied 1
  obtain ⟨k,hk⟩ := H.occupied 2
  obtain ⟨l,hl⟩ := H.occupied 3
  obtain ⟨_,⟨v,rfl⟩,hn,hv⟩ := H.close.line H.dim_A H.dim_C
    (H.different hi hj (by decide)) (H.different hi hk (by decide))
    (H.different hj hk (by decide)) (H.different hi hl (by decide))
    (H.different hj hl (by decide)) (H.different hk hl (by decide))
  refine ⟨v,fun h => hn (by rw [h,map_zero]),fun i hi => ?_⟩
  let r : s := ⟨i,hi.1⟩
  have he := congrFun (ratio_mul H.live v).symm r
  rw [Pi.mul_apply,hv r ((H.hitJ r).mpr hi),zero_mul] at he
  rw [exteriorFan_at] at he
  exact he

theorem dimension : finrank K H.core = 8 := by
  have := H.deficit
  by_contra ht
  have hh (g : Fin 4) : 2 ≤ H.count g := by have := H.core_dim g;omega
  obtain ⟨v,hv,he⟩ := H.projected
  have hs : H.J.ncard ≤ 10 := by
    refine H.centered (normal (K ∙ v)) (plane_normal (finrank_span_singleton hv)).le ?_
    intro i hi y hy
    obtain ⟨L,hL,hf⟩ := H.constant (hh (H.ray i))
    obtain ⟨r,hr⟩ := direction_multiple hL (hf i (H.member hi) p H.hp)
      (H.nonzero ⟨i,hi.1⟩) (hf i (H.member hi) y hy)
    apply normal_mem.mpr
    intro w hw
    obtain ⟨d,rfl⟩ := mem_span_singleton.mp hw
    rw [← hr,smul_dotProduct,dotProduct_smul,he _ hi,smul_zero,smul_zero]
  have := H.balance
  have := hh 0
  have := hh 1
  have := hh 2
  have := hh 3
  have := H.core_dim 0
  omega

theorem outer : width b (s \ H.J) + H.J.ncard ≤ 15 := by
  obtain ⟨v,hv,he⟩ := H.projected
  let L : Family K := K ∙ dy p v
  let t := active a L
  have ht : t ⊆ s \ H.J := by
    rintro i ⟨X,hx,hxi⟩
    have hl : L ≤ byCols P := (span_singleton_le_iff_mem _ _).mpr (dy_cols H.hp v)
    refine ⟨H.active_eq.le (seen_active a (hl hx) hxi),fun hi => hxi ?_⟩
    obtain ⟨r,rfl⟩ := mem_span_singleton.mp hx
    change trace (a i * (r • dy p v)) = 0
    rw [mul_smul_comm,trace_smul,dy,mul_vecMulVec,trace_vecMulVec,he i hi,smul_zero]
  have hl := (H.formula.gives (s := t) (seen_active a (show dy p v ∈ L from
    mem_span_singleton_self _))).left_space
  rw [cPart_dy hv] at hl
  have hm := finrank_mono (H.fill _ (ht.trans Set.sdiff_subset) hl)
  rw [cols_dim,H.plane] at hm
  have ha := H.formula.active_read (S := L) (cols_sends (show L ≤ byCols (K ∙ p)
    from (span_singleton_le_iff_mem _ _).mpr (dy_cols (mem_span_singleton_self _) v)))
  have hb : readWidth c (perp (byCols (K ∙ p))) t + 3 = width c t := by
    have hh := exteriorTests_dim hl
    rw [finrank_span_singleton H.hp0,mul_one] at hh
    exact hh
  have hc := read_drop b ⊤ (s \ H.J) t
  rw [read_top,read_top] at hc
  have := read_le b ((⊤ : Family K) ⊓ perp (hull b t)) ((s \ H.J) \ t)
  have := Set.ncard_sdiff_add_ncard_of_subset ht
  have := Set.ncard_sdiff_add_ncard_of_subset (show H.J ⊆ s from Set.inter_subset_left)
  have := H.size
  change width b t + readWidth c (perp (byCols (K ∙ p))) t ≤ t.ncard at ha
  change 3 * 2 ≤ width c t at hm
  omega

def thin := {i ∈ H.J | H.count (H.ray i) ≤ 1}

theorem thick (g : Fin 4) :
    readWidth b H.core (H.block g \ H.thin) + 1 ≤ H.count g := by
  by_cases hh : H.count g ≤ 1
  · have h0 := (read_zero b H.core (H.block g \ H.thin)).mpr (by
      intro i hi
      exact False.elim (hi.2 ⟨hi.1.1,by rw [hi.1.2];exact hh⟩))
    have := H.core_dim g
    have := H.dimension
    omega
  have := read_mono b H.core (show H.block g \ H.thin ⊆ H.block g from Set.sdiff_subset)
  have := H.cost g
  have := H.cost_core g
  omega

theorem thick_all : readWidth b H.core (H.J \ H.thin) + 8 ≤ H.J.ncard := by
  let t (i : Fin 4) := H.block i \ H.thin
  have he : H.J \ H.thin = t 0 ∪ t 1 ∪ t 2 ∪ t 3 := by
    conv => lhs;lhs;rw [H.partition]
    simp only [t,Set.union_sdiff_distrib]
  rw [he]
  have := read_union b H.core (t 0 ∪ t 1 ∪ t 2) (t 3)
  have := read_union b H.core (t 0 ∪ t 1) (t 2)
  have := read_union b H.core (t 0) (t 1)
  have hh (g : Fin 4) : readWidth b H.core (t g) + 1 ≤ H.count g := H.thick g
  have := hh 0
  have := hh 1
  have := hh 2
  have := hh 3
  have := H.balance
  have := H.dimension
  omega

theorem survives : ∃ Y : M K, Y ≠ 0 ∧ s ∩ seen b Y ⊆ H.thin := by
  have hb : readWidth b H.core (s \ H.thin) < finrank K H.core := by
    have hh := read_union b H.core (s \ H.J) (H.J \ H.thin)
    have hl := read_mono b H.core (show s \ H.thin ⊆ (s \ H.J) ∪ (H.J \ H.thin) from
      fun i hi => (em (i ∈ H.J)).elim (fun h => Or.inr ⟨h,hi.2⟩) (fun h => Or.inl ⟨hi.1,h⟩))
    have hm := read_subspace b (s \ H.J) (show H.core ≤ ⊤ from le_top)
    rw [read_top] at hm
    have := H.outer
    have := H.thick_all
    have := H.dimension
    omega
  obtain ⟨Y,hy,hy'⟩ := nonzero_of_dim (A := H.core ⊓ perp (hull b (s \ H.thin)))
    (by have := read_sum b H.core (s \ H.thin);omega)
  exact ⟨Y,hy',fun i hi => by_contra fun ht => hi.2 (mem_perp_hull.mp hy.2 i ⟨hi.1,ht⟩)⟩

end Tight

theorem supported (h : Computes a b c s (byCols P)) (hy : s ∩ seen b Y ⊆ t) :
    byCols (cPart Y) ≤ hull a t ⊔ perp (byCols P) := by
  conv => rhs;rw [← perp_perp (hull a t ⊔ perp (byCols P))]
  rw [← image_left]
  rintro _ ⟨Z,rfl⟩
  apply mem_perp.mpr
  intro X hx
  have ha := perp_anti (show hull a t ≤ hull a t ⊔ perp (byCols P) from le_sup_left) hx
  have hp := perp_anti (show perp (byCols P) ≤ hull a t ⊔ perp (byCols P) from le_sup_right) hx
  rw [perp_perp] at hp
  change trace (Y * Z * X) = 0
  rw [trace_mul_cycle,h hp]
  apply sum_eq_zero
  intro i hi
  by_cases hh : trace (b i * Y) = 0
  · rw [hh,mul_zero,zero_mul]
  rw [mem_perp_hull.mp ha i (hy ⟨Set.mem_toFinset.mp hi,hh⟩),zero_mul,zero_mul]

theorem column_plane (hp : finrank K P = 2) (hy : y ≠ 0) :
    finrank K ((byCols (K ∙ y)).map (quotient P)) = 2 := by
  have hh := dim_map (quotient P) (byCols (K ∙ y))
  rw [quotient,ker_mkQ,perp_cols,← show rectangle (K ∙ y) (normal P) =
    byCols (K ∙ y) ⊓ byRows (normal P) from rfl,ray_rectangle (normal P) hy,
    dim_inj (normal P) _ (dy_inj hy),cols_dim,finrank_span_singleton hy] at hh
  have := normal_dim P
  unfold quotient
  rw [perp_cols]
  omega

theorem at_column (h : Computes a b c s (byCols P)) (hp : finrank K P = 2)
    (hy : s ∩ seen b Y ⊆ t) (hn : Y ≠ 0) (hw : readWidth a (byCols P) t ≤ 2)
    (hx : p ∈ P) : readWidth a (byCols P) t = 2 ∧ atLine a p t := by
  have hy0 : ∃ v, Y *ᵥ v ≠ 0 := by
    by_contra! hno
    exact hn (Matrix.mulVec_injective (funext fun v => by rw [hno,zero_mulVec]))
  obtain ⟨v,hy'⟩ := hy0
  let y := Y *ᵥ v
  have hcy : y ∈ cPart Y := ⟨v,rfl⟩
  have he : (byCols (K ∙ y)).map (quotient P) ≤ (hull a t).map (quotient P) := by
    rintro _ ⟨X,hx,rfl⟩
    obtain ⟨U,hu,V,hv,rfl⟩ := mem_sup.mp (supported h hy
      (cols_sub ((span_singleton_le_iff_mem _ _).mpr hcy) hx))
    exact ⟨U,hu,by rw [map_add,vanishes.mpr hv,add_zero]⟩
  have hh := finrank_mono he
  rw [column_plane hp hy',restrict_map] at hh
  have he' := Submodule.eq_of_le_of_finrank_eq he
    (by rw [column_plane hp hy',restrict_map];exact le_antisymm hh hw)
  refine ⟨le_antisymm hw hh,_,finrank_span_singleton hy',fun i hi => ?_⟩
  obtain ⟨X,hX,hX'⟩ := he'.ge (show quotient P (a i) ∈ (hull a t).map (quotient P)
    from ⟨_,mem_hull _ hi,rfl⟩)
  rw [← same_shadow hX' _ hx]
  rw [← fan_image] at hX
  obtain ⟨v,rfl⟩ := hX
  rw [show fan y v = vecMulVec y v from rfl,vecMulVec_mulVec,op_smul_eq_smul]
  exact smul_mem _ _ (mem_span_singleton_self _)

namespace Tight

variable (H : Tight a b c P s p q) {g d : Fin 4}
include H

theorem thin_width : readWidth a (byCols P) H.thin ≤ 2 := by
  obtain ⟨Y,_,hy⟩ := outside (A := ⊤) (B := H.core)
    (by rw [H.dimension,finrank_top,dimM];decide)
  have hn (g : Fin 4) : H.res g Y ≠ 0 := fun h => hy ((H.mem_core_iff g).mpr h)
  let W := (K ∙ H.res 2 Y) ⊔ (K ∙ H.res 3 Y)
  have hw : finrank K W ≤ 2 := by
    have hh := finrank_sup_add_finrank_inf_eq (K ∙ H.res 2 Y) (K ∙ H.res 3 Y)
    rw [finrank_span_singleton (hn 2),finrank_span_singleton (hn 3)] at hh
    unfold W
    omega
  have hm (g : Fin 4) : H.res g Y ∈ W := by
    have h2 : H.res 2 Y ∈ W := mem_sup_left (mem_span_singleton_self _)
    have h3 : H.res 3 Y ∈ W := mem_sup_right (mem_span_singleton_self _)
    have he := eq_neg_of_add_eq_zero_left (H.link_one Y)
    have hf := eq_neg_of_add_eq_zero_left (H.link_two Y)
    fin_cases g
    · change H.res 0 Y ∈ W
      rw [eq_sub_of_add_eq he]
      exact sub_mem (neg_mem h3) h2
    · exact (sub_mem_iff_left W h2).mp (hf.symm ▸ neg_mem h3)
    · exact h2
    exact h3
  rw [← restrict_map]
  apply le_trans _ hw
  apply finrank_mono
  rw [map_le_iff_le_comap,hull_le]
  intro i hi
  have hl := Twin.line_of_mem (A := H.window (H.ray i)) (by rw [H.window_dim];exact hi.2)
    (H.res_in _ Y) (hn _)
  exact (span_singleton_le_iff_mem _ _).mpr (hm _) (hl (H.reads_in (H.member hi.1)))

theorem impossible : False := by
  obtain ⟨Y,hy,hs⟩ := H.survives
  obtain ⟨hh,L,hL,ha⟩ := at_column H.computes H.plane hs hy H.thin_width H.hp
  rcases H.thin.eq_empty_or_nonempty with h0|⟨i,hi⟩
  · have := (read_zero a (byCols P) H.thin).mpr (by simp [h0])
    omega
  have hm : H.thin ⊆ H.block (H.ray i) := by
    intro j hj
    exact ⟨hj.1,H.separate hL (H.member hj.1) (H.member hi.1) (ha _ hj) (ha _ hi)⟩
  have := (read_mono a (byCols P) hm).trans hi.2
  omega

end Tight

theorem Plot.crossing_bound (H : Plot a b c P s p q) :
    4 ≤ finrank K (crossed H.A H.C) := by
  by_contra ht
  exact Tight.impossible (⟨H,by omega⟩ : Tight a b c P s p q)

theorem clean_view {a b c : I → M F₃} {P : Lines F₃} {p q : V K}
    (f : F₃ →+* K) (h : Frame a b c P s)
    (H : View (upList f a) (upList f b) (upList f c) (grow f P) s p q)
    (hu : Across a c P s) :
    Clean H.A H.Z ∧ finrank K H.Z ≤ 2 ∧ 4 ≤ finrank K H.D := by
  obtain ⟨R⟩ := plot f h H hu
  have hc := H.clean R.free R.crossing_bound
  have hz := clean_bound f h H hc
  exact ⟨hc,hz,by have := H.lower_bound;omega⟩

end

end Lemmata.MatmulRank23.Ternary.Splice
