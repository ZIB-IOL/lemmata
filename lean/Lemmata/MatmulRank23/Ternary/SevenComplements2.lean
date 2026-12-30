module

public import Lemmata.MatmulRank23.Ternary.SevenComplements1

/-!
# Decomposing the support outside an atom (2 of 2)
-/

@[expose] public section

namespace Lemmata.MatmulRank23.Ternary

open Matrix Module Submodule Finset
open scoped Classical

noncomputable section

variable {K I : Type} [Field K] [Fintype I] {a b c : I → M K} {X Y Z : M K}
    {S T L : Family K} {P Q : Lines K} {p q r : V K}
    {s t u : Set I} {i j : I}
variable {a b c : I → M F₃} {P Q : Lines F₃} {X Y Z : M F₃} {S T : Family F₃}
variable {D E G H v w : Set I} {x y z p q r : V F₃} {L R : Lines F₃} {k l : I}

section

open Hyper High FiveOuter

section

variable {Z₀ : M F₃} {o : I} {W : Family F₃} {d e f g : Set I}

theorem combined_le {B : Space F₃ u} (hs : s ⊆ u) (ht : t ⊆ u) (he : u ⊆ s ∪ t) :
    finrank F₃ B ≤ finrank F₃ (B.map (pull hs)) + finrank F₃ (B.map (pull ht)) := by
  let L := B ⊓ (pull hs).ker
  have hh : L ⊓ (pull ht).ker = ⊥ := by
    refine eq_bot_iff.mpr fun w hw => ?_
    change w = 0
    funext j
    rcases he j.property with hj|hj
    · exact congrFun (show pull hs w = 0 from hw.1.2) ⟨_,hj⟩
    exact congrFun (show pull ht w = 0 from hw.2) ⟨_,hj⟩
  have hl := dim_map (pull ht) L
  rw [hh,finrank_bot] at hl
  have := finrank_mono (Submodule.map_mono (f := pull ht) (show L ≤ B from inf_le_left))
  have hd := dim_map (pull hs) B
  change _ + finrank F₃ L = _ at hd
  omega

theorem atJoin_union (a c : I → M F₃) (P : Lines F₃) (T W : Family F₃) (s t : Set I) :
    finrank F₃ (atJoin a c P T W (s ∪ t)) ≤ finrank F₃ (atJoin a c P T W s) +
      finrank F₃ (atJoin a c P T W t) := by
  have hh := combined_le (B := atJoin a c P T W (s ∪ t))
    (Set.subset_union_left (s := s)) (Set.subset_union_right (t := t)) (Set.Subset.refl _)
  unfold atJoin at *
  rw [Submodule.map_sup,Submodule.map_sup,pull_relations,pull_relations,pull_relations,pull_relations] at hh
  exact hh

namespace AtParts

variable (h : AtParts a b c Z₀ i P s u T X o W d e f g)
include h

theorem levels :
    readWidth a (byCols P) d = 2 ∧ readWidth a (byCols P) e = 2 ∧
    readWidth a (byCols P) f = 2 ∧ readWidth a (byCols P) g = 1 :=
  ⟨(h.first.sizes'.2.2.1 h.sizes.1).1,(h.second.sizes'.2.2.1 h.sizes.2.1).1,
    (h.third.sizes'.2.2.1 h.sizes.2.2.1).1,(h.last.sizes'.2.2.2 h.sizes.2.2.2.1 h.sizes.2.2.2.2).1⟩

theorem sum_gain :
    4 ≤ atGain a c P T W d + atGain a c P T W e + atGain a c P T W f + atGain a c P T W g := by
  have hu : 11 ≤ finrank F₃ (atJoin a c P T W u) := h.lower
  rw [← h.cover.cover] at hu
  have := atJoin_union a c P T W (d ∪ e ∪ f) g
  have := atJoin_union a c P T W (d ∪ e) f
  have := atJoin_union a c P T W d e
  have := h.first.gain;have := h.second.gain;have := h.third.gain;have := h.last.gain
  have := h.levels
  omega

theorem count_zero {v : Set I} (hv : AtSlice a b c Z₀ i P s u T X o W v) (hn : 3 ≤ v.ncard) (hr : readWidth a (byCols (cPart X)) v = 0) : atGain a c P T W v ≤ 1 := by
  have := hv.limit_gain;have := (hv.sizes'.2.2.1 hn).1
  have he : v ⊆ u \ active a (byCols (cPart X)) := fun i hi => ⟨hv.small hi,(read_zero _ _ _).mp hr hi⟩
  have := (Set.ncard_mono he).trans h.few;omega

theorem small :
    readWidth a (byCols (cPart X)) d = 1 ∧ readWidth a (byCols (cPart X)) e = 1 ∧
    readWidth a (byCols (cPart X)) f = 1 ∧ readWidth a (byCols (cPart X)) g ≤ 1 := by
  have h₀ := (h.cover.minus (active a (byCols (cPart X)))).le.trans h.few
  have := h.first.limit_add h.sizes.1
  have := h.second.limit_add h.sizes.2.1
  have := h.third.limit_add h.sizes.2.2.1
  have := h.last.limit_last h.sizes.2.2.2.1 h.sizes.2.2.2.2
  have h₁ := h.count_zero h.first h.sizes.1
  have h₂ := h.count_zero h.second h.sizes.2.1
  have h₃ := h.count_zero h.third h.sizes.2.2.1
  have := h.sum_gain
  omega

end AtParts

end

section

variable {d e f g : Set I}

namespace AtWord

def onPart (u d : Set I) : Space F₃ u :=
  (pull (show u \ d ⊆ u from Set.sdiff_subset)).ker

def keep (d : Set I) : (u → F₃) →ₗ[F₃] u → F₃ where
  toFun w j := if j.val ∈ d then w j else 0
  map_add' _ _ := funext fun _ => by simp;split <;> simp
  map_smul' _ _ := funext fun _ => by simp

variable {w y : u → F₃} {L : Space F₃ u}

omit [Fintype I] in
theorem on_iff : w ∈ onPart u d ↔ ∀ j : u, j.val ∉ d → w j = 0 := by
  constructor
  · intro h j hj
    exact congrFun (show pull (show u \ d ⊆ u from Set.sdiff_subset) w = 0 from h)
      ⟨_,j.property,hj⟩
  exact fun h => LinearMap.mem_ker.mpr (funext fun j => h _ j.property.2)

omit [Fintype I] in
theorem keep_on (d : Set I) (w : u → F₃) : keep d w ∈ onPart u d :=
  on_iff.mpr fun _ h => ite_eq_right h

omit [Fintype I] in
theorem keep_in (h : w ∈ onPart u d) : keep d w = w := by
  funext j
  by_cases hj : j.val ∈ d
  · exact ite_eq_left hj
  exact (ite_eq_right hj).trans (on_iff.mp h j hj).symm

omit [Fintype I] in
theorem keep_out (h : w ∈ onPart u d) (hd : Disjoint d e) : keep e w = 0 := by
  funext j
  by_cases hj : j.val ∈ e
  · exact (ite_eq_left hj).trans (on_iff.mp h j (Set.disjoint_right.mp hd hj))
  exact ite_eq_right hj

omit [Fintype I] in
theorem keep_sum (h : Quads u d e f g) (w : u → F₃) :
    keep d w + keep e w + keep f w + keep g w = w := by
  funext j
  have := h.cover.ge j.property
  have := h.st;have := h.sv;have := h.sw;have := h.tv;have := h.tw;have := h.vw
  simp only [Pi.add_apply,keep,LinearMap.coe_mk,AddHom.coe_mk]
  grind

omit [Fintype I] in
theorem keep_mul (d : Set I) (w y : u → F₃) : keep d (w * y) = w * keep d y := by
  funext j
  simp only [Pi.mul_apply,keep,LinearMap.coe_mk,AddHom.coe_mk]
  split <;> simp

omit [Fintype I] in
theorem on_mul (h : w ∈ onPart u d) (y : u → F₃) : y * w ∈ onPart u d :=
  on_iff.mpr fun j hj => mul_eq_zero_of_right _ (on_iff.mp h j hj)

omit [Fintype I] in
theorem keep_zero (hd : d ⊆ u) : keep d w = 0 ↔ pull hd w = 0 := by
  constructor
  · intro he
    funext j
    have := congrFun he ⟨_,hd j.property⟩
    exact (ite_eq_left j.property).symm.trans this
  intro he
  funext j
  by_cases hj : j.val ∈ d
  · exact (ite_eq_left hj).trans (congrFun he ⟨_,hj⟩)
  exact ite_eq_right hj

omit [Fintype I] in
theorem pull_keep (hd : d ⊆ u) (w : u → F₃) : pull hd (keep d w) = pull hd w :=
  funext fun j => ite_eq_left j.property

theorem on_rank (hd : d ⊆ u) (hl : L ≤ onPart u d) :
    finrank F₃ (L.map (pull hd)) = finrank F₃ L := by
  have hh : L ⊓ (pull hd).ker = ⊥ := by
    refine eq_bot_iff.mpr fun w hw => ?_
    exact (keep_in (hl hw.1)).symm.trans ((keep_zero hd).mpr hw.2)
  have := dim_map (pull hd) L
  rwa [hh,finrank_bot,add_zero] at this

end AtWord

end

variable {Z₀ : M F₃} {o : I} {W : Family F₃} {d e f g : Set I}

namespace AtWord

abbrev code (a : I → M F₃) (P : Lines F₃) (u : Set I) := (byCols P).map (words a u)
abbrev priv (a : I → M F₃) (P : Lines F₃) (u d : Set I) : Space F₃ u :=
  code a P u ⊓ onPart u d
abbrev triple (a : I → M F₃) (P : Lines F₃) (u d e f : Set I) :=
  priv a P u d ⊔ priv a P u e ⊔ priv a P u f
abbrev base (a c : I → M F₃) (P : Lines F₃) (T : Family F₃) (u : Set I) :=
  relations a c (byCols P) T u

omit [Fintype I] in
theorem pull_code (hd : d ⊆ u) : (code a P u).map (pull hd) = code a P d := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨_,⟨A,hA,rfl⟩,rfl⟩;exact ⟨_,hA,rfl⟩
  rintro _ ⟨A,hA,rfl⟩;exact ⟨_,⟨_,hA,rfl⟩,rfl⟩

theorem priv_dim (a : I → M F₃) (P : Lines F₃) (u d : Set I) :
    readWidth a (byCols P) (u \ d) + finrank F₃ (priv a P u d) = readWidth a (byCols P) u := by
  have hh := dim_map (pull (show u \ d ⊆ u from Set.sdiff_subset)) (code a P u)
  rw [pull_code] at hh
  exact hh

omit [Fintype I] in
theorem triple_in : triple a P u d e f ≤ code a P u :=
  sup_le (sup_le inf_le_left inf_le_left) inf_le_left

omit [Fintype I] in
theorem triple_parts {w : u → F₃} (hq : Quads u d e f g) (hw : w ∈ triple a P u d e f) :
    keep d w ∈ priv a P u d ∧ keep e w ∈ priv a P u e ∧ keep f w ∈ priv a P u f ∧
      keep g w = 0 := by
  obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hw
  obtain ⟨r,hr,t,ht,rfl⟩ := Submodule.mem_sup.mp hy
  simp only [map_add,keep_in hr.2,keep_in ht.2,keep_in hz.2,
    keep_out hr.2 hq.st,keep_out hr.2 hq.sv,keep_out hr.2 hq.sw,
    keep_out ht.2 hq.st.symm,keep_out ht.2 hq.tv,keep_out ht.2 hq.tw,
    keep_out hz.2 hq.sv.symm,keep_out hz.2 hq.tv.symm,keep_out hz.2 hq.vw,
    add_zero,zero_add]
  exact ⟨hr,ht,hz,trivial⟩

omit [Fintype I] in
theorem disjoint (hd : Disjoint d e) : Disjoint (priv a P u d) (priv a P u e) :=
  Submodule.disjoint_def.mpr fun _ h h' => (keep_in h.2).symm.trans (keep_out h'.2 hd.symm)

theorem triple_dim (hq : Quads u d e f g) (hd : finrank F₃ (priv a P u d) = 1)
    (he : finrank F₃ (priv a P u e) = 1) (hf : finrank F₃ (priv a P u f) = 1) :
    finrank F₃ (triple a P u d e f) = 3 := by
  have hh : Disjoint (priv a P u d ⊔ priv a P u e) (priv a P u f) := by
    refine Submodule.disjoint_def.mpr fun w hw hw' => (keep_in hw'.2).symm.trans ?_
    obtain ⟨r,hr,t,ht,rfl⟩ := Submodule.mem_sup.mp hw
    rw [map_add,keep_out hr.2 hq.sv,keep_out ht.2 hq.tv,add_zero]
  have h₁ := finrank_sup_add_finrank_inf_eq (priv a P u d) (priv a P u e)
  rw [(disjoint hq.st).eq_bot,finrank_bot,hd,he] at h₁
  have h₂ := finrank_sup_add_finrank_inf_eq (priv a P u d ⊔ priv a P u e) (priv a P u f)
  rw [hh.eq_bot,finrank_bot,hf] at h₂
  unfold triple;omega

end AtWord

end

section

open Hyper High FiveOuter AtWord

variable {Z₀ : M F₃} {o : I} {W : Family F₃} {d e f g : Set I}

namespace AtProbe

variable (h : AtProbe a b c Z₀ i P s u T X o)
include h

theorem two_code : finrank F₃ (code a (cPart X) u) = 2 := by
  have hh : finrank F₃ ↥(byCols P ⊓ perp (hull a u)) = 1 := by
    have := read_sum a (byCols P) u
    have := h.counts.1
    have := h.six
    omega
  have hz : X ≠ 0 := by intro he;have := h.dyad;rw [he,rank_zero] at this;omega
  have hx : X ∈ byCols (cPart X) ⊓ perp (hull a u) := ⟨columns X,mem_perp_hull.mpr
    fun _ hj => by_contra fun hn => (h.subset hn).2 hj⟩
  have h₁ := finrank_mono ((span_singleton_le_iff_mem _ _).mpr hx)
  rw [finrank_span_singleton hz] at h₁
  have h₂ := (finrank_mono (inf_le_inf_right (perp (hull a u)) h.col))
  have hd := read_sum a (byCols (cPart X)) u
  rw [cols_dim,cPart_dim,h.dyad] at hd
  change readWidth a (byCols (cPart X)) u = 2
  omega

theorem many {w : u → F₃} (hw : w ∈ code a (cPart X) u) (hn : w ≠ 0)
    (ht : t.ncard ≤ 4) (ho : w ∈ onPart u t) : False := by
  obtain ⟨Y,hy,rfl⟩ := hw
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hn
  have hd := h.dispersed hy j.property hj
  have he : u ∩ seen a Y ⊆ t :=
    fun k hk => by_contra fun hh => hk.2 (on_iff.mp ho ⟨_,hk.1⟩ hh)
  have := Set.ncard_mono he;omega

end AtProbe

namespace AtSlice

variable (h : AtSlice a b c Z₀ i P s u T X o W d)
include h

theorem local_dim (hn : 3 ≤ d.ncard) : finrank F₃ (priv a P u d) = 1 := by
  have := priv_dim a P u d;have := h.counts.1
  have := (h.sizes'.2.2.1 hn).2;omega

theorem last_dim (hn : 1 ≤ d.ncard) (hn' : d.ncard ≤ 2) : priv a P u d = ⊥ := by
  apply Submodule.finrank_eq_zero.mp
  have := priv_dim a P u d;have := h.counts.1
  have := (h.sizes'.2.2.2 hn hn').2;omega

theorem proj_rank (Q : Lines F₃) :
    finrank F₃ ((code a Q u).map (keep d)) = readWidth a (byCols Q) d := by
  have hh : (code a Q u).map (keep d) ≤ onPart u d := by
    rintro _ ⟨w,_,rfl⟩
    exact keep_on _ _
  rw [← on_rank h.small hh]
  have he : ((code a Q u).map (keep d)).map (pull h.small) = (code a Q u).map (pull h.small) := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨_,⟨w,hw,rfl⟩,rfl⟩
      exact ⟨w,hw,(pull_keep _ _).symm⟩
    rintro _ ⟨w,hw,rfl⟩
    exact ⟨_,⟨w,hw,rfl⟩,pull_keep _ _⟩
  rw [he,pull_code]
  rfl

end AtSlice

namespace AtParts

variable (h : AtParts a b c Z₀ i P s u T X o W d e f g)
include h

theorem rotate : AtParts a b c Z₀ i P s u T X o W e f d g :=
  ⟨h.toAtTest,⟨by have := h.cover.cover;grind,
    h.cover.tv,h.cover.st.symm,h.cover.tw,h.cover.sv.symm,h.cover.vw,h.cover.sw⟩,
    h.second,h.third,h.first,h.last,h.sizes.2.1,h.sizes.2.2.1,h.sizes.1,h.sizes.2.2.2⟩

theorem three_code : finrank F₃ (triple a P u d e f) = 3 :=
  triple_dim h.cover (h.first.local_dim h.sizes.1)
    (h.second.local_dim h.sizes.2.1) (h.third.local_dim h.sizes.2.2.1)

theorem direction : ∃ Z ∈ T, u \ g ⊆ seen c Z ∧ g ⊆ (seen c Z)ᶜ := by
  obtain ⟨Z,hz,_,he,hg,_⟩ := h.last.covered
  rw [mask_seen] at he
  exact ⟨_,hz,he.ge.trans Set.inter_subset_right,hg⟩

theorem rank_others :
    5 ≤ finrank F₃ (base a c P T (u \ d)) := by
  obtain ⟨Y,hy,_,he,he',Z,hz,hz'⟩ := h.second.covered
  rw [mask_seen] at he
  have he'' : e ⊆ u \ d := fun _ hi => ⟨h.second.small hi,Set.disjoint_right.mp h.cover.st hi⟩
  have hw : (u \ d) \ e ⊆ u \ d := Set.sdiff_subset
  have hv : (u \ d) \ e ⊆ seen c Y := fun _ hi => (he.ge ⟨hi.1.1,hi.2⟩).2
  have hh := rank_pair a c (byCols P) he'' hz hz' hy hw hv he'
  have hn : 5 ≤ ((u \ d) \ e).ncard := by
    have := Set.ncard_sdiff_add_ncard_of_subset h.first.small
    have := Set.ncard_sdiff_add_ncard_of_subset he''
    have := h.first.sizes'.1;have := h.second.sizes'.1
    have := h.thirteen;omega
  have := (h.reads (hw.trans (Set.sdiff_subset.trans h.sub))).2.2.1 hn
  have := h.levels.2.1
  unfold base;omega

theorem only (hz : Z ∈ T) (hd : d ⊆ seen c Z) :
    base a c P T u ⊓ onPart u d = (priv a P u d).map (scale (words c u Z)) := by
  have hl : (priv a P u d).map (scale (words c u Z)) ≤ base a c P T u ⊓ onPart u d := by
    rintro _ ⟨v,hv,rfl⟩
    exact ⟨raw_sub _ _ _ _ hz ⟨_,hv.1,rfl⟩,on_mul hv.2 _⟩
  have h₀ : priv a P u d ⊓ (scale (words c u Z)).ker = ⊥ := by
    refine eq_bot_iff.mpr fun w hw => ?_
    change w = 0
    funext j
    by_cases hj : j.val ∈ d
    · have he := congrFun (show scale (words c u Z) w = 0 from hw.2) j
      exact (mul_eq_zero.mp he).resolve_left (hd hj)
    exact on_iff.mp hw.1.2 j hj
  refine (Submodule.eq_of_le_of_finrank_le hl ?_).symm
  have hh := dim_map (scale (words c u Z)) (priv a P u d)
  rw [h₀,finrank_bot,h.first.local_dim h.sizes.1] at hh
  have ht := dim_map (pull (show u \ d ⊆ u from Set.sdiff_subset)) (base a c P T u)
  rw [pull_relations] at ht
  have := h.base
  have := h.rank_others
  unfold onPart base at *
  omega

end AtParts

namespace AtWord

omit [Fintype I] in
theorem part_map (hd : d ⊆ u) (hq : Quads u d e f g) :
    (triple a P u d e f).map (pull hd) ≤ (priv a P u d).map (pull hd) := by
  rintro _ ⟨w,hw,rfl⟩
  exact ⟨_,(triple_parts hq hw).1,pull_keep _ _⟩

theorem line_in {v w : u → F₃} {A : Space F₃ u} (hv : v ∈ A) (hn : v ≠ 0)
    (hd : finrank F₃ A = 1) (hw : w ∈ A) :
    ∃ a : F₃, a • v = w := by
  have he := Submodule.eq_of_le_of_finrank_eq ((span_singleton_le_iff_mem _ _).mpr hv)
    ((finrank_span_singleton hn).trans hd.symm)
  exact mem_span_singleton.mp (he.ge hw)

end AtWord

namespace AtParts

variable (h : AtParts a b c Z₀ i P s u T X o W d e f g)
include h

theorem private_basis (hfull : code a (cPart X) u ⊔ triple a P u d e f = code a P u)
    {t : u → F₃} (ht : t ∈ priv a P u d) (ht' : t ≠ 0) :
    ∃ r ∈ code a (cPart X) d, Apart F₃ r (pull h.first.small t) := by
  obtain ⟨r,hr,hr'⟩ := nonzero_of_dim h.small.1.ge
  refine ⟨r,hr,hr',fun he => ?_⟩
  have hl : code a P d ≤ code a (cPart X) d := by
    rw [← pull_code h.first.small,← hfull,Submodule.map_sup,pull_code]
    refine sup_le le_rfl ((part_map h.first.small h.cover).trans ?_)
    rintro _ ⟨w,hw,rfl⟩
    obtain ⟨a,rfl⟩ := line_in ht ht' (h.first.local_dim h.sizes.1) hw
    rw [map_smul]
    exact smul_mem _ _ (((span_singleton_le_iff_mem _ _).mpr hr) he)
  have := show readWidth a (byCols P) d ≤ readWidth a (byCols (cPart X)) d from finrank_mono hl
  have := h.small.1;have := h.levels.1
  omega

omit h [Fintype I] in
theorem cycle_full (hfull : code a (cPart X) u ⊔ triple a P u d e f = code a P u) :
    code a (cPart X) u ⊔ triple a P u e f d = code a P u := by
  rw [← hfull]
  unfold AtWord.triple
  ac_rfl

end AtParts

end

open Hyper FiveOuter AtWord

variable {Z₀ : M F₃} {o : I} {W : Family F₃} {d e f g : Set I}

namespace AtWord

def pad (_hd : d ⊆ u) (v : d → F₃) (i : u) : F₃ := if hi : i.val ∈ d then v ⟨_,hi⟩ else 0

omit [Fintype I] in
theorem padded (hd : d ⊆ u) {w : u → F₃} (hw : w ∈ onPart u d) :
    pad hd (pull hd w) = w := by
  funext i
  by_cases hi : i.val ∈ d
  · simp [pad,hi,pull]
  simp [pad,hi,on_iff.mp hw _ hi]

omit [Fintype I] in
theorem pad_in (hd : d ⊆ u) {w y : u → F₃} {v : d → F₃}
    (hw : w ∈ onPart u d) (hy : y ∈ onPart u d)
    (hh : pull hd w ∈ F₃ ∙ pull hd y ⊔ F₃ ∙ v) :
    w ∈ F₃ ∙ y ⊔ F₃ ∙ pad hd v := by
  obtain ⟨_,h₁,_,h₂,he⟩ := Submodule.mem_sup.mp hh
  obtain ⟨a,rfl⟩ := mem_span_singleton.mp h₁
  obtain ⟨b,rfl⟩ := mem_span_singleton.mp h₂
  refine Submodule.mem_sup.mpr ⟨_,smul_mem _ a (mem_span_singleton_self _),
    _,smul_mem _ b (mem_span_singleton_self _),?_⟩
  funext i
  by_cases hi : i.val ∈ d
  · simpa [pad,hi,pull] using congrFun he ⟨_,hi⟩
  simp [pad,hi,on_iff.mp hw _ hi,on_iff.mp hy _ hi]

end AtWord

namespace AtParts

variable (h : AtParts a b c Z₀ i P s u T X o W d e f g)
include h

theorem private_cost (hfull : code a (cPart X) u ⊔ triple a P u d e f = code a P u) :
    ∃ L : Space F₃ u, finrank F₃ L ≤ 2 ∧
      ((d \ active a (byCols (cPart X))).ncard ≤ 1 → finrank F₃ L ≤ 1) ∧
      ∀ Y ∈ W, ∀ t ∈ priv a P u d, words c u Y * t ∈ base a c P T u ⊔ L := by
  obtain ⟨t,ht,ht'⟩ := nonzero_of_dim (h.first.local_dim h.sizes.1).ge
  by_cases hh : (d \ active a (byCols (cPart X))).ncard ≤ 1
  · obtain ⟨Z,hz,hg⟩ := h.first.choose
    obtain ⟨r,hr,ha⟩ := h.private_basis hfull ht ht'
    have hQ : code a (cPart X) d ≤ code a P d := Submodule.map_mono h.col
    have hu : pull h.first.small t ∈ code a P d :=
      (pull_code h.first.small).le ⟨_,ht.1,rfl⟩
    obtain ⟨v,hv⟩ := AtScale.thin h.levels.1 (hQ hr) hu ha h.first.cover
      (x := words c d Z) (fun i => hg i.property)
      (AtSlice.thin_word h.small.1 hh hr ha.1)
    have h₁ : finrank F₃ (F₃ ∙ pad h.first.small v) ≤ 1 := by
      by_cases hn : pad h.first.small v = 0
      · rw [Submodule.span_singleton_eq_bot.mpr hn,finrank_bot];omega
      exact (finrank_span_singleton hn).le
    refine ⟨_,h₁.trans (by decide),fun _ => h₁,fun Y hy w hw => ?_⟩
    obtain ⟨a',rfl⟩ := line_in ht ht' (h.first.local_dim h.sizes.1) hw
    rw [mul_smul_comm]
    have h₀ : words c u Z * t ∈ base a c P T u := raw_sub _ _ _ _ hz ⟨_,ht.1,rfl⟩
    exact smul_mem _ _ ((sup_le_sup_right ((span_singleton_le_iff_mem _ _).mpr h₀) _)
      (pad_in h.first.small (on_mul ht.2 (words c u Y)) (on_mul ht.2 _)
        (hv _ (h.first.row_mul hz hg hy hr))))
  let L := (W.map (words c u)).map (scale t)
  have hl : finrank F₃ L ≤ 2 :=
    (finrank_map_le _ _).trans ((finrank_map_le _ _).trans h.dim.le)
  refine ⟨L,hl,fun hh' => (hh hh').elim,fun Y hy w hw => ?_⟩
  obtain ⟨a',rfl⟩ := line_in ht ht' (h.first.local_dim h.sizes.1) hw
  rw [mul_smul_comm,mul_comm]
  exact Submodule.mem_sup_right (smul_mem L _ ⟨_,⟨Y,hy,rfl⟩,rfl⟩)

theorem short : code a (cPart X) u ⊔ triple a P u d e f ≠ code a P u := by
  intro hfull
  obtain ⟨L,hL,hL',hl⟩ := h.private_cost hfull
  obtain ⟨M,hM,hM',hm⟩ := h.rotate.private_cost (cycle_full hfull)
  obtain ⟨N,hN,hN',hn⟩ := h.rotate.rotate.private_cost (cycle_full (cycle_full hfull))
  let B := base a c P T u
  have hh : atJoin a c P T W u ≤ B ⊔ L ⊔ M ⊔ N := by
    refine sup_le (le_sup_left.trans (le_sup_left.trans le_sup_left))
      (iSup_le fun Y => iSup_le fun hy => ?_)
    rintro _ ⟨w,hw,rfl⟩
    obtain ⟨r,hr,v,hv,rfl⟩ := Submodule.mem_sup.mp (hfull.ge hw)
    obtain ⟨w',hw',z,hz,rfl⟩ := Submodule.mem_sup.mp hv
    obtain ⟨t,ht,y,hY,rfl⟩ := Submodule.mem_sup.mp hw'
    have h₀ : B ≤ B ⊔ L ⊔ M ⊔ N := le_sup_left.trans (le_sup_left.trans le_sup_left)
    have h₁ : B ⊔ L ≤ B ⊔ L ⊔ M ⊔ N := le_sup_left.trans le_sup_left
    have h₂ : B ⊔ M ≤ B ⊔ L ⊔ M ⊔ N := sup_le h₀ (le_sup_right.trans le_sup_left)
    have h₃ : B ⊔ N ≤ B ⊔ L ⊔ M ⊔ N := sup_le h₀ le_sup_right
    rw [scale,LinearMap.mulLeft_apply,mul_add,mul_add,mul_add]
    exact add_mem (h₀ (h.zero (raw_sub _ _ _ _ hy ⟨_,hr,rfl⟩))) (add_mem
      (add_mem (h₁ (hl _ hy _ ht)) (h₂ (hm _ hy _ hY))) (h₃ (hn _ hy _ hz)))
  have ht := (h.cover.minus (active a (byCols (cPart X)))).le.trans h.few
  have hd : finrank F₃ L + finrank F₃ M + finrank F₃ N ≤ 4 := by
    by_cases h₁ : (d \ active a (byCols (cPart X))).ncard ≤ 1
    · have := hL' h₁
      by_cases h₂ : (e \ active a (byCols (cPart X))).ncard ≤ 1
      · have := hM' h₂;omega
      have := hN' (by omega);omega
    have := hM' (by omega);have := hN' (by omega);omega
  have := h.lower.trans (finrank_mono hh)
  have := dim_join (B ⊔ L ⊔ M) N;have := dim_join (B ⊔ L) M;have := dim_join B L
  have : finrank F₃ B = 6 := h.base
  omega

theorem shared : ∃ w ∈ code a (cPart X) u, w ∈ triple a P u d e f ∧ w ≠ 0 := by
  have hl := sup_le (Submodule.map_mono (f := words a u) h.col)
    (triple_in (d := d) (e := e) (f := f))
  have hd := finrank_lt_finrank_of_lt (lt_of_le_of_ne hl h.short)
  change finrank F₃ ↥(code a (cPart X) u ⊔ triple a P u d e f) < finrank F₃ (code a P u) at hd
  have hu := finrank_sup_add_finrank_inf_eq (code a (cPart X) u) (triple a P u d e f)
  rw [h.two_code,h.three_code] at hu
  have : finrank F₃ (code a P u) = 5 := h.counts.1
  obtain ⟨w,hw,hn⟩ := nonzero_of_dim (A := code a (cPart X) u ⊓ triple a P u d e f) (by omega)
  exact ⟨w,hw.1,hw.2,hn⟩

end AtParts

namespace AtWord

omit [Fintype I] in
theorem mul_in {y : u → F₃} (hy : y ∈ code a P u) (hz : Z ∈ T) :
    words c u Z * y ∈ base a c P T u := raw_sub _ _ _ _ hz ⟨_,hy,rfl⟩

omit [Fintype I] in
theorem cancel_on (hd : d ⊆ seen c Z) {w v : u → F₃} (hw : w ∈ onPart u d)
    (hv : v ∈ onPart u d)
    (he : words c u Z * w = words c u Z * v) : w = v := by
  funext j
  by_cases hj : j.val ∈ d
  · exact mul_left_cancel₀ (show words c u Z j ≠ 0 from hd hj) (congrFun he j)
  exact (on_iff.mp hw j hj).trans (on_iff.mp hv j hj).symm

end AtWord

namespace AtParts

variable (h : AtParts a b c Z₀ i P s u T X o W d e f g)
include h

theorem carry {w : u → F₃} (hw : w ∈ code a P u)
    (he : keep e w ∈ code a P u) (hf : keep f w ∈ code a P u) :
    keep d w ∈ priv a P u d := by
  obtain ⟨Z,hz,hu,hg⟩ := h.direction
  have hd : d ⊆ seen c Z := fun _ hj => hu ⟨h.first.small hj,Set.disjoint_left.mp h.cover.sw hj⟩
  let z := words c u Z
  have hh : z * keep g w = 0 := by
    funext j
    by_cases hj : j.val ∈ g
    · exact mul_eq_zero_of_left (show z j = 0 from not_not.mp (hg hj)) _
    exact mul_eq_zero_of_right _ (on_iff.mp (keep_on g w) _ hj)
  have heq : z * (keep d w + keep e w + keep f w + keep g w) = z * w := by rw [keep_sum h.cover]
  rw [mul_add,mul_add,mul_add,hh,add_zero] at heq
  have hb : z * keep d w ∈ base a c P T u := by
    have := sub_mem (sub_mem (mul_in (c := c) hw hz) (mul_in hf hz)) (mul_in he hz)
    change z * w - z * keep f w - z * keep e w ∈ _ at this
    rwa [← heq,add_sub_cancel_right,add_sub_cancel_right] at this
  obtain ⟨v,hv,he'⟩ := Submodule.mem_map.mp ((h.only hz hd).le
    (show z * keep d w ∈ base a c P T u ⊓ onPart u d from ⟨hb,on_mul (keep_on d w) _⟩))
  exact (cancel_on hd hv.2 (keep_on d w) he') ▸ hv

theorem propagate {w : u → F₃} (hw : w ∈ code a (cPart X) u)
    (hd : keep d w ∈ priv a P u d) (hn : keep d w ≠ 0) :
    (code a (cPart X) u).map (keep d) = priv a P u d := by
  have he : finrank F₃ ((code a (cPart X) u).map (keep d)) = 1 :=
    (h.first.proj_rank _).trans h.small.1
  refine Submodule.eq_of_le_of_finrank_eq ?_ (he.trans (h.first.local_dim h.sizes.1).symm)
  intro v hv
  obtain ⟨a,rfl⟩ := line_in (show keep d w ∈ (code a (cPart X) u).map (keep d) from
    ⟨_,hw,rfl⟩) hn he hv
  exact smul_mem _ _ hd

theorem aligned : (code a (cPart X) u).map (keep d) = priv a P u d := by
  obtain ⟨w,hw,hv,hn⟩ := h.shared
  obtain ⟨hd,he,hf,hg⟩ := triple_parts h.cover hv
  by_cases hh : keep d w = 0
  · have hh' := keep_sum h.cover w
    rw [hh,hg,zero_add,add_zero] at hh'
    have h₁ : keep e w ≠ 0 := by
      intro h₀
      rw [h₀,zero_add] at hh'
      exact h.many hw hn h.third.sizes'.1 (hh' ▸ hf.2)
    have h₂ : keep f w ≠ 0 := by
      intro h₀
      rw [h₀,add_zero] at hh'
      exact h.many hw hn h.second.sizes'.1 (hh' ▸ he.2)
    have hl := h.rotate.propagate hw he h₁
    have hr := h.rotate.rotate.propagate hw hf h₂
    refine Submodule.eq_of_le_of_finrank_eq ?_
      (((h.first.proj_rank _).trans h.small.1).trans (h.first.local_dim h.sizes.1).symm)
    rintro _ ⟨t,ht,rfl⟩
    exact h.carry (Submodule.map_mono h.col ht) (hl.le ⟨_,ht,rfl⟩).1 (hr.le ⟨_,ht,rfl⟩).1
  exact h.propagate hw hd hh

theorem missing {r : u → F₃} (hr : r ∈ code a (cPart X) u) : keep g r = 0 := by
  have hd := h.aligned.le (show keep d r ∈ (code a (cPart X) u).map (keep d) from ⟨_,hr,rfl⟩)
  have he := h.rotate.aligned.le (show keep e r ∈ (code a (cPart X) u).map (keep e) from ⟨_,hr,rfl⟩)
  have hf := h.rotate.rotate.aligned.le (show keep f r ∈ (code a (cPart X) u).map (keep f) from
    ⟨_,hr,rfl⟩)
  have hh : keep g r ∈ priv a P u g := by
    refine ⟨?_,keep_on _ _⟩
    have hh := sub_mem (show r ∈ code a P u from Submodule.map_mono h.col hr)
      (add_mem (add_mem hd.1 he.1) hf.1)
    rwa [eq_sub_of_add_eq (keep_sum h.cover r),sub_sub_cancel] at hh
  rw [h.last.last_dim h.sizes.2.2.2.1 h.sizes.2.2.2.2] at hh
  exact hh

end AtParts

namespace AtWord

def sends (a c : I → M F₃) (P : Lines F₃) (T : Family F₃) (u d : Set I) (Y : M F₃) :=
  ∀ t ∈ priv a P u d, words c u Y * t ∈ base a c P T u

end AtWord

namespace AtParts

variable (h : AtParts a b c Z₀ i P s u T X o W d e f g)
include h

theorem private_in {w : u → F₃} (hw : w ∈ code a (cPart X) u) : keep d w ∈ priv a P u d :=
  h.aligned.le ⟨_,hw,rfl⟩

theorem private_product {w : u → F₃} (hw : w ∈ code a (cPart X) u) (hy : Y ∈ W) :
    words c u Y * w ∈ base a c P T u :=
  h.zero (raw_sub _ _ _ _ hy ⟨_,hw,rfl⟩)

theorem local_product {t : u → F₃} (ht : t ∈ priv a P u d) (hy : Y ∈ W) :
    pull h.first.small (words c u Y * t) ∈ base a c P T d := by
  obtain ⟨w,hw,rfl⟩ := Submodule.mem_map.mp (h.aligned.ge ht)
  rw [← keep_mul,pull_keep,base,← pull_relations h.first.small]
  exact ⟨_,h.private_product hw hy,rfl⟩

theorem near {w : u → F₃} (hw : w ∈ code a (cPart X) u) (hn : w ≠ 0)
    (hd : keep d w = 0) : keep e w ≠ 0 := by
  intro he
  have hh := keep_sum h.cover w
  rw [hd,he,h.missing hw,zero_add,zero_add,add_zero] at hh
  exact h.many hw hn h.third.sizes'.1 (hh ▸ keep_on f w)

theorem partial_word : ∃ w ∈ code a (cPart X) u, w ≠ 0 ∧ keep d w = 0 := by
  have hh := dim_map (keep d) (code a (cPart X) u)
  rw [h.first.proj_rank,h.small.1,h.two_code] at hh
  obtain ⟨w,hw,hn⟩ := nonzero_of_dim (A := code a (cPart X) u ⊓ (keep d).ker) (by omega)
  exact ⟨w,hw.1,hn,hw.2⟩

theorem all_send (hy : Y ∈ W) (hd : sends a c P T u d Y) : sends a c P T u e Y := by
  obtain ⟨w,hw,hn,hf⟩ := h.rotate.rotate.partial_word
  have he : keep e w ≠ 0 := fun he => h.rotate.near hw hn he hf
  have hh := keep_sum h.cover w
  rw [hf,h.missing hw,add_zero,add_zero] at hh
  have hu := sub_mem (h.private_product hw hy) (hd _ (h.private_in hw))
  rw [← mul_sub,← eq_sub_of_add_eq' hh] at hu
  intro t ht
  obtain ⟨k,rfl⟩ := line_in (h.rotate.private_in hw) he (h.second.local_dim h.sizes.2.1) ht
  rw [mul_smul_comm]
  exact smul_mem _ _ hu

theorem private_pull {t : u → F₃} (ht : t ∈ priv a P u d) :
    pull h.first.small t ∈ code a (cPart X) d := by
  obtain ⟨w,hw,rfl⟩ := Submodule.mem_map.mp (h.aligned.ge ht)
  rw [pull_keep,← pull_code h.first.small]
  exact ⟨_,hw,rfl⟩

theorem nonzero_pull {t : u → F₃} (ht : t ∈ priv a P u d) (hn : t ≠ 0) :
    pull h.first.small t ≠ 0 :=
  fun he => hn ((keep_in ht.2).symm.trans ((keep_zero _).mpr he))

theorem active_pull {t : u → F₃} (ht : t ∈ priv a P u d) (hn : t ≠ 0)
    (j : d) : pull h.first.small t j ≠ 0 ↔ j.val ∈ active a (byCols (cPart X)) := by
  constructor
  · intro hj
    obtain ⟨A,hA,hA'⟩ := h.private_pull ht
    exact ⟨A,hA,show words a d A j ≠ 0 from hA'.symm ▸ hj⟩
  rintro ⟨A,hA,ha⟩ hj
  obtain ⟨k,hk⟩ := line_in (h.private_pull ht) (h.nonzero_pull ht hn) h.small.1
    (show words a d A ∈ code a (cPart X) d from ⟨_,hA,rfl⟩)
  apply ha
  change words a d A j = 0
  rw [← hk];simp [hj]

theorem on_zero (hj : j ∈ d \ active a (byCols (cPart X))) (hy : Y ∈ W) :
    sends a c P T u d Y := by
  obtain ⟨Z,hz,hd⟩ := h.first.choose
  intro t ht
  by_cases hn : t = 0
  · rw [hn,mul_zero];exact zero_mem _
  have hr : pull h.first.small t ∈ code a P d :=
    Submodule.map_mono h.col (h.private_pull ht)
  have he := h.local_product ht hy
  rw [base,h.first.layer hz hd] at he
  obtain ⟨k,hk⟩ := AtScale.on_zero h.levels.1 hr (h.nonzero_pull ht hn) h.first.cover
    (x := words c d Z) (y := words c d Y) (fun i => hd i.property) he
    (not_not.mp (mt (h.active_pull ht hn ⟨j,hj.1⟩).mp hj.2))
  have hh : words c u Y * t = k • (words c u Z * t) := by
    funext l
    by_cases hl : l.val ∈ d
    · exact congrFun hk ⟨_,hl⟩
    simp [on_iff.mp ht.2 l hl]
  rw [hh]
  exact smul_mem _ _ (mul_in ht.1 hz)

theorem multiple (hs : sends a c P T u d Y) (hz : Z ∈ T) (hd : d ⊆ seen c Z) :
    ∃ k : F₃, ∀ j ∈ d ∩ active a (byCols (cPart X)), trace (c j * Y) = k * trace (c j * Z) := by
  obtain ⟨t,ht,hn⟩ := nonzero_of_dim (h.first.local_dim h.sizes.1).ge
  obtain ⟨w,hw,he⟩ := Submodule.mem_map.mp ((h.only hz hd).le
    (show words c u Y * t ∈ base a c P T u ⊓ onPart u d from ⟨hs _ ht,on_mul ht.2 _⟩))
  obtain ⟨k,rfl⟩ := line_in ht hn (h.first.local_dim h.sizes.1) hw
  refine ⟨k,fun j hj => ?_⟩
  let l : u := ⟨j,h.first.small hj.1⟩
  have hl : t l ≠ 0 := (h.active_pull ht hn ⟨j,hj.1⟩).mpr hj.2
  have hh : words c u Z l * (k * t l) = words c u Y l * t l := congrFun he l
  exact mul_right_cancel₀ hl (hh.symm.trans (by rw [← mul_assoc,mul_comm _ k];rfl))

theorem low_gain (hs : ∀ Y ∈ W, sends a c P T u d Y) :
    atGain a c P T W d ≤ (d \ active a (byCols (cPart X))).ncard := by
  let v := d ∩ active a (byCols (cPart X))
  have hv : v ⊆ d := Set.inter_subset_left
  obtain ⟨Z,hz,hd⟩ := h.first.choose
  have he : relations a c (byCols P) W v ≤ relations a c (byCols P) T v := by
    refine iSup_le fun Y => iSup_le fun hy => ?_
    obtain ⟨k,hk⟩ := h.multiple (hs _ hy) hz hd
    have hh : words c v Y = k • words c v Z := funext fun j => hk _ j.property
    rintro _ ⟨r,hr,rfl⟩
    rw [hh,scale,LinearMap.mulLeft_apply,smul_mul_assoc]
    exact smul_mem _ _ (raw_sub _ _ _ _ hz ⟨_,hr,rfl⟩)
  have hl := finrank_map_le (pull hv) (base a c P T d)
  rw [base,pull_relations,h.first.projected] at hl
  have hv' : d \ active a (byCols (cPart X)) ⊆ d := Set.sdiff_subset
  have hu := combined_le (B := atJoin a c P T W d) hv hv' (by unfold v;grind)
  unfold atJoin at hu
  rw [Submodule.map_sup,pull_relations,pull_relations,sup_eq_left.mpr he] at hu
  have hh := Submodule.finrank_le ((atJoin a c P T W d).map (pull hv'))
  rw [finrank_pi,Set.fintypeCard_eq_ncard] at hh
  have ht := h.first.gain
  unfold atJoin at ht hh
  omega

theorem last_zero : g ⊆ (active a (byCols (cPart X)))ᶜ := by
  rintro j hj ⟨A,hA,hj'⟩
  have hu := h.missing (show words a u A ∈ code a (cPart X) u from ⟨_,hA,rfl⟩)
  exact hj' (congrFun ((keep_zero h.last.small).mp hu) ⟨_,hj⟩)

theorem no_zero : d ⊆ active a (byCols (cPart X)) := by
  intro j hj
  by_contra hn
  have h₁ := h.low_gain (fun _ hy => h.on_zero ⟨hj,hn⟩ hy)
  have h₂ := h.rotate.low_gain (fun _ hy => h.all_send hy (h.on_zero ⟨hj,hn⟩ hy))
  have h₃ := h.rotate.rotate.low_gain (fun _ hy =>
    h.rotate.all_send hy (h.all_send hy (h.on_zero ⟨hj,hn⟩ hy)))
  have h₄ : g.ncard ≤ (g \ active a (byCols (cPart X))).ncard :=
    Set.ncard_mono fun _ hk => ⟨hk,h.last_zero hk⟩
  have := (h.cover.minus (active a (byCols (cPart X)))).le.trans h.few
  have := h.last.limit_gain
  have := h.sum_gain
  omega

theorem single_probe : ∃ Y ∈ W, Y ≠ 0 ∧ sends a c P T u d Y := by
  obtain ⟨Z,hz,hd⟩ := h.first.choose
  obtain ⟨t,ht,hn⟩ := nonzero_of_dim (h.first.local_dim h.sizes.1).ge
  let L := (pull h.first.small) ∘ₗ ((scale t) ∘ₗ (words c u))
  have hl : W.map L ≤ base a c P T d := by
    rintro _ ⟨Y,hy,rfl⟩
    change pull h.first.small (t * words c u Y) ∈ _
    rw [mul_comm];exact h.local_product ht hy
  have hex : ∃ Y ∈ W, Y ≠ 0 ∧ words c u Y * t ∈ base a c P T u := by
    by_cases hm : finrank F₃ (W.map L) < 2
    · obtain ⟨Y,hy,hY⟩ := nonzero_of_dim (A := W ⊓ L.ker) (by
        have := h.dim;have := dim_map L W;omega)
      have hh : pull h.first.small (t * words c u Y) = 0 := hy.2
      rw [mul_comm] at hh
      have hv := (keep_in (on_mul ht.2 (words c u Y))).symm.trans ((keep_zero _).mpr hh)
      exact ⟨Y,hy.1,hY,by rw [hv];exact zero_mem _⟩
    have he := Submodule.eq_of_le_of_finrank_le hl
      ((h.first.projected.trans h.levels.1).le.trans (le_of_not_gt hm))
    have hh := mul_in (c := c) ht.1 hz
    have hh' : pull h.first.small (words c u Z * t) ∈ base a c P T d := by
      rw [base,← pull_relations h.first.small];exact ⟨_,hh,rfl⟩
    obtain ⟨Y,hy,hY⟩ := he.ge hh'
    change pull h.first.small (t * words c u Y) = _ at hY
    rw [mul_comm] at hY
    have hv : words c u Y * t = words c u Z * t := by
      rw [← padded h.first.small (on_mul ht.2 (words c u Y)),
        ← padded h.first.small (on_mul ht.2 (words c u Z)),hY]
    refine ⟨Y,hy,fun h₀ => hn ?_,by rw [hv];exact hh⟩
    apply cancel_on hd ht.2 (zero_mem _)
    rw [← hv,h₀,map_zero,zero_mul,mul_zero]
  obtain ⟨Y,hy,hY,hv⟩ := hex
  refine ⟨Y,hy,hY,fun w hw => ?_⟩
  obtain ⟨k,rfl⟩ := line_in ht hn (h.first.local_dim h.sizes.1) hw
  rw [mul_smul_comm]
  exact smul_mem _ _ hv

end AtParts

namespace AtWord

def separate (a c : I → M F₃) (P : Lines F₃) (T : Family F₃) (u d e f g : Set I) :=
  let B := base a c P T u
  B.map (keep d) ⊔ B.map (keep e) ⊔ B.map (keep f) ⊔ B.map (keep g)

theorem enlarge {B A L : Space F₃ u} (m : (u → F₃) →ₗ[F₃] u → F₃)
    (hl : L ≤ A) (hh : L.map m ≤ B) :
    finrank F₃ ↥(B ⊔ A.map m) + finrank F₃ L ≤ finrank F₃ B + finrank F₃ A := by
  have := finrank_sup_add_finrank_inf_eq B (A.map m)
  have := finrank_mono (le_inf hh (Submodule.map_mono hl))
  have := dim_map m L;have := dim_map m A
  have := finrank_mono (inf_le_inf_right m.ker hl)
  omega

omit [Fintype I] in
theorem separate_in {w : u → F₃} (hq : Quads u d e f g)
    (hd : keep d w ∈ (base a c P T u).map (keep d))
    (he : keep e w ∈ (base a c P T u).map (keep e))
    (hf : keep f w ∈ (base a c P T u).map (keep f))
    (hg : keep g w ∈ (base a c P T u).map (keep g)) :
    w ∈ separate a c P T u d e f g := by
  rw [← keep_sum hq w]
  exact Submodule.mem_sup.mpr ⟨_,Submodule.mem_sup.mpr
    ⟨_,Submodule.mem_sup.mpr ⟨_,hd,_,he,rfl⟩,_,hf,rfl⟩,_,hg,rfl⟩

omit [Fintype I] in
theorem base_in (hq : Quads u d e f g) : base a c P T u ≤ separate a c P T u d e f g :=
  fun _w hw => separate_in hq ⟨_,hw,rfl⟩ ⟨_,hw,rfl⟩ ⟨_,hw,rfl⟩ ⟨_,hw,rfl⟩

end AtWord

theorem AtSlice.keep_rank (h : AtSlice a b c Z₀ i P s u T X o W d) :
    finrank F₃ ((AtWord.base a c P T u).map (keep d)) ≤ readWidth a (byCols P) d := by
  have hl : (AtWord.base a c P T u).map (keep d) ≤ onPart u d := by
    rintro _ ⟨w,_,rfl⟩;exact keep_on _ _
  rw [← on_rank h.small hl,← h.projected,← pull_relations h.small]
  apply finrank_mono
  rintro _ ⟨_,⟨w,hw,rfl⟩,rfl⟩
  exact ⟨w,hw,(pull_keep _ _).symm⟩

theorem AtParts.bound (h : AtParts a b c Z₀ i P s u T X o W d e f g) :
    finrank F₃ (separate a c P T u d e f g) ≤ 7 := by
  let B := AtWord.base a c P T u
  have := h.first.keep_rank;have := h.second.keep_rank
  have := h.third.keep_rank;have := h.last.keep_rank
  have := h.levels
  have := dim_join (B.map (keep d)) (B.map (keep e))
  have := dim_join (B.map (keep d) ⊔ B.map (keep e)) (B.map (keep f))
  have h₃ := dim_join (B.map (keep d) ⊔ B.map (keep e) ⊔ B.map (keep f)) (B.map (keep g))
  refine h₃.trans ?_
  dsimp only [B] at *;omega

namespace AtParts

variable (h : AtParts a b c Z₀ i P s u T X o W d e f g)
include h

theorem single_keep (hs : sends a c P T u d Y)
    {w : u → F₃} (hw : w ∈ code a P u) :
    keep d (words c u Y * w) ∈ (base a c P T u).map (keep d) := by
  obtain ⟨Z,hz,hd⟩ := h.first.choose
  obtain ⟨k,hk⟩ := h.multiple hs hz hd
  refine ⟨_,smul_mem _ k (mul_in (c := c) hw hz),?_⟩
  funext j
  by_cases hj : j.val ∈ d
  · have hh : words c u Y j = k * words c u Z j := hk _ ⟨hj,h.no_zero hj⟩
    simp [keep,hj,hh,mul_assoc]
  simp [keep,hj]

theorem triple_keep (hy : Y ∈ W) {w : u → F₃} (hw : keep d w ∈ priv a P u d) :
    keep d (words c u Y * w) ∈ (base a c P T u).map (keep d) := by
  obtain ⟨r,hr,he⟩ := Submodule.mem_map.mp (h.aligned.ge hw)
  exact ⟨_,h.private_product hr hy,by rw [keep_mul,keep_mul,he]⟩

theorem triple_le (hy : Y ∈ W) :
    (triple a P u d e f).map (scale (words c u Y)) ≤ separate a c P T u d e f g := by
  rintro _ ⟨w,hw,rfl⟩
  obtain ⟨hd,he,hf,hg⟩ := triple_parts h.cover hw
  refine separate_in h.cover (h.triple_keep hy hd) (h.rotate.triple_keep hy he)
    (h.rotate.rotate.triple_keep hy hf) ?_
  rw [scale,LinearMap.mulLeft_apply,keep_mul,hg,mul_zero]
  exact zero_mem _

theorem single_bound (hy : Y ∈ W) (hs : sends a c P T u d Y) :
    finrank F₃ ↥(separate a c P T u d e f g ⊔ rawWord a c (byCols P) u Y) ≤ 8 := by
  let L : Space F₃ u := code a P u ⊓ (pull h.last.small).ker
  have he : finrank F₃ L = 4 := by
    have hh := dim_map (pull h.last.small) (code a P u)
    rw [pull_code] at hh
    change readWidth a (byCols P) g + finrank F₃ L = readWidth a (byCols P) u at hh
    have := h.counts.1;have := h.levels.2.2.2;omega
  have hl : L.map (scale (words c u Y)) ≤ separate a c P T u d e f g := by
    rintro _ ⟨w,hw,rfl⟩
    have h₁ := h.all_send hy hs
    have h₂ := h.rotate.all_send hy h₁
    refine separate_in h.cover (h.single_keep hs hw.1) (h.rotate.single_keep h₁ hw.1)
      (h.rotate.rotate.single_keep h₂ hw.1) ?_
    rw [scale,LinearMap.mulLeft_apply,keep_mul,(keep_zero h.last.small).mpr hw.2,mul_zero]
    exact zero_mem _
  have hh := enlarge _ (show L ≤ code a P u from inf_le_left) hl
  have := h.bound;have hD : finrank F₃ (code a P u) = 5 := h.counts.1
  unfold rawWord at *
  unfold code at *
  omega

end AtParts

theorem AtParts.impossible (h : AtParts a b c Z₀ i P s u T X o W d e f g) : False := by
  obtain ⟨Y,hy,hy',hs⟩ := h.single_probe
  obtain ⟨Z,hz,ha⟩ := pair_inside h.dim.ge hy hy'
  let L : Space F₃ u := separate a c P T u d e f g ⊔ rawWord a c (byCols P) u Y
  have hh : atJoin a c P T W u ≤ L ⊔ rawWord a c (byCols P) u Z := by
    refine sup_le ((base_in h.cover).trans (le_sup_left.trans le_sup_left))
      (iSup_le fun A => iSup_le fun hA => ?_)
    obtain ⟨d,e,rfl⟩ := ha.expand h.dim hy hz hA
    rintro _ ⟨w,hw,rfl⟩
    rw [map_add,map_smul,map_smul,scale,LinearMap.mulLeft_apply,add_mul,smul_mul_assoc,smul_mul_assoc]
    exact Submodule.mem_sup.mpr ⟨_,Submodule.mem_sup_right (smul_mem _ d ⟨_,hw,rfl⟩),
      _,smul_mem _ e ⟨_,hw,rfl⟩,rfl⟩
  have ht := enlarge (scale (words c u Z)) (triple_in (d := d) (e := e) (f := f))
    (show (triple a P u d e f).map (scale (words c u Z)) ≤ L from (h.triple_le hz).trans le_sup_left)
  have he : finrank F₃ L ≤ 8 := h.single_bound hy hs
  have hu : finrank F₃ (code a P u) = 5 := h.counts.1
  have hv := h.lower.trans (finrank_mono hh)
  rw [h.three_code,hu] at ht
  change 11 ≤ finrank F₃ ↥(L ⊔ (code a P u).map (scale (words c u Z))) at hv
  omega

theorem AtProbe.impossible (h : AtProbe a b c Z₀ i P s u T X o) : False := by
  obtain ⟨_,hW⟩ := h.test
  obtain ⟨_,_,_,_,hp⟩ := hW.parts
  exact hp.impossible

theorem AtAxis.six_zeros (h : AtAxis a b c Z₀ i P s u T) (hz : (s \ u).ncard = 6) :
    ∃ X ∈ byCols P, X.rank = 2 ∧ wt a X = 6 ∧ seen a X = s \ u := by
  have hq : readWidth a (byCols P) u = 5 := by have := h.possibilities (by omega);omega
  obtain ⟨X,hx,hx0⟩ := nonzero_of_dim (A := byCols P ⊓ perp (hull a u)) (by
    have := read_sum a (byCols P) u;have := h.six;omega)
  have hs := (seen_active _ hx).trans (h.shortened u)
  have hv : wt a X ≤ 6 := (Set.ncard_mono hs).trans hz.le
  have hw := h.heavy _ hx.1 hx0
  have := h.formula.weight X
  have := rank_nonzero hx0
  by_cases hr : X.rank = 1
  · have := h.caps.dyad h.formula h.length hr
    have he : wt a X = 5 := by omega
    obtain ⟨j,hj,hj'⟩ := Set.exists_of_ssubset (show seen a X ⊂ s \ u from
      ⟨hs,fun ht => by have := Set.ncard_mono ht;unfold wt at *;omega⟩)
    exact (AtProbe.impossible (show AtProbe a b c Z₀ i P s u T X j from
      ⟨h,hz,hx.1,hr,he,hs,hj,hj'⟩)).elim
  exact ⟨_,hx.1,by omega,by omega,Set.eq_of_subset_of_ncard_le hs (by unfold wt at *;omega)⟩

end

end Lemmata.MatmulRank23.Ternary
