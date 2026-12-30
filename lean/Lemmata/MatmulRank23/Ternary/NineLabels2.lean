module

public import Lemmata.MatmulRank23.Ternary.NineLabels1

/-!
# Nine positions and the two types of square hyperplanes (2 of 2)
-/

@[expose] public section

namespace Lemmata.MatmulRank23.Ternary.Cp

open Matrix Module Submodule Finset
open scoped Classical

noncomputable section

namespace Board

section

variable {I : Type} [Fintype I] (h : Board I) {i j k l : I} {m n o : Axis}
    {X Y Z D E : M F₃} {x y z u v w q r : V F₃} {α β γ : F₃} {t g e f : Set I}
    {L R Q : Lines F₃} {S T : Family F₃}

theorem shadow_image (hs : h.Square r) (hx : X ∈ h.zone r) : h.coords X ∈ h.shadow r := by
  apply h.shadow_iff.mpr
  rw [←sub_sub_cancel X (h.sectionMap (h.coords X))]
  exact sub_mem hx (h.zone_le hs (h.coords_sub hx.2))

theorem shadow_ne (hs : h.Square r) : ∃ z ∈ h.shadow r, z ≠ 0 := by
  have hn : ¬ h.zone r ≤ h.H := by
    intro ht
    have hh := finrank_mono ht
    rw [h.zone_dim hs] at hh
    exact (by decide : ¬ (4 : ℕ) ≤ 3) (hh.trans h.rim.triple.le)
  obtain ⟨X,hx,hx'⟩ := Set.not_subset.mp hn
  exact ⟨h.coords X,h.shadow_image hs hx,mt (h.coords_ker hx.2).mp hx'⟩

theorem shadow_line (hs : h.Square r) (hz : z ∈ h.shadow r) (hz' : z ≠ 0) :
    h.shadow r = F₃ ∙ z := by
  refine le_antisymm ?_ (Submodule.span_le.mpr <| Set.singleton_subset_iff.mpr hz)
  intro w hw
  obtain ⟨A,ha,B,hb,he⟩ := Submodule.mem_sup.mp
    ((h.zone_plus hs (h.shadow_iff.mp hz) (h.shadow_miss hz')).ge (h.shadow_iff.mp hw))
  obtain ⟨a,rfl⟩ := mem_span_singleton.mp hb
  have hh : h.sectionMap (w - a • z) ∈ h.H := by
    rw [map_sub,map_smul,←he,add_sub_cancel_right]
    exact ha
  have hh' : w - a • z = 0 := by
    exact by_contra (fun hn => h.shadow_miss hn hh)
  exact mem_span_singleton.mpr ⟨a,(sub_eq_zero.mp hh').symm⟩

theorem shadow_dim (hs : h.Square r) : finrank F₃ (h.shadow r) = 1 := by
  obtain ⟨z,hz,hz'⟩ := h.shadow_ne hs
  rw [h.shadow_line hs hz hz']
  have hh := normal_dim (F₃ ∙ z)
  rw [normal_two hz'] at hh
  omega

theorem zone_charge (hs : h.Square r) (hx : X ∈ h.zone r) (hx' : X ∉ h.H) :
    2 ≤ finrank F₃ (extent h.a h.b h.c h.s X).range := by
  by_contra! hd
  have he : remains h.a h.b h.c h.sᶜ X = extent h.a h.b h.c h.s X := by
    ext Y : 1
    rw [remains_apply,eq_sub_iff_add_eq.mpr (extent_pair h.rim.formula h.s X Y)]
  rw [←he] at hd
  have hi := h.frame.outer 0
  obtain ⟨_,_,_,hc⟩ := append_one h.rim.interior hx'
    (show h.J 0 ∉ h.sᶜ from fun hj => hj hi) (show _ ≤ 1 by omega)
  rw [h.zone_plus hs hx hx'] at hc
  have hv := square_lb I (normal_two hs.nz) h.rim.plane hc
  rw [Set.ncard_insert_of_notMem (show h.J 0 ∉ h.sᶜ from fun hj => hj hi),h.rim.nine] at hv
  omega

end

section

variable {I : Type} [Fintype I] (h : Board I) {i j k l : I} {m n o : Axis}
    {X Y Z D E : M F₃} {x y z u v w q r : V F₃} {α β γ : F₃} {t g e f : Set I}
    {L R Q : Lines F₃} {S T : Family F₃}
    {d : Board I}

structure Reverse (d : Board I) : Prop where
  a : d.a = flipList h.b
  b : d.b = flipList h.a
  c : d.c = flipList h.c
  ext : d.s = h.s

theorem reverse_exists (hs : h.Square r) : ∃ d : Board I, h.Reverse d ∧ d.p = r := by
  have hh := h.rim.reverse (normal_two hs.nz) hs.cols
  rw [normal_normal] at hh
  obtain ⟨J,T,ht⟩ := hh.coordinates
  exact ⟨⟨_,_,_,_,r,hs.nz,hh,J,T,ht⟩,⟨rfl,rfl,rfl,rfl⟩,rfl⟩

theorem reverse_flip (hd : h.Reverse d) : d.Reverse h :=
  ⟨by rw [hd.b];ext i m n;rfl,by rw [hd.a];ext i m n;rfl,
    by rw [hd.c];ext i m n;rfl,hd.ext.symm⟩

theorem reverse_H (hd : h.Reverse d) : d.H = turn h.H := by
  rw [H,H,hd.ext,hd.c,turn_hull,turn_perp]

theorem reverse_square (hd : h.Reverse d) : h.Square d.p := by
  refine ⟨d.nz,?_⟩
  have hh := flip_subset d.rim.row_block
  rw [turn_rows] at hh
  exact (d.reverse_H (h.reverse_flip hd)).le.trans hh

theorem reverse_x (hd : h.Reverse d) (i : I) : d.x i = h.y d.p i := by
  rw [x,hd.a]
  exact mulVec_transpose _ _

theorem y_ne (hs : h.Square r) (hi : i ∈ h.s) : h.y r i ≠ 0 := by
  obtain ⟨d,hd,rfl⟩ := h.reverse_exists hs
  rw [← h.reverse_x hd]
  exact d.x_ne (hd.ext.ge hi)

theorem y_inside (hs : h.Square r) (hi : i ∉ h.s) : h.y r i = 0 := by
  obtain ⟨d,hd,rfl⟩ := h.reverse_exists hs
  rw [← h.reverse_x hd]
  exact d.x_inside (fun hh => hi (hd.ext.le hh))

theorem square_probe (hs : h.Square r) (q : V F₃) : h.probe r q :=
  fun _ hi => Or.inl (h.y_inside hs hi)

theorem square_hit (hs : h.Square r) (hz : z ∉ h.shadow r) :
    ∃ q, h.probe r q ∧ h.reading r q z ≠ 0 := by
  have hn : r ᵥ* h.sectionMap z ≠ 0 := fun hh => hz (panel_iff.mpr hh)
  obtain ⟨q,hq⟩ := dual_vector hn
  exact ⟨q,h.square_probe hs _,by rw [reading,dotProduct_mulVec,hq];exact one_ne_zero⟩

theorem square_pivot (hs : h.Square r) (hz : z ∈ h.shadow r) (x : V F₃) :
    h.actor z (dy x r) = 0 := by
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [h.actor_probe (h.square_probe hs (Pi.single i 1)),zero_mulVec]
  rw [reading,dotProduct_mulVec,panel_iff.mp hz,zero_dotProduct,zero_smul]

theorem square_hole (hs : h.Square r) (hz : z ∈ h.shadow r) (hz' : z ≠ 0) :
    h.Hole (h.shadow r) r z :=
  ⟨h.zone_charge hs (h.shadow_iff.mp hz) (h.shadow_miss hz'),fun _ hi => h.y_ne hs hi,
    h.square_pivot hs hz,fun _ hw => h.square_hit hs hw⟩

theorem square_stencil (hs : h.Square r) : h.Stencil (h.shadow r) r := by
  refine ⟨(h.shadow_dim hs).le,fun w hw => ?_,fun _ hz hz' => h.square_hole hs hz hz'⟩
  exact ⟨r,h.square_hit hs hw⟩

theorem square_estimates (hs : h.Square r) : h.Estimates :=
  h.estimates (h.square_stencil hs)

end

section

variable {I : Type} [Fintype I] (h : Board I) {i j k l : I} {m n o : Axis}
    {X Y Z D E : M F₃} {x y z u v w q r : V F₃} {α β γ : F₃} {t g e f : Set I}
    {L R Q : Lines F₃} {S T : Family F₃}

abbrev wide := Wide h.a h.b h.c h.sᶜ (normal h.P) h.H

theorem inner_seen (hx : X ∈ h.H) : seen h.c X ⊆ h.sᶜ :=
  fun i hi hs => hi (mem_perp_hull.mp hx i hs)

theorem inner_atomic (hw : h.wide) (hx : X ∈ h.H) (hr : X.rank = 1) : Atomic h.c h.a h.b X := by
  rcases hw.choose hr with ha|ha
  · exact ha
  have ht := h.inner_seen hx
  have hu := width_union h.b (h.sᶜ \ seen h.c X) (seen h.c X)
  rw [Set.sdiff_union_of_subset ht,hw.full] at hu
  have hc := Set.ncard_sdiff_add_ncard_of_subset ht
  rw [h.rim.nine] at hc
  have hh := width_le h.b (h.sᶜ \ seen h.c X)
  have he := h.rim.formula.cycle.cycle.factor_rank X
  rw [hr] at he
  have hh' := (Residual.dyad h.rim.formula.cycle.cycle h.rim.count hr).resolve_left
    (by omega)
  unfold wt at *
  omega

theorem inner_cover (ht : Tripod h.a h.b h.c h.sᶜ (normal h.P) h.H X Y Z) :
    seen h.c X ∪ seen h.c Y ∪ seen h.c Z = h.sᶜ := by
  have hx := h.inner_atomic ht.toWide ht.x ht.rx
  have hy := h.inner_atomic ht.toWide ht.y ht.ry
  have hz := ht.atom_z
  apply Set.eq_of_subset_of_ncard_le (Set.union_subset
    (Set.union_subset (h.inner_seen ht.x) (h.inner_seen ht.y)) (h.inner_seen ht.z))
  rw [Set.ncard_union_eq (Set.disjoint_union_left.mpr
      ⟨hx.disjoint hz ht.xz,hy.disjoint hz ht.yz⟩),
    Set.ncard_union_eq (hx.disjoint hy ht.xy),h.rim.nine,hx.three,hy.three,hz.three]

end

section

variable {I : Type} [Fintype I] (h : Board I) {i j k l : I} {m n o : Axis}
    {X Y Z D E : M F₃} {x y z u v w q r : V F₃} {α β γ : F₃} {t g e f : Set I}
    {L R Q : Lines F₃} {S T : Family F₃}
    {p₀ r₀ t₀ q₀ : Axis → V F₃}

structure Triplet (p₀ r₀ t₀ q₀ : Axis → V F₃) : Prop where
  dual : ∀ i j, r₀ i ⬝ᵥ p₀ j = if i = j then 1 else 0
  short : ∀ i, t₀ i ∈ normal h.P
  kill : ∀ i, t₀ i ⬝ᵥ q₀ i = 0
  hit : ∀ i j, i ≠ j → t₀ i ⬝ᵥ q₀ j ≠ 0
  total : ∑ i, q₀ i = 0
  atomic : ∀ i, Atomic h.c h.a h.b (dy (p₀ i) (t₀ i))
  cover : ∀ j ∉ h.s, ∃ i, j ∈ seen h.c (dy (p₀ i) (t₀ i))

theorem triplet (hw : h.wide) : ∃ p₀ r₀ t₀ q₀, h.Triplet p₀ r₀ t₀ q₀ := by
  obtain ⟨X,Y,Z,ht⟩ := hw.tripod
  obtain ⟨p,x,y,hX,hY,hZ,hp,hx,hy,hxy⟩ := ht.shape
  subst X Y Z
  obtain ⟨r,hr⟩ := axis_dual hp
  obtain ⟨u,v,hxu,hyu,hxv,hyv⟩ := dual_two hxy
  refine ⟨p,r,short x y,transverse u v,hr,?_,?_,?_,Chart.total,?_,?_⟩
  · intro i
    fin_cases i
    · exact hx
    · exact hy
    · exact add_mem hx hy
  · intro i
    fin_cases i <;>
      simp [short,transverse,add_dotProduct,dotProduct_sub,dotProduct_neg,hxu,hyu,hxv,hyv]
  · intro i j
    fin_cases i <;> fin_cases j <;>
      simp [short,transverse,add_dotProduct,dotProduct_sub,dotProduct_neg,hxu,hyu,hxv,hyv]
  · intro i
    fin_cases i
    · exact h.inner_atomic hw ht.x ht.rx
    · exact h.inner_atomic hw ht.y ht.ry
    · exact ht.atom_z
  · intro j hj
    rcases (h.inner_cover ht).ge hj with (ha|ha)|ha
    · exact ⟨0,ha⟩
    · exact ⟨1,ha⟩
    · exact ⟨2,ha⟩

theorem probe_annihilate (hp : h.probe r q) (hx : X ∈ h.H) : r ⬝ᵥ X *ᵥ q = 0 := by
  have he : extent h.a h.b h.c h.s X (dy h.p r) = 0 := by
    rw [extent_sum]
    refine sum_eq_zero fun i hi => ?_
    rw [mem_perp_hull.mp hx _ (Set.mem_toFinset.mp hi),zero_mul,zero_smul]
  have hw := h.probe_extent hp X h.p
  rw [he,zero_mulVec] at hw
  exact (smul_eq_zero.mp hw.symm).resolve_right h.nz

theorem probe_coords (hp : h.probe r q) (hx : X ∈ h.block) :
    h.reading r q (h.coords X) = r ⬝ᵥ X *ᵥ q := by
  have he := h.probe_annihilate hp (h.coords_sub hx)
  rw [sub_mulVec,dotProduct_sub] at he
  exact (sub_eq_zero.mp he).symm

def signal (r₀ q₀ : Axis → V F₃) : V F₃ →ₗ[F₃] V F₃ where
  toFun z m := h.reading (r₀ m) (q₀ m) z
  map_add' x y := funext fun _ => map_add (h.meter _ _) x y
  map_smul' a x := funext fun _ => map_smul (h.meter _ _) a x

theorem triplet_probe (ht : h.Triplet p₀ r₀ t₀ q₀) (m : Axis) : h.probe (r₀ m) (q₀ m) := by
  intro i hi
  obtain ⟨n,hn⟩ := ht.cover i hi
  by_cases he : m = n
  · subst n
    exact Or.inr ((ht.atomic m).kill_a (ht.kill _) hn)
  exact Or.inl ((ht.atomic n).kill_b (by rw [ht.dual,ite_eq_right he]) hn)

theorem signal_ray (ht : h.Triplet p₀ r₀ t₀ q₀) (m n : Axis) :
    h.signal r₀ q₀ (h.coords (dy (p₀ m) (t₀ n))) = Pi.single m (t₀ n ⬝ᵥ q₀ m) := by
  ext j
  change h.reading (r₀ j) (q₀ j) _ = _
  rw [h.probe_coords (h.triplet_probe ht _) (dy_rows (ht.short n) _),
    dy_project,dotProduct_smul,ht.dual]
  by_cases hj : j = m
  · subst j
    rw [ite_eq_left rfl,smul_eq_mul,mul_one,Pi.single_eq_same]
  rw [ite_eq_right hj,smul_zero,Pi.single_eq_of_ne hj]

theorem signal_single (ht : h.Triplet p₀ r₀ t₀ q₀) (m : Axis) (a : F₃) :
    Pi.single m a ∈ (h.signal r₀ q₀).range := by
  obtain ⟨n,hn⟩ := exists_ne m
  have hh : Pi.single m (t₀ n ⬝ᵥ q₀ m) ∈ (h.signal r₀ q₀).range := ⟨_,h.signal_ray ht m n⟩
  have hm := smul_mem _ (a * (t₀ n ⬝ᵥ q₀ m)⁻¹) hh
  rwa [←Pi.single_smul,smul_eq_mul,inv_mul_cancel_right₀ (ht.hit _ _ hn)] at hm

theorem signal_onto (ht : h.Triplet p₀ r₀ t₀ q₀) :
    Function.Surjective (h.signal r₀ q₀) := by
  intro z
  change z ∈ (h.signal r₀ q₀).range
  rw [← Finset.univ_sum_single z]
  exact Submodule.sum_mem _ (fun m _ => h.signal_single ht _ _)

theorem signal_nz (ht : h.Triplet p₀ r₀ t₀ q₀) (hz : z ≠ 0) :
    ∃ m, h.reading (r₀ m) (q₀ m) z ≠ 0 := by
  by_contra! hh
  refine hz (LinearMap.injective_iff_surjective.mpr (h.signal_onto ht) ?_)
  rw [map_zero]
  exact funext hh

theorem wide_stencil (hw : h.wide) : h.Stencil ⊥ 0 := by
  refine ⟨by rw [finrank_bot];decide,?_,fun _ hz hz' => (hz' ((Submodule.mem_bot _).mp hz)).elim⟩
  intro z hz
  obtain ⟨p₀,r₀,t₀,q₀,ht⟩ := h.triplet hw
  obtain ⟨m,hm⟩ := h.signal_nz ht (fun hh => hz ((Submodule.mem_bot _).mpr hh))
  exact ⟨_,_,h.triplet_probe ht m,hm⟩

theorem alternatives : h.wide ∨ ∃ r, h.Square r := by
  rcases h.rim.either with hw|⟨Q,hq,hh⟩
  · exact Or.inl hw
  exact Or.inr (h.square_of hq hh)

theorem confirmed : h.Estimates := by
  rcases h.alternatives with hw|⟨r,hs⟩
  · exact h.estimates (h.wide_stencil hw)
  exact h.square_estimates hs

theorem rank4 : h.dimG h.s = 4 := h.must_four h.confirmed

theorem shared_all : h.shares := h.must_share h.confirmed

theorem rank_cases : h.directAll ∨ ∃ q, h.Separated q := h.dichotomy h.confirmed

end

section

variable {I : Type} [Fintype I] (h : Board I) {i j k l : I} {m n o : Axis}
    {X Y Z D E : M F₃} {x y z u v w q r : V F₃} {α β γ : F₃} {t g e f : Set I}
    {L R Q : Lines F₃} {S T : Family F₃}

theorem private_le (hi : i ∈ h.s) : h.privateDim i ≤ 1 := h.confirmed.short i hi

theorem private_pay (hi : i ∈ h.s) (hp : 0 < h.privateDim i) :
    3 ≤ h.dimB (h.group i) := h.confirmed.cost i hi hp

theorem d_le_two (hi : i ∈ h.s) : h.d (h.group i) ≤ 2 := by
  have := h.private_bounds i
  have := h.private_le hi
  omega

theorem light_rank (hi : i ∈ h.light) : h.d (h.group i) = h.privateDim i + 1 := by
  have he : h.privateDim i < h.d (h.group i) := h.shared_all _ hi.1 hi.2
  exact le_antisymm (h.private_bounds i).2 he

theorem d_positive (hi : i ∈ h.light) : 0 < h.d (h.group i) := by
  rw [h.light_rank hi]
  omega

theorem group_pair (ht : t ⊆ h.group i) (hn : 2 ≤ t.ncard) : 2 ≤ h.dimB t :=
  h.rim.least.cell_pair h.rim.formula ht hn

theorem b_positive (hi : i ∈ h.s) : 0 < h.dimB (h.group i) := by
  by_contra! hh
  have he : finrank F₃ (h.B (h.group i)) = 0 := Nat.eq_zero_of_le_zero hh
  have ht := mem_hull h.b (h.point hi)
  change h.b i ∈ h.B (h.group i) at ht
  rw [Submodule.finrank_eq_zero.mp he,Submodule.mem_bot] at ht
  exact h.rim.formula.cycle.live22 h.rim.count i ht

theorem direct_evaluator (hd : h.directAll) (hi : i ∈ h.s) :
    Evaluator (h.B (h.group i)) (h.B (h.other i)) (h.x i) :=
  h.evaluator hi (h.b_direct h.rank4 (hd i hi))

theorem direct_bound (hd : h.directAll) (hi : i ∈ h.s) : h.dimB (h.group i) ≤ 3 := by
  have := h.b_direct h.rank4 (hd i hi)
  have := h.six hi
  omega

theorem nonzero_direct (hd : h.directAll) (hi : i ∈ h.light) : 2 ≤ h.dimB (h.group i) := by
  have := h.b_positive hi.1
  have := h.d_positive hi
  have := h.short_eq h.rank4 (hd i hi.1)
  exact h.group_pair (i := i) Set.Subset.rfl (by omega)

theorem direct_count (hd : h.directAll) (hi : i ∈ h.s) (hh : h.dimB (h.group i) = 3) :
    h.dimB (h.other i) = 6 ∧ h.d (h.group i) = 2 ∧ (h.group i).ncard = 5 := by
  have := h.b_direct h.rank4 (hd i hi)
  have he : h.dimB (h.other i) = 6 := by omega
  have hs := h.confirmed.six i hi he
  have := h.d_le_two hi
  have := h.short_eq h.rank4 (hd i hi)
  exact ⟨he,by omega,by omega⟩

structure Triad (i : I) : Prop where
  mem : i ∈ h.s
  b : h.dimB (h.group i) = 2
  d : h.d (h.group i) = 1
  n : (h.group i).ncard = 3

structure Cluster (i : I) : Prop where
  mem : i ∈ h.s
  d : h.d (h.group i) = 2
  n : (h.group i).ncard = 5

theorem direct_shape (hd : h.directAll) (hi : i ∈ h.light) : h.Triad i ∨ h.Cluster i := by
  have := h.direct_bound hd hi.1
  have := h.nonzero_direct hd hi
  by_cases hh : h.dimB (h.group i) = 3
  · have hc := h.direct_count hd hi.1 hh
    exact Or.inr ⟨hi.1,hc.2.1,hc.2.2⟩
  have hx := h.light_rank hi
  have hp := h.private_pay hi.1
  have hu := h.short_eq h.rank4 (hd i hi.1)
  exact Or.inl ⟨hi.1,by omega,by omega,by omega⟩

theorem cluster_six (hi : h.Cluster i) : h.dimB (h.other i) = 6 :=
  h.equal_six h.rank4 hi.mem (by rw [hi.n,hi.d])

theorem cluster_private (hi : h.Cluster i) : h.privateDim i = 1 := by
  have := h.private_le hi.mem
  have := h.private_bounds i
  have := hi.d
  omega

theorem cluster_square (hi : h.Cluster i) : ∃ r, h.Square r := by
  refine h.alternatives.resolve_left (fun hw => ?_)
  have he := h.trim_six (h.wide_stencil hw) hi.mem (h.cluster_six hi)
  have hh : h.d (h.group i) + finrank F₃ (normal (h.D (h.group i))) = 3 := normal_dim _
  rw [hi.d,eq_bot_iff.mpr he,finrank_bot] at hh
  contradiction

theorem cluster_line (hs : h.Square r) (hi : h.Cluster i) :
    normal (h.D (h.group i)) = h.shadow r := by
  refine eq_of_le_of_finrank_le
    (h.trim_six (h.square_stencil hs) hi.mem (h.cluster_six hi)) ?_
  have hh : h.d (h.group i) + finrank F₃ (normal (h.D (h.group i))) = 3 := normal_dim _
  rw [hi.d] at hh
  rw [h.shadow_dim hs]
  omega

theorem cluster_full (hs : h.Square r) (hi : h.Cluster i) : h.onto (h.group i) r := by
  obtain ⟨z,hz,hz'⟩ := h.trim_nonzero (i := i) (by rw [h.cluster_private hi];decide)
  have hn : z ∉ h.shadow r := by
    rw [← h.cluster_line hs hi]
    intro hh
    have hu : z ∈ h.trim (h.other i) := by
      have ht : h.outer (h.other i) = h.group i := Set.sdiff_sdiff_cancel_left (h.group_sub _)
      rwa [trim,ht]
    exact hz' (Submodule.disjoint_def.mp (h.trim_disjoint Set.disjoint_sdiff_right) z hz hu)
  obtain ⟨q,hq,hw⟩ := h.square_hit hs hn
  exact h.proj_of_probe hz hq hw

theorem cluster_unique (hi : h.Cluster i) (hj : h.Cluster j) : j ∈ h.group i := by
  by_contra hn
  obtain ⟨r,hr⟩ := h.cluster_square hi
  obtain ⟨Y,hy,hy'⟩ := h.supply_eval (h.proj_supply (h.cluster_full hr hj)) hi.mem
  have hh : h.observe i (h.other i) = ⊥ := Submodule.finrank_eq_zero.mp
    (by have := h.observe_dim hi.mem;have := h.cluster_six hi;omega)
  exact hy' ((Submodule.mem_bot _).mp (hh.le ⟨Y,hull_mono h.b (h.group_other hn) hy,rfl⟩))

theorem dark_drop (ht : t ⊆ h.s) (hi : i ∈ t) (hz : h.w i = 0) :
    h.dimB (t \ {i}) + 1 = h.dimB t := by
  have he : h.G (h.outer (t \ {i})) = h.G (h.outer t) := by
    refine le_antisymm (hull_le.mpr ?_) (hull_mono _
      (Set.sdiff_subset_sdiff_right Set.sdiff_subset))
    intro j hj
    by_cases hn : j = i
    · subst j
      rw [product,hz,dy,vecMulVec_zero]
      exact zero_mem _
    exact mem_hull _ ⟨hj.1,fun hk => hj.2 ⟨hk,hn⟩⟩
  have he' : h.dimG (h.outer (t \ {i})) = h.dimG (h.outer t) := congrArg (fun S : Family F₃ => finrank F₃ S) he
  have hu := h.exact_at h.rank4 ht
  have hv := h.exact_at h.rank4 (show t \ {i} ⊆ h.s from Set.sdiff_subset.trans ht)
  rw [Set.ncard_sdiff_singleton_of_mem hi,he'] at hv
  have hh : 0 < t.ncard := (Set.ncard_pos (s := t)).mpr ⟨_,hi⟩
  omega

theorem triad_light (hi : h.Triad i) : h.group i ⊆ h.light := by
  intro j hj
  refine ⟨h.group_sub _ hj,?_⟩
  intro hz
  have hh := h.dark_drop (h.group_sub i) hj hz
  have he := h.group_pair (i := i) (t := h.group i \ {j}) Set.sdiff_subset
    (by rw [Set.ncard_sdiff_singleton_of_mem hj,hi.n])
  rw [hi.b] at hh
  omega

theorem triad_line (hi : h.Triad i) : h.D (h.group i) = F₃ ∙ h.w i :=
  line_of_mem (h.mem_D (h.point hi.mem)) (h.triad_light hi (h.point hi.mem)).2 hi.d.le

theorem triad_restrict (hi : h.Triad i) (hz : h.weight z i = 0) :
    ∀ j ∈ h.group i, h.weight z j = 0 := by
  intro j hj
  obtain ⟨a,ha⟩ := mem_span_singleton.mp ((h.triad_line hi).le (h.mem_D hj))
  rw [weight,←ha,smul_dotProduct]
  exact (congrArg (a • ·) hz).trans (smul_zero _)

structure Bundle (t : Set I) : Prop where
  sub : t ⊆ h.s
  closed : ∀ i ∈ t, h.group i ⊆ t

theorem full_bundle : h.Bundle h.s := ⟨Set.Subset.rfl,fun _ _ => h.group_sub _⟩

theorem remove (ht : h.Bundle t) (i : I) : h.Bundle (t \ h.group i) := by
  refine ⟨Set.sdiff_subset.trans ht.sub,?_⟩
  intro j hj k hk
  exact ⟨ht.closed j hj.1 hk,(h.group_other hj.2 hk).2⟩

theorem G_split (ht : h.group i ⊆ t) :
    h.G t = h.G (t \ h.group i) ⊔ h.G (h.group i) := by
  refine le_antisymm (hull_le.mpr ?_) (sup_le (hull_mono _ Set.sdiff_subset) (hull_mono _ ht))
  intro j hj
  by_cases hn : j ∈ h.group i
  · exact mem_sup_right (mem_hull _ hn)
  exact mem_sup_left (mem_hull _ ⟨hj,hn⟩)

theorem direct_independent (hd : h.direct i) :
    Disjoint (h.G (h.other i)) (h.G (h.group i)) := by
  apply disjoint_iff.mpr
  rw [←Submodule.finrank_eq_zero]
  have he := finrank_sup_add_finrank_inf_eq (h.G (h.other i)) (h.G (h.group i))
  have hs : h.G h.s = h.G (h.other i) ⊔ h.G (h.group i) := h.G_split (h.group_sub _)
  rw [←hs] at he
  change h.dimG h.s + _ = h.dimG (h.other i) + h.dimG (h.group i) at he
  rw [h.group_rank,show h.dimG (h.other i) + h.d (h.group i) = _ from hd] at he
  exact Nat.add_left_cancel (he.trans (Nat.add_zero _).symm)

theorem bundle_count (hd : h.directAll) (ht : h.Bundle t) (hi : i ∈ t) :
    h.dimG (t \ h.group i) + h.d (h.group i) = h.dimG t := by
  have hh := finrank_sup_add_finrank_inf_eq (h.G (t \ h.group i)) (h.G (h.group i))
  have hl : t \ h.group i ⊆ h.other i := Set.sdiff_subset_sdiff_left ht.sub
  have hv := (h.direct_independent (hd _ (ht.sub hi))).mono_left (hull_mono _ hl)
  rw [←h.G_split (ht.closed _ hi),hv.eq_bot,finrank_bot,add_zero] at hh
  rw [←h.group_rank]
  exact hh.symm

theorem bundle_dark (ht : h.Bundle t) (hh : h.dimG t = 0) : t ⊆ h.dark := by
  have he : h.d t = 0 := Nat.eq_zero_of_le_zero ((h.product_ge ht.sub).trans hh.le)
  exact fun _ hi => ⟨ht.sub hi,h.d_zero.mp he _ hi⟩

theorem bundle_light (ht : h.Bundle t) (hh : 0 < h.dimG t) : ∃ i ∈ t, i ∈ h.light := by
  by_contra! hn
  have he : h.G t = ⊥ := by
    refine eq_bot_iff.mpr (hull_le.mpr fun i hi => ?_)
    have hz : h.w i = 0 := by_contra (fun he => hn i hi ⟨ht.sub hi,he⟩)
    rw [product,hz,dy,vecMulVec_zero]
    exact zero_mem _
  exact hh.ne' (Submodule.finrank_eq_zero.mpr he)

structure Patch (t : Set I) : Prop extends h.Bundle t where
  small : ∀ i ∈ t, i ∈ h.light → h.Triad i

theorem patch_full (hd : h.directAll) (hn : ¬ ∃ i, h.Cluster i) : h.Patch h.s :=
  ⟨h.full_bundle,fun _ _ hi =>
    (h.direct_shape hd hi).resolve_right (fun hc => hn ⟨_,hc⟩)⟩

theorem patch_other (hd : h.directAll) (hc : h.Cluster i) : h.Patch (h.other i) :=
  ⟨h.remove h.full_bundle i,fun _ hj hk =>
    (h.direct_shape hd hk).resolve_right (fun hh => hj.2 (h.cluster_unique hc hh))⟩

theorem patch_cut (hp : h.Patch t) (i : I) : h.Patch (t \ h.group i) :=
  ⟨h.remove hp.toBundle i,fun _ hj => hp.small _ hj.1⟩

theorem patch_peel (hd : h.directAll) (hp : h.Patch t)
    (hi : i ∈ t) (hi' : h.Triad i) :
    h.dimG (t \ h.group i) + 1 = h.dimG t ∧ (t \ h.group i).ncard + 3 = t.ncard := by
  rw [←hi'.d,←hi'.n]
  exact ⟨h.bundle_count hd hp.toBundle hi, Set.ncard_sdiff_add_ncard_of_subset (hp.closed _ hi)⟩

theorem patch_take (hd : h.directAll) (hp : h.Patch t) (ht : 0 < h.dimG t) :
    ∃ i ∈ t, h.Triad i ∧ h.Patch (t \ h.group i) ∧
      h.dimG (t \ h.group i) + 1 = h.dimG t ∧ (t \ h.group i).ncard + 3 = t.ncard := by
  obtain ⟨i,hi,hl⟩ := h.bundle_light hp.toBundle ht
  have hh := hp.small _ hi hl
  exact ⟨i,hi,hh,h.patch_cut hp i,h.patch_peel hd hp hi hh⟩

structure Pair (t : Set I) (i j : I) : Prop where
  left : h.Triad i
  right : h.Triad j
  apart : j ∈ h.other i
  final : (t \ h.group i) \ h.group j ⊆ h.dark

theorem patch_pair (hd : h.directAll) (hp : h.Patch t) (ht : h.dimG t = 2) :
    ∃ i j, h.Pair t i j := by
  obtain ⟨i,_,hi',hp',he,_⟩ := h.patch_take hd hp (by omega)
  obtain ⟨j,hj,hj',hp'',he',_⟩ := h.patch_take hd hp' (by omega)
  exact ⟨i,j,hi',hj',⟨hj'.mem,hj.2⟩,
    h.bundle_dark hp''.toBundle (by omega)⟩

end

section

variable {I : Type} [Fintype I] (h : Board I) {i j k l : I} {m n o : Axis}
    {X Y Z D E : M F₃} {x y z u v w q r : V F₃} {α β γ : F₃} {t g e f : Set I}
    {L R Q : Lines F₃} {S T : Family F₃}
    {o₀ i₀ i₁ i₂ i₃ : I}

structure Fan (o₀ : I) : Prop where
  patch : h.Patch h.s
  dark : h.dark = {o₀}
  bare : h.group o₀ = {o₀}

theorem dark_off (hi : h.Triad i) : Disjoint h.dark (h.group i) := by
  refine Set.disjoint_left.mpr ?_
  intro j hj hj'
  exact (h.triad_light hi hj').2 hj.2

theorem fan_exists (hd : h.directAll) (hp : h.Patch h.s) : ∃ o₀, h.Fan o₀ := by
  obtain ⟨i,hi,hi',hp₁,he₁,hn₁⟩ := h.patch_take hd hp (by rw [h.rank4];decide)
  obtain ⟨j,hj,hj',hp₂,he₂,hn₂⟩ := h.patch_take hd hp₁ (by rw [h.rank4] at he₁;omega)
  obtain ⟨k,hk,hk',hp₃,he₃,hn₃⟩ := h.patch_take hd hp₂ (by rw [h.rank4] at he₁;omega)
  obtain ⟨l,hl,hl',hp₄,he₄,hn₄⟩ := h.patch_take hd hp₃ (by rw [h.rank4] at he₁;omega)
  let t := (((h.s \ h.group i) \ h.group j) \ h.group k) \ h.group l
  have he : h.dark = t := by
    refine Set.Subset.antisymm ?_ (h.bundle_dark hp₄.toBundle (by unfold t; rw [h.rank4] at he₁;omega))
    intro x hx
    exact ⟨⟨⟨⟨hx.1,Set.disjoint_left.mp (h.dark_off hi') hx⟩,
      Set.disjoint_left.mp (h.dark_off hj') hx⟩,Set.disjoint_left.mp (h.dark_off hk') hx⟩,
      Set.disjoint_left.mp (h.dark_off hl') hx⟩
  have hn : t.ncard = 1 := by unfold t;rw [h.total] at hn₁;omega
  obtain ⟨o,ho⟩ := Set.ncard_eq_one.mp hn
  have hh : o ∈ t := ho.ge rfl
  exact ⟨o,hp,he.trans ho,Set.Subset.antisymm ((hp₄.closed _ hh).trans ho.le)
    (Set.singleton_subset_iff.mpr (h.point (hp₄.sub hh)))⟩

theorem fan_mem (hf : h.Fan o₀) : o₀ ∈ h.s := (show o₀ ∈ h.dark from hf.dark.ge rfl).1

theorem fan_dark (hf : h.Fan o₀) : h.w o₀ = 0 := (show o₀ ∈ h.dark from hf.dark.ge rfl).2

theorem fan_small (hf : h.Fan o₀) (hi : i ∈ h.s) (hn : i ≠ o₀) : h.Triad i :=
  hf.patch.small _ hi ⟨hi,fun hh => hn (hf.dark.le ⟨hi,hh⟩)⟩

theorem fan_other (hf : h.Fan o₀) (hi : h.Triad i) : o₀ ∈ h.other i :=
  ⟨h.fan_mem hf,Set.disjoint_left.mp (h.dark_off hi) (hf.dark.ge rfl)⟩

theorem ray_mem : i ∈ seen h.a (dy h.p q) ↔ q ⬝ᵥ h.x i ≠ 0 := by
  change trace (h.a i * dy h.p q) ≠ 0 ↔ _
  rw [h.ray_read]

theorem ray_outer (hi : i ∈ seen h.a (dy h.p q)) : i ∈ h.s := by
  by_contra hn
  apply h.ray_mem.mp hi
  rw [h.x_inside hn,dotProduct_zero]

theorem ray_off (hi : q ⬝ᵥ h.x i = 0) : Disjoint (seen h.a (dy h.p q)) (h.group i) := by
  refine Set.disjoint_left.mpr ?_
  intro j hj hj'
  obtain ⟨a,ha⟩ := mem_span_singleton.mp (h.group_at.mp hj').2
  apply h.ray_mem.mp hj
  rw [←ha,dotProduct_smul,hi,smul_zero]

theorem ray_on (hi : i ∈ seen h.a (dy h.p q)) : h.group i ⊆ seen h.a (dy h.p q) := by
  intro j hj
  by_contra hn
  have hh : q ⬝ᵥ h.x j = 0 := by_contra (fun he => hn (h.ray_mem.mpr he))
  exact Set.disjoint_left.mp (h.ray_off hh) hi ((h.group_eq hj).le (h.point (h.ray_outer hi)))

theorem fan_test (hf : h.Fan o₀) (hq : q ≠ 0) : 5 ≤ wt h.a (dy h.p q) := by
  have hr := dy_rank h.nz hq
  rcases Residual.dyad h.rim.formula h.rim.count hr with hh|hh
  · have ha : Atomic h.a h.b h.c (dy h.p q) :=
      ⟨h.rim.formula,h.rim.count,hr,hh⟩
    have hn : ¬ seen h.a (dy h.p q) ⊆ {o₀} := by
      intro ht
      have := Set.ncard_le_ncard ht
      rw [ha.three,Set.ncard_singleton] at this
      contradiction
    obtain ⟨i,hi,hi'⟩ := Set.not_subset.mp hn
    have ht := h.fan_small hf (h.ray_outer hi) hi'
    have he := Set.eq_of_subset_of_ncard_le (h.ray_on hi) (by rw [ha.three,ht.n])
    have := ha.free_a
    rw [←he,ht.n] at this
    exact (by decide : (2 : ℕ) ≠ 3) (ht.b.symm.trans this) |>.elim
  exact hh.1

theorem fan_arc (hd : h.directAll) (hf : h.Fan o₀)
    (hi : h.Triad i) (hj : h.Triad j) (hk : h.Triad k)
    (hij : j ∈ h.other i) (hik : k ∈ h.other i) (hjk : k ∈ h.other j) :
    h.x k ∉ h.sector i j := by
  intro hn
  have ht := normal_dim (h.sector i j)
  rw [h.sector_dim hi.mem hij] at ht
  obtain ⟨q,hq,hq'⟩ := (Submodule.ne_bot_iff (normal (h.sector i j))).mp
    (by intro hh;rw [hh,finrank_bot] at ht;omega)
  have he : seen h.a (dy h.p q) ⊆ ((h.s \ h.group i) \ h.group j) \ h.group k := by
    intro l hl
    exact ⟨⟨⟨h.ray_outer hl,Set.disjoint_left.mp (h.ray_off (hq _ (h.sector_left i j))) hl⟩,
      Set.disjoint_left.mp (h.ray_off (hq _ (h.sector_right i j))) hl⟩,
      Set.disjoint_left.mp (h.ray_off (hq _ hn)) hl⟩
  have hi' := (h.patch_peel hd hf.patch hi.mem hi).2
  have hj' := (h.patch_peel hd (h.patch_cut hf.patch i) hij hj).2
  have hk' := (h.patch_peel hd (h.patch_cut (h.patch_cut hf.patch i) j)
    ⟨hik,hjk.2⟩ hk).2
  have hh := (h.fan_test hf hq').trans (Set.ncard_le_ncard he)
  rw [h.total] at hi'
  omega

structure Frame4 (i j k l : I) : Prop where
  ti : h.Triad i
  tj : h.Triad j
  tk : h.Triad k
  tl : h.Triad l
  ij : j ∈ h.other i
  ik : k ∈ h.other i
  il : l ∈ h.other i
  jk : k ∈ h.other j
  jl : l ∈ h.other j
  kl : l ∈ h.other k

theorem fan_frame (hd : h.directAll) (hf : h.Fan o₀) : ∃ i j k l, h.Frame4 i j k l := by
  have := h.rank4
  obtain ⟨i,_,hi,hp₁,he₁,_⟩ := h.patch_take hd hf.patch (by omega)
  obtain ⟨j,hj,hj',hp₂,he₂,_⟩ := h.patch_take hd hp₁ (by omega)
  obtain ⟨k,hk,hk',hp₃,he₃,_⟩ := h.patch_take hd hp₂ (by omega)
  obtain ⟨l,hl,hl',_,_,_⟩ := h.patch_take hd hp₃ (by omega)
  exact ⟨i,j,k,l,hi,hj',hk',hl',hj,hk.1,hl.1.1,⟨hk'.mem,hk.2⟩,
    ⟨hl'.mem,hl.1.2⟩,⟨hl'.mem,hl.2⟩⟩

theorem span_two : x ∈ h.sector i j ↔ ∃ a b : F₃, x = a • h.x i + b • h.x j := by
  constructor
  · intro hx
    obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨a,rfl⟩ := mem_span_singleton.mp hy
    obtain ⟨b,rfl⟩ := mem_span_singleton.mp hz
    exact ⟨a,b,rfl⟩
  rintro ⟨a,b,rfl⟩
  exact add_mem (smul_mem _ _ (h.sector_left _ _)) (smul_mem _ _ (h.sector_right _ _))

theorem span_three (hi : i ∈ h.s) (hj : j ∈ h.other i) (hk : h.x k ∉ h.sector i j)
    (x : V F₃) : ∃ a b c : F₃, x = a • h.x i + b • h.x j + c • h.x k := by
  have he : h.sector i j ⊔ F₃ ∙ h.x k = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Submodule.finrank_sup_span_singleton hk,h.sector_dim hi hj,dimV]
  obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp (he.ge (mem_top (x := x)))
  obtain ⟨a,b,rfl⟩ := h.span_two.mp hy
  obtain ⟨c,rfl⟩ := mem_span_singleton.mp hz
  exact ⟨a,b,c,rfl⟩

theorem fan_coords (hd : h.directAll) (hf : h.Fan o₀) (ht : h.Frame4 i j k l) :
    ∃ a b c : F₃, a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧
      h.x l = a • h.x i + b • h.x j + c • h.x k := by
  have hk := h.fan_arc hd hf ht.ti ht.tj ht.tk ht.ij ht.ik ht.jk
  obtain ⟨a,b,c,he⟩ := h.span_three ht.ti.mem ht.ij hk (h.x l)
  refine ⟨a,b,c,?_,?_,?_,he⟩
  · intro ha
    rw [ha,zero_smul,zero_add] at he
    exact h.fan_arc hd hf ht.tj ht.tk ht.tl ht.jk ht.jl ht.kl
      (h.span_two.mpr ⟨b,c,he⟩)
  · intro hb
    rw [hb,zero_smul,add_zero] at he
    exact h.fan_arc hd hf ht.ti ht.tk ht.tl ht.ik ht.il ht.kl
      (h.span_two.mpr ⟨a,c,he⟩)
  intro hc
  rw [hc,zero_smul,add_zero] at he
  exact h.fan_arc hd hf ht.ti ht.tj ht.tl ht.ij ht.il ht.jl
    (h.span_two.mpr ⟨a,b,he⟩)

theorem scalar_overlap : ∀ a b c : F₃, a = 0 ∨ b = 0 ∨ c = 0 ∨ a = b ∨ a = c ∨ b = c := by
  decide

theorem span_scaled (hi : i ∈ h.s) (hj : j ∈ h.other i) (hk : h.x k ∉ h.sector i j)
    (ha : α ≠ 0) (hb : β ≠ 0) (hc : γ ≠ 0) (x : V F₃) :
    ∃ a b c : F₃, x = a • α • h.x i + b • β • h.x j + c • γ • h.x k := by
  obtain ⟨a,b,c,he⟩ := h.span_three hi hj hk x
  exact ⟨a * α⁻¹,b * β⁻¹,c * γ⁻¹,by
    rwa [smul_smul,smul_smul,smul_smul,inv_mul_cancel_right₀ ha,
      inv_mul_cancel_right₀ hb,inv_mul_cancel_right₀ hc]⟩

theorem fan_secant (hd : h.directAll) (hf : h.Fan o₀) :
    ∃ i j, h.Triad i ∧ h.Triad j ∧ j ∈ h.other i ∧ h.x o₀ ∈ h.sector i j := by
  obtain ⟨i,j,k,l,ht⟩ := h.fan_frame hd hf
  obtain ⟨a,b,c,ha,hb,hc,he⟩ := h.fan_coords hd hf ht
  have hk := h.fan_arc hd hf ht.ti ht.tj ht.tk ht.ij ht.ik ht.jk
  obtain ⟨A,B,C,hw⟩ := h.span_scaled ht.ti.mem ht.ij hk ha hb hc (h.x o₀)
  rcases scalar_overlap A B C with hh|hh|hh|hh|hh|hh
  · rw [hh,zero_smul,zero_add,smul_smul,smul_smul] at hw
    exact ⟨j,k,ht.tj,ht.tk,ht.jk,h.span_two.mpr ⟨_,_,hw⟩⟩
  · rw [hh,zero_smul,add_zero,smul_smul,smul_smul] at hw
    exact ⟨i,k,ht.ti,ht.tk,ht.ik,h.span_two.mpr ⟨_,_,hw⟩⟩
  · rw [hh,zero_smul,add_zero,smul_smul,smul_smul] at hw
    exact ⟨i,j,ht.ti,ht.tj,ht.ij,h.span_two.mpr ⟨_,_,hw⟩⟩
  · refine ⟨k,l,ht.tk,ht.tl,ht.kl,h.span_two.mpr ⟨(C-A)*c,A,?_⟩⟩
    rw [hw,he,hh]
    module
  · refine ⟨j,l,ht.tj,ht.tl,ht.jl,h.span_two.mpr ⟨(B-A)*b,A,?_⟩⟩
    rw [hw,he,hh]
    module
  refine ⟨i,l,ht.ti,ht.tl,ht.il,h.span_two.mpr ⟨(A-B)*a,B,?_⟩⟩
  rw [hw,he,hh]
  module

def confined (i : I) (x t : V F₃) :=
  ∀ j ∈ h.s, j ≠ i → t ⬝ᵥ h.b j *ᵥ x = 0

theorem singleton_function (hd : h.directAll) (hi : i ∈ h.s) (hh : h.group i = {i}) :
    ∃ t, h.confined i (h.x i) t ∧ t ⬝ᵥ h.b i *ᵥ h.x i ≠ 0 := by
  let R := h.observe i (h.other i)
  have he : h.b i *ᵥ h.x i ∉ R := by
    rintro ⟨Y,hy,he⟩
    exact h.rim.formula.cycle.live22 h.rim.count i
      ((h.direct_evaluator hd hi).clear (mem_hull _ (h.point hi)) hy he.symm)
  have hn : ∃ t ∈ normal R, t ⬝ᵥ h.b i *ᵥ h.x i ≠ 0 := by
    by_contra! hz
    apply he
    rw [←normal_normal R]
    intro t ht
    rw [dotProduct_comm]
    exact hz t ht
  obtain ⟨t,ht,ht'⟩ := hn
  refine ⟨t,?_,ht'⟩
  intro j hj hn
  have hj' : j ∈ h.other i := ⟨hj,fun he => hn (hh.le he)⟩
  exact ht _ ⟨_,mem_hull _ hj',rfl⟩

theorem confined_actor (hc : h.confined i x r) (hz : h.weight z i = 0) :
    h.actor z (dy x r) = 0 := by
  rw [h.actor_sum]
  apply sum_eq_zero
  intro j hj
  by_cases hn : j = i
  · rw [hn,hz,zero_mul,zero_smul]
  rw [dy_trace,←dotProduct_mulVec,hc _ (Set.mem_toFinset.mp hj) hn,mul_zero,zero_smul]

theorem triad_observe (hd : h.directAll) (hi : h.Triad i) :
    finrank F₃ (h.observe i (h.other i)) = 1 := by
  have hh := h.b_direct h.rank4 (hd i hi.mem)
  rw [hi.b] at hh
  have := h.observe_dim hi.mem
  omega

theorem actor_move (hz : z ∈ h.trim t)
    (he : ∀ i ∈ t, r ⬝ᵥ h.b i *ᵥ x = α * (y ⬝ᵥ h.b i *ᵥ x)) :
    h.actor z (dy x r) = α • h.actor z (dy x y) := by
  rw [h.actor_sum,h.actor_sum,smul_sum]
  refine sum_congr rfl ?_
  intro j hj
  by_cases ht : j ∈ t
  · rw [dy_trace,dy_trace,←dotProduct_mulVec,←dotProduct_mulVec,he j ht,
      mul_left_comm,smul_smul]
  rw [h.on_trim.mp hz _ (Set.mem_toFinset.mp hj) ht,zero_mul,zero_mul,zero_smul,smul_zero]

theorem triad_trim (hi : h.Triad i) (hz : h.weight z i = 0) : z ∈ h.trim (h.other i) := by
  apply h.on_trim.mpr
  intro j hj hn
  exact h.triad_restrict hi hz _ (by_contra (fun he => hn ⟨hj,he⟩))

theorem triad_axis (hd : h.directAll) (hi : h.Triad i)
    (hz : h.weight z i = 0) (hp : h.probe r q) (hy : h.reading r q z ≠ 0) :
    ∃ x, h.observe i (h.other i) = F₃ ∙ x ∧ r ⬝ᵥ x ≠ 0 := by
  have he : ∃ j ∈ h.other i, r ⬝ᵥ h.b j *ᵥ h.x i ≠ 0 := by
    by_contra! hh
    have hu := h.actor_move (h.triad_trim hi hz) (r := r) (y := r) (x := h.x i) (α := 0)
      (fun j hj => by rw [hh j hj,zero_mul])
    rw [zero_smul] at hu
    have hv := h.actor_probe hp z (h.x i)
    rw [hu,zero_mulVec] at hv
    exact (smul_ne_zero hy (h.x_ne hi.mem)) hv.symm
  obtain ⟨j,hj,hj'⟩ := he
  refine ⟨_,line_of_mem ⟨_,mem_hull _ hj,rfl⟩ ?_ (h.triad_observe hd hi).le,hj'⟩
  intro hn
  apply hj'
  change h.b j *ᵥ h.x i = 0 at hn
  rw [hn,dotProduct_zero]

theorem triad_ratio (hd : h.directAll) (hi : h.Triad i)
    (hz : h.weight z i = 0) (hp : h.probe r q) (hy : h.reading r q z ≠ 0) (u : V F₃) :
    ∃ a : F₃, h.actor z (dy (h.x i) u) *ᵥ q = (a * h.reading r q z) • h.x i ∧
        ∀ j ∈ h.other i, u ⬝ᵥ h.b j *ᵥ h.x i = a * (r ⬝ᵥ h.b j *ᵥ h.x i) := by
  obtain ⟨x,hx,hx'⟩ := h.triad_axis hd hi hz hp hy
  let a := (u ⬝ᵥ x) * (r ⬝ᵥ x)⁻¹
  have hm : ∀ j ∈ h.other i, u ⬝ᵥ h.b j *ᵥ h.x i = a * (r ⬝ᵥ h.b j *ᵥ h.x i) := by
    intro j hj
    have hh : h.b j *ᵥ h.x i ∈ F₃ ∙ x := hx.le ⟨_,mem_hull _ hj,rfl⟩
    obtain ⟨b,hb⟩ := mem_span_singleton.mp hh
    rw [←hb,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul,mul_left_comm a b,
      show a * (r ⬝ᵥ x) = _ from inv_mul_cancel_right₀ hx' (u ⬝ᵥ x)]
  exact ⟨a,by rw [h.actor_move (h.triad_trim hi hz) hm,smul_mulVec,h.actor_probe hp,smul_smul],hm⟩

theorem apart_other (hi : i ∈ h.s) (hj : j ∈ h.other i) : Apart F₃ (h.x i) (h.x j) :=
  ⟨h.x_ne hi,fun hh => hj.2 (h.group_at.mpr ⟨hj.1,hh⟩)⟩

theorem fan_conflict (hd : h.directAll) (hf : h.Fan o₀)
    (hi : h.Triad i) (hj : h.Triad j) (hij : j ∈ h.other i)
    (hx : h.x o₀ ∈ h.sector i j) (hzi : h.weight z i = 0) (hzj : h.weight z j = 0)
    (hp : h.probe r q) (hy : h.reading r q z ≠ 0) : False := by
  obtain ⟨u,hu,hu'⟩ := h.singleton_function hd (h.fan_mem hf) hf.bare
  obtain ⟨a,ha,ha'⟩ := h.triad_ratio hd hi hzi hp hy u
  obtain ⟨b,hb,hb'⟩ := h.triad_ratio hd hj hzj hp hy u
  obtain ⟨A,B,hAB⟩ := h.span_two.mp hx
  have he := h.confined_actor hu (z := z) (by rw [weight,h.fan_dark hf,zero_dotProduct])
  have ht := congrArg (fun Y : M F₃ => Y *ᵥ q) he
  have hm : dy (h.x o₀) u = A • dy (h.x i) u + B • dy (h.x j) u := by
    rw [hAB,dy,add_vecMulVec,smul_vecMulVec,smul_vecMulVec]
  change h.actor z (dy (h.x o₀) u) *ᵥ q = 0 *ᵥ q at ht
  rw [hm,map_add,map_smul,map_smul,add_mulVec,smul_mulVec,smul_mulVec,ha,hb,
    smul_smul,smul_smul,zero_mulVec] at ht
  obtain ⟨ha₀,hb₀⟩ := (h.apart_other hi.mem hij).cancel _ _ ht
  rw [←mul_assoc] at ha₀ hb₀
  apply hu'
  rw [hAB,mulVec_add,mulVec_smul,mulVec_smul,dotProduct_add,dotProduct_smul,
    dotProduct_smul,ha' _ (h.fan_other hf hi),hb' _ (h.fan_other hf hj),smul_eq_mul,smul_eq_mul,
    ← mul_assoc,← mul_assoc B,(mul_eq_zero.mp ha₀).resolve_right hy,
    (mul_eq_zero.mp hb₀).resolve_right hy,zero_mul,zero_mul,zero_add]

theorem fan_stencil (hd : h.directAll) (hf : h.Fan o₀) (hb : h.Stencil L r)
    (hi : h.Triad i) (hj : h.Triad j) (hij : j ∈ h.other i)
    (hx : h.x o₀ ∈ h.sector i j) (hzi : h.weight z i = 0) (hzj : h.weight z j = 0) :
    z ∈ L := by
  by_contra hn
  obtain ⟨y,q,hp,hy⟩ := hb.ordinary _ hn
  exact h.fan_conflict hd hf hi hj hij hx hzi hzj hp hy

structure Target (L : Lines F₃) (t : Set I) : Prop where
  patch : h.Patch t
  dim : h.dimG t = 2
  count : 7 ≤ t.ncard
  large : 0 < finrank F₃ (h.trim t)
  line : h.trim t ≤ L

theorem cluster_target (hd : h.directAll) (hb : h.Stencil L r) (hc : h.Cluster i) :
    h.Target L (h.other i) := by
  have he : h.dimG (h.other i) + h.d (h.group i) = h.dimG h.s := hd i hc.mem
  rw [hc.d,h.rank4] at he
  have hn : (h.other i).ncard + (h.group i).ncard = 13 := h.cardinal (h.group_sub _)
  rw [hc.n] at hn
  have ht : h.trim (h.other i) = normal (h.D (h.group i)) := by
    rw [trim,outer,other,outer,Set.sdiff_sdiff_cancel_left (h.group_sub _)]
  have hh : h.d (h.group i) + finrank F₃ (h.trim (h.other i)) = 3 :=
    by rw [ht];exact normal_dim _
  rw [hc.d] at hh
  exact ⟨h.patch_other hd hc,by omega,by omega,by omega,
    ht.le.trans (h.trim_six hb hc.mem (h.cluster_six hc))⟩

theorem fan_target (hd : h.directAll) (hb : h.Stencil L r) (hf : h.Fan o₀) :
    ∃ t, h.Target L t := by
  obtain ⟨i,j,hi,hj,hij,hx⟩ := h.fan_secant hd hf
  let t := (h.s \ h.group i) \ h.group j
  have ht := h.patch_cut (h.patch_cut hf.patch i) j
  obtain ⟨h₁,h₂⟩ := h.patch_peel hd hf.patch hi.mem hi
  obtain ⟨h₃,h₄⟩ := h.patch_peel hd (h.patch_cut hf.patch i) hij hj
  rw [h.rank4] at h₁
  rw [h.total] at h₂
  refine ⟨t,ht,by unfold t;omega,by unfold t;omega,?_,?_⟩
  · have hh := width_union h.product (h.group i) (h.group j)
    change h.dimG _ ≤ h.dimG _ + h.dimG _ at hh
    rw [h.group_rank,h.group_rank,hi.d,hj.d] at hh
    have hu : h.outer t = h.group i ∪ h.group j := by
      rw [outer,show t = _ from Set.sdiff_sdiff,Set.sdiff_sdiff_cancel_left
        (Set.union_subset (h.group_sub _) (h.group_sub _))]
    have hv := (h.product_ge (show h.outer t ⊆ h.s from Set.sdiff_subset))
    have hm : h.d (h.outer t) + finrank F₃ (h.trim t) = 3 := normal_dim _
    rw [hu] at hv hm
    omega
  · intro z hz
    refine h.fan_stencil hd hf hb hi hj hij hx ?_ ?_
    · exact h.on_trim.mp hz _ hi.mem (fun hh => hh.1.2 (h.point hi.mem))
    exact h.on_trim.mp hz _ hj.mem (fun hh => hh.2 (h.point hj.mem))

theorem direct_target (hd : h.directAll) (hb : h.Stencil L r) : ∃ t, h.Target L t := by
  by_cases hn : ∃ i, h.Cluster i
  · obtain ⟨i,hc⟩ := hn
    exact ⟨_,h.cluster_target hd hb hc⟩
  obtain ⟨o,hf⟩ := h.fan_exists hd (h.patch_full hd hn)
  exact h.fan_target hd hb hf

theorem direct_square (hd : h.directAll) : ∃ r, h.Square r := by
  refine h.alternatives.resolve_left (fun hw => ?_)
  obtain ⟨t,ht⟩ := h.direct_target hd (h.wide_stencil hw)
  have := ht.large
  rw [eq_bot_iff.mpr ht.line,finrank_bot] at this
  omega

abbrev hit (z : V F₃) := {i ∈ h.s | h.weight z i ≠ 0}

theorem hit_light : h.hit z ⊆ h.light := by
  intro i hi
  exact ⟨hi.1,fun hz => hi.2 (by rw [weight,hz,zero_dotProduct])⟩

theorem hit_trim : h.hit z ⊆ t ↔ z ∈ h.trim t := by
  rw [h.on_trim]
  exact ⟨fun hh i hi hn => by_contra (fun he => hn (hh ⟨hi,he⟩)),
    fun hh _ hi => by_contra (fun hn => hi.2 (hh _ hi.1 hn))⟩

theorem hit_test (hx : X ∈ h.block) : h.hit (h.coords X) = h.s ∩ seen h.c X := by
  ext i
  constructor
  · intro hi
    exact ⟨hi.1,show trace (h.c i * X) ≠ 0 by rw [h.eval hi.1 hx];exact hi.2⟩
  intro hi
  exact ⟨hi.1,by rw [weight,←h.eval hi.1 hx];exact hi.2⟩

theorem triad_transfer (hi : h.Triad i) (hj : j ∈ h.group i) : h.Triad j :=
  ⟨h.group_sub _ hj,by rw [←h.group_eq hj,hi.b],by rw [←h.group_eq hj,hi.d],
    by rw [←h.group_eq hj,hi.n]⟩

theorem triad_hit (hi : h.Triad i) (hi' : i ∈ h.hit z) : h.group i ⊆ h.hit z := by
  intro j hj
  have hh : i ∈ h.group j := (h.group_eq hj).le (h.point hi.mem)
  exact ⟨h.group_sub _ hj,fun hz => hi'.2 (h.triad_restrict (h.triad_transfer hi hj) hz _ hh)⟩

theorem triad_short (hi : h.Triad i) (hz : z ≠ 0) : ¬ h.hit z ⊆ h.group i := by
  intro hh
  have hx : z ∈ h.localWords i := h.hit_trim.mp hh
  have hn : h.localWords i ≠ ⊥ := (Submodule.ne_bot_iff _).mpr ⟨z,hx,hz⟩
  have hp := h.private_pay hi.mem (Nat.pos_of_ne_zero (mt Submodule.finrank_eq_zero.mp hn))
  rw [hi.b] at hp
  omega

structure Pattern (z : V F₃) (i j : I) : Prop where
  left : h.Triad i
  right : h.Triad j
  apart : j ∈ h.other i
  hits : h.hit z = h.group i ∪ h.group j
  spare : (h.light \ h.hit z).ncard ≤ 6

theorem pair_light (hp : h.Pair t i j) : h.light ∩ t ⊆ h.group i ∪ h.group j := by
  intro k hk
  by_cases hn : k ∈ h.group i
  · exact Or.inl hn
  exact Or.inr (by_contra (fun he => hk.1.2 (hp.final ⟨⟨hk.2,hn⟩,he⟩).2))

theorem pair_cover (hp : h.Pair t i j) (hz : z ∈ h.trim t) (hz' : z ≠ 0) :
    h.hit z = h.group i ∪ h.group j := by
  have hh : h.hit z ⊆ h.group i ∪ h.group j :=
    (Set.subset_inter h.hit_light (h.hit_trim.mpr hz)).trans (h.pair_light hp)
  refine Set.Subset.antisymm hh (Set.union_subset ?_ ?_)
  · refine h.triad_hit hp.left ⟨hp.left.mem,?_⟩
    intro he
    exact h.triad_short hp.right hz' fun k hk =>
      (hh hk).resolve_left (fun hm => hk.2 (h.triad_restrict hp.left he _ hm))
  refine h.triad_hit hp.right ⟨hp.right.mem,?_⟩
  intro he
  exact h.triad_short hp.left hz' fun k hk =>
    (hh hk).resolve_right (fun hm => hk.2 (h.triad_restrict hp.right he _ hm))

theorem direct_pattern (hd : h.directAll) (hs : h.Square r)
    (hz : z ∈ h.shadow r) (hz' : z ≠ 0) : ∃ i j, h.Pattern z i j := by
  obtain ⟨t,ht⟩ := h.direct_target hd (h.square_stencil hs)
  obtain ⟨i,j,hp⟩ := h.patch_pair hd ht.patch ht.dim
  have he : h.trim t = h.shadow r :=
    eq_of_le_of_finrank_le ht.line (by rw [h.shadow_dim hs];exact ht.large)
  have hh := h.pair_cover hp (he.ge hz) hz'
  refine ⟨i,j,hp.left,hp.right,hp.apart,hh,?_⟩
  have hv : h.light \ h.hit z ⊆ h.outer t :=
    fun k hk => ⟨hk.1.1,fun hl => hk.2 (hh.ge (h.pair_light hp ⟨hk.1,hl⟩))⟩
  exact (Set.ncard_le_ncard hv).trans (by have := h.cardinal ht.patch.sub;have := ht.count;omega)

theorem pattern_size (hp : h.Pattern z i j) : (h.hit z).ncard = 6 := by
  rw [hp.hits,Set.ncard_union_eq (h.group_disjoint hp.apart.2),hp.left.n,hp.right.n]

end

variable {I : Type} [Fintype I] (h : Board I) {i j k l : I} {m n o : Axis}
    {X Y Z D E : M F₃} {x y z u v w q r : V F₃} {α β γ : F₃} {t g e f : Set I}
    {L R Q : Lines F₃} {S T : Family F₃}
    {d : Board I}

theorem reverse_zone (d : Board I) (hx : X ∈ h.zone d.p) : Xᵀ ∈ d.zone h.p :=
  ⟨mem_cols.mpr (by rw [transpose_transpose];exact mem_rows.mp hx.2),
    mem_rows.mpr (mem_cols.mp hx.1)⟩

theorem reverse_seen (hr : h.Reverse d) (X : M F₃) :
    seen d.c Xᵀ = seen h.c X := by
  ext i
  rw [hr.c]
  change trace ((h.c i)ᵀ * Xᵀ) ≠ 0 ↔ trace (h.c i * X) ≠ 0
  rw [←transpose_mul,trace_transpose,trace_mul_comm]

theorem hit_section (z : V F₃) : h.hit z = h.s ∩ seen h.c (h.sectionMap z) :=
  by simpa only [h.section_coords] using h.hit_test (h.section_in z)

theorem reverse_hit (hr : h.Reverse d) (hz : z ∈ h.shadow d.p) (hz' : z ≠ 0) :
    ∃ w ∈ d.shadow h.p, w ≠ 0 ∧ d.hit w = h.hit z := by
  have hh := h.reverse_zone d (h.shadow_iff.mp hz)
  have hs := d.reverse_square (h.reverse_flip hr)
  refine ⟨_,d.shadow_image hs hh,?_,?_⟩
  · intro hn
    have hu := (d.coords_ker hh.2).mp hn
    rw [h.reverse_H hr] at hu
    change (h.sectionMap z)ᵀᵀ ∈ h.H at hu
    rw [transpose_transpose] at hu
    exact h.shadow_miss hz' hu
  rw [d.hit_test hh.2,hr.ext,h.reverse_seen hr,h.hit_section z]

abbrev xSpan (t : Set I) := (h.U t).map (evalColumn h.p)
abbrev xRank (t : Set I) := finrank F₃ (h.xSpan t)
abbrev yRank (t : Set I) (r : V F₃) := finrank F₃ (h.ySpace t r)

theorem x_span_le : h.xSpan t ≤ L ↔ ∀ i ∈ t, h.x i ∈ L := by
  rw [xSpan,Submodule.map_le_iff_le_comap,U,hull_le]
  rfl

theorem y_space_le : h.ySpace t r ≤ L ↔ ∀ i ∈ t, h.y r i ∈ L := by
  rw [ySpace,Submodule.map_le_iff_le_comap,B,hull_le]
  rfl

theorem x_mem (hi : i ∈ t) : h.x i ∈ h.xSpan t :=
  h.x_span_le.mp le_rfl _ hi

theorem y_mem (hi : i ∈ t) (r : V F₃) : h.y r i ∈ h.ySpace t r :=
  h.y_space_le.mp le_rfl _ hi

theorem reverse_span (hr : h.Reverse d) (t : Set I) : d.xSpan t = h.ySpace t d.p := by
  refine le_antisymm (d.x_span_le.mpr ?_) (h.y_space_le.mpr ?_)
  · intro i hi
    rw [h.reverse_x hr]
    exact h.y_mem hi _
  intro i hi
  rw [←h.reverse_x hr]
  exact d.x_mem hi

theorem x_line (ht : t ⊆ h.s) (hi : i ∈ t) (hh : h.xRank t ≤ 1) :
    t ⊆ h.group i := by
  have he := line_of_mem (h.x_mem hi) (h.x_ne (ht hi)) hh
  exact fun _ hj => h.group_at.mpr ⟨ht hj,he.le (h.x_mem hj)⟩

theorem x_floor (t : Set I) : h.xRank t + finrank F₃ (h.floor t) = h.dimU t := by
  have hh := dim_map (evalColumn h.p) (h.U t)
  rw [evalColumn_ker] at hh
  exact hh

theorem floor_four (ht : t ⊆ h.s) (hn : t.ncard ≤ 6) : finrank F₃ (h.floor t) ≤ 4 := by
  have hh := h.x_floor t
  have hu : h.dimU t ≤ t.ncard := width_le _ _
  by_contra! h5
  obtain ⟨i,hi⟩ := (Set.ncard_pos (s := t)).mp (by omega)
  have he := Set.ncard_le_ncard (h.x_line ht hi (by omega))
  have := h.group_cap (ht hi)
  have := h.floor_cap ht ⟨_,hi⟩
  omega

theorem projected_full (hs : h.Square r) (y : V F₃) (hy : y ∈ normal h.P) (x : V F₃) :
    ∃ z, h.actor z (dy x r) = dy x y := by
  obtain ⟨u,hu⟩ := dual_vector hs.nz
  refine ⟨h.coords (dy u y),?_⟩
  apply Matrix.ext_of_mulVec_single
  intro i
  have hp := h.square_probe hs (Pi.single i 1)
  rw [h.actor_probe hp,h.probe_coords hp (dy_rows hy u),dy_project,dy_project,
    dotProduct_smul,hu,smul_eq_mul,mul_one]

theorem projected_span (hs : h.Square r)
    (hh : ∀ z x, h.actor z (dy x r) ∈ S) : h.block ≤ S := by
  refine rows_le_iff.mpr fun y hy x => ?_
  obtain ⟨z,hz⟩ := h.projected_full hs y hy x
  rw [←hz]
  exact hh _ _

theorem projected_cost (hs : h.Square r)
    (hh : ∀ z x, h.actor z (dy x r) ∈ S) : 6 ≤ finrank F₃ S := by
  have he := finrank_mono (h.projected_span hs hh)
  rwa [block,rows_dim,h.rim.plane] at he

def contribution (t : Set I) (z : V F₃) (Y : M F₃) : M F₃ :=
  ∑ i ∈ t.toFinset, (h.weight z i * trace (h.b i * Y)) • h.a i

theorem contribution_le (z : V F₃) (Y : M F₃) : h.contribution t z Y ∈ h.U t :=
  Submodule.sum_mem _ (fun _ hi => smul_mem _ _ (mem_hull _ (Set.mem_toFinset.mp hi)))

theorem contribution_union (z : V F₃) (Y : M F₃) (ht : Disjoint t g) :
    h.contribution (t ∪ g) z Y = h.contribution t z Y + h.contribution g z Y := by
  rw [contribution,contribution,contribution,Set.toFinset_union,Finset.sum_union]
  exact Finset.disjoint_left.mpr fun _ hi hj =>
    Set.disjoint_left.mp ht (Set.mem_toFinset.mp hi) (Set.mem_toFinset.mp hj)

theorem contribution_trim (ht : t ⊆ h.s) (hz : z ∈ h.trim t) (Y : M F₃) :
    h.contribution t z Y = h.actor z Y := by
  rw [h.actor_sum,contribution]
  refine Finset.sum_subset (fun _ hi => Set.mem_toFinset.mpr (ht (Set.mem_toFinset.mp hi))) ?_
  intro j hj hn
  rw [h.on_trim.mp hz _ (Set.mem_toFinset.mp hj) (fun hh => hn (Set.mem_toFinset.mpr hh)),
    zero_mul,zero_smul]

theorem contribution_light (z : V F₃) (Y : M F₃) :
    h.contribution h.light z Y = h.actor z Y :=
  h.contribution_trim h.light_sub (h.hit_trim.mp h.hit_light) Y

theorem contribution_direct (hd : h.directAll) (hi : i ∈ h.s) (z : V F₃) (Y : M F₃) :
    h.contribution (h.group i) z Y ∈ h.block := by
  have he : h.s \ h.other i = h.group i := Set.sdiff_sdiff_cancel_left (h.group_sub _)
  have he' : readWidth h.b ⊤ h.s = readWidth h.b ⊤ (h.s \ h.other i) +
      readWidth h.b ⊤ (h.other i) := by
    rw [he,read_top,read_top,read_top,h.rim.width_b]
    exact (h.b_direct h.rank4 (hd i hi)).symm
  obtain ⟨X,_,hx,hz⟩ := read_isolate h.b ⊤ h.s (h.other i) he' (Z := Y) mem_top
  rw [he] at hx
  have hh : h.contribution (h.group i) z Y = h.actor z X := by
    rw [contribution,h.actor_sum]
    rw [← Finset.sum_subset
      (show (h.group i).toFinset ⊆ h.s.toFinset from
        fun _ hi => Set.mem_toFinset.mpr (h.group_sub _ (Set.mem_toFinset.mp hi)))
      (f := fun j => (h.weight z j * trace (h.b j * X)) • h.a j) (by
        intro j hj hn
        rw [hz j ⟨Set.mem_toFinset.mp hj,fun hv => hn (Set.mem_toFinset.mpr hv)⟩,
          mul_zero,zero_smul])]
    exact sum_congr rfl fun j hj => by rw [hx j (Set.mem_toFinset.mp hj)]
  rw [hh]
  exact h.actor_block _ _

theorem triad_weights (hi : h.Triad i) (hz : h.weight z i ≠ 0) (w : V F₃) :
    ∃ a : F₃, ∀ j ∈ h.group i, h.weight w j = a * h.weight z j := by
  refine ⟨h.weight w i * (h.weight z i)⁻¹,?_⟩
  intro j hj
  obtain ⟨a,ha⟩ := mem_span_singleton.mp ((h.triad_line hi).le (h.mem_D hj))
  have hs (x : V F₃) : h.weight x j = a * h.weight x i := by
    rw [weight,←ha,smul_dotProduct,smul_eq_mul,weight]
  rw [hs,hs,mul_left_comm (_ * _) a,inv_mul_cancel_right₀ hz]

theorem triad_scale (hi : h.Triad i) (hz : h.weight z i ≠ 0) (w : V F₃) :
    ∃ a : F₃, ∀ Y, h.contribution (h.group i) w Y = a • h.contribution (h.group i) z Y := by
  obtain ⟨a,ha⟩ := h.triad_weights hi hz w
  refine ⟨a,fun Y => ?_⟩
  rw [contribution,contribution,smul_sum]
  exact sum_congr rfl fun j hj => by rw [ha j (Set.mem_toFinset.mp hj),mul_assoc,smul_smul]

theorem contribution_line (hs : h.Square r) (hi : i ∈ h.s)
    (hy : h.yRank (h.group i) r ≤ 1) (z : V F₃) :
    ∃ X, ∀ x, h.contribution (h.group i) z (dy x r) ∈ F₃ ∙ X := by
  obtain ⟨v,hv⟩ := dual_vector (h.y_ne hs hi)
  have he := line_of_mem (h.y_mem (h.point hi) r) (h.y_ne hs hi) hy
  refine ⟨h.contribution (h.group i) z (dy v r),fun x => mem_span_singleton.mpr
    ⟨h.y r i ⬝ᵥ x,?_⟩⟩
  rw [contribution,contribution,smul_sum]
  refine sum_congr rfl ?_
  intro j hj
  obtain ⟨a,ha⟩ := mem_span_singleton.mp (he.le (h.y_mem (Set.mem_toFinset.mp hj) r))
  have he' (u : V F₃) : trace (h.b j * dy u r) = a * (h.y r i ⬝ᵥ u) := by
    rw [dy_trace,←show a • h.y r i = r ᵥ* h.b j from ha,smul_dotProduct,smul_eq_mul]
  rw [he',he',hv,mul_one,smul_smul,mul_comm (h.y r i ⬝ᵥ x),mul_assoc]

theorem pattern_apply (hp : h.Pattern z i j) (w : V F₃) (Y : M F₃) :
    h.contribution (h.hit z) w Y =
      h.contribution (h.group i) w Y + h.contribution (h.group j) w Y := by
  rw [hp.hits,h.contribution_union _ _ (h.group_disjoint hp.apart.2)]

theorem pattern_push (hs : h.Square r) (hz : z ∈ h.shadow r) (hp : h.Pattern z i j)
    (hy : h.yRank (h.group i) r ≤ 1) :
    ∃ X, ∀ w x, h.contribution (h.hit z) w (dy x r) ∈ F₃ ∙ X := by
  obtain ⟨X,hX⟩ := h.contribution_line hs hp.left.mem hy z
  have he (x : V F₃) :
      h.contribution (h.group j) z (dy x r) = -h.contribution (h.group i) z (dy x r) := by
    apply eq_neg_of_add_eq_zero_right
    rw [← h.pattern_apply hp,h.contribution_trim (h.hit_light.trans h.light_sub)
      (h.hit_trim.mp Set.Subset.rfl), h.square_pivot hs hz]
  have hi := hp.hits.ge (Or.inl (h.point hp.left.mem))
  have hj := hp.hits.ge (Or.inr (h.point hp.right.mem))
  refine ⟨X,fun w x => ?_⟩
  obtain ⟨a,ha⟩ := h.triad_scale hp.left hi.2 w
  obtain ⟨b,hb⟩ := h.triad_scale hp.right hj.2 w
  rw [h.pattern_apply hp,ha,hb,he]
  exact add_mem (smul_mem _ _ (hX _)) (smul_mem _ _ (neg_mem (hX _)))

theorem pattern_expand (z w : V F₃) (Y : M F₃) :
    h.contribution (h.light \ h.hit z) w Y + h.contribution (h.hit z) w Y = h.actor w Y := by
  rw [← h.contribution_union _ _ Set.disjoint_sdiff_left,
    Set.sdiff_union_of_subset h.hit_light,h.contribution_light]

theorem pattern_spare (hd : h.directAll) (hp : h.Pattern z i j) (w : V F₃) (Y : M F₃) :
    h.contribution (h.light \ h.hit z) w Y ∈ h.floor (h.light \ h.hit z) := by
  refine ⟨h.contribution_le _ _,?_⟩
  rw [eq_sub_iff_add_eq.mpr (h.pattern_expand z w Y),h.pattern_apply hp]
  exact sub_mem (h.actor_block _ _) (add_mem (h.contribution_direct hd hp.left.mem _ _)
    (h.contribution_direct hd hp.right.mem _ _))

theorem pattern_rank (hd : h.directAll) (hs : h.Square r)
    (hz : z ∈ h.shadow r) (hp : h.Pattern z i j) :
    2 ≤ h.yRank (h.group i) r := by
  by_contra! hh
  obtain ⟨X,hX⟩ := h.pattern_push hs hz hp (by omega)
  let S := h.floor (h.light \ h.hit z)
  have he : finrank F₃ S ≤ 4 :=
    h.floor_four (Set.sdiff_subset.trans h.light_sub) hp.spare
  have ht : 6 ≤ finrank F₃ (S ⊔ F₃ ∙ X : Family F₃) := by
    refine h.projected_cost hs ?_
    intro w x
    rw [← h.pattern_expand z]
    exact add_mem (mem_sup_left (h.pattern_spare hd hp _ _)) (mem_sup_right (hX _ _))
  have hu : finrank F₃ (F₃ ∙ X) ≤ 1 := by
    have hv := finrank_span_le_card (R := F₃) ({X} : Set (M F₃))
    simpa using hv
  have hm := finrank_sup_add_finrank_inf_eq S (F₃ ∙ X)
  omega

theorem reverse_pair (hr : h.Reverse d) (hd : h.directAll)
    (hz : z ∈ h.shadow d.p) (hp : h.Pattern z i j) (ht : t ⊆ h.group i)
    (hn : 2 ≤ t.ncard) : 2 ≤ d.xRank t := by
  have he := h.pattern_rank hd (h.reverse_square hr) hz hp
  have hb : h.B t = h.B (h.group i) :=
    eq_of_le_of_finrank_le (hull_mono _ ht) (hp.left.b.le.trans (h.group_pair ht hn))
  rw [xRank,h.reverse_span hr,ySpace,hb]
  exact he

theorem group_rank_one (i : I) : h.xRank (h.group i) ≤ 1 := by
  have he : h.xSpan (h.group i) ≤ F₃ ∙ h.x i :=
    h.x_span_le.mpr (fun _ hj => (h.group_at.mp hj).2)
  exact (finrank_mono he).trans (by
    have := finrank_span_le_card (R := F₃) ({h.x i} : Set (V F₃))
    simpa using this)

theorem reverse_thin (hr : h.Reverse d) (hd : h.directAll)
    (hz : z ∈ h.shadow d.p) (hp : h.Pattern z i j) (k : I) :
    (h.group i ∩ d.group k).ncard ≤ 1 := by
  by_contra! hh
  have he := h.reverse_pair hr hd hz hp Set.inter_subset_left (t := h.group i ∩ d.group k)
    (by omega)
  have ht : d.xSpan (h.group i ∩ d.group k) ≤ d.xSpan (d.group k) :=
    Submodule.map_mono (hull_mono _ Set.inter_subset_right)
  have : 2 ≤ 1 := he.trans ((finrank_mono ht).trans (d.group_rank_one k))
  omega

theorem reverse_not_direct (hr : h.Reverse d) (hd : h.directAll) : ¬ d.directAll := by
  intro hd'
  have hs := h.reverse_square hr
  have hs' := d.reverse_square (h.reverse_flip hr)
  obtain ⟨z,hz,hz'⟩ := h.shadow_ne hs
  obtain ⟨w,hw,hw',he⟩ := h.reverse_hit hr hz hz'
  obtain ⟨i,j,hp⟩ := h.direct_pattern hd hs hz hz'
  obtain ⟨k,l,hp'⟩ := d.direct_pattern hd' hs' hw hw'
  have hu : h.group i ⊆ d.group k ∪ d.group l :=
    (Set.subset_union_left.trans hp.hits.ge).trans (he.ge.trans hp'.hits.le)
  have hv : h.group i = (h.group i ∩ d.group k) ∪ (h.group i ∩ d.group l) := by
    rw [← Set.inter_union_distrib_left,Set.inter_eq_self_of_subset_left hu]
  have hm := hp.left.n
  rw [hv,Set.ncard_union_eq (Disjoint.mono Set.inter_subset_right Set.inter_subset_right
    (d.group_disjoint hp'.apart.2))] at hm
  have := h.reverse_thin hr hd hz hp k
  have := h.reverse_thin hr hd hz hp l
  omega

theorem either_separated (hr : h.Reverse d) :
    (∃ q, h.Separated q) ∨ ∃ q, d.Separated q := by
  rcases h.rank_cases with hd|hs
  · exact Or.inr (d.separated (h.reverse_not_direct hr hd) d.shared_all)
  exact Or.inl hs

theorem cut_product (i : I) (z : V F₃) :
    evalColumn z (h.product i) = h.weight z i • h.x i :=
  dy_project _ _ _

theorem hit_project (z : V F₃) :
    h.xSpan (h.hit z) ≤ (h.G h.s).map (evalColumn z) := by
  apply h.x_span_le.mpr
  intro i hi
  refine ⟨(h.weight z i)⁻¹ • h.product i,smul_mem _ _ (mem_hull _ hi.1),?_⟩
  rw [map_smul,h.cut_product,inv_smul_smul₀ hi.2]

theorem hit_kernel (z : V F₃) :
    h.G (h.outer (h.hit z)) ≤ h.G h.s ⊓ (evalColumn z).ker := by
  refine le_inf (hull_mono _ Set.sdiff_subset) (hull_le.mpr ?_)
  intro i hi
  have hh : h.weight z i = 0 := by_contra (fun he => hi.2 ⟨hi.1,he⟩)
  rw [LinearMap.mem_ker,h.cut_product,hh,zero_smul]

theorem hit_budget (z : V F₃) : h.dimB (h.hit z) + h.xRank (h.hit z) ≤ (h.hit z).ncard := by
  have he := dim_map (evalColumn z) (h.G h.s)
  have hh := Nat.add_le_add (finrank_mono (h.hit_project z)) (finrank_mono (h.hit_kernel z))
  rw [he] at hh
  change h.xRank (h.hit z) + h.dimG (h.outer (h.hit z)) ≤ h.dimG h.s at hh
  rw [h.rank4] at hh
  have := h.exact_at h.rank4 (show h.hit z ⊆ h.s from h.hit_light.trans h.light_sub)
  omega

theorem actor_budget (hs : h.Square r) (hz : z ∈ h.shadow r) :
    finrank F₃ (h.actor z).range + h.yRank (h.hit z) r ≤ h.dimB (h.hit z) := by
  have hb : perp (h.B (h.hit z)) ≤ (h.actor z).ker :=
    (h.actor_image (h.hit_trim.mp Set.Subset.rfl)).bound
  have hp : byRows (F₃ ∙ r) ≤ (h.actor z).ker :=
    rows_ray.mpr (fun x => LinearMap.mem_ker.mpr (h.square_pivot hs hz x))
  have hh : perp (h.actor z).ker ≤ h.B (h.hit z) ⊓ (rowMap r).ker := by
    refine le_inf ((perp_anti hb).trans (perp_perp _).le) ?_
    have he := perp_anti hp
    rw [perp_rows] at he
    exact fun _ hx => LinearMap.mem_ker.mpr (panel_iff.mp (he hx))
  have he := dim_map (rowMap r) (h.B (h.hit z))
  change h.yRank _ _ + _ = h.dimB _ at he
  have hf := (h.actor z).finrank_range_add_finrank_ker
  rw [dimM] at hf
  have := perp_dim (h.actor z).ker
  have := finrank_mono hh
  omega

theorem square_budget (hr : h.Reverse d) (hz : z ∈ h.shadow d.p) :
    finrank F₃ (h.actor z).range + h.xRank (h.hit z) + d.xRank (h.hit z) ≤ (h.hit z).ncard := by
  have hh := h.actor_budget (h.reverse_square hr) hz
  have he := h.hit_budget z
  rw [show d.xRank (h.hit z) = h.yRank (h.hit z) d.p from
    congrArg (fun L : Lines F₃ => finrank F₃ L) (h.reverse_span hr _)]
  omega

theorem dark_sub : h.dark ⊆ h.s := fun _ hi => hi.1

theorem dark_B (hq : h.Separated q) : h.B h.dark = byRows (F₃ ∙ q) := by
  rw [B,← hq.dark,hq.atom.rows,rPart_dy h.nz]

theorem dark_C (hq : h.Separated q) : hull h.c h.dark = byCols h.P := by
  rw [← hq.dark,hq.atom.cols,cPart_dy hq.nz]

theorem dark_y (hq : h.Separated q) (hi : i ∈ h.dark) (r : V F₃) :
    h.y r i ∈ F₃ ∙ q := by
  obtain ⟨x,hx⟩ := hq.atom.dy_a (hq.dark.ge hi)
  rw [y,←hx,dy,vecMul_vecMulVec]
  exact smul_mem _ _ (mem_span_singleton_self _)

theorem light_rank_cap (hq : h.Separated q) (ht : t ⊆ h.light) : h.xRank t ≤ 2 := by
  have he : h.xSpan t ≤ normal (F₃ ∙ q) :=
    h.x_span_le.mpr fun _ hi => dot_at_line.mpr ((dotProduct_comm _ _).trans (h.light_axis hq (ht hi)))
  exact (finrank_mono he).trans (normal_two hq.nz).le

theorem reverse_dark_line (hr : h.Reverse d) (hq : h.Separated q) (hi : i ∈ h.dark) :
    F₃ ∙ d.x i = F₃ ∙ q := by
  have he : d.x i ∈ F₃ ∙ q := by rw [h.reverse_x hr];exact h.dark_y hq hi _
  exact (line_of_mem he (d.x_ne (hr.ext.ge hi.1)) (by rw [finrank_span_singleton hq.nz])).symm

theorem reverse_dark_group (hr : h.Reverse d) (hq : h.Separated q) (hi : i ∈ h.dark) :
    h.dark ⊆ d.group i := by
  intro j hj
  rw [d.group_at,h.reverse_dark_line hr hq hi,h.reverse_x hr]
  exact ⟨hr.ext.ge hj.1,h.dark_y hq hj _⟩

theorem reverse_dark_C (hr : h.Reverse d) (hq : h.Separated q) :
    hull d.c h.dark = byRows h.P := by
  rw [hr.c,turn_hull,h.dark_C hq,turn_cols]

theorem reverse_dark_dim (hr : h.Reverse d) (hq : h.Separated q) :
    d.d h.dark = 2 := by
  have he := dim_map (words d.c h.dark) d.block
  have hp : (words d.c h.dark).ker = byCols (normal h.P) := by
    rw [words,read_ker,h.reverse_dark_C hr hq,perp_rows]
  rw [hp,inf_comm] at he
  change readWidth d.c d.block h.dark +
    finrank F₃ (rectangle (normal h.P) (normal d.P)) = _ at he
  rw [rect_dim h.rim.plane,d.rim.plane,←d.dim_D (h.dark_sub.trans hr.ext.ge)] at he
  have ht : finrank F₃ d.block = 6 := by rw [block,rows_dim,d.rim.plane]
  omega

theorem reverse_dark_U (hr : h.Reverse d) (hq : h.Separated q) :
    d.U h.dark = byCols (F₃ ∙ q) := by
  rw [U,hr.a,turn_hull,← turn_rows]
  exact congrArg turn (h.dark_B hq)

theorem reverse_dark_two (hr : h.Reverse d) (hq : h.Separated q) (hi : i ∈ h.dark) :
    d.d (d.group i) = 2 := by
  have he := d.d_le_two (hr.ext.ge hi.1)
  have ht := finrank_mono (d.D_mono (h.reverse_dark_group hr hq hi))
  exact le_antisymm he ((h.reverse_dark_dim hr hq).ge.trans ht)

theorem reverse_dark_equal (hr : h.Reverse d) (hq : h.Separated q) (hi : i ∈ h.dark) :
    d.D h.dark = d.D (d.group i) :=
  eq_of_le_of_finrank_le (d.D_mono (h.reverse_dark_group hr hq hi))
    ((h.reverse_dark_two hr hq hi).le.trans (h.reverse_dark_dim hr hq).ge)

theorem dark_disjoint (z : V F₃) : Disjoint h.dark (h.hit z) :=
  Set.disjoint_left.mpr fun _ hi hj => (h.hit_light hj).2 hi.2

theorem reverse_dark_miss (hr : h.Reverse d) (hq : h.Separated q) (hi : i ∈ h.dark)
    (hz : z ∈ d.shadow h.p) : Disjoint (d.group i) (d.hit z) := by
  have he : z ∈ normal (d.D h.dark) := by
    have hu : z ∈ d.trim (d.outer h.dark) := by
      apply d.hit_trim.mp
      intro j hj
      refine ⟨hj.1,?_⟩
      intro hj'
      by_cases hn : z = 0
      · exact hj.2 (by rw [hn,weight,dotProduct_zero])
      obtain ⟨w,_,_,hw⟩ := d.reverse_hit (h.reverse_flip hr) hz hn
      exact Set.disjoint_left.mp (h.dark_disjoint w) hj' (hw.ge hj)
    have ht : d.outer (d.outer h.dark) = h.dark :=
      Set.sdiff_sdiff_cancel_left (h.dark_sub.trans hr.ext.ge)
    rwa [trim,ht] at hu
  rw [h.reverse_dark_equal hr hq hi] at he
  exact Set.disjoint_left.mpr fun j hj hj' =>
    hj'.2 ((dotProduct_comm _ _).trans (he _ (d.mem_D hj)))

theorem reverse_dark_private (hr : h.Reverse d) (hq : h.Separated q) (hi : i ∈ h.dark) :
    d.privateDim i = 1 := by
  have := d.private_bounds i
  have := h.reverse_dark_two hr hq hi
  have := d.private_le (hr.ext.ge hi.1)
  omega

theorem column_loss (hx : x ≠ 0) (v : V F₃) :
    2 ≤ finrank F₃ (byCols (F₃ ∙ x) ⊓ (evalColumn v).ker : Family F₃) := by
  have he := dim_map (evalColumn v) (byCols (F₃ ∙ x))
  rw [cols_dim,finrank_span_singleton hx] at he
  have hh : (byCols (F₃ ∙ x)).map (evalColumn v) ≤ F₃ ∙ x := by
    rintro _ ⟨Y,hy,rfl⟩
    change Y *ᵥ v ∈ _
    rw [Matrix.mulVec_eq_sum]
    apply Submodule.sum_mem
    intro j _
    rw [op_smul_eq_smul]
    exact smul_mem _ _ (mem_cols.mp hy j)
  have hm := finrank_mono hh
  rw [finrank_span_singleton hx] at hm
  omega

theorem private_nonzero (hz : z ∈ h.trim t) (hz' : z ≠ 0) :
    (h.hit z).Nonempty := by
  by_contra hn
  have he : h.hit z ⊆ ∅ := by exact fun i hi => (hn ⟨i,hi⟩).elim
  exact hz' (Submodule.disjoint_def.mp (h.trim_disjoint (show Disjoint t ∅ by simp))
    z hz (h.hit_trim.mp he))

theorem reverse_dark_probe (hr : h.Reverse d) (hq : h.Separated q) (hi : i ∈ h.dark) :
    ∃ v, (d.U (d.group i)).map (evalColumn v) = ⊤ := by
  obtain ⟨z,hz,hz'⟩ := d.trim_nonzero (i := i) (by
    rw [h.reverse_dark_private hr hq hi];decide)
  have hn : z ∉ d.shadow h.p := by
    intro ht
    obtain ⟨j,hj⟩ := d.private_nonzero hz hz'
    exact Set.disjoint_left.mp (h.reverse_dark_miss hr hq hi ht) (d.hit_trim.mpr hz hj) hj
  obtain ⟨v,hv,hv'⟩ := d.square_hit (d.reverse_square (h.reverse_flip hr)) hn
  exact ⟨v,top_unique ((d.actor_observe hv hv').ge.trans
    (Submodule.map_mono ((d.actor_le hz).trans inf_le_left)))⟩

theorem reverse_dark_five (hr : h.Reverse d) (hq : h.Separated q) (hi : i ∈ h.dark) :
    (d.group i).ncard = 5 := by
  obtain ⟨v,hv⟩ := h.reverse_dark_probe hr hq hi
  have ht := dim_map (evalColumn v) (d.U (d.group i))
  rw [hv,finrank_top,dimV] at ht
  have hu : byCols (F₃ ∙ q) ≤ d.U (d.group i) :=
    (h.reverse_dark_U hr hq).ge.trans (hull_mono _ (h.reverse_dark_group hr hq hi))
  have hl := (column_loss hq.nz v).trans (finrank_mono (inf_le_inf hu le_rfl))
  have hh : finrank F₃ (d.U (d.group i)) ≤ (d.group i).ncard := width_le _ _
  have := d.group_cap (hr.ext.ge hi.1)
  omega

theorem dark_point (hq : h.Separated q) : h.dark.Nonempty :=
  (Set.ncard_pos (s := h.dark)).mp (by rw [h.dark_size hq];decide)

theorem reverse_dark_off (hr : h.Reverse d) (hq : h.Separated q) (hi : i ∈ h.dark)
    (hj : j ∈ d.other i) : q ᵥ* h.a j = 0 := by
  have he := d.equal_six d.rank4 (hr.ext.ge hi.1) (by
    rw [h.reverse_dark_two hr hq hi,h.reverse_dark_five hr hq hi])
  have ht := d.six_off (hr.ext.ge hi.1) he.le hj
  rw [hr.b] at ht
  change (h.a j)ᵀ *ᵥ d.x i = 0 at ht
  rw [←mulVec_transpose]
  obtain ⟨a,ha⟩ := mem_span_singleton.mp
    ((h.reverse_dark_line hr hq hi).ge (mem_span_singleton_self _))
  rw [←ha,mulVec_smul,ht,smul_zero]

theorem dark_kill (hr : h.Reverse d) (hq : h.Separated q)
    (hz : z ∈ h.shadow d.p) (hz' : z ≠ 0) (hj : j ∈ h.hit z) : q ᵥ* h.a j = 0 := by
  obtain ⟨i,hi⟩ := h.dark_point hq
  obtain ⟨w,hw,_,hw'⟩ := h.reverse_hit hr hz hz'
  exact h.reverse_dark_off hr hq hi ⟨hr.ext.ge hj.1,
    Set.disjoint_right.mp (h.reverse_dark_miss hr hq hi hw) (hw'.ge hj)⟩

theorem dark_contract (hr : h.Reverse d) (hq : h.Separated q)
    (hz : z ∈ h.shadow d.p) (hz' : z ≠ 0) (Y : M F₃) :
    q ᵥ* h.actor z Y = 0 := by
  rw [h.actor_sum,vecMul_sum]
  apply sum_eq_zero
  intro i hi
  by_cases hn : h.weight z i = 0
  · rw [hn,zero_mul,zero_smul,vecMul_zero]
  rw [vecMul_smul,h.dark_kill hr hq hz hz' ⟨Set.mem_toFinset.mp hi,hn⟩,smul_zero]

theorem hit_small_group (hs : h.Square r) (hz : z ∈ h.shadow r) (hi : i ∈ h.hit z) :
    (h.group i).ncard ≤ 4 := by
  by_contra! hh
  have he := h.equal_six h.rank4 hi.1 (by have := h.d_le_two hi.1;omega)
  have ht := h.trim_six (h.square_stencil hs) hi.1 he
  have hu : normal (h.D (h.group i)) = h.shadow r := by
    refine eq_of_le_of_finrank_le ht ?_
    have hm : h.d (h.group i) + finrank F₃ (normal (h.D (h.group i))) = 3 := normal_dim _
    rw [h.shadow_dim hs]
    have := h.d_le_two hi.1
    omega
  have hx := hu.ge hz
  exact hi.2 ((dotProduct_comm _ _).trans (hx _ (h.mem_D (h.point hi.1))))

theorem hit_rank_two (hs : h.Square r) (hz : z ∈ h.shadow r)
    (hn : 5 ≤ (h.hit z).ncard) : 2 ≤ h.xRank (h.hit z) := by
  by_contra! hh
  obtain ⟨i,hi⟩ := (Set.ncard_pos (s := h.hit z)).mp (by omega)
  have ht := h.x_line (h.hit_light.trans h.light_sub) hi (by omega)
  have := Set.ncard_le_ncard ht
  have := h.hit_small_group hs hz hi
  omega

theorem light_group (hq : h.Separated q) (hi : i ∈ h.light) : h.group i ⊆ h.light := by
  intro j hj
  refine ⟨h.group_sub _ hj,?_⟩
  intro hn
  obtain ⟨a,ha⟩ := mem_span_singleton.mp (h.group_at.mp hj).2
  apply h.dark_axis hq (show j ∈ h.dark from ⟨h.group_sub _ hj,hn⟩)
  rw [←ha,smul_dotProduct,h.light_axis hq hi,smul_zero]

theorem reverse_dark_light (hr : h.Reverse d) (hq : h.Separated q)
    (hu : d.Separated u) (hi : i ∈ h.dark) : d.group i ⊆ d.light := by
  have ht := h.reverse_dark_two hr hq hi
  have hn : ¬ ∀ j ∈ d.group i, d.w j = 0 := by
    intro he
    rw [d.d_zero.mpr he] at ht
    contradiction
  push Not at hn
  obtain ⟨j,hj,hj'⟩ := hn
  rw [d.group_eq hj]
  exact d.light_group hu ⟨d.group_sub _ hj,hj'⟩

theorem reverse_hit_cap (hr : h.Reverse d) (hq : h.Separated q)
    (hz : z ∈ d.shadow h.p) (hz' : z ≠ 0) : (d.hit z).ncard ≤ 6 := by
  rcases d.rank_cases with hd|⟨u,hu⟩
  · obtain ⟨i,j,hp⟩ := d.direct_pattern hd (d.reverse_square (h.reverse_flip hr)) hz hz'
    exact (d.pattern_size hp).le
  obtain ⟨i,hi⟩ := h.dark_point hq
  have ht := Set.ncard_le_ncard (Set.union_subset
    (h.reverse_dark_light hr hq hu hi) (d.hit_light (z := z)))
  rw [Set.ncard_union_eq (h.reverse_dark_miss hr hq hi hz),d.light_size hu,
    h.reverse_dark_five hr hq hi] at ht
  omega

theorem hit_positive (hz : z ≠ 0) : 1 ≤ h.xRank (h.hit z) := by
  obtain ⟨i,hi⟩ := h.private_nonzero (h.hit_trim.mp Set.Subset.rfl) hz
  have hn := (Submodule.ne_bot_iff _).mpr ⟨_,h.x_mem hi,h.x_ne hi.1⟩
  exact Nat.pos_of_ne_zero (mt Submodule.finrank_eq_zero.mp hn)

theorem contract_rank (hr : h.Reverse d) (hq : h.Separated q)
    (hz : z ∈ h.shadow d.p) (hz' : z ≠ 0) : finrank F₃ (h.actor z).range ≤ 2 := by
  obtain ⟨w,hw,hw',he⟩ := h.reverse_hit hr hz hz'
  have hn := h.reverse_hit_cap hr hq hw hw'
  rw [he] at hn
  have hb := h.square_budget hr hz
  by_cases ht : 5 ≤ (h.hit z).ncard
  · have := h.hit_rank_two (h.reverse_square hr) hz ht
    have hu := d.hit_rank_two (d.reverse_square (h.reverse_flip hr)) hw
    rw [he] at hu
    omega
  have := h.hit_positive hz'
  have hu := d.hit_positive hw'
  rw [he] at hu
  omega

structure Contraction (r q : V F₃) (X : M F₃) : Prop where
  sq : h.Square r
  nz : q ≠ 0
  inside : X ∈ h.zone r
  outside : X ∉ h.H
  small : finrank F₃ (remains h.a h.b h.c h.sᶜ X).range ≤ 2
  zero : ∀ Y, q ᵥ* remains h.a h.b h.c h.sᶜ X Y = 0

theorem contraction (hr : h.Reverse d) (hq : h.Separated q) : ∃ X, h.Contraction d.p q X := by
  have hs := h.reverse_square hr
  obtain ⟨z,hz,hz'⟩ := h.shadow_ne hs
  have he : remains h.a h.b h.c h.sᶜ (h.sectionMap z) = h.actor z := by
    ext Y : 1
    rw [remains_apply,eq_sub_iff_add_eq.mpr (extent_pair h.rim.formula h.s (h.sectionMap z) Y)]
  exact ⟨_,hs,hq.nz,h.shadow_iff.mp hz,h.shadow_miss hz',by
    rw [he];exact h.contract_rank hr hq hz hz',by rw [he];exact h.dark_contract hr hq hz hz'⟩

theorem contraction_of_square (hs : h.Square r) :
    ∃ (d : Board I), ∃ q v X, d.Contraction q v X := by
  obtain ⟨d,hd,rfl⟩ := h.reverse_exists hs
  rcases h.either_separated hd with ⟨q,hq⟩|⟨q,hq⟩
  · exact ⟨h,_,_,h.contraction hd hq⟩
  exact ⟨d,_,_,d.contraction (h.reverse_flip hd) hq⟩

end Board

structure SkewNine (I : Type) [Fintype I] where
  S : Set I
  e : I → V F₃
  index : I → V F₃ →ₗ[F₃] F₃
  d : I → F₃
  D : VecEnd
  T : PairEnd
  q : V F₃
  s : F₃
  size : S.ncard = 3
  nz : q ≠ 0
  scalar : s ≠ 0
  small : finrank F₃ T.range ≤ 2
  left : ∀ z, q ⬝ᵥ (T z).1 = 0
  right : ∀ z, q ⬝ᵥ (T z).2 = 0
  coord : ∀ i ∈ S, ∀ j ∈ S, index i (e j) = if i = j then 1 else 0
  expr : ∀ x, ∑ i ∈ S.toFinset, index i x • e i = x
  eigen : ∀ i ∈ S, D (e i) = d i • e i
  pull : ∀ i ∈ S, ∀ x, index i (D x) = d i * index i x
  skew : ∀ x, NE T x + D (SE T x) = SW T x + SE T (D x) + s • x
  cross : ∀ i ∈ S, ∀ j ∈ S, d i ≠ d j →
    index i (NW T (e j)) = (d i * d j) * index i (SE T (e j)) ∧
    index i (NE T (e j)) = d j * index i (SE T (e j)) ∧
    index i (SW T (e j)) = d i * index i (SE T (e j))

namespace SkewNine

variable {I : Type} [Fintype I] (h : SkewNine I) {i j k : I}
    {x y z u v w : V F₃} {α β γ : F₃} {F G : VecEnd} {a b c : PairV}

abbrev A := NW h.T
abbrev B := NE h.T
abbrev C := SW h.T
abbrev E := SE h.T
abbrev leftGap := h.A - h.C.comp h.D
abbrev rightGap := h.B - h.E.comp h.D

theorem eq (he : ∀ i ∈ h.S, h.index i x = h.index i y) : x = y := by
  rw [← h.expr x,← h.expr y]
  exact sum_congr rfl fun i hi => by rw [he _ (Set.mem_toFinset.mp hi)]

theorem left_off (hi : i ∈ h.S) (hj : j ∈ h.S) (hd : h.d i ≠ h.d j) :
    h.index i (h.leftGap (h.e j)) = 0 := by
  obtain ⟨hu,_,hv⟩ := h.cross _ hi _ hj hd
  rw [leftGap,LinearMap.sub_apply,LinearMap.comp_apply,h.eigen _ hj,map_smul,
    map_sub,map_smul,A,C,hu,hv,smul_eq_mul]
  ring

theorem right_off (hi : i ∈ h.S) (hj : j ∈ h.S) (hd : h.d i ≠ h.d j) :
    h.index i (h.rightGap (h.e j)) = 0 := by
  obtain ⟨_,hu,_⟩ := h.cross _ hi _ hj hd
  rw [rightGap,LinearMap.sub_apply,LinearMap.comp_apply,h.eigen _ hj,map_smul,
    map_sub,map_smul,B,E,hu,smul_eq_mul,sub_self]

theorem eig (he : h.D x = α • x) (hi : i ∈ h.S) (hd : h.d i ≠ α) : h.index i x = 0 := by
  have hh := h.pull _ hi x
  rw [he,map_smul,smul_eq_mul] at hh
  exact by_contra (fun hn => hd (mul_right_cancel₀ hn hh.symm))

theorem respects (hh : ∀ i ∈ h.S, ∀ j ∈ h.S, h.d i ≠ h.d j → h.index i (F (h.e j)) = 0)
    (he : h.D x = α • x) : h.D (F x) = α • F x := by
  apply h.eq
  intro i hi
  rw [h.pull _ hi,map_smul,smul_eq_mul]
  by_cases hn : h.d i = α
  · rw [hn]
  have hz : h.index i (F x) = 0 := by
    rw [←h.expr x,map_sum,map_sum]
    refine sum_eq_zero fun j hj => ?_
    have hj' := Set.mem_toFinset.mp hj
    by_cases hz : h.d i = h.d j
    · rw [h.eig he hj' (hz ▸ hn),zero_smul,map_zero,map_zero]
    rw [map_smul,map_smul,hh _ hi _ hj' hz,smul_zero]
  rw [hz,mul_zero,mul_zero]

def row : V F₃ →ₗ[F₃] F₃ where
  toFun x := h.q ⬝ᵥ x
  map_add' _ _ := dotProduct_add _ _ _
  map_smul' _ _ := dotProduct_smul _ _ _

abbrev tilt := h.row.comp h.D
abbrev U (x : V F₃) := h.T (x,0)
abbrev W (x : V F₃) := h.T (0,x)

theorem row_A (x : V F₃) : h.row (h.A x) = 0 := h.left (x,0)
theorem row_B (x : V F₃) : h.row (h.B x) = 0 := h.left (0,x)
theorem row_C (x : V F₃) : h.row (h.C x) = 0 := h.right (x,0)
theorem row_E (x : V F₃) : h.row (h.E x) = 0 := h.right (0,x)

theorem skew_eq (x : V F₃) : h.B x + h.D (h.E x) = h.C x + h.E (h.D x) + h.s • x :=
  h.skew x

theorem tilt_E (x : V F₃) : h.tilt (h.E x) = h.s * h.row x := by
  have he := congrArg h.row (h.skew_eq x)
  rw [map_add,map_add,map_add,h.row_B,h.row_C,h.row_E,map_smul,smul_eq_mul,
    zero_add,zero_add,zero_add] at he
  exact he

theorem left_same (he : h.D x = α • x) : h.D (h.A x - α • h.C x) = α • (h.A x - α • h.C x) := by
  have hh := h.respects (F := h.leftGap) (fun _ hi _ hj => h.left_off hi hj) he
  rwa [leftGap,LinearMap.sub_apply,LinearMap.comp_apply,he,map_smul] at hh

theorem right_same (he : h.D x = α • x) : h.D (h.B x - α • h.E x) = α • (h.B x - α • h.E x) := by
  have hh := h.respects (F := h.rightGap) (fun _ hi _ hj => h.right_off hi hj) he
  rwa [rightGap,LinearMap.sub_apply,LinearMap.comp_apply,he,map_smul] at hh

theorem tilt_A (he : h.D x = α • x) : h.tilt (h.A x) = α * h.tilt (h.C x) := by
  have hh : h.tilt (h.A x - α • h.C x) = 0 := by
    rw [tilt,LinearMap.comp_apply,h.left_same he,map_smul,map_sub,map_smul,
      h.row_A,h.row_C,smul_zero,sub_zero,smul_zero]
  rwa [map_sub,map_smul,smul_eq_mul,sub_eq_zero] at hh

theorem tilt_B (he : h.D x = α • x) : h.tilt (h.B x) = α * h.tilt (h.E x) := by
  have hh : h.tilt (h.B x - α • h.E x) = 0 := by
    rw [tilt,LinearMap.comp_apply,h.right_same he,map_smul,map_sub,map_smul,
      h.row_B,h.row_E,smul_zero,sub_zero,smul_zero]
  rwa [map_sub,map_smul,smul_eq_mul,sub_eq_zero] at hh

def live (i : I) := i ∈ h.S ∧ h.row (h.e i) ≠ 0

theorem beyond (α : F₃) : ∃ i, h.live i ∧ h.d i ≠ α := by
  by_contra hn
  have he (x : V F₃) : h.tilt x = α * h.row x := by
    rw [← h.expr x,map_sum,map_sum,Finset.mul_sum]
    refine sum_congr rfl fun i hi => ?_
    have hi' := Set.mem_toFinset.mp hi
    have hh : h.tilt (h.e i) = h.d i * h.row (h.e i) := by
      rw [tilt,LinearMap.comp_apply,h.eigen _ hi',map_smul,smul_eq_mul]
    rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,hh,mul_left_comm α]
    by_cases hz : h.row (h.e i) = 0
    · simp [hz]
    rw [show h.d i = α from by_contra (fun he => hn ⟨i,⟨hi',hz⟩,he⟩)]
  obtain ⟨u,hu⟩ := dual_vector h.nz
  change h.row u = 1 at hu
  have hv := he (h.E u)
  rw [h.tilt_E,h.row_E,hu,mul_one,mul_zero] at hv
  exact h.scalar hv

theorem pair : ∃ i j, h.live i ∧ h.live j ∧ h.d i ≠ h.d j := by
  obtain ⟨i,hi,_⟩ := h.beyond 0
  obtain ⟨j,hj,hj'⟩ := h.beyond (h.d i)
  exact ⟨i,j,hi,hj,hj'.symm⟩

abbrev twist (a : PairV) : SquareRank.Bin := (h.tilt a.1,h.tilt a.2)

theorem twist_W (hi : h.live i) :
    (h.twist (h.W (h.e i))).1 = h.d i * (h.twist (h.W (h.e i))).2 :=
  h.tilt_B (h.eigen _ hi.1)

theorem twist_nz (hi : h.live i) : (h.twist (h.W (h.e i))).2 ≠ 0 :=
  fun he => mul_ne_zero h.scalar hi.2 ((h.tilt_E (h.e i)).symm.trans he)

theorem twist_apart (hi : h.live i) (hj : h.live j) (hd : h.d i ≠ h.d j) :
    Apart F₃ (h.twist (h.W (h.e i))) (h.twist (h.W (h.e j))) := by
  refine ⟨fun he => h.twist_nz hi (congrArg Prod.snd he),?_⟩
  intro hn
  obtain ⟨a,ha⟩ := mem_span_singleton.mp hn
  apply hd
  refine mul_right_cancel₀ (h.twist_nz hj) ?_
  rw [← h.twist_W hj,← ha,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
    smul_eq_mul,h.twist_W hi,mul_left_comm]

theorem twist_add (a b : PairV) : h.twist (a+b) = h.twist a + h.twist b := by
  simp [twist,Prod.mk_add_mk]

theorem twist_smul (t : F₃) (a : PairV) : h.twist (t • a) = t • h.twist a := by
  ext <;> simp [twist]

theorem independent (hi : h.live i) (hj : h.live j) (hd : h.d i ≠ h.d j) :
    Apart F₃ (h.W (h.e i)) (h.W (h.e j)) := by
  have hh := h.twist_apart hi hj hd
  refine ⟨fun he => hh.1 (by rw [he];simp [twist]),?_⟩
  intro hn
  obtain ⟨a,ha⟩ := mem_span_singleton.mp hn
  exact hh.2 (mem_span_singleton.mpr ⟨a,by rw [← h.twist_smul,ha]⟩)

theorem span (hi : h.live i) (hj : h.live j) (hd : h.d i ≠ h.d j) (ha : a ∈ h.T.range) :
    ∃ b c : F₃, b • h.W (h.e i) + c • h.W (h.e j) = a := by
  have he : F₃ ∙ h.W (h.e i) ⊔ F₃ ∙ h.W (h.e j) = h.T.range := by
    refine eq_of_le_of_finrank_le (sup_le ?_ ?_) ?_
    · exact (span_singleton_le_iff_mem _ _).mpr (LinearMap.mem_range_self _ _)
    · exact (span_singleton_le_iff_mem _ _).mpr (LinearMap.mem_range_self _ _)
    rw [(h.independent hi hj hd).dim]
    exact h.small
  obtain ⟨u,hu,v,hv,he'⟩ := Submodule.mem_sup.mp (he.ge ha)
  obtain ⟨b,rfl⟩ := mem_span_singleton.mp hu
  obtain ⟨c,rfl⟩ := mem_span_singleton.mp hv
  exact ⟨b,c,he'⟩

theorem twist_zero (ha : a ∈ h.T.range) (hx : h.tilt a.1 = 0) (hy : h.tilt a.2 = 0) :
    a = 0 := by
  obtain ⟨i,j,hi,hj,hd⟩ := h.pair
  obtain ⟨b,c,rfl⟩ := h.span hi hj hd ha
  have he : h.twist (b • h.W (h.e i) + c • h.W (h.e j)) = 0 := Prod.ext hx hy
  rw [h.twist_add,h.twist_smul,h.twist_smul] at he
  obtain ⟨rfl,rfl⟩ := (h.twist_apart hi hj hd).cancel _ _ he
  rw [zero_smul,zero_smul,zero_add]

theorem eigen_zero (he : h.D x = α • x) (hx : h.row x = 0) : x = 0 := by
  have ht : h.tilt (h.E x) = 0 := by rw [h.tilt_E,hx,mul_zero]
  have hw : h.W x = 0 := h.twist_zero (LinearMap.mem_range_self _ _)
    ((h.tilt_B he).trans (by rw [ht,mul_zero])) ht
  have hb : h.B x = 0 := congrArg Prod.fst hw
  have hs : h.E x = 0 := congrArg Prod.snd hw
  have hu := h.skew_eq x
  rw [hb,hs,he,map_zero,map_smul,hs,smul_zero,zero_add,add_zero] at hu
  have hc : h.C x = -(h.s • x) := eq_neg_of_add_eq_zero_left hu.symm
  have hm : h.tilt (h.C x) = 0 := by
    rw [hc,map_neg,map_smul,tilt,LinearMap.comp_apply,he,map_smul,hx,
      smul_zero,smul_zero,neg_zero]
  have hn : h.U x = 0 := h.twist_zero (LinearMap.mem_range_self _ _)
    ((h.tilt_A he).trans (by rw [hm,mul_zero])) hm
  rw [show h.C x = 0 from congrArg Prod.snd hn,zero_add] at hu
  exact (smul_eq_zero.mp hu.symm).resolve_left h.scalar

theorem all_live (hi : i ∈ h.S) : h.live i := by
  refine ⟨hi,fun hh => ?_⟩
  have he := h.eigen_zero (h.eigen _ hi) hh
  have := h.coord i hi i hi
  rw [he,map_zero,ite_eq_left rfl] at this
  exact zero_ne_one this

theorem simple (hi : i ∈ h.S) (hj : j ∈ h.S) (hij : i ≠ j) : h.d i ≠ h.d j := by
  intro hh
  let z := h.row (h.e j) • h.e i - h.row (h.e i) • h.e j
  have he : h.D z = h.d j • z := by
    unfold z
    rw [map_sub,map_smul,map_smul,h.eigen _ hi,h.eigen _ hj,hh]
    module
  have hz : h.row z = 0 := by
    unfold z
    rw [map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm,sub_self]
  have hu := congrArg (h.index i) (h.eigen_zero he hz)
  dsimp only [z] at hu
  rw [map_sub,map_smul,map_smul,h.coord i hi i hi,h.coord i hi j hj,
    ite_eq_left rfl,ite_eq_right hij,smul_zero,sub_zero,smul_eq_mul,mul_one,map_zero] at hu
  exact (h.all_live hj).2 hu

theorem right_equal (he : h.D x = α • x) : h.B x = α • h.E x :=
  sub_eq_zero.mp (h.eigen_zero (h.right_same he) (by
    rw [map_sub,map_smul,h.row_B,h.row_E,smul_zero,sub_zero]))

theorem right_eq (x : V F₃) : h.B x = h.E (h.D x) := by
  rw [← h.expr x,map_sum,map_sum,map_sum]
  refine sum_congr rfl fun i hi => ?_
  have he := h.eigen _ (Set.mem_toFinset.mp hi)
  rw [map_smul,map_smul,h.right_equal he,he,map_smul,map_smul]

theorem reduced (x : V F₃) : h.s • x = h.D (h.E x) - h.C x := by
  have he := h.skew_eq x
  rw [h.right_eq] at he
  rw [show h.D (h.E x) = _ from eq_sub_of_add_eq' he]
  abel

theorem E_live (hi : h.live i) : h.E (h.e i) ≠ 0 := by
  intro hh
  apply h.twist_nz hi
  change h.tilt (h.E (h.e i)) = 0
  rw [hh,map_zero]

theorem second_span (hi : h.live i) (hj : h.live j) (hd : h.d i ≠ h.d j)
    (ht : h.E (h.e j) ∈ F₃ ∙ h.E (h.e i)) (ha : a ∈ h.T.range) :
    a.2 ∈ F₃ ∙ h.E (h.e i) := by
  obtain ⟨b,c,rfl⟩ := h.span hi hj hd ha
  change b • h.E (h.e i) + c • h.E (h.e j) ∈ _
  exact add_mem (smul_mem _ _ (mem_span_singleton_self _)) (smul_mem _ _ ht)

theorem E_apart (hi : h.live i) (hj : h.live j) (hd : h.d i ≠ h.d j) :
    Apart F₃ (h.E (h.e i)) (h.E (h.e j)) := by
  refine ⟨h.E_live hi,?_⟩
  intro ht
  let L : Lines F₃ := F₃ ∙ h.E (h.e i)
  have he : (L.map h.D ⊔ L : Lines F₃) = ⊤ := by
    refine top_unique ?_
    intro x _
    have hs : h.s • x ∈ L.map h.D ⊔ L := by
      rw [h.reduced]
      exact sub_mem
        (mem_sup_left ⟨_,h.second_span (a := h.W x) hi hj hd ht (LinearMap.mem_range_self _ _),rfl⟩)
        (mem_sup_right (h.second_span (a := h.U x) hi hj hd ht (LinearMap.mem_range_self _ _)))
    simpa only [inv_smul_smul₀ h.scalar] using smul_mem _ h.s⁻¹ hs
  have hs := finrank_sup_add_finrank_inf_eq (L.map h.D) L
  rw [he,finrank_top,dimV] at hs
  have := Submodule.finrank_map_le h.D L
  have hl : finrank F₃ L = 1 := finrank_span_singleton (h.E_live hi)
  omega

theorem three (hi : i ∈ h.S) (hj : j ∈ h.S) (hk : k ∈ h.S)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : False := by
  have hd := h.simple hi hj hij
  have hd' := h.simple hi hk hik
  have hd'' := h.simple hj hk hjk
  obtain ⟨a,b,he⟩ := h.span (h.all_live hi) (h.all_live hj) hd (a := h.W (h.e k))
    (LinearMap.mem_range_self _ _)
  have he' : a • h.E (h.e i) + b • h.E (h.e j) = h.E (h.e k) := congrArg Prod.snd he
  have ht : a • h.B (h.e i) + b • h.B (h.e j) = h.B (h.e k) := congrArg Prod.fst he
  rw [h.right_equal (h.eigen _ hi),h.right_equal (h.eigen _ hj),
    h.right_equal (h.eigen _ hk),←he'] at ht
  have hh : (a * (h.d i - h.d k)) • h.E (h.e i) +
      (b * (h.d j - h.d k)) • h.E (h.e j) = 0 := by
    refine Eq.trans ?_ (sub_eq_zero.mpr ht)
    module
  obtain ⟨ha,hb⟩ := (h.E_apart (h.all_live hi) (h.all_live hj) hd).cancel _ _ hh
  rw [(mul_eq_zero.mp ha).resolve_right (sub_ne_zero.mpr hd'),
    (mul_eq_zero.mp hb).resolve_right (sub_ne_zero.mpr hd''),zero_smul,zero_smul,zero_add] at he'
  exact h.E_live (h.all_live hk) he'.symm

include h in
theorem impossible : False := by
  obtain ⟨i,j,k,hij,hik,hjk,he⟩ := Set.ncard_eq_three.mp h.size
  exact h.three (he.ge (by simp)) (he.ge (by simp)) (he.ge (by simp)) hij hik hjk

end SkewNine

section

variable {I : Type} [Fintype I] {a b c : I → M F₃} {X Y Z D E F : M F₃}
    {S T H G : Family F₃} {P Q L R : Lines F₃} {p q r x y z u v w : V F₃}
    {s t d e f : Set I} {i j k l : I}

structure Nine (a b c : I → M F₃) (s : Set I) (P Q : Lines F₃) :
    Prop extends Rim a b c s P where
  cols : finrank F₃ Q = 2
  insideQ : perp (hull c s) ≤ byCols Q

namespace Nine

section

variable (h : Nine a b c s P Q)
include h

theorem sub : perp (hull c s) ≤ rectangle Q (normal P) := le_inf h.insideQ h.row_block

theorem square_complete (hx : X ∈ rectangle Q (normal P)) (hh : X ∉ perp (hull c s)) :
    perp (hull c s) ⊔ F₃ ∙ X = rectangle Q (normal P) := by
  apply Submodule.eq_of_le_of_finrank_eq
  · exact sup_le h.sub (Submodule.span_le.mpr <| Set.singleton_subset_iff.mpr hx)
  rw [Submodule.finrank_sup_span_singleton hh,h.triple,rect_dim h.cols,h.plane]

theorem no_triangle (ht : TriangleFrame (perp (hull c s)) p q x y) : False := by
  have hh : TriangleData c a b (dy p x) (dy q x) (dy p y) :=
    ⟨h.formula.cycle.cycle,h.count,p,q,x,y,ht.px,ht.qy,rfl,rfl,rfl⟩
  have hu : triSupport c (dy p x) (dy q x) (dy p y) ⊆ sᶜ := by
    refine Set.union_subset (Set.union_subset ?_ ?_) (Set.union_subset ?_ ?_)
    · exact (seen_active c ht.center).trans h.inner_full.le
    · exact (seen_active c ht.hor).trans h.inner_full.le
    · exact (seen_active c ht.center).trans h.inner_full.le
    · exact (seen_active c ht.ver).trans h.inner_full.le
  exact (by decide : ¬ (10 : ℕ) ≤ 9)
    (hh.panel_ten.trans ((Set.ncard_le_ncard hu).trans h.nine.le))

theorem cut_pair (hi : i ∈ active c (perp (hull c s))) :
    ∃ X ∈ cut c (perp (hull c s)) i, ∃ Y ∈ cut c (perp (hull c s)) i,
      X.rank = 1 ∧ Y.rank = 1 ∧ Apart F₃ X Y := by
  by_contra! hn
  let T := cut c (perp (hull c s)) i
  have ht : T ≤ rectangle Q (normal P) := cut_le.trans h.sub
  have hd : finrank F₃ T = 2 := by
    have := dim_cut c _ hi
    rw [h.triple] at this
    unfold T cut
    omega
  have hc := nonsecant_cost I h.cols h.plane ht hd (by
    intro X hx hr Y hy hr'
    by_contra hn'
    exact hn X hx Y hy hr hr' ⟨by rintro rfl;simp at hr,hn'⟩)
  have he : active c T ⊆ sᶜ \ {i} := by
    rintro j ⟨X,hX,hx⟩
    refine ⟨h.inner_full.le ⟨_,hX.1,hx⟩,fun h => hx ?_⟩
    rw [show j = i from h];exact hX.2
  have hv := hc (h.formula.cycle.cycle.computes he)
  rw [Set.ncard_sdiff_singleton_of_mem (h.inner_full.le hi),h.nine] at hv
  omega

end

variable {W : M F₃} (h : Nine a b c s P Q)
include h

theorem atom : ∃ X ∈ perp (hull c s), X.rank = 1 ∧ wt c X = 3 := by
  obtain ⟨X,Y,Z,W,hv⟩ : ∃ X Y Z W, FourVertices (perp (hull c s)) X Y Z W := by
    refine (rectangle_section h.cols h.plane h.sub h.triple).resolve_left ?_
    rintro ⟨_,_,_,_,ht⟩
    exact h.no_triangle ht
  have hu := hv.sum_le h.inner_full.le (hv.two_vanish (fun _ hi => h.cut_pair hi))
  rw [h.nine] at hu
  by_contra hn
  have he (D) (hd : D ∈ perp (hull c s)) (hr : D.rank = 1) : 5 ≤ wt c D :=
    ((Residual.dyad h.formula.cycle.cycle h.count hr).resolve_left
      (fun hw => hn ⟨D,hd,hr,hw⟩)).1
  obtain ⟨hx,hy,hz,hw⟩ := hv.ranks
  obtain ⟨hx',hy',hz',hw'⟩ := hv.inside
  have := he X hx' hx
  have := he Y hy' hy
  have := he Z hz' hz
  have := he W hw' hw
  omega

end Nine

/-- A symmetric square with nine positions from the outset. -/
structure Reflect (I : Type) [Fintype I] extends SquareSection I where
  missing : M F₃
  axis : V F₃
  nonzero : axis ≠ 0
  square : missing ∈ rectangle Q (normal P)
  outer : missing ∉ perp (hull c s)
  small : finrank F₃ (remains a b c sᶜ missing).range ≤ 2
  contract : ∀ Y, axis ᵥ* remains a b c sᶜ missing Y = 0
  entire : sites = sᶜ
  unchanged : labels = b

theorem Nine.reflect (h : Nine a b c s P Q)
    (hu : u ≠ 0) (hx₁ : X ∈ rectangle Q (normal P)) (hx' : X ∉ perp (hull c s))
    (hr : finrank F₃ (remains a b c sᶜ X).range ≤ 2)
    (hc₁ : ∀ Y, u ᵥ* remains a b c sᶜ X Y = 0) : Nonempty (Reflect I) := by
  obtain ⟨A,hA,hR,hw⟩ := h.atom
  rcases square_vertex h.cols h.plane h.sub h.triple hA hR with
    hf|⟨p,x,q',y',rfl,hq',hx,hy',hpq,hxy,hc⟩
  · obtain ⟨_,_,_,_,ht⟩ := hf
    exact (h.no_triangle ht).elim
  obtain ⟨r,t,hpr,hqr,hpt,hqt⟩ := dual_two hpq
  obtain ⟨u,v,hxu,hyu,hxv,hyv⟩ := dual_two hxy
  rw [dotProduct_comm] at hpr hqr hpt hqt

  refine ⟨⟨⟨a,b,c,s,P,Q,p,q',x,y',r,t,u,v,
    hxy,hq',hx,hy',hpr,hqr,hpt,hqt,hxu,hxv,hyu,hyv,hc,
    ⟨h.formula.cycle.cycle,h.count,hR,hw⟩,sᶜ,b,h.formula,h.nine,?_,
    fun i _ => rfl,h.interior,fun _ => h.square_complete,hc.two_vanish (fun _ hi => h.cut_pair hi)⟩,X,_,hu,hx₁,hx',hr,hc₁,rfl,rfl⟩⟩
  exact fun i hi hs => hi (mem_perp_hull.mp hc.inside.1 i hs)

end

open SquareSection

variable {I : Type} [Fintype I] {a b c : I → M F₃} {X Y Z D E F : M F₃}
    {S T H G : Family F₃} {P Q L R : Lines F₃} {p q r x y z u v w : V F₃}
    {s t d e f : Set I} {i j k l : I}

namespace Reflect

variable (h : Reflect I)

theorem rank : finrank F₃ (h.err h.missing).range ≤ 2 := by
  have he : (h.err h.missing).range ≤ (h.M₀ h.missing).range.map h.wrap := by
    rintro _ ⟨z,rfl⟩
    exact ⟨_,LinearMap.mem_range_self _ (h.feed z),rfl⟩
  rw [M₀,b',h.entire,h.unchanged] at he
  exact (finrank_mono he).trans ((Submodule.finrank_map_le _ _).trans h.small)

theorem off (z : PairV) (v : V F₃) :
    h.axis ⬝ᵥ (h.M₀ h.missing (h.feed z) *ᵥ v) = 0 := by
  rw [dotProduct_mulVec,M₀,b',h.entire,h.unchanged,h.contract,zero_dotProduct]

def skewCase : SkewNine I where
  S := h.S
  e := h.e
  index := h.index
  d := h.d
  D := h.D
  T := h.err h.missing
  s := h.skew h.missing
  q := h.axis
  size := h.atom.weight
  nz := h.nonzero
  scalar := fun he => h.outer (h.skew_of_square h.square he)
  small := h.rank
  left z := h.off z h.u
  right z := h.off z h.v
  coord _ hi _ hj := h.index_e hi hj
  expr := h.basis.expr
  eigen := h.D_e
  pull _ hi := h.index_D hi
  skew := h.skew_err _
  cross _ hi _ hj := h.err_cross _ hi hj

include h in
theorem impossible : False := h.skewCase.impossible

end Reflect

theorem Board.no_contraction (h : Board I) (hc : h.Contraction r q X) : False := by
  have hh : Nine h.a h.b h.c h.s h.P (normal (F₃ ∙ r)) :=
    ⟨h.rim,normal_two hc.sq.nz,hc.sq.cols⟩
  obtain ⟨f⟩ := hh.reflect hc.nz hc.inside hc.outside hc.small hc.zero
  exact f.impossible

theorem Board.no_square (h : Board I) (hs : h.Square r) : False := by
  obtain ⟨d,_,_,_,hc⟩ := h.contraction_of_square hs
  exact d.no_contraction hc

theorem Board.wide_case (h : Board I) : h.wide := by
  refine h.alternatives.resolve_right ?_
  rintro ⟨_,hs⟩
  exact h.no_square hs

theorem Board.dependent (h : Board I) : ¬ h.directAll := by
  intro hd
  obtain ⟨_,hs⟩ := h.direct_square hd
  exact h.no_square hs

theorem Board.has_plane (h : Board I) : ∃ q, h.Separated q :=
  h.separated h.dependent h.shared_all

end

end Lemmata.MatmulRank23.Ternary.Cp
