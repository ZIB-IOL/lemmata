module

public import Lemmata.RiemannianMinMax.SionStatement

public section

namespace Lemmata.RiemannianMinMax.Proof

open Lemmata.Riemannian Set
open scoped RealInnerProductSpace

variable {M N : Type*} [MetricSpace M] {T : M → Type*} [∀ x, NormedAddCommGroup (T x)]
  [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T]
  [MetricSpace N] {S : N → Type*} [∀ y, NormedAddCommGroup (S y)]
  [∀ y, InnerProductSpace ℝ (S y)] [GeodesicSpace N S]

private theorem preconnected_of_geodesicallyConvex {X : Set M} (hX : GConvexSet X) : IsPreconnected X := by
  refine isPreconnected_iff_subset_of_disjoint_closed.mpr fun U V hU hV hcover hsep => ?_
  by_contra! h
  obtain ⟨a, ha, haU⟩ := not_subset.mp h.1
  obtain ⟨b, hb, hbV⟩ := not_subset.mp h.2
  let P := geodesic a b '' Icc (0 : ℝ) 1
  have hP : IsPreconnected P := isPreconnected_Icc.image _ (continuousOn_geodesic a b)
  have hPX : P ⊆ X := by
    rintro _ ⟨t, ht, rfl⟩
    exact hX a ha b hb t ht
  have haP : a ∈ P := ⟨0, by norm_num, geodesic_zero _ _⟩
  have hbP : b ∈ P := ⟨1, by norm_num, geodesic_one _ _⟩
  have hsep' : P ∩ (U ∩ V) = ∅ := by
    apply eq_empty_of_subset_empty
    rw [← hsep]
    exact inter_subset_inter_left _ hPX
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp hP _ _ hU hV (hPX.trans hcover) hsep' with hu | hv
  · exact haU (hu haP)
  · exact hbV (hv hbP)

variable {X : Set M} {Y : Set N} {f : M → N → ℝ}

private def slice (X : Set M) (f : M → N → ℝ) (b : ℝ) (y : N) : Set X :=
  {x | f x y ≤ b}

omit [MetricSpace M] [MetricSpace N] in
private theorem slice_image (b : ℝ) (y : N) :
    Subtype.val '' slice X f b y = X ∩ (fun x => f x y) ⁻¹' Iic b := by
  ext a
  exact ⟨fun ⟨⟨_, hx⟩, h, ha⟩ => ha ▸ ⟨hx, h⟩, fun h => ⟨⟨a, h.1⟩, h.2, rfl⟩⟩

omit [MetricSpace N] in
private theorem slice_closed {y : N} (h : LowerSemicontinuousOn (fun x => f x y) X) (b : ℝ) :
    IsClosed (slice X f b y) := by
  obtain ⟨W, hW, he⟩ := lowerSemicontinuousOn_iff_preimage_Iic.mp h b
  convert hW.preimage (continuous_subtype_val : Continuous ((↑) : X → M)) using 1
  ext x
  have hh := Set.ext_iff.mp he (x : M)
  simpa only [slice, mem_ofPred_eq, mem_preimage, mem_inter_iff, mem_Iic, x.2, true_and] using hh

/-- The two-slice separation. There is slack between the two levels even if the infima
are not attained. The entire `b`-sublevel must lie in one endpoint sublevel. -/
private theorem separate_pair (hY : GConvexSet Y)
    (hl : ∀ y ∈ Y, LowerSemicontinuousOn (fun x => f x y) X)
    (hq : ∀ y ∈ Y, GeodesicallyQuasiconvexOn X (fun x => f x y))
    (hu : ∀ x ∈ X, UpperSemicontinuousOn (f x) Y)
    (hc : ∀ x ∈ X, GeodesicallyQuasiconcaveOn Y (f x))
    {a b : ℝ} (hab : a < b) {y₁ y₂ : N} (hy₁ : y₁ ∈ Y) (hy₂ : y₂ ∈ Y)
    (h : ∀ x ∈ X, b < max (f x y₁) (f x y₂)) : ∃ y ∈ Y, ∀ x ∈ X, a < f x y := by
  by_contra! hsmall
  let γ (t : Icc (0 : ℝ) 1) : Y := ⟨geodesic y₁ y₂ t, hY y₁ hy₁ y₂ hy₂ t t.2⟩
  have hγ : Continuous γ :=
    (continuousOn_iff_continuous_domRestrict.mp (continuousOn_geodesic y₁ y₂)).subtype_mk _
  let U := slice X f b y₁
  let V := slice X f b y₂
  have hUV : Disjoint U V := by
    refine disjoint_left.mpr fun x hx₁ hx₂ => ?_
    exact (h x x.2).not_ge (max_le hx₁ hx₂)
  have hside (t : Icc (0 : ℝ) 1) : slice X f b (γ t) ⊆ U ∨ slice X f b (γ t) ⊆ V := by
    have hp : IsPreconnected (slice X f b (γ t)) := by
      apply Topology.IsInducing.subtypeVal.isPreconnected_image.mp
      rw [slice_image]
      exact preconnected_of_geodesicallyConvex (hq _ (γ t).2 b)
    apply isPreconnected_iff_subset_of_disjoint_closed.mp hp _ _ (slice_closed (hl _ hy₁) b)
      (slice_closed (hl _ hy₂) b) _ (by rw [hUV.inter_eq, inter_empty])
    intro x hx
    have he := hc x x.2 (min (f x y₁) (f x y₂)) y₁ ⟨hy₁, min_le_left _ _⟩
      y₂ ⟨hy₂, min_le_right _ _⟩ t t.2
    exact min_le_iff.mp ((show min (f x y₁) (f x y₂) ≤ f x (γ t) from he.2).trans hx)
  let J (W : Set X) : Set (Icc (0 : ℝ) 1) := {t | ∃ x ∈ W, f x (γ t) < b}
  have hJ (W : Set X) : IsOpen (J W) := by
    have he : J W = ⋃ x : W, {t | f x.val (γ t) < b} := by ext t; simp [J]
    rw [he]
    refine isOpen_iUnion fun x => ?_
    exact ((upperSemicontinuousOn_iff_restrict.mpr (hu x.val x.val.2)).comp hγ).isOpen_preimage b
  have hJdis : Disjoint (J U) (J V) := by
    refine disjoint_left.mpr fun t ⟨x, hx, ht⟩ ⟨z, hz, ht'⟩ => ?_
    rcases hside t with hl | hr
    · exact disjoint_left.mp hUV (hl ht'.le) hz
    · exact disjoint_left.mp hUV hx (hr ht.le)
  have hcover : (univ : Set (Icc (0 : ℝ) 1)) ⊆ J U ∪ J V := by
    intro t _
    obtain ⟨x, hx, hle⟩ := hsmall _ (γ t).2
    have ht := hle.trans_lt hab
    exact (hside t).imp (fun hs => ⟨⟨x, hx⟩, hs ht.le, ht⟩) (fun hs => ⟨⟨x, hx⟩, hs ht.le, ht⟩)
  have ha : (⟨0, by norm_num⟩ : Icc (0 : ℝ) 1) ∈ J U := by
    obtain ⟨x, hx, hle⟩ := hsmall _ hy₁
    refine ⟨⟨x, hx⟩, hle.trans hab.le, ?_⟩
    simpa [γ, geodesic_zero] using hle.trans_lt hab
  have hb : (⟨1, by norm_num⟩ : Icc (0 : ℝ) 1) ∈ J V := by
    obtain ⟨x, hx, hle⟩ := hsmall _ hy₂
    refine ⟨⟨x, hx⟩, hle.trans hab.le, ?_⟩
    simpa [γ, geodesic_one] using hle.trans_lt hab
  have hp : IsPreconnected (univ : Set (Icc (0 : ℝ) 1)) := by
    apply Topology.IsInducing.subtypeVal.isPreconnected_image.mp
    rw [image_univ, Subtype.range_coe]
    exact isPreconnected_Icc
  rcases hp.subset_or_subset (hJ U) (hJ V) hJdis hcover with h₁ | h₂
  · exact disjoint_left.mp hJdis (h₁ (mem_univ _)) hb
  · exact disjoint_left.mp hJdis ha (h₂ (mem_univ _))

/-- **Lemma 19 with uniform slack.** A finite strict cover at a higher level supplies a
single slice separating the feasible set at the lower level, without attainment or compactness. -/
theorem finite_slice_separation_aux (hY : GConvexSet Y) (hne : Y.Nonempty)
    (hl : ∀ y ∈ Y, LowerSemicontinuousOn (fun x => f x y) X)
    (hq : ∀ y ∈ Y, GeodesicallyQuasiconvexOn X (fun x => f x y))
    (hu : ∀ x ∈ X, UpperSemicontinuousOn (f x) Y)
    (hc : ∀ x ∈ X, GeodesicallyQuasiconcaveOn Y (f x))
    {a b : ℝ} (hab : a < b) (s : Finset N) (hs : ∀ y ∈ s, y ∈ Y)
    (h : ∀ x ∈ X, ∃ y ∈ s, b < f x y) : ∃ y ∈ Y, ∀ x ∈ X, a < f x y := by
  classical
  induction s using Finset.induction_on generalizing X a with
  | empty =>
    obtain ⟨y, hy⟩ := hne
    exact ⟨y, hy, fun x hx => by simpa using h x hx⟩
  | @insert y s _ ih =>
    have hy := hs y (Finset.mem_insert_self _ _)
    obtain ⟨m, ham, hmb⟩ := exists_between hab
    let X' := X ∩ (fun x => f x y) ⁻¹' Iic m
    have hm (x : M) (hx : x ∈ X') : ∃ v ∈ s, b < f x v := by
      obtain ⟨v, hv, hl'⟩ := h x hx.1
      rw [Finset.mem_insert] at hv
      rcases hv with rfl | hv
      · exact False.elim (hl'.not_ge ((show f x v ≤ m from hx.2).trans hmb.le))
      · exact ⟨v, hv, hl'⟩
    have hq' (v : N) (hv : v ∈ Y) : GeodesicallyQuasiconvexOn X' (fun x => f x v) := by
      intro r
      rw [show X' ∩ (fun x => f x v) ⁻¹' Iic r =
        (X ∩ (fun x => f x y) ⁻¹' Iic m) ∩ (X ∩ (fun x => f x v) ⁻¹' Iic r) by ext; simp [X', and_assoc, and_left_comm]]
      exact (hq y hy m).inter (hq v hv r)
    obtain ⟨v, hv, hsep⟩ := ih (X := X') (fun v hv => (hl v hv).mono inter_subset_left) hq'
      (fun x hx => hu x hx.1) (fun x hx => hc x hx.1) hmb (fun z hz => hs z (Finset.mem_insert_of_mem hz)) hm
    refine separate_pair hY hl hq hu hc ham hy hv fun x hx => lt_max_iff.mpr ?_
    by_cases hxy : m < f x y
    · exact Or.inl hxy
    · exact Or.inr (hsep x ⟨hx, le_of_not_gt hxy⟩)

omit [MetricSpace N] in
private theorem slice_compact {y : N} {b : ℝ} (h : IsCompact (X ∩ (fun x => f x y) ⁻¹' Iic b)) :
    IsCompact (slice X f b y) :=
  Topology.IsInducing.subtypeVal.isCompact_iff.mpr (by rwa [slice_image])

/-- Compress an open cover to finitely many slices using the compact anchor sublevel. -/
private theorem separate_of_compact_anchor (hY : GConvexSet Y)
    (hl : ∀ y ∈ Y, LowerSemicontinuousOn (fun x => f x y) X)
    (hq : ∀ y ∈ Y, GeodesicallyQuasiconvexOn X (fun x => f x y))
    (hu : ∀ x ∈ X, UpperSemicontinuousOn (f x) Y)
    (hc : ∀ x ∈ X, GeodesicallyQuasiconcaveOn Y (f x))
    {a b : ℝ} (hab : a < b) {y₀ : N} (hy₀ : y₀ ∈ Y)
    (hK : IsCompact (X ∩ (fun x => f x y₀) ⁻¹' Iic b))
    (h : ∀ x ∈ X, ∃ y ∈ Y, b < f x y) : ∃ y ∈ Y, ∀ x ∈ X, a < f x y := by
  classical
  let A (y : Y) := slice X f b y
  have hd : Disjoint (slice X f b y₀) (⋂ y : Y, A y) := by
    refine disjoint_left.mpr fun x _ hx => ?_
    obtain ⟨y, hy, hxy⟩ := h x x.2
    exact hxy.not_ge (mem_iInter.mp hx ⟨y, hy⟩)
  obtain ⟨s, hs⟩ := (slice_compact hK).elim_finite_subfamily_closed A (fun y => slice_closed (hl _ y.2) b) hd
  let F := insert y₀ (s.image Subtype.val)
  have hFY (y : N) (hy : y ∈ F) : y ∈ Y := by
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact hy₀
    · obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hy
      exact v.2
  refine finite_slice_separation_aux hY ⟨y₀, hy₀⟩ hl hq hu hc hab F hFY fun x hx => ?_
  by_cases hxy : b < f x y₀
  · exact ⟨y₀, Finset.mem_insert_self _ _, hxy⟩
  have hx₀ : (⟨x, hx⟩ : X) ∈ slice X f b y₀ := le_of_not_gt hxy
  have hnot := disjoint_left.mp hs hx₀
  simp only [mem_iInter, not_forall] at hnot
  obtain ⟨y, hy, hh⟩ := hnot
  exact ⟨y, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hy), lt_of_not_ge hh⟩

omit [MetricSpace M] [MetricSpace N] in
private def upperCertificates (X : Set M) (Y : Set N) (f : M → N → ℝ) : Set ℝ :=
  {b | ∃ x ∈ X, ∀ y ∈ Y, f x y ≤ b}

omit [MetricSpace N] in
/-- Compactness of one family of anchor sublevels gives attainment of the least upper
certificate. This construction never takes a real supremum of an unbounded slice. -/
private theorem least_upper_certificate
    (hl : ∀ y ∈ Y, LowerSemicontinuousOn (fun x => f x y) X) {y₀ : N} (hy₀ : y₀ ∈ Y)
    (hK : ∀ b : ℝ, IsCompact (X ∩ (fun x => f x y₀) ⁻¹' Iic b))
    (hne : (upperCertificates X Y f).Nonempty) : ∃ b, IsLeast (upperCertificates X Y f) b := by
  let U := upperCertificates X Y f
  have hbdd : BddBelow U := by
    obtain ⟨_, x₀, hx₀, _⟩ := hne
    let b₀ := f x₀ y₀
    let Z := X ∩ (fun x => f x y₀) ⁻¹' Iic b₀
    have hneZ : Z.Nonempty := ⟨x₀, hx₀, le_rfl⟩
    obtain ⟨a, ha, hmin⟩ := ((hl _ hy₀).mono inter_subset_left).exists_isMinOn hneZ (hK b₀)
    refine ⟨f a y₀, fun b ⟨x, hx, h⟩ => le_trans ?_ (h y₀ hy₀)⟩
    by_cases hxy : f x y₀ ≤ b₀
    · exact hmin (show x ∈ X ∩ (fun x => f x y₀) ⁻¹' Iic b₀ from ⟨hx, hxy⟩)
    · exact ha.2.trans (le_of_not_ge hxy)
  let c := sInf U
  let I := Ioi c
  have : Nonempty I := ⟨⟨c + 1, lt_add_one c⟩⟩
  let K (b : I) := ⋂ y : Y, slice X f b y
  have hcl (b : I) : IsClosed (K b) := isClosed_iInter fun y => slice_closed (hl _ y.2) b
  have hcomp (b : I) : IsCompact (K b) :=
    (slice_compact (hK b)).of_isClosed_subset (hcl b) (iInter_subset (fun y : Y => slice X f b y) ⟨y₀, hy₀⟩)
  have hdir : Directed (· ⊇ ·) K := by
    intro a b
    refine ⟨⟨min a.val b.val, lt_min a.2 b.2⟩, ?_, ?_⟩ <;> intro x hx <;>
      apply mem_iInter.mpr <;> intro y
    · have hxy : f x y ≤ min a.val b.val := mem_iInter.mp hx y
      exact hxy.trans (min_le_left _ _)
    · have hxy : f x y ≤ min a.val b.val := mem_iInter.mp hx y
      exact hxy.trans (min_le_right _ _)
  have hneK (b : I) : (K b).Nonempty := by
    obtain ⟨a, ⟨x, hx, h⟩, hab⟩ := exists_lt_of_csInf_lt hne b.2
    exact ⟨⟨x, hx⟩, mem_iInter.mpr fun y => (h y y.2).trans hab.le⟩
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed K hdir hneK hcomp hcl
  refine ⟨c, ⟨x, x.2, fun y hy => ?_⟩, fun _ hb => csInf_le hbdd hb⟩
  by_contra! hxy
  obtain ⟨b, hb, hby⟩ := exists_between hxy
  exact hby.not_ge (mem_iInter.mp (mem_iInter.mp hx (⟨b, hb⟩ : I)) (⟨y, hy⟩ : Y))

/-- **Theorem 3.** Generalized geodesic Sion theorem under compact anchor levels. -/
theorem geodesic_sion_aux (hY : GConvexSet Y)
    (hl : ∀ y ∈ Y, LowerSemicontinuousOn (fun x => f x y) X)
    (hq : ∀ y ∈ Y, GeodesicallyQuasiconvexOn X (fun x => f x y))
    (hu : ∀ x ∈ X, UpperSemicontinuousOn (f x) Y)
    (hc : ∀ x ∈ X, GeodesicallyQuasiconcaveOn Y (f x))
    {x₀ : M} (hx₀ : x₀ ∈ X) {y₀ : N} (hy₀ : y₀ ∈ Y)
    (hL : ∀ b : ℝ, IsCompact (X ∩ (fun x => f x y₀) ⁻¹' Iic b))
    (hU : ∀ b : ℝ, IsCompact (Y ∩ f x₀ ⁻¹' Ici b)) : ∃ x y, IsSaddlePointOn X Y f x y := by
  let f' (y : N) (x : M) := -f x y
  have hU' (b : ℝ) : IsCompact (Y ∩ (fun y => f' y x₀) ⁻¹' Iic b) := by
    convert hU (-b) using 1
    ext y
    simp [f', neg_le]
  have hu' (x : M) (hx : x ∈ X) : LowerSemicontinuousOn (fun y => f' y x) Y := (hu x hx).neg
  have hne : (upperCertificates X Y f).Nonempty := by
    let b₀ := f x₀ y₀
    have hn : (Y ∩ f x₀ ⁻¹' Ici b₀).Nonempty := ⟨y₀, hy₀, le_rfl⟩
    obtain ⟨b, hb, hmax⟩ := ((hu _ hx₀).mono inter_subset_left).exists_isMaxOn hn (hU b₀)
    refine ⟨f x₀ b, x₀, hx₀, fun y hy => ?_⟩
    by_cases hby : b₀ ≤ f x₀ y
    · exact hmax (show y ∈ Y ∩ f x₀ ⁻¹' Ici b₀ from ⟨hy, hby⟩)
    · exact (le_of_not_ge hby).trans hb.2
  have hne' : (upperCertificates Y X f').Nonempty := by
    let b₀ := f x₀ y₀
    have hn : (X ∩ (fun x => f x y₀) ⁻¹' Iic b₀).Nonempty := ⟨x₀, hx₀, le_rfl⟩
    obtain ⟨a, ha, hmin⟩ := ((hl _ hy₀).mono inter_subset_left).exists_isMinOn hn (hL b₀)
    refine ⟨-f a y₀, y₀, hy₀, fun x hx => neg_le_neg ?_⟩
    by_cases hax : f x y₀ ≤ b₀
    · exact hmin (show x ∈ X ∩ (fun x => f x y₀) ⁻¹' Iic b₀ from ⟨hx, hax⟩)
    · exact ha.2.trans (le_of_not_ge hax)
  obtain ⟨a, ⟨x, hx, hxa⟩, hamin⟩ := least_upper_certificate hl hy₀ hL hne
  obtain ⟨b, ⟨y, hy, hyb⟩, hbmin⟩ := least_upper_certificate hu' hx₀ hU' hne'
  have hba : -b ≤ a := (neg_le.mp (hyb x hx)).trans (hxa y hy)
  have hab : a ≤ -b := by
    by_contra! hlt
    obtain ⟨r, hr, hra⟩ := exists_between hlt
    have hcover (x : M) (hx : x ∈ X) : ∃ y ∈ Y, r < f x y := by
      by_contra! hr'
      exact hra.not_ge (hamin (show r ∈ upperCertificates X Y f from ⟨x, hx, hr'⟩))
    obtain ⟨s, hs₁, hs₂⟩ := exists_between hr
    obtain ⟨y', hy', hy's⟩ := separate_of_compact_anchor hY hl hq hu hc hs₂ hy₀ (hL r) hcover
    have hb' : b ≤ -s := hbmin (show -s ∈ upperCertificates Y X f' from ⟨y', hy', fun x hx => neg_le_neg (hy's x hx).le⟩)
    exact hs₁.not_ge (le_neg.mp hb')
  have hv : f x y = a := le_antisymm (hxa _ hy) (hab.trans (neg_le.mp (hyb x hx)))
  exact ⟨x, y, hx, hy, fun z hz => hv.trans_le (hab.trans (neg_le.mp (hyb z hz))),
    fun z hz => (hxa z hz).trans_eq hv.symm⟩

omit [MetricSpace M] [MetricSpace N] in
/-- The order-theoretic equality uses extended values away from the optimizing slices. -/
theorem saddle_ereal_values_aux {x : M} {y : N} (h : IsSaddlePointOn X Y f x y) :
    (⨅ a : X, ⨆ b : Y, (f a b : EReal)) = (f x y : EReal) ∧
      (⨆ b : Y, ⨅ a : X, (f a b : EReal)) = (f x y : EReal) := by
  obtain ⟨hx, hy, hx', hy'⟩ := h
  let a₀ : X := ⟨x, hx⟩
  let b₀ : Y := ⟨y, hy⟩
  constructor <;> apply le_antisymm
  · exact (iInf_le _ a₀).trans (iSup_le fun b => EReal.coe_le_coe_iff.mpr (hy' b b.2))
  · exact le_iInf fun a : X => (EReal.coe_le_coe_iff.mpr (hx' a a.2)).trans
      (le_iSup (fun b : Y => (f a b : EReal)) b₀)
  · exact iSup_le fun b => (iInf_le _ a₀).trans (EReal.coe_le_coe_iff.mpr (hy' b b.2))
  · have hm : (f x y : EReal) ≤ ⨅ a : X, (f a b₀ : EReal) :=
      le_iInf fun a => EReal.coe_le_coe_iff.mpr (hx' a a.2)
    exact hm.trans (le_iSup (fun b : Y => ⨅ a : X, (f a b : EReal)) b₀)

/-- A convex function has convex feasible sublevel sets. -/
theorem quasi_of_geodesicallyConvex_aux {g : M → ℝ} (hX : GConvexSet X)
    (hg : GeodesicallyConvexOn X g) : GeodesicallyQuasiconvexOn X g := by
  intro b x hx y hy t ht
  refine ⟨hX x hx.1 y hy.1 t ht, (hg x hx.1 y hy.1 t ht).trans ?_⟩
  have h₁ := mul_le_mul_of_nonneg_left (show g x ≤ b from hx.2) (sub_nonneg.mpr ht.2)
  have h₂ := mul_le_mul_of_nonneg_left (show g y ≤ b from hy.2) ht.1
  linarith only [h₁, h₂]

omit [MetricSpace N] in
theorem compact_sublevel_of_strong_support_aux [ProperSpace M] {g : M → ℝ} {μ : ℝ} (hμ : 0 < μ)
    (hX : IsClosed X) (hl : LowerSemicontinuousOn g X) {a : M} {v : T a}
    (h : IsSubgradientOn X g μ a v) (b : ℝ) : IsCompact (X ∩ g ⁻¹' Iic b) := by
  let B := max (b - g a + ‖v‖ ^ 2 / μ) 0
  let R := Real.sqrt (4 * B / μ)
  have hR : 0 ≤ 4 * B / μ := by dsimp only [B]; positivity
  have hball : X ∩ g ⁻¹' Iic b ⊆ Metric.closedBall a R := by
    intro x hx
    have hlb := h x hx.1
    have hxb : g x ≤ b := hx.2
    have hi₀ := neg_abs_le ⟪v, logMap a x⟫
    have hi₁ := abs_real_inner_le_norm v (logMap a x)
    rw [norm_logMap] at hi₁
    have hd := le_max_left (b - g a + ‖v‖ ^ 2 / μ) 0
    have h₁ : μ * dist a x ^ 2 / 4 ≤ b - g a + ‖v‖ ^ 2 / μ := by
      have he : μ * (‖v‖ ^ 2 / μ) = ‖v‖ ^ 2 := by field_simp
      apply le_of_mul_le_mul_left _ hμ
      have hh := mul_le_mul_of_nonneg_left (show - (‖v‖ * dist a x) ≤ ⟪v, logMap a x⟫ by linarith only [hi₀, hi₁]) hμ.le
      have hh' := mul_le_mul_of_nonneg_left (show g a + ⟪v, logMap a x⟫ + μ / 2 * dist a x ^ 2 ≤ b from hlb.trans hxb) hμ.le
      nlinarith only [he, hh, hh', sq_nonneg (μ * dist a x / 2 - ‖v‖)]
    rw [Metric.mem_closedBall, dist_comm x a]
    apply (Real.le_sqrt dist_nonneg hR).mpr
    rw [le_div_iff₀ hμ]
    nlinarith only [h₁, hd]
  obtain ⟨C, hC, h⟩ := lowerSemicontinuousOn_iff_preimage_Iic.mp hl b
  exact (isCompact_closedBall a R).of_isClosed_subset (h ▸ hX.inter hC) hball

/-- **Corollary 4.** Each domain may be compact, or closed with strongly convex anchor
support in the corresponding proper space. Only the supported slices need positive moduli. -/
theorem geodesic_sion_convex_concave_aux (hX : GConvexSet X) (hY : GConvexSet Y) (hf : ConvexConcaveOn X Y f)
    (hl : ∀ y ∈ Y, LowerSemicontinuousOn (fun x => f x y) X)
    (hu : ∀ x ∈ X, UpperSemicontinuousOn (f x) Y)
    {x₀ : M} (hx₀ : x₀ ∈ X) {y₀ : N} (hy₀ : y₀ ∈ Y)
    (h₁ : IsCompact X ∨ ProperSpace M ∧ IsClosed X ∧
      ∃ μ > 0, ∃ v : T x₀, IsSubgradientOn X (fun x => f x y₀) μ x₀ v)
    (h₂ : IsCompact Y ∨ ProperSpace N ∧ IsClosed Y ∧
      ∃ μ > 0, ∃ v : S y₀, IsSubgradientOn Y (fun y => -f x₀ y) μ y₀ v) :
    ∃ x y, IsSaddlePointOn X Y f x y := by
  have hc : ∀ x ∈ X, GeodesicallyQuasiconcaveOn Y (f x) := by
    intro x hx b
    have he : Y ∩ f x ⁻¹' Ici b = Y ∩ (fun y => -f x y) ⁻¹' Iic (-b) := by ext; simp
    rw [he]
    exact quasi_of_geodesicallyConvex_aux hY (hf.2 x hx) (-b)
  refine geodesic_sion_aux hY hl (fun y hy => quasi_of_geodesicallyConvex_aux hX (hf.1 y hy)) hu hc hx₀ hy₀ ?_ ?_
  · intro b
    rcases h₁ with hk | ⟨hproper, hcl, μ, hμ, v, hv⟩
    · exact (hl y₀ hy₀).isCompact_inter_preimage_Iic hk b
    · exact compact_sublevel_of_strong_support_aux hμ hcl (hl y₀ hy₀) hv b
  · intro b
    rcases h₂ with hk | ⟨hproper, hcl, μ, hμ, v, hv⟩
    · exact (hu x₀ hx₀).isCompact_inter_preimage_Ici hk b
    · have he : Y ∩ f x₀ ⁻¹' Ici b = Y ∩ (fun y => -f x₀ y) ⁻¹' Iic (-b) := by
        ext; simp
      rw [he]
      exact compact_sublevel_of_strong_support_aux hμ hcl (hu x₀ hx₀).neg hv (-b)

end Lemmata.RiemannianMinMax.Proof
