module

public import Lemmata.ThreeSpaceColorBounds.SphereReduction
public import Lemmata.ThreeSpaceNine.ContractionFill
public import Lemmata.ThreeSpaceNine.FillPatches
public import Lemmata.ThreeSpaceNine.ExceptionalComponents
public import Lemmata.ThreeSpaceNine.ComponentCover
public import Lemmata.ThreeSpaceNine.AmbientExclusion

/-!
# Persistent faces for arbitrary palette sizes

The patch filling and cube-crossing proof generalize Nico Pelleriti's
ThresholdMap, FillPatches and PersistentObstruction at the pinned revision.
Only the upper bound on the size of persistent faces is required.
-/
public section
namespace Lemmata.ThreeSpaceColorBounds.Persistence
open Lemmata Lemmata.ThreeSpaceColoring Lemmata.ThreeSpaceNine
open Lemmata.ThreeSpaceColorBounds.SphereReduction Metric Filter Set MeasureTheory Asymptotics
open scoped Topology Classical

/-- Normalize the excesses of the ball densities above a common threshold. -/
noncomputable def densityThreshold {k : ℕ} (C : ColorClasses k) {r : ℝ} (hr : 0 < r) {α : ℝ}
    (hα : k*α < 1) : C(Space, Fin k → ℝ) :=
  simplexThreshold (k := k) (fun i => ⟨_,continuous_ballDensity (C.carrier i) hr⟩)
    (fun x => C.sum_ballDensity x hr) hα

theorem densityThreshold_properties {k : ℕ} (C : ColorClasses k) {r α : ℝ} (hr : 0 < r) (hα : k*α < 1)
    (x : Space) : (∀ i, 0 ≤ densityThreshold C hr hα x i) ∧ (∑ i, densityThreshold C hr hα x i) = 1 ∧
      ∀ i, 0 < densityThreshold C hr hα x i ↔ α < ballDensity (C.carrier i) r x :=
  simplexThreshold_properties (k := k) (fun i => ⟨_,continuous_ballDensity (C.carrier i) hr⟩)
    (fun y => C.sum_ballDensity y hr) hα x

/-- Modify the threshold map inside a finite family of disjoint balls. -/
theorem fill_threshold_patches {k : ℕ} (C : ColorClasses k) {K : Set Space} (P : Finset Space)
    (R : Space → ℝ) (hcover : K ⊆ ⋃ a ∈ P, ball a (R a/8))
    (M : Set (Fin k → ℝ)) (hsubM : ∀ a ∈ P, faceSpace (fun s => PersistentAt C s a) ⊆ M)
    (hfill : ∀ a ∈ P, FillsIntoSpatialBalls (faceSpace (fun s => PersistentAt C s a)) M)
    {r α : ℝ} (hr : 0 < r) (hα : k*α < 1)
    (T : Finset (Space × ℝ)) (hpos : ∀ b ∈ T, 0 < b.2)
    (hdis : (↑T : Set (Space × ℝ)).PairwiseDisjoint (fun b => closedBall b.1 b.2))
    (hrad : ∀ a ∈ P, (∑ b ∈ T, b.2) ≤ R a/8)
    (hbad : ∀ a ∈ P, ∀ s, ¬ PersistentAt C s a →
      {x ∈ closedBall a (R a/2) | ∀ i ∈ s, α ≤ ballDensity (C.carrier i) r x}
        ⊆ ⋃ b ∈ T, ball b.1 b.2) :
    ∃ F : C(Space, Fin k → ℝ), (∀ x ∈ K, F x ∈ M) ∧
      ∀ x, (∀ b ∈ T, x ∉ ball b.1 b.2) → F x = densityThreshold C hr hα x := by
  classical
  let q := densityThreshold C hr hα
  have good (x a : Space) (ha : a ∈ P) (hx : x ∈ closedBall a (R a/2))
      (ho : ∀ b ∈ T, x ∉ ball b.1 b.2) : q x ∈ faceSpace (fun s => PersistentAt C s a) := by
    have hq := densityThreshold_properties C hr hα x
    refine ⟨hq.1, hq.2.1, ?_⟩
    by_contra hn
    have h := hbad a ha _ hn (show x ∈ {y ∈ closedBall a (R a/2) |
      ∀ i ∈ positiveLabels (q x), α ≤ ballDensity (C.carrier i) r y} from
      ⟨hx, fun i hi => ((hq.2.2 i).mp (Finset.mem_filter.mp hi).2).le⟩)
    obtain ⟨b, hb, hxb⟩ := mem_iUnion₂.mp h
    exact ho b hb hxb
  exact fill_buffered_patches P R hcover _ M q T hpos hdis hrad hsubM good
    (fun a ha b hb => (hfill a ha).extend_coordinates (hpos b hb) q)

/-- The nonextension theorem for any finite palette with persistent faces of size at most three. -/
theorem obstruction_of_rank_three {k : ℕ} (C : ColorClasses k)
    (rank : ∀ {a s}, PersistentAt C s a → s.card ≤ 3) :
    ∃ a : Space, ¬ FillsIntoSpatialBalls (faceSpace (fun s => PersistentAt C s a))
      (faceSpace (fun s => s.card ≤ 3)) := by
  classical
  by_contra! hfill
  let : CompactSpace (@Cubical.unit_cube 3) :=
    isCompact_iff_compactSpace.mp (isCompact_Icc : IsCompact (Icc (0 : Fin 3 → ℝ) 1))
  let embed (u : @Cubical.unit_cube 3) : Space := WithLp.toLp 2 (fun j => 5 * u.val j)
  have hec : Continuous embed := by
    apply (PiLp.continuous_toLp 2 _).comp
    exact continuous_pi fun j => continuous_const.mul ((continuous_apply j).comp continuous_subtype_val)
  let K := range embed
  have hK : IsCompact K := isCompact_range hec
  obtain ⟨P, R, hR, hcover, hsmall⟩ := finite_witness_patches C hK
  have hpatch (a : P) : ∀ᶠ t : ℝ in 𝓝[>] 0, t < R a.val/8 :=
    nhdsWithin_le_nhds (gt_mem_nhds (div_pos (hR _) (by norm_num)))
  have hpositive : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨τ, hτP, hτ, hτsmall⟩ := ((eventually_all.mpr hpatch).and
    (hpositive.and (nhdsWithin_le_nhds
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/2))))).exists
  change 0 < τ at hτ
  let ε (n : ℕ) := τ * (1/2 : ℝ)^n
  have hε (n) : 0 < ε n := mul_pos hτ (by positivity)
  have hετ (n) : ε n ≤ τ := mul_le_of_le_one_right hτ.le (pow_le_one₀ (by norm_num) (by norm_num))
  let α : ℝ := 1/((k : ℝ)+1)
  have hα : 0 < α := by dsimp [α]; positivity
  have hαk : k*α < 1 := by
    rw [show (k : ℝ)*α = (k : ℝ)/((k : ℝ)+1) by simp [α, div_eq_mul_inv],
      div_lt_one (by positivity)]
    linarith
  have ex (n : ℕ) := ((simultaneous_exceptional_balls C P R (fun a _ => hR a) hsmall hα (hε n)).and
    (hpositive.and (nhdsWithin_le_nhds
      (gt_mem_nhds (by positivity : 0 < 1/((n:ℝ)+1)))))).exists
  choose r hr using ex
  choose T hpos hdis hrad hbad using fun n => (hr n).1
  have hrpos (n) : 0 < r n := (hr n).2.1
  have hrt : Tendsto r atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨
    squeeze_zero (fun n => (hrpos n).le) (fun n => (hr n).2.2.le) tendsto_one_div_add_atTop_nhds_zero_nat,
    .of_forall hrpos⟩
  have hbounded (n b) (hb : b ∈ T n) : b.2 ≤ ∑ a ∈ T n, a.2 :=
    Finset.single_le_sum (fun a ha => (hpos n a ha).le) hb
  have hsum : Summable (fun n => ∑ a ∈ T n, a.2) := Summable.of_nonneg_of_le
    (fun n => Finset.sum_nonneg fun a ha => (hpos n a ha).le) (fun n => (hrad n).le)
    ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left τ)
  have hmod (n) := fill_threshold_patches C P R hcover (faceSpace (fun s : Finset (Fin k) => s.card ≤ 3))
    (fun a _ _ hp => ⟨hp.1, hp.2.1, rank hp.2.2⟩) (fun a _ => hfill a) (hrpos n) hαk (T n)
    (hpos n) (hdis n) (fun a ha => (hrad n).le.trans ((hετ n).trans (hτP ⟨a,ha⟩).le)) (hbad n)
  choose F hface hout using hmod
  have hdiam (i : Fin k) := eventually_small_modified_components (C.measurable i) (C.independent i)
    hK hα hrt T (fun n a ha => ⟨hpos n a ha,
      (hbounded n a ha).trans ((hrad n).le.trans ((hετ n).trans hτsmall.le))⟩) hdis hsum
  obtain ⟨n, hn⟩ := (eventually_all.mpr hdiam).exists
  let U (i : Fin k) := {u : @Cubical.unit_cube 3 | 0 < F n (embed u) i}
  have ho (i) : IsOpen (U i) :=
    isOpen_lt continuous_const (((continuous_apply i).comp (F n).continuous).comp hec)
  have hf (u) := hface n (embed u) (mem_range_self u)
  have hc (u) : ∃ i, u ∈ U i := by
    have hp := hf u
    by_contra! h
    have hz : ∀ i, F n (embed u) i = 0 := fun i =>
      le_antisymm (not_lt.mp (h i)) (hp.1 i)
    have htotal := hp.2.1
    simp [hz] at htotal
  have hcard (u) : (Finset.univ.filter (fun i => u ∈ U i)).card ≤ 3 := by
    have hp := hf u
    exact hp.2.2
  obtain ⟨i, S, hSU, hSc, j, x, hx, y, hy, hxj, hyj⟩ := cube_connected_crossing U ho hc hcard
  have hd := hn i (embed '' S) (image_subset_range _ _) (hSc.image embed hec.continuousOn)
    (by
      rintro _ ⟨u, hu, rfl⟩ huout
      have hh : 0 < F n (embed u) i := hSU hu
      rw [hout n _ huout] at hh
      exact ((densityThreshold_properties C (hrpos n) hαk _).2.2 i).mp hh)
    (embed x) (mem_image_of_mem _ hx) (embed y) (mem_image_of_mem _ hy)
  have hj := PiLp.dist_apply_le (embed x) (embed y) j
  change dist (5*x.val j) (5*y.val j) ≤ dist (embed x) (embed y) at hj
  rw [hxj, hyj] at hj
  norm_num [Real.dist_eq] at hj
  linarith

/-- A persistent face of size q in a palette of k leaves k-q spherical colors.
The trace is realized by spheres centered at points converging to the same x. -/
theorem sphere_of_persistent {k l : ℕ} [NeZero l] {C : ColorClasses k}
    {x : Space} {s : Finset (Fin k)} (hp : PersistentAt C s x) (hsize : k - s.card = l) :
    SphereColorable l := by
  obtain ⟨T, _, hz⟩ := hp.exists_avoiding_trace
  apply measurable_of_trace T (Finset.univ \ s)
  · simpa [Finset.card_sdiff_of_subset (Finset.subset_univ _)] using hsize
  · intro i hi
    exact hz i (by simpa using hi)

/-- Every finite spatial palette has a persistent three-label face. If all faces
had size at most two, coning to a fixed vertex would give a filling in the
two-skeleton, contrary to the cube-crossing theorem. -/
theorem exists_persistent_triple {k : ℕ} [NeZero k] (C : ColorClasses k) :
    ∃ (x : Space) (s : Finset (Fin k)), s.card = 3 ∧ PersistentAt C s x := by
  classical
  by_contra! hn
  have rank {x s} (hp : PersistentAt C s x) : s.card ≤ 2 := by
    by_contra! h
    obtain ⟨t,ht,htc⟩ := Finset.exists_subset_card_eq (show 3 ≤ s.card by omega)
    exact hn x t htc (hp.mono ht)
  obtain ⟨x,hx⟩ := obstruction_of_rank_three C (fun hp => (rank hp).trans (by decide))
  apply hx
  apply ContractsInto.fills
  let b (i : Fin k) : ℝ := if i=0 then 1 else 0
  let H : C(ℝ × (Fin k → ℝ), Fin k → ℝ) :=
    ⟨fun u => (1-u.1) • b + u.1 • u.2, by fun_prop⟩
  refine ⟨b,H,fun p => by simp [H],fun p => by simp [H],?_⟩
  intro t ht p hp
  have hb (i) : 0 ≤ b i := by dsimp [b]; split <;> norm_num
  have hmass : ∑ i, b i = 1 := by simp [b]
  have he (i) : H (t,p) i = (1-t)*b i+t*p i := rfl
  refine ⟨fun i => (he i).symm ▸ add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (hb i))
    (mul_nonneg ht.1 (hp.1 i)), ?_, ?_⟩
  · simp only [he,Finset.sum_add_distrib,← Finset.mul_sum,hmass,hp.2.1]
    ring
  · have hs : positiveLabels (H (t,p)) ⊆ insert 0 (positiveLabels p) := by
      intro i hi
      by_cases hz : i = 0
      · simp [hz]
      · apply Finset.mem_insert_of_mem
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _, ?_⟩
        have hhi := (Finset.mem_filter.mp hi).2
        rw [he] at hhi
        simp only [b,ite_eq_right hz,mul_zero,zero_add] at hhi
        exact pos_of_mul_pos_right hhi ht.1
    exact (Finset.card_le_card hs).trans ((Finset.card_insert_le ..).trans
      (by have := rank hp.2.2; omega))

/-- The palette shift holds for every positive m. An ordinary (m+3)-coloring of
space yields an everywhere proper, surface-measurable m-coloring of its unit sphere. -/
theorem sphere_of_space {m : ℕ} [NeZero m] (c : Space → Fin (m+3)) (hc : Proper c) :
    SphereColorable m := by
  obtain ⟨C⟩ := cores_of_arbitrary_coloring c hc
  obtain ⟨x,s,hs,hp⟩ := exists_persistent_triple C
  exact sphere_of_persistent hp (by omega)

/-- A measurable lower bound of m+1 on the unit sphere gives an ordinary
lower bound of m+4 in three-space. -/
theorem space_lower_of_sphere_lower {m : ℕ} [NeZero m] (h : ¬ SphereColorable m) :
    ((m+4 : ℕ) : ℕ∞) ≤ unitDistanceGraph.chromaticNumber := by
  change ((m+3 : ℕ) : ℕ∞) + 1 ≤ _
  apply (ENat.add_one_le_iff (ENat.natCast_ne_top _)).2
  apply lt_of_not_ge
  intro hχ
  obtain ⟨c,hc⟩ := unitDistanceGraph_colorable_iff.mp
    (SimpleGraph.chromaticNumber_le_iff_colorable.mp hχ)
  exact h (sphere_of_space c hc)

/-- Excluding a measurable five-coloring forces every persistent face in nine
spatial classes to have at most three labels. -/
theorem rank_three_of_no_five (noFive : ¬ SphereColorable 5) {C : ColorClasses 9}
    {x : Space} {s : Finset (Fin 9)} (hp : PersistentAt C s x) : s.card ≤ 3 := by
  by_contra! h
  obtain ⟨t, hts, ht⟩ := Finset.exists_subset_card_eq (show 4 ≤ s.card by omega)
  exact noFive (sphere_of_persistent (hp.mono hts) (by omega))

/-- If five surface-measurable colors are impossible, a nine-color spatial
partition has a sphere map that cannot fill in the entire two-skeleton. -/
theorem five_or_nonfillable (C : ColorClasses 9) :
    SphereColorable 5 ∨ ∃ a : Space,
      ¬ FillsIntoSpatialBalls (faceSpace (fun s => PersistentAt C s a))
        (faceSpace (fun s => s.card ≤ 3)) := by
  by_cases h : SphereColorable 5
  · exact Or.inl h
  · exact Or.inr (obstruction_of_rank_three C (fun hp => rank_three_of_no_five h hp))

end Lemmata.ThreeSpaceColorBounds.Persistence
