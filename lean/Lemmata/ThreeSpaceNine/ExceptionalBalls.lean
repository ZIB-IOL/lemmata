module

public import Lemmata.ThreeSpaceNine.PersistentFaces
public import Mathlib.Topology.MetricSpace.CoveringNumbers

public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring Metric Filter Set MeasureTheory Asymptotics
open scoped ENNReal NNReal Topology

/-- A finite separated family whose doubled balls cover a totally bounded set. -/
theorem finite_packing_cover {X : Type*} [MetricSpace X] {A : Set X}
    (hA : TotallyBounded A) {d : ℝ} (hd : 0 < d) :
    ∃ B : Finset X, (↑B : Set X) ⊆ A ∧ A ⊆ ⋃ x ∈ B, closedBall x (2*d) ∧
      (↑B : Set X).Pairwise (fun x y => 2*d < dist x y) := by
  classical
  let δ : ℝ≥0 := ⟨d, hd.le⟩
  have hδ : δ ≠ 0 := fun h => hd.ne' (congrArg NNReal.toReal h)
  obtain ⟨D, _, hDfin, hD⟩ := exists_finite_isCover_of_totallyBounded hδ hA
  have htop : packingNumber (2*δ) A ≠ ⊤ :=
    ((packingNumber_two_mul_le_externalCoveringNumber δ A).trans
      hD.externalCoveringNumber_le_encard).trans_lt hDfin.encard_lt_top |>.ne
  let N := maximalSeparatedSet (2*δ) A
  have hNfin : N.Finite := by
    apply Set.encard_ne_top_iff.mp
    rwa [encard_maximalSeparatedSet htop]
  refine ⟨hNfin.toFinset, ?_, ?_, ?_⟩
  · simpa [N] using (maximalSeparatedSet_subset (ε := 2*δ) (A := A))
  · have hcover : A ⊆ ⋃ x ∈ N, closedBall x ((2 * δ : ℝ≥0) : ℝ) :=
      (isCover_maximalSeparatedSet htop).subset_iUnion_closedBall
    change A ⊆ ⋃ x ∈ hNfin.toFinset, closedBall x ((2 * δ : ℝ≥0) : ℝ)
    simpa only [Set.Finite.mem_toFinset] using hcover
  · intro x hx y hy hne
    have hh := (isSeparated_maximalSeparatedSet (ε := 2*δ) (A := A))
      (show x ∈ N by simpa using hx) (show y ∈ N by simpa using hy) hne
    change (↑(2*δ : ℝ≥0) : ℝ≥0∞) < edist x y at hh
    rw [edist_nndist, ENNReal.coe_lt_coe] at hh
    exact (show ((2*δ : ℝ≥0) : ℝ) < (nndist x y : ℝ) from hh)

/-- Overlap at a threshold persists on a ball of radius proportional to the scale. -/
theorem faceWeight_lower_on_ball {k : ℕ} (C : ColorClasses k) (s : Finset (Fin k))
    {α r : ℝ} (hα : 0 < α) (hr : 0 < r) {x : Space}
    (hx : ∀ i ∈ s, α ≤ ballDensity (C.carrier i) r x) :
    ∀ y ∈ ball x (α / 14 * r), (α/2)^s.card ≤ faceWeight C s r y := by
  intro y hy
  change (α/2)^s.card ≤ ∏ i ∈ s, ballDensity (C.carrier i) r y
  rw [← Finset.prod_const]
  apply Finset.prod_le_prod₀ (fun _ _ => (half_pos hα).le)
  intro i hi
  have hb := ballDensity_dist_le (C.carrier i) hr y x
  rw [Real.dist_eq, abs_le] at hb
  have hlt : (7 / r) * dist y x < α / 2 := calc
    _ < (7 / r) * (α / 14 * r) := mul_lt_mul_of_pos_left hy (by positivity)
    _ = _ := by field_simp; ring
  linarith [(hx i hi), hb.1]

/-- At each scale the high-overlap points in the smaller patch fit in a finite
ball cover. The product integral on the larger patch bounds its total radius. -/
theorem overlap_packing_bound {k : ℕ} (C : ColorClasses k) (s : Finset (Fin k))
    {α r : ℝ} (hα : 0 < α) (hr : 0 < r) {A K : Set Space} (hK : IsCompact K)
    (hbuf : ∀ x ∈ A, ball x (α/14*r) ⊆ K) (hA : TotallyBounded A)
    (hbad : ∀ x ∈ A, ∀ i ∈ s, α ≤ ballDensity (C.carrier i) r x) :
    ∃ B : Finset Space, (↑B : Set Space) ⊆ A ∧ A ⊆ ⋃ x ∈ B, ball x (3*(α/14*r)) ∧
      B.card * ((α/14*r)^3 * volume.real (ball (0 : Space) 1) * (α/2)^s.card)
        ≤ ∫ y in K, faceWeight C s r y := by
  classical
  let d := α / 14 * r
  have hd : 0 < d := by dsimp [d]; positivity
  obtain ⟨B, hBA, hcov, hsep⟩ := finite_packing_cover hA hd
  refine ⟨B, hBA, hcov.trans (iUnion₂_mono fun x _ => closedBall_subset_ball (show 2*d < 3*d by linarith)), ?_⟩
  have hb (x) (hx : x ∈ B) := hbuf x (hBA hx)
  have ih := integrableOn_faceWeight C s hK hr
  have hsub : (⋃ x ∈ B, ball x d) ⊆ K := iUnion₂_subset hb
  have hle := setIntegral_mono_set ih (.of_forall (fun y => faceWeight_nonneg C s r y))
    (.of_forall hsub)
  rw [integral_biUnion_finset B (fun _ _ => measurableSet_ball)
    (fun x hx y hy hxy => ball_disjoint_ball (show d+d ≤ dist x y by linarith [hsep hx hy hxy]))
    (fun x hx => ih.mono_set (hb x hx))] at hle
  apply le_trans _ hle
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro x hx
  have hvol : volume.real (ball x d) = d^3 * volume.real (ball (0 : Space) 1) := by
    simp only [measureReal_def, Measure.addHaar_ball_of_pos volume x hd, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg hd.le _)]
    simp [Space]
  rw [← hvol, ← smul_eq_mul, ← setIntegral_const]
  apply setIntegral_mono_on (integrableOn_const (measure_ball_lt_top.ne)) (ih.mono_set (hb x hx))
    measurableSet_ball
  exact faceWeight_lower_on_ball C s hα hr (hbad x (hBA hx))

/-- If a face fails to persist on a ball, its threshold violations on the half
ball admit covers of arbitrarily small total radius at all sufficiently small scales. -/
theorem small_total_radius_of_littleO {k : ℕ} (C : ColorClasses k) (s : Finset (Fin k))
    {a : Space} {R α : ℝ} (hR : 0 < R) (hα : 0 < α)
    (ho : (fun r => ∫ y in closedBall a R, faceWeight C s r y) =o[𝓝[>] (0:ℝ)] (fun r => r^2))
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ r in 𝓝[>] (0:ℝ), ∃ B : Finset Space,
      {x ∈ closedBall a (R/2) | ∀ i ∈ s, α ≤ ballDensity (C.carrier i) r x}
        ⊆ ⋃ x ∈ B, ball x (3*(α/14*r)) ∧ B.card * (3*(α/14*r)) < ε := by
  let c := α/14
  let v := volume.real (ball (0 : Space) 1)
  have hc : 0 < c := by dsimp [c]; positivity
  have hv : 0 < v := ENNReal.toReal_pos (isOpen_ball.measure_pos volume
    (nonempty_ball.mpr (by norm_num : (0 : ℝ) < 1))).ne' measure_ball_lt_top.ne
  let D := c^3 * v * (α/2)^s.card
  have hD : 0 < D := by dsimp [D]; positivity
  have hfac : 0 < ε/(6*c)*D := by positivity
  have hscale : ∀ᶠ r in 𝓝[>] (0:ℝ), r < R/(2*c) :=
    nhdsWithin_le_nhds (gt_mem_nhds (by positivity))
  filter_upwards [self_mem_nhdsWithin, hscale, ho.bound hfac] with r hr hbuffer hmass
  change 0 < r at hr
  let A := {x ∈ closedBall a (R/2) | ∀ i ∈ s, α ≤ ballDensity (C.carrier i) r x}
  have hb (x) (hx : x ∈ A) : ball x (c*r) ⊆ closedBall a R := by
    intro y hy
    have hu := (lt_div_iff₀ (by positivity : 0 < 2*c)).mp hbuffer
    have hd : dist x a ≤ R/2 := hx.1
    have he : dist y x < c*r := hy
    change dist y a ≤ R
    linarith [dist_triangle y x a]
  obtain ⟨B, _, hcov, hle⟩ := overlap_packing_bound C s hα hr (isCompact_closedBall a R)
    hb ((isCompact_closedBall a (R/2)).totallyBounded.subset (fun _ hx => hx.1))
    (fun _ hx => hx.2)
  refine ⟨B, hcov, ?_⟩
  have hnon : 0 ≤ ∫ y in closedBall a R, faceWeight C s r y := integral_nonneg
    (fun y => faceWeight_nonneg C s r y)
  rw [Real.norm_of_nonneg hnon, Real.norm_of_nonneg (sq_nonneg r)] at hmass
  have hm : (B.card * r) * (D*r^2) ≤ (ε/(6*c)) * (D*r^2) := calc
    _ = B.card * ((α/14*r)^3 * volume.real (ball (0 : Space) 1) * (α/2)^s.card) := by
      dsimp [D, v, c]; ring
    _ ≤ _ := hle.trans hmass |>.trans_eq (by ring)
  have hcount := le_of_mul_le_mul_right hm (mul_pos hD (sq_pos_of_pos hr))
  have hs := (le_div_iff₀ (by positivity : 0 < 6*c)).mp hcount
  change B.card * (3*(c*r)) < ε
  nlinarith

end Lemmata.ThreeSpaceNine
