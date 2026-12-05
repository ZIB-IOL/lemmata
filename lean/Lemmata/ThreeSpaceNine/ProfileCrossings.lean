module

public import Lemmata.ThreeSpaceNine.PencilIntersections

@[expose] public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring Real Set MeasureTheory MeasureTheory.Measure Metric Filter
open scoped ENNReal NNReal Topology

/-- A line profile occurs at a pole when its set of slopes has positive measure. -/
def ProfileOccurs {k : ℕ} (A : Fin k → Set ℂ) (p : ℂ) (a : Finset (Fin k)) : Prop :=
  volume {s | lineProfile A p s = a} ≠ 0

private theorem intersection_bound (p q : ℂ) {a b M δ : ℝ} (ha : |a| ≤ M)
    (hδ : 0 < δ) (hg : δ ≤ |a-b|) :
    dist (pencilIntersection p q a b) p ≤ (1+M)*(1+(1+M)/δ)*dist q p := by
  let dx := q.re-p.re
  let dy := q.im-p.im
  let t := crossParameter p q a b
  let d := dist q p
  have hx : |dx| ≤ d := by simpa only [dx,d,dist_eq_norm,Complex.sub_re] using Complex.abs_re_le_norm (q-p)
  have hy : |dy| ≤ d := by simpa only [dy,d,dist_eq_norm,Complex.sub_im] using Complex.abs_im_le_norm (q-p)
  have hM : 0 ≤ M := (abs_nonneg a).trans ha
  have hne : a-b ≠ 0 := abs_pos.mp (hδ.trans_le hg)
  have he : t = dx+(dy-a*dx)/(a-b) := by
    change (dy-b*dx)/(a-b) = _; field_simp [hne]; ring
  have H : |dy-a*dx| ≤ (1+M)*d := by
    have H := abs_sub dy (a*dx)
    rw [abs_mul] at H
    exact H.trans ((add_le_add hy (mul_le_mul ha hx (abs_nonneg _) hM)).trans_eq (by ring))
  have ht : |t| ≤ (1+(1+M)/δ)*d := by
    rw [he]
    apply (abs_add_le ..).trans
    rw [abs_div]
    exact (add_le_add hx (div_le_div₀ (by positivity) H hδ hg)).trans_eq (by ring)
  have hn := Complex.norm_le_abs_re_add_abs_im (⟨t,t*a⟩ : ℂ)
  rw [dist_eq_norm]
  change ‖(⟨t,t*a⟩:ℂ)+p-p‖ ≤ _
  rw [add_sub_cancel_right]
  apply hn.trans
  change |t|+|t*a| ≤ _
  rw [abs_mul]
  have hmul := mul_le_mul_of_nonneg_left ha (abs_nonneg t)
  calc
    _ ≤ (1+M)*|t| := by linarith
    _ ≤ _ := (mul_le_mul_of_nonneg_left ht (by linarith)).trans_eq (by ring)

private theorem bounded_positive_piece {S : Set ℝ} (hS : volume S ≠ 0) :
    ∃ n : ℕ, volume (S ∩ closedBall 0 (n:ℝ)) ≠ 0 := by
  by_contra! h
  exact hS (iUnion_inter_closedBall_nat S 0 ▸ measure_iUnion_null h)

/-- Every positive-measure profile at p meets almost every profile through
any sufficiently close distinct pole q. Slopes nearly parallel to a fixed
q-line may be discarded uniformly in that line. -/
theorem occurs_meets_nearby {k : ℕ} {A : Fin k → Set ℂ} (hm : ∀ i, MeasurableSet (A i))
    {D : Set ℂ} (hcov : ∀ᵐ z ∂(volume : Measure ℂ), z ∈ D → ∃ i, z ∈ A i)
    {p : ℂ} (hp : D ∈ 𝓝 p) {a : Finset (Fin k)} (ha : ProfileOccurs A p a) :
    ∃ ε > 0, ∀ q ∈ ball p ε, q ≠ p → ∀ᵐ s ∂(volume : Measure ℝ), ¬ Disjoint a (lineProfile A q s) := by
  obtain ⟨R,hR,hsD⟩ := Metric.mem_nhds_iff.mp hp
  obtain ⟨n,hn⟩ := bounded_positive_piece ha
  let M := (n : ℝ)
  let F := {t | lineProfile A p t = a} ∩ closedBall 0 M
  have hf : volume F ≠ ⊤ := (measure_mono (show F ⊆ closedBall 0 M from inter_subset_right)).trans_lt
    (isCompact_closedBall (0:ℝ) M).measure_lt_top |>.ne
  let δ := volume.real F/4
  have hμ : 0 < volume.real F := ENNReal.toReal_pos hn hf
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let L := (1+M)*(1+(1+M)/δ)
  have hM : 0 ≤ M := Nat.cast_nonneg _
  have hL : 0 < L := by dsimp [L]; positivity
  refine ⟨R/L,div_pos hR hL,fun q hq hne => ?_⟩
  have H := ae_ae_of_ae_prod (measurePreserving_swap.quasiMeasurePreserving.ae
    (profiles_meet_at_intersection hm hcov hne.symm))
  filter_upwards [H] with s hs hdis
  have hcon : F ≤ᵐ[(volume : Measure ℝ)] ball s δ := by
    filter_upwards [hs] with t ht htF
    by_contra hnear
    have htM : |t| ≤ M := by simpa [Real.norm_eq_abs] using htF.2
    have hg : δ ≤ |t-s| := le_of_not_gt (by simpa only [mem_ball,Real.dist_eq] using hnear)
    have hbound := intersection_bound p q htM hδ hg
    have hlt : dist (pencilIntersection p q t s) p < R := hbound.trans_lt ((lt_div_iff₀ hL).mp hq |>.trans_eq' (mul_comm ..))
    apply ht (hsD hlt)
    change Disjoint (lineProfile A p t) (lineProfile A q s)
    rwa [htF.1]
  have Hle := measure_mono_ae hcon
  have Hreal := ENNReal.toReal_mono (measure_ne_top_of_subset (ball_subset_closedBall) (isCompact_closedBall _ _).measure_ne_top) Hle
  change volume.real F ≤ volume.real (ball s δ) at Hreal
  rw [Real.volume_real_ball hδ.le] at Hreal
  dsimp only [δ] at Hreal; linarith

end Lemmata.ThreeSpaceNine
