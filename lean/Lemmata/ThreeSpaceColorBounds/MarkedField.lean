module

public import Lemmata.ThreeSpaceColorBounds.LocalMarker

/-! # A measurable field retaining a prescribed set of labels locally -/
@[expose] public section
namespace Lemmata.ThreeSpaceColorBounds.LocalTransfer
open Lemmata.ThreeSpaceColoring.Transfer.OAI
open HN3 PlaneFiveColor.Spectral EuclideanFiveColor EuclideanFiveColor.ContinuousVectors
open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Topology Classical
noncomputable section

variable {k : ℕ} (s : Finset (Fin k)) (ω : HN3.Space k)

private def InRange (v : Hilbert k ω) : Prop :=
  ∀ᵐ η ∂measure k ω, (v η).im = 0 ∧ 0 ≤ (v η).re ∧ (v η).re ≤ 1

private theorem clamp_iff (v : Hilbert k ω) :
    clamp_lipschitz.compLp clamp_zero v = v ↔ InRange ω v := by
  have H := clamp_lipschitz.coeFn_compLp clamp_zero v
  constructor
  · intro h
    rw [h] at H
    exact H.mono fun η he => he ▸ clamp_range _
  · intro hr
    apply Lp.ext
    filter_upwards [H,hr] with η he hh
    exact he.trans (clamp_eq hh)

private theorem projected_difference : InRange ω (∑ i ∈ s, pv k ω i - markerV s ω 0) := by
  let d := (∑ i ∈ s, colorVector k ω i) - markerV s ω 0
  have h : InRange ω d := by
    filter_upwards [Lp.coeFn_sub (∑ i ∈ s, colorVector k ω i) (markerV s ω 0),
      Lp.coeFn_fun_finsetSum s (colorVector k ω),ae_all_iff.mpr (color_ae k ω),markerV_ae s ω 0]
      with η hd hsum hc hm
    simp only [d,hd,Pi.sub_apply,hsum,hc,colorValue,hm]
    by_cases hgood : η.val 0 ∈ s
    · simp [hgood,(marker_range s η 0).1,(marker_range s η 0).2]
    · simp [hgood,marker_at_forbidden s η hgood]
  have hp := projection_range (measure k ω) (planeRep k ω) (fun z : E => trans k (z,0))
    (fun z => trans_preserving k ω (z,0)) (fun _ _ => rfl) d h
  have hq := projection_range (measure k ω) (lineRep k ω) (fun t : AF => trans k (0,t))
    (fun t => trans_preserving k ω (0,t)) (fun _ _ => rfl) (PE k ω d) hp
  change InRange ω (P0 k ω (PE k ω d)) at hq
  simpa only [d,map_sub,map_sum,(marker_fixed s ω).1,(marker_fixed s ω).2,pv,gv] using hq

/-- The sum of the permitted color fields dominates the Lipschitz marker at
all real positions. The exceptional set of samples may depend on the position. -/
theorem field_dominates (x : X) : ∀ᵐ η ∂measure k ω,
    marker s η x ≤ ∑ i ∈ s, (fieldV k ω i x η).re := by
  let d (x : X) := (∑ i ∈ s, fieldV k ω i x) - markerV s ω x
  have cont : Continuous d := (continuous_finsetSum _ (fun i _ => fieldV_continuous k ω i)).sub
    (markerV_continuous s ω)
  have clampD : clamp_lipschitz.compLp clamp_zero (d x) = d x := by
    refine emb_dense.induction_on x (isClosed_eq ((clamp_lipschitz.continuous_compLp clamp_zero).comp cont) cont) ?_
    intro a
    let v := (∑ i ∈ s, pv k ω i) - markerV s ω 0
    have he : d (emb a) = T k ω a v := by simp only [d,v,fieldV_alg,map_sub,map_sum,markerV_translation]
    rw [he]
    apply (clamp_iff ω _).mpr
    have hr : InRange ω v := projected_difference s ω
    rw [translation_apply]
    filter_upwards [Lp.coeFn_compMeasurePreserving v (trans_preserving k ω a),
      (trans_preserving k ω a).quasiMeasurePreserving.ae hr] with η h hh
    exact h ▸ hh
  have hr := (clamp_iff ω _).mp clampD
  filter_upwards [hr,Lp.coeFn_sub (∑ i ∈ s, fieldV k ω i x) (markerV s ω x),
    Lp.coeFn_fun_finsetSum s (fun i => fieldV k ω i x),markerV_ae s ω x] with η hd hs hsum hm
  have H := hd.2.1
  change 0 ≤ (((∑ i ∈ s, fieldV k ω i x) - markerV s ω x : Hilbert k ω) η).re at H
  simpa only [hs,Pi.sub_apply,hsum,hm,Complex.sub_re,Complex.re_sum,Complex.ofReal_re,sub_nonneg] using H

/-- The three-space transfer admits an almost-everywhere proper Borel color
selection with a permitted label wherever the sample marker is positive. -/
theorem marked_sample [NeZero k] {F : Set (HN3.Space k)} (full : ∀ᵐ η ∂measure k ω, η ∈ F) :
    ∃ η ∈ F, ∃ d : X → Fin k, Measurable d ∧
      (∀ y : X, usq y = 1 → ∀ᵐ x ∂volume, d x ≠ d (x+y)) ∧
      ∀ᵐ x ∂volume, 0 < marker s η x → d x ∈ s := by
  choose G mg rep using fun i => exists_measurable_field (measure k ω) (fieldV k ω i) (fieldV_continuous k ω i)
  let H (i : Fin k) (p : X × HN3.Space k) := (G i p).re
  have mh (i) : Measurable (H i) := Complex.continuous_re.measurable.comp (mg i)
  let supp := positiveSupport H
  let pick (S : Finset (Fin k)) := if h : (S ∩ s).Nonempty then h.choose else pickSupport S
  let paint (p : X × HN3.Space k) := pick (supp p)
  have mp : Measurable paint := (measurable_of_countable pick).comp (positiveSupport_measurable H mh)
  have mem_pick {S : Finset (Fin k)} (hn : S.Nonempty) : pick S ∈ S := by
    dsimp only [pick]
    split
    · rename_i h; exact (Finset.mem_inter.mp h.choose_spec).1
    · simpa only [pickSupport,dite_eq_left hn] using hn.choose_spec
  have sum (x : X) : ∀ᵐ η ∂measure k ω, ∑ i, H i (x,η) = 1 := by
    have hh := Lp.coeFn_fun_finsetSum Finset.univ (fun i => fieldV k ω i x)
    rw [fieldV_sum] at hh
    filter_upwards [ae_all_iff.mpr (fun i => rep i x),hh,oneV_ae k ω] with η he hs ho
    have hv : ∑ i, G i (x,η) = 1 := by simp_rw [he]; exact hs.symm.trans ho
    simpa [H,Complex.re_sum] using congrArg Complex.re hv
  have proper (p : X × Dir) : ∀ᵐ η ∂measure k ω, paint (p.1,η) ≠ paint (p.1+dvec p.2,η) := by
    have positive (x : X) : ∀ᵐ η ∂measure k ω, 0 < H (paint (x,η)) (x,η) := (sum x).mono fun η hs => by
      have hn : (supp (x,η)).Nonempty := ⟨positiveSelect H (x,η), Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,positiveSelect_pos H (x,η) hs⟩⟩
      exact (Finset.mem_filter.mp (mem_pick hn)).2
    have zero (i) := positive_orthogonal (measure k ω) (fieldV k ω i p.1) (fieldV k ω i (p.1+dvec p.2))
      ((fieldV_range k ω i p.1).mono fun _ h => ⟨h.1,h.2.1⟩)
      ((fieldV_range k ω i _).mono fun _ h => ⟨h.1,h.2.1⟩) (fieldV_unit_correlation k ω i _ _ (dvec_unit _))
    filter_upwards [positive p.1,positive (p.1+dvec p.2),ae_all_iff.mpr zero,
      ae_all_iff.mpr (fun i => rep i p.1),ae_all_iff.mpr (fun i => rep i (p.1+dvec p.2))] with η hx hy hz h₁ h₂ he
    rw [← he] at hy
    exact (mul_pos hx hy).ne' (by simpa only [H,h₁,h₂] using hz (paint (p.1,η)))
  have prop_ae : ∀ᵐ η ∂measure k ω, ∀ᵐ p ∂(volume : Measure X).prod dirMeasure,
      paint (p.1,η) ≠ paint (p.1+dvec p.2,η) := by
    apply (Measure.ae_ae_comm ?_).mp (.of_forall proper)
    exact (measurableSet_eq_fun (mp.comp (measurable_fst.fst.prodMk measurable_snd))
      (mp.comp ((measurable_fst.fst.add (dvec_continuous.measurable.comp measurable_fst.snd)).prodMk measurable_snd))).compl
  have allowed (x : X) : ∀ᵐ η ∂measure k ω, 0 < marker s η x → paint (x,η) ∈ s := by
    filter_upwards [field_dominates s ω x,ae_all_iff.mpr (fun i => rep i x)] with η hl he hp
    have hn : (supp (x,η) ∩ s).Nonempty := by
      by_contra! h
      have neg (i) (hi : i ∈ s) : (fieldV k ω i x η).re ≤ 0 := by
        by_contra! pos
        have hit : i ∈ supp (x,η) ∩ s := Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_univ _,by simpa only [H,he] using pos⟩,hi⟩
        simp [h] at hit
      linarith [Finset.sum_nonpos neg]
    change pick (supp (x,η)) ∈ s
    rw [show pick (supp (x,η)) = hn.choose from dite_eq_left hn]
    exact (Finset.mem_inter.mp hn.choose_spec).2
  have allowed_ae : ∀ᵐ η ∂measure k ω, ∀ᵐ x ∂volume, 0 < marker s η x → paint (x,η) ∈ s := by
    apply (Measure.ae_ae_comm ?_).mp (.of_forall allowed)
    simp_rw [imp_iff_not_or,ofPred_or]
    exact ((measurableSet_lt measurable_const (marker_measurable s)).compl).union (s.measurableSet.preimage mp)
  obtain ⟨η,hη,hp,ha⟩ := (full.and (prop_ae.and allowed_ae)).exists
  exact ⟨η,hη,fun x => paint (x,η),mp.comp (measurable_id.prodMk measurable_const),
    all_directions _ (mp.comp (measurable_id.prodMk measurable_const)) hp,ha⟩

end
end Lemmata.ThreeSpaceColorBounds.LocalTransfer
