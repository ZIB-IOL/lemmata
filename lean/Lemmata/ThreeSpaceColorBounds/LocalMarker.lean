module

public import Lemmata.ThreeSpaceColoring.Ordinary

/-! # Preserving an open region of permitted labels in the three-space transfer

The marker is the distance to the nearest algebraic point of a forbidden label,
truncated at one. As a function of position it is uniformly Lipschitz, even for
an arbitrary coloring. Both continuous-vector projections therefore fix it.
-/
@[expose] public section
namespace Lemmata.ThreeSpaceColorBounds.LocalTransfer
open Lemmata.ThreeSpaceColoring.Transfer.OAI
open HN3 PlaneFiveColor.Spectral EuclideanFiveColor EuclideanFiveColor.ContinuousVectors
open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Topology Classical
noncomputable section

abbrev X := ℂ × ℝ
variable {k : ℕ} (s : Finset (Fin k))

def cap (η : HN3.Space k) (x : X) (b : V) : ℝ :=
  if η.val b ∈ s then 1 else min 1 (dist x (emb b))

private theorem cap_range (η : HN3.Space k) (x : X) (b : V) : cap s η x b ∈ Icc (0:ℝ) 1 := by
  dsimp [cap]; split <;> simp [dist_nonneg]

/-- A Lipschitz minorant of the indicator that the label is permitted. -/
def marker (η : HN3.Space k) (x : X) : ℝ := ⨅ b, cap s η x b

private theorem lower_bound (η : HN3.Space k) (x : X) : BddBelow (range (cap s η x)) :=
  ⟨0,forall_mem_range.mpr fun b => (cap_range s η x b).1⟩

theorem marker_range (η : HN3.Space k) (x : X) : marker s η x ∈ Icc (0:ℝ) 1 :=
  ⟨le_ciInf fun b => (cap_range s η x b).1,
   (ciInf_le (lower_bound s η x) (0:V)).trans (cap_range s η x 0).2⟩

theorem marker_at_forbidden (η : HN3.Space k) (h : η.val 0 ∉ s) : marker s η 0 = 0 := by
  have H : marker s η 0 ≤ cap s η 0 0 := ciInf_le (lower_bound s η 0) (0:V)
  exact le_antisymm (by simpa [cap,h,emb] using H) (marker_range s η 0).1

private theorem cap_lipschitz (η : HN3.Space k) (b : V) : LipschitzWith 1 (fun x => cap s η x b) := by
  by_cases h : η.val b ∈ s
  · simpa only [cap,ite_eq_left h] using (LipschitzWith.const (1:ℝ)).weaken (by norm_num : (0:ℝ≥0)≤1)
  · simpa only [cap,ite_eq_right h,min_comm] using (LipschitzWith.dist_left (emb b)).const_min 1

theorem marker_lipschitz (η : HN3.Space k) : LipschitzWith 1 (marker s η) := by
  apply LipschitzWith.of_le_add
  intro x y
  apply sub_le_iff_le_add.mp
  apply le_ciInf
  intro b
  have H := (cap_lipschitz s η b).dist_le_mul x y
  rw [Real.dist_eq,NNReal.coe_one,one_mul] at H
  linarith [(abs_le.mp H).2,show marker s η x ≤ cap s η x b from ciInf_le (lower_bound s η x) b]

theorem marker_measurable : Measurable (fun p : X × HN3.Space k => marker s p.2 p.1) := by
  apply Measurable.iInf
  intro b
  apply Measurable.ite _ measurable_const (measurable_const.min (measurable_fst.dist measurable_const))
  exact (s.measurableSet).preimage (((continuous_apply b).comp
    (continuous_subtype_val.comp continuous_snd)).measurable)

theorem marker_translate (η : HN3.Space k) (a : V) (x : X) :
    marker s (trans k a η) x = marker s η (x+emb a) := by
  have cap_eq (b : V) : cap s (trans k a η) x b = cap s η (x+emb a) (b+a) := by
    simp only [cap,trans_apply,emb_add,dist_add_right]
    rfl
  unfold marker
  simp_rw [cap_eq]
  exact (Equiv.addRight a).iInf_comp

theorem marker_lower (η : HN3.Space k) {x : X} {d : ℝ} (hd : d≤1)
    (inside : ∀ b : V, dist x (emb b) < d → η.val b ∈ s) : d ≤ marker s η x := by
  apply le_ciInf
  intro b
  dsimp [cap]
  split
  · exact hd
  · rename_i h; exact le_min hd (not_lt.mp fun H => h (inside b H))

theorem marker_memLp (ω : HN3.Space k) (x : X) :
    MemLp (fun η => (marker s η x : ℂ)) 2 (measure k ω) := by
  apply MemLp.of_bound (Complex.continuous_ofReal.measurable.comp
    ((marker_measurable s).comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable 1
  exact .of_forall fun η => by simp [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (marker_range s η x).1,(marker_range s η x).2]

def markerV (ω : HN3.Space k) (x : X) : Hilbert k ω := (marker_memLp s ω x).toLp _

theorem markerV_ae (ω : HN3.Space k) (x : X) : markerV s ω x =ᵐ[measure k ω] fun η => (marker s η x : ℂ) :=
  (marker_memLp s ω x).coeFn_toLp

theorem markerV_continuous (ω : HN3.Space k) : Continuous (markerV s ω) := by
  suffices H : LipschitzWith 1 (markerV s ω) from H.continuous
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [NNReal.coe_one,one_mul,dist_eq_norm]
  have hb : ∀ᵐ η ∂measure k ω, ‖(markerV s ω x - markerV s ω y) η‖ ≤ dist x y := by
    filter_upwards [Lp.coeFn_sub (markerV s ω x) (markerV s ω y),markerV_ae s ω x,markerV_ae s ω y] with η he hx hy
    rw [he,Pi.sub_apply,hx,hy,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using (marker_lipschitz s η).dist_le_mul x y
  simpa [measureUnivNNReal] using Lp.norm_le_of_ae_bound dist_nonneg hb

theorem markerV_translation (ω : HN3.Space k) (a : V) :
    T k ω a (markerV s ω 0) = markerV s ω (emb a) := by
  rw [translation_apply]
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving (markerV s ω 0) (trans_preserving k ω a),
    (trans_preserving k ω a).quasiMeasurePreserving.ae (markerV_ae s ω 0),markerV_ae s ω (emb a)] with η he hx hy
  exact he.trans (hx.trans ((congrArg Complex.ofReal (by simpa using marker_translate s η a 0)).trans hy.symm))

/-- The projections used in the global transfer retain the marker. -/
theorem marker_fixed (ω : HN3.Space k) :
    PE k ω (markerV s ω 0) = markerV s ω 0 ∧ P0 k ω (markerV s ω 0) = markerV s ω 0 := by
  constructor <;> apply Submodule.starProjection_eq_self_iff.mpr
  · change Tendsto (fun z : E => T k ω (z,0) (markerV s ω 0)) (𝓝 0) (𝓝 _)
    simp_rw [markerV_translation]
    exact ((markerV_continuous s ω).comp (continuous_subtype_val.prodMk continuous_const)).continuousAt.tendsto
  · change Tendsto (fun t : AF => T k ω (0,t) (markerV s ω 0)) (𝓝 0) (𝓝 _)
    simp_rw [markerV_translation]
    exact ((markerV_continuous s ω).comp (continuous_const.prodMk continuous_subtype_val)).continuousAt.tendsto

end
end Lemmata.ThreeSpaceColorBounds.LocalTransfer
