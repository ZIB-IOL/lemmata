module

public import Lemmata.ThreeSpaceColorBounds.Spheres.Model
public import Lemmata.ThreeSpaceColoring.Transfer.HN3.Line
public import Lemmata.ThreeSpaceColoring.AxialDensity

/-! Projecting to continuous vectors using translates arbitrarily near the identity. -/
@[expose] public section
namespace Lemmata.ThreeSpaceColorBounds.Spheres
open Metric Set Filter
open Lemmata.ThreeSpaceColoring (reciprocalRadius reciprocalRadius_pos reciprocalRadius_tendsto)
open Lemmata.ThreeSpaceColoring.Transfer.OAI.EuclideanFiveColor.ContinuousVectors
open scoped Topology
noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private theorem midpoint_bound {x y : H} {q : ℝ} (hq : 0 ≤ q)
    (h : q ≤ ‖(1/2 : ℝ) • (x+y)‖) : ‖x-y‖^2 ≤ 2*(‖x‖^2+‖y‖^2)-4*q^2 := by
  rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)] at h
  have hh : 2*q ≤ ‖x+y‖ := by linarith
  nlinarith [(sq_le_sq₀ (by positivity : 0 ≤ 2*q) (norm_nonneg _)).mpr hh, parallelogram_law_with_norm ℂ x y]

private theorem nested_hulls (K : ℕ → Set H) (anti : Antitone K) (cv : ∀ n, Convex ℝ (K n))
    (cl : ∀ n, IsClosed (K n)) (v : H) (hv : ∀ n, v ∈ K n) :
    ∃ (w : H) (q : ℕ → ℝ), (∀ n, w ∈ K n) ∧ Tendsto q atTop (𝓝 ‖w‖) ∧
      (∀ n, 0 ≤ q n) ∧ ∀ n x, x ∈ K n → q n ≤ ‖x‖ := by
  let : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
  have ex (n) : ∃ w ∈ K n, ∀ x ∈ K n, ‖w‖ ≤ ‖x‖ := by
    obtain ⟨w,hw,hh⟩ := exists_norm_eq_iInf_of_complete_convex ⟨v,hv n⟩ (cl n).isComplete (cv n) 0
    refine ⟨w,hw,fun x hx => ?_⟩
    simp only [zero_sub,norm_neg] at hh
    rw [hh]
    exact ciInf_le ⟨0,forall_mem_range.mpr fun _ => norm_nonneg _⟩ (⟨x,hx⟩ : K n)
  choose w hw hmin using ex
  let q (n : ℕ) := ‖w n‖
  let L := ⨆ n, q n
  have mono : Monotone q := fun i j h => hmin _ _ (anti h (hw j))
  have bdd : BddAbove (range q) := ⟨‖v‖,forall_mem_range.mpr fun n => hmin n v (hv n)⟩
  have hL : Tendsto q atTop (𝓝 L) := tendsto_atTop_ciSup mono bdd
  have upper (n) : q n ≤ L := le_ciSup bdd n
  have hLpos : 0 ≤ L := (norm_nonneg (w 0)).trans (upper 0)
  have cauchy : CauchySeq w := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := eventually_atTop.mp ((hL.pow 2).eventually (lt_mem_nhds
      (show L^2-ε^2/4 < L^2 by nlinarith [sq_pos_of_pos hε])))
    refine ⟨N,fun i hi j hj => ?_⟩
    have hmid : (1/2 : ℝ) • (w i+w j) ∈ K N := by
      rw [smul_add]
      exact cv N (anti hi (hw i)) (anti hj (hw j)) (by norm_num) (by norm_num) (by norm_num)
    have hm := midpoint_bound (norm_nonneg (w N)) (hmin N _ hmid)
    have hq := hN N le_rfl
    change L^2-ε^2/4 < ‖w N‖^2 at hq
    rw [dist_eq_norm]
    nlinarith [(sq_le_sq₀ (norm_nonneg _) hLpos).mpr (upper i), (sq_le_sq₀ (norm_nonneg _) hLpos).mpr (upper j), norm_nonneg (w i-w j)]
  obtain ⟨a,ha⟩ := cauchySeq_tendsto_of_complete cauchy
  refine ⟨a,q,fun n => (cl n).mem_of_tendsto ha ?_,ha.norm,fun n => norm_nonneg _,hmin⟩
  exact (eventually_ge_atTop n).mono fun j hj => anti hj (hw j)

variable {G : Type*} [SeminormedAddCommGroup G]
variable (U : Multiplicative G →* unitary (H →L[ℂ] H))

def localOrbitHull (v : H) (r : ℝ) : Set H := closedConvexHull ℝ ((fun a => op U a v) '' ball 0 r)

private theorem hull_mono (v : H) {r s : ℝ} (h : r ≤ s) : localOrbitHull U v r ⊆ localOrbitHull U v s :=
  (closedConvexHull ℝ).monotone (image_mono (ball_subset_ball h))

/-- The continuous part of any vector belongs to the closed convex hull of its translates in every identity neighborhood. -/
theorem projection_in_local_hull (v : H) {r : ℝ} (hr : 0 < r) :
    (space U).starProjection v ∈ localOrbitHull U v r := by
  let K (n : ℕ) := localOrbitHull U v (reciprocalRadius n)
  have anti : Antitone K := by
    intro a b hab
    apply hull_mono
    unfold reciprocalRadius
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hab 1)
  have hv (n) : v ∈ K n := by
    apply subset_closedConvexHull (𝕜 := ℝ)
    exact ⟨0,mem_ball_self (reciprocalRadius_pos n),by simp⟩
  obtain ⟨w,q,hw,hq,hqpos,hmin⟩ := nested_hulls K anti (fun _ => convex_closedConvexHull)
    (fun _ => isClosed_closedConvexHull) v hv
  have allr {s : ℝ} (hs : 0 < s) : w ∈ localOrbitHull U v s := by
    obtain ⟨n,hn⟩ := ((tendsto_nhdsWithin_iff.mp reciprocalRadius_tendsto).1.eventually (gt_mem_nhds hs)).exists
    exact hull_mono U v (le_of_lt hn) (hw n)
  have translate {a : G} {s : ℝ} (hs : 0 < s) (ha : ‖a‖ < s/2) : op U a w ∈ localOrbitHull U v s := by
    let T := (op U a).restrictScalars ℝ
    have sub : localOrbitHull U v (s/2) ⊆ T ⁻¹' localOrbitHull U v s := by
      apply closedConvexHull_min _ (convex_closedConvexHull.linear_preimage T.toLinearMap) (isClosed_closedConvexHull.preimage T.continuous)
      rintro _ ⟨b,hb,rfl⟩
      change op U a (op U b v) ∈ localOrbitHull U v s
      apply subset_closedConvexHull (𝕜 := ℝ)
      refine ⟨a+b,?_,?_⟩
      · rw [mem_ball,dist_zero_right] at hb ⊢
        linarith [norm_add_le a b]
      · exact op_add U a b v
    exact sub (allr (half_pos hs))
  have wc : w ∈ space U := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have h := (hq.pow 2).eventually (lt_mem_nhds (show ‖w‖^2-ε^2/4 < ‖w‖^2 by nlinarith [sq_pos_of_pos hε]))
    obtain ⟨n,hn⟩ := h.exists
    filter_upwards [ball_mem_nhds (0 : G) (half_pos (reciprocalRadius_pos n))] with a ha
    rw [mem_ball,dist_zero_right] at ha
    have hh : (1/2 : ℝ) • (op U a w+w) ∈ K n := by
      rw [smul_add]
      exact convex_closedConvexHull (translate (reciprocalRadius_pos n) ha) (hw n) (by norm_num) (by norm_num) (by norm_num)
    have hm := midpoint_bound (hqpos n) (hmin n _ hh)
    have he : ‖op U a w‖ = ‖w‖ := Unitary.norm_map _ _
    change ‖w‖^2-ε^2/4 < q n^2 at hn
    rw [dist_eq_norm]
    rw [he] at hm
    exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp (by linarith)
  let P := (space U).starProjection
  have pw : P w = w := Submodule.starProjection_eq_self_iff.mpr wc
  have hp : P w = P v := by
    apply dist_le_zero.mp
    apply le_of_forall_gt_imp_ge_of_dense
    intro ε hε
    have cont := (space U).starProjection_apply_mem v
    obtain ⟨s,hs,hsmall⟩ := Metric.mem_nhds_iff.mp ((Metric.tendsto_nhds.mp cont) ε hε)
    let T := P.restrictScalars ℝ
    have sub : localOrbitHull U v s ⊆ T ⁻¹' closedBall (P v) ε := by
      apply closedConvexHull_min _ ((convex_closedBall _ _).linear_preimage T.toLinearMap) (isClosed_closedBall.preimage T.continuous)
      rintro _ ⟨a,ha,rfl⟩
      change dist (P (op U a v)) (P v) ≤ ε
      have he := Lemmata.ThreeSpaceColoring.Transfer.OAI.HN3.comm_projection U (U (Multiplicative.ofAdd a)) (fun b z => op_comm U a b z) v
      rw [show P (op U a v) = op U a (P v) from he]
      exact (hsmall ha).le
    exact sub (allr hs)
  change P v ∈ localOrbitHull U v r
  rw [← hp,pw]
  exact allr hr

end
end Lemmata.ThreeSpaceColorBounds.Spheres
