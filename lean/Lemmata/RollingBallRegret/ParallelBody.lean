module

public import Lemmata.RollingBallRegret.Geometry
public import Mathlib.Topology.Algebra.Group.Pointwise
public import Mathlib.Analysis.Convex.Topology

/-! Parallel bodies, the diameter identity, and a fixed selector for any body. -/

@[expose] public section
namespace Lemmata.RollingBallRegret
open scoped Pointwise RealInnerProductSpace
variable {n : ℕ} {a : Space n} {D r : ℝ}

/-- Compactness supplies a fixed minimizing selector, including on tied faces. -/
theorem Body.oracle_nonempty (C : Body a D r) : Nonempty (Oracle C) := by
  classical
  have supports (q : Space n) : ∃ x ∈ C.carrier, IsMinOn (fun y : Space n => ⟪q,y⟫) C.carrier x :=
    C.compact.exists_isMinOn ⟨a,C.anchor_mem⟩ (by fun_prop)
  choose s hs hmin using supports
  refine ⟨⟨fun q => if q=0 then a else s q, ?_, ?_, by simp⟩⟩
  · intro q
    split_ifs
    · exact C.anchor_mem
    · exact hs q
  · intro q u hu
    by_cases h : q=0
    · simp [h]
    · simpa [h] using (isMinOn_iff.mp (hmin q) u hu)

theorem support_ball_eq {v b : Space n} (hr : 0 ≤ r) (hv : ‖v‖ = 1) (hb : ‖b‖ ≤ r)
    (hs : r ≤ ⟪v,b⟫) : b = r • v := by
  have hn : ‖r • v‖ = r := by simp [norm_smul,hv,abs_of_nonneg hr]
  have h := norm_sub_sq_real (r • v) b
  rw [hn,real_inner_smul_left] at h
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hb 2
  have hz : ‖r • v-b‖ = 0 := by nlinarith only [h,hsq,mul_le_mul_of_nonneg_left hs hr]
  exact (sub_eq_zero.mp (norm_eq_zero.mp hz)).symm

/-- Adding a Euclidean ball certifies the rolling condition at every support point. -/
noncomputable def Body.parallel (K : Set (Space n)) (compact : IsCompact K)
    (convex : Convex ℝ K) (hr : 0 ≤ r)
    (width : ∀ x ∈ K, ∀ y ∈ K, ‖x-y‖ ≤ D-2*r)
    (anchor : a ∈ K + Metric.closedBall 0 r) : Body a D r where
  carrier := K + Metric.closedBall 0 r
  compact := compact.add (isCompact_closedBall _ _)
  convex := convex.add (convex_closedBall _ _)
  anchor_mem := anchor
  diameter := by
    rintro _ ⟨x,hx,b,hb,rfl⟩ _ ⟨y,hy,c,hc,rfl⟩
    have hb' : ‖b‖ ≤ r := by simpa [Metric.mem_closedBall] using hb
    have hc' : ‖c‖ ≤ r := by simpa [Metric.mem_closedBall] using hc
    rw [show x+b-(y+c) = (x-y)+(b-c) by abel]
    linarith [width x hx y hy,norm_add_le (x-y) (b-c),norm_sub_le b c]
  rolling := by
    rintro _ ⟨x,hx,b,hb,rfl⟩ v hv hmax u hu
    have hrv : r • v ∈ Metric.closedBall (0 : Space n) r := by
      simp [Metric.mem_closedBall,norm_smul,abs_of_nonneg hr,hv]
    have h := hmax (x+r • v) ⟨x,hx,r • v,hrv,rfl⟩
    simp only [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hv,one_pow,mul_one,
      add_le_add_iff_left] at h
    have he := support_ball_eq hr hv (by simpa [Metric.mem_closedBall] using hb) h
    exact ⟨x,hx,u,by simpa [Metric.mem_closedBall] using hu,by
      change x+u = x+b-r • v+u
      rw [he,add_sub_cancel_right]⟩

theorem Body.carrier_eq_parallel (C : Body a D r) (hn : 0 < n) (hr : 0 ≤ r) :
    C.carrier = C.core + Metric.closedBall 0 r := by
  ext u
  constructor
  · intro hu
    obtain ⟨k,hk,h⟩ := C.exists_core_near C.oracle_nonempty.some hn hr hu
    exact ⟨k,hk,u-k,by simpa [Metric.mem_closedBall] using h,by change k+(u-k)=u; abel⟩
  · rintro ⟨k,hk,b,hb,rfl⟩
    exact hk _ (by simpa [Metric.mem_closedBall] using hb)

theorem Body.core_compact (C : Body a D r) (hr : 0 ≤ r) : IsCompact C.core :=
  C.compact.of_isClosed_subset C.core_closed (C.core_subset hr)

theorem Body.diam_core_eq (C : Body a D r) (hn : 0 < n) (hr : 0 ≤ r) :
    Metric.diam C.core = Metric.diam C.carrier-2*r := by
  let d := Metric.diam C.carrier
  let O := C.oracle_nonempty.some
  let v := firstDirection hn
  have hv : ‖v‖=1 := norm_firstDirection hn
  obtain ⟨k,hk,_⟩ := C.exists_core_near O hn hr C.anchor_mem
  have hball : ‖r • v‖ ≤ r := by simp [norm_smul,hv,abs_of_nonneg hr]
  have hdiam (x y : Space n) (hx : x ∈ C.carrier) (hy : y ∈ C.carrier) : ‖x-y‖ ≤ d :=
    (dist_eq_norm x y) ▸ Metric.dist_le_diam_of_mem C.compact.isBounded hx hy
  have hoff := hdiam _ _ (hk _ hball) (hk (-(r • v)) (by simpa using hball))
  rw [show k+r • v-(k+ -(r • v)) = (2*r) • v by rw [mul_smul,two_smul]; abel] at hoff
  rw [norm_smul,hv,mul_one,Real.norm_eq_abs,abs_of_nonneg (by positivity)] at hoff
  let C' : Body a d r := {C with diameter := fun x hx y hy => hdiam x y hx hy}
  apply le_antisymm
  · exact Metric.diam_le_of_forall_dist_le (sub_nonneg.mpr hoff) (fun x hx y hy => by
      rw [dist_eq_norm]; exact C'.core_width hr hoff hx hy)
  · apply sub_le_iff_le_add.mpr
    apply Metric.diam_le_of_forall_dist_le (add_nonneg Metric.diam_nonneg (by positivity))
    intro x hx y hy
    rw [C.carrier_eq_parallel hn hr] at hx hy
    obtain ⟨k,hk,b,hb,rfl⟩ := hx
    obtain ⟨l,hl,c,hc,rfl⟩ := hy
    have hb' : ‖b‖ ≤ r := by simpa [Metric.mem_closedBall] using hb
    have hc' : ‖c‖ ≤ r := by simpa [Metric.mem_closedBall] using hc
    have hh := Metric.dist_le_diam_of_mem (C.core_compact hr).isBounded hk hl
    rw [dist_eq_norm] at hh ⊢
    rw [show k+b-(l+c) = (k-l)+(b-c) by abel]
    linarith [norm_add_le (k-l) (b-c),norm_sub_le b c]

end Lemmata.RollingBallRegret
