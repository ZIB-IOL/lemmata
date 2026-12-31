module

public import Lemmata.RollingBallRegret.Unknown.UniqueGeometry
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Tactic

/-! Exact finite certification when all nonzero objectives have unique minimizers. -/

@[expose] public section
namespace Lemmata.RollingBallRegret.Unknown
open Filter
open scoped RealInnerProductSpace Pointwise
variable {n : ℕ} {a : Space n} {D r b : ℝ} {C : Body a D r}
  {ι : Type*} {q y : ι → Space n} {x : Space n}

/-- Move the center far down the separating normal. All the finitely many
generators become strictly closer to the center than the excluded point. -/
theorem separating_ball {S : Set (Space n)} (hf : S.Finite) (hne : S.Nonempty)
    (hx : x ∉ convexHull ℝ S) :
    ∃ c : Space n, ∃ R : ℝ, convexHull ℝ S ⊆ Metric.closedBall c R ∧ R < dist x c := by
  obtain ⟨f, u, hu, hux⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ S) (hf.isClosed_convexHull ℝ) hx
  obtain ⟨v, rfl⟩ := (InnerProductSpace.toDual ℝ (Space n)).surjective f
  simp only [InnerProductSpace.toDual_apply_apply] at hu hux
  have he : ∀ᶠ t : ℝ in atTop, ∀ z ∈ S, dist z (-(t • v)) < dist x (-(t • v)) := by
    apply (eventually_all_finite hf).mpr
    intro z hz
    have hg : 0 < 2 * (⟪v,x⟫ - ⟪v,z⟫) := by
      linarith [hu z (subset_convexHull ℝ S hz)]
    filter_upwards [eventually_gt_atTop ((‖z‖ ^ 2 - ‖x‖ ^ 2) / (2 * (⟪v,x⟫ - ⟪v,z⟫)))]
      with t ht
    have h := (div_lt_iff₀ hg).mp ht
    rw [dist_eq_norm, dist_eq_norm, sub_neg_eq_add, sub_neg_eq_add, add_comm z, add_comm x]
    apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
    rw [norm_add_sq_real, norm_add_sq_real, real_inner_smul_left, real_inner_smul_left]
    linarith
  obtain ⟨t, ht⟩ := he.exists
  let c := -(t • v)
  obtain ⟨z, hz, hm⟩ := hf.isCompact.exists_isMaxOn hne
    (f := fun z => dist z c) (by fun_prop)
  exact ⟨c, dist z c, convexHull_min (fun p hp => isMaxOn_iff.mp hm p hp)
    (convex_closedBall c _), ht z hz⟩

/-- Only promised bodies are tested, including in the comparison class. -/
def uniqueCertifiedSet (a : Space n) (D : ℝ) (q y : ι → Space n) : Set (Space n) :=
  {z | ∀ b : ℝ, 0 < b → ∀ (B : Body a D b), UniqueMin B → ∀ F : Oracle B,
    (∀ i, F.answer (q i) = y i) → z ∈ B.carrier}

/-- Restricting to a subbody containing the answers forces every selector
to reproduce them. At zero this uses the common anchor. -/
theorem UniqueMin.restrict (hC : UniqueMin C) (O : Oracle C) {B : Body a D b}
    (F : Oracle B) (hsub : B.carrier ⊆ C.carrier) {d : Space n}
    (hd : O.answer d ∈ B.carrier) : F.answer d = O.answer d := by
  by_cases hz : d = 0
  · rw [hz, O.at_zero, F.at_zero]
  exact hC d hz _ (hsub (F.feasible d)) _ (O.feasible d)
    (fun z hz => (F.minimizes d _ hd).trans (O.minimizes d z hz)) (O.minimizes d)

/-- Intersect the reduced core with a ball enlarged just enough to contain
the chosen centers. Restoring the radius costs a second margin of size b. -/
theorem unique_cut [Finite ι] (hn : 0 < n) (hC : UniqueMin C) (O : Oracle C)
    (h : ∀ i, O.answer (q i) = y i) (hb : 0 < b) (hbr : b ≤ r)
    {c : Space n} {R : ℝ} (hball : hull a y ⊆ Metric.closedBall c R) :
    ∃ (B : Body a D b) (F : Oracle B), UniqueMin B ∧ Measurable F.answer ∧
      (∀ i, F.answer (q i) = y i) ∧ B.carrier ⊆ C.carrier ∧
      B.carrier ⊆ Metric.closedBall c (R + 2 * b) := by
  let S := insert a (Set.range y)
  let A := C.reduceRadius hb.le hbr
  have hf : S.Finite := (Set.finite_range y).insert a
  have hs : S ⊆ C.carrier := (subset_convexHull ℝ S).trans (hull_subset O h)
  obtain ⟨P, _, hk, hcover, hnear⟩ := finite_centers A hn hb.le hf hs
  have step {u v : Space n} {d : ℝ} (hu : u ∈ Metric.closedBall c d)
      (hv : v ∈ Metric.closedBall 0 b) : u + v ∈ Metric.closedBall c (d + b) := by
    simp only [Metric.mem_closedBall, dist_eq_norm, sub_zero] at hu hv ⊢
    rw [show u + v - c = u - c + v by abel]
    exact (norm_add_le ..).trans (add_le_add hu hv)
  let K := A.core ∩ Metric.closedBall c (R + b)
  have hc : IsCompact K := (A.core_compact hb.le).inter_right Metric.isClosed_closedBall
  have hsc : StrictConvex ℝ K :=
    (strict_core (C := A) (hC.strict hn (hb.trans_le hbr))).inter (strictConvex_closedBall ..)
  have width : ∀ u ∈ K, ∀ v ∈ K, ‖u - v‖ ≤ D - 2 * b :=
    fun _ hu _ hv => A.core_width hb.le (A.twice_radius_le hn hb.le) hu.1 hv.1
  have hS : S ⊆ K + Metric.closedBall 0 b := by
    intro z hz
    obtain ⟨u, hu, v, hv, rfl⟩ := hcover hz
    refine ⟨u, ⟨hk hu, ?_⟩, v, hv, rfl⟩
    obtain ⟨p, hp, w, hw, rfl⟩ := hnear hu
    exact step (hball hp) hw
  let B := Body.parallel K hc hsc.convex hb.le width (hS (Set.mem_insert a _))
  have hB : UniqueMin B := UniqueMin.of_strict (hsc.add (strictConvex_closedBall ..))
  have sub : B.carrier ⊆ C.carrier := by
    rintro _ ⟨u, hu, v, hv, rfl⟩
    exact hu.1 v (by simpa [Metric.mem_closedBall] using hv)
  let F := B.oracle_nonempty.some
  refine ⟨B, F, hB, hB.measurable F, fun i => (hC.restrict O F sub ?_).trans (h i), sub, ?_⟩
  · rw [h i]
    exact hS (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
  · rintro _ ⟨u, hu, v, hv, rfl⟩
    rw [show R + 2 * b = R + b + b by ring]
    exact step hu.2 hv

/-- For every sufficiently small positive radius there is one promised
subbody agreeing on the whole record and excluding the specified point. -/
theorem unique_exclusion [Finite ι] (hr : 0 < r) (hC : UniqueMin C) (O : Oracle C)
    (h : ∀ i, O.answer (q i) = y i) (hx : x ∉ hull a y) :
    ∃ δ : ℝ, 0 < δ ∧ δ < r ∧ ∀ b : ℝ, 0 < b → b ≤ δ →
      ∃ (B : Body a D b) (F : Oracle B), UniqueMin B ∧ Measurable F.answer ∧
        (∀ i, F.answer (q i) = y i) ∧ B.carrier ⊆ C.carrier ∧ x ∉ B.carrier := by
  have ha : a ∈ insert a (Set.range y) := Set.mem_insert _ _
  have hn : 0 < n := by
    by_contra! h0
    have : n = 0 := by omega
    subst n
    exact hx (by rw [Subsingleton.elim x a]; exact subset_convexHull ℝ _ ha)
  obtain ⟨c, R, hball, hgap⟩ := separating_ball ((Set.finite_range y).insert a) ⟨a, ha⟩ hx
  let δ := min (r / 2) ((dist x c - R) / 3)
  have hd : δ < r := (min_le_left ..).trans_lt (by linarith)
  refine ⟨δ, lt_min (by positivity) (by linarith), hd, ?_⟩
  intro b hb hbd
  obtain ⟨B, F, hB, hm, he, hs, hc⟩ := unique_cut hn hC O h hb (hbd.trans hd.le) hball
  refine ⟨B, F, hB, hm, he, hs, fun hmem => ?_⟩
  have hdist := Metric.mem_closedBall.mp (hc hmem)
  linarith [hbd.trans (min_le_right ..)]

theorem unique_hull_certification [Finite ι] (hr : 0 < r) (hC : UniqueMin C)
    (O : Oracle C) (h : ∀ i, O.answer (q i) = y i) :
    uniqueCertifiedSet a D q y = hull a y := by
  refine Set.Subset.antisymm ?_ (fun _ hz _ _ _ _ F he => hull_subset F he hz)
  intro z hz
  by_contra hno
  obtain ⟨δ, hd, _, hcut⟩ := unique_exclusion hr hC O h hno
  obtain ⟨B, F, hB, _, he, _, hnot⟩ := hcut δ hd le_rfl
  exact hnot (hz δ hd B hB F he)

end Lemmata.RollingBallRegret.Unknown
