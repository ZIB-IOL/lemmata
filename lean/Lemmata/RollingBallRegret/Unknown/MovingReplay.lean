module

public import Lemmata.RollingBallRegret.Unknown.MovingBody
public import Lemmata.RollingBallRegret.Unknown.ReplayPrefix
public import Mathlib.Tactic

/-! Exact deletion for the averaged oracle and isolation of a newly
active node by a gap in its deleted replay. -/

@[expose] public section
noncomputable section
namespace Lemmata.RollingBallRegret.Unknown.MovingNodes
open MeasureTheory Filter
open scoped RealInnerProductSpace
variable {n : ℕ} {ι : Type} {is : List ι} {i : ι} {a ε : ℝ} {q : Space n}
  (M : MovingNodes ι n)

def win (is : List ι) (q : Space n) (u : ℝ) :=
  Ordered.winner q (Ellipsoid.point M.e q) (M.node u) is

/-- Only names winning on a non-null set can affect an integral. -/
def Active (is : List ι) (q : Space n) (i : ι) : Prop :=
  ¬ (∀ᵐ u ∂uniform, M.win is q u ≠ some i)

theorem active_ae (is : List ι) (q : Space n) :
    ∀ᵐ u ∂uniform, ∀ i, M.win is q u = some i → M.Active is q i := by
  have h : ∀ᵐ u ∂uniform, ∀ i ∈ is, M.win is q u = some i → M.Active is q i := by
    apply (ae_ball_iff is.finite_toSet.countable).mpr
    intro i _
    by_cases ha : M.Active is q i
    · exact Eventually.of_forall fun _ _ => ha
    exact (not_not.mp ha).mono fun _ hn he => (hn he).elim
  filter_upwards [h] with u hu i he
  exact hu i (Ordered.winner_mem _ _ _ he) he

theorem witness (h : M.Active is q i) : ∃ u : ℝ, |u| ≤ 1 ∧ M.win is q u = some i := by
  by_contra! hn
  exact h (within.mono fun u hu => hn u hu)

theorem winner_point {u : ℝ} (h : M.win is q u = some i) :
    M.pick is q u = M.node u i := by
  unfold win at h
  rw [pick, Ordered.winner_eq, h]
  rfl

/-- This comparison allows even the deleted nodes' coordinates to change.
The fallback, ordering and motion of every survivor agree. -/
theorem delete_answer (G : MovingNodes ι n) (hl : is.Nodup) (ha : 0 ≤ a)
    (keep : ι → Bool) (axis : G.e = M.e)
    (stable : ∀ i ∈ is, keep i = true → ∀ u, G.node u i = M.node u i)
    (kept : q ≠ 0 → ∀ i, M.Active is q i → keep i = true) :
    (M.oracle hl ha).answer q = (G.oracle (hl.filter keep) ha).answer q := by
  by_cases hz : q = 0
  · rw [hz, Oracle.at_zero, Oracle.at_zero]
  rw [M.answer hl ha hz, G.answer _ ha hz]
  congr 1
  apply integral_congr_ae
  filter_upwards [M.active_ae is q] with u hu
  rw [pick, pick, axis]
  exact (Ordered.delete _ _ _ _ _ _ (fun i hi h => stable i hi h u)
    (fun i h => kept hz i (hu i h))).symm

/-- Translating a core point by its ball offset commutes with the mean.
A linear estimate only needs to hold for almost every winning generator. -/
theorem price (hl : is.Nodup) (ha : 0 ≤ a) (hq : q ≠ 0) {p : Space n} {B : ℝ}
    (h : ∀ᵐ u ∂uniform, ⟪p,M.pick is q u - a • unitDirection q⟫ ≤ B) :
    ⟪p,(M.oracle hl ha).answer q⟫ ≤ B := by
  have hi : Integrable (M.pick is q) uniform := (M.support hl).integrable q
  have hh := integral_mono_ae (hi.const_inner p)
    (integrable_const (B + ⟪p,a • unitDirection q⟫)) (h.mono fun u hu => by
      rw [inner_sub_right] at hu
      exact sub_le_iff_le_add.mp hu)
  rw [integral_inner hi, integral_const, probReal_univ, one_smul] at hh
  rw [M.answer hl ha hq, inner_sub_right]
  exact sub_le_iff_le_add.mpr hh

variable (hq : ‖q‖ = 1) (hs : ∀ j, |M.slope j| ≤ ε)

include hq hs in
theorem movement (i : ι) {u : ℝ} (hu : |u| ≤ 1) :
    |⟪q,M.node u i⟫ - ⟪q,M.node 0 i⟫| ≤ ε := by
  have hp := abs_real_inner_le_norm q M.e
  rw [hq, M.unit, one_mul] at hp
  rw [affine, affine, mul_zero, add_zero, add_sub_cancel_left, abs_mul, abs_mul]
  simpa using mul_le_mul (mul_le_mul (hs i) hp (abs_nonneg _) ((abs_nonneg _).trans (hs i)))
    hu (abs_nonneg _) (by have := (abs_nonneg _).trans (hs i); positivity)

theorem compare (is : List ι) {u v : ℝ}
    (h : ∀ j, ⟪q,M.node u j⟫ ≤ ⟪q,M.node v j⟫ + ε) (hε : 0 ≤ ε) :
    ⟪q,M.pick is q u⟫ ≤ ⟪q,M.pick is q v⟫ + ε := by
  rcases M.pick_mem is q v with he | ⟨j,hj,he⟩
  · rw [he]; exact (M.pick_base is q u).trans (le_add_of_nonneg_right hε)
  rw [← he]
  exact (M.pick_node hj q u).trans (h j)

include hq hs in
/-- If a new active name is the only active name removed, and its
unperturbed score misses the deleted tie interval, it wins alone.
No independence is needed for this deterministic implication. -/
theorem isolated (keep : ι → Bool) (hi : M.Active is q i)
    (survive : ∀ j, M.Active is q j → j ≠ i → keep j = true)
    (gap : 2 * ε < |⟪q,M.node 0 i⟫ - ⟪q,M.pick (is.filter keep) q 0⟫|) :
    ∀ᵐ u ∂uniform, M.win is q u = some i := by
  have hε := (abs_nonneg _).trans (hs i)
  let js := is.filter keep
  obtain ⟨v,hv,hw⟩ := M.witness hi
  have him : i ∈ is := Ordered.winner_mem _ _ _ hw
  have hm : ⟪q,M.node v i⟫ ≤ ⟪q,M.pick js q v⟫ := by
    rw [← M.winner_point hw]
    exact Ordered.filtered_min _ _ _ _ _
  have hv' := M.compare (q := q) js (u := v) (v := 0)
    (fun j => sub_le_iff_le_add'.mp (abs_le.mp (M.movement hq hs j hv)).2) hε
  change 2 * ε < |⟪q,M.node 0 i⟫ - ⟪q,M.pick js q 0⟫| at gap
  have below : ⟪q,M.node 0 i⟫ + 2 * ε < ⟪q,M.pick js q 0⟫ := by
    rcases lt_abs.mp gap with h | h <;> linarith [(abs_le.mp (M.movement hq hs i hv)).1]
  filter_upwards [M.active_ae is q, within] with u hu hu'
  by_contra hn
  have he : M.pick js q u = M.pick is q u := by
    exact Ordered.delete _ _ _ _ _ _ (fun _ _ _ => rfl)
      (fun j h => survive j (hu j h) (by rintro rfl; exact hn h))
  have hu₀ := M.compare (q := q) js (u := 0) (v := u) (fun j => by
    linarith [(abs_le.mp (M.movement hq hs j hu')).1]) hε
  rw [he] at hu₀
  linarith only [hu₀, below, M.pick_node him q u, (abs_le.mp (M.movement hq hs i hu')).2]

theorem single_answer (hl : is.Nodup) (ha : 0 ≤ a) (hne : q ≠ 0)
    (h : ∀ᵐ u ∂uniform, M.win is q u = some i) :
    (M.oracle hl ha).answer q = M.x i - a • unitDirection q := by
  rw [M.answer hl ha hne, ← M.node_mean i]
  exact congrArg (· - a • unitDirection q) (integral_congr_ae
    (h.mono fun _ hu => M.winner_point hu))

end Lemmata.RollingBallRegret.Unknown.MovingNodes
end
