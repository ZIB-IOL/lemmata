module

public import Lemmata.PolyhedralPPAD.Applications.PerformativePrediction.LowerGeometry

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! The three separate search relations of `thm:perflower` and their common reduction.
Only the deployment is returned. Retraining in the residual and risk specifications
is the exact minimizer, which exists uniquely on every promised domain. -/

noncomputable section
namespace Lemmata.PolyhedralPPAD.Performative.Lower

inductive Task
  | gap
  | residual
  | improvement

def Cutoff (ρ c : ℝ) : Prop :=
  0 < c ∧ c < min (ρ / 128) (ρ ^ 2 / (2 * 128 ^ 2))

variable {ι : Type} [Fintype ι]

def Answer (t : Task) (X : Set (ι ⊕ Fin 2 → ℝ)) (M : Matching ι)
    (D s α c : ℝ) (x : ι ⊕ Fin 2 → ℝ) : Prop :=
  x ∈ X ∧ match t with
    | .gap => FirstOrderLE X M α s x (c * α * s * D ^ 2)
    | .residual => ∃ p, IsRetrain X M α s x p ∧ l2 (x - p) ≤ c * s * D
    | .improvement => ∃ p, IsRetrain X M α s x p ∧
        risk M α s x x - risk M α s x p ≤ c * α * s ^ 2 * D ^ 2

variable [DecidableEq ι] {P : Set (ι → ℝ)} {θ D s α c ρ : ℝ}

/-- The domain, deterministic data and quadratic risk of the theorem.
The point-mass Wasserstein distance is the distance between the atoms.
The first-order remainder and the two gradient lengths use the same `α`. -/
structure Promises (X : Set (ι ⊕ Fin 2 → ℝ)) (M : Matching ι) (D s α : ℝ) : Prop where
  pos : 0 < D ∧ 0 < s ∧ s ≤ 1 ∧ 0 < α
  nonempty : X.Nonempty
  compact : IsCompact X
  convex : Convex ℝ X
  upper : ∀ x ∈ X, ∀ y ∈ X, l2 (x - y) ≤ D
  lower : ∃ x ∈ X, ∃ y ∈ X, D / 2 ≤ l2 (x - y)
  lip : ∀ x y, l2 (datum M s x - datum M s y) ≤ (1 + s) * l2 (x - y)
  actual : 1 + s / 3 ≤ sensitivity X M s ∧ sensitivity X M s ≤ 1 + s
  expansion : ∀ x u v, risk M α s x v = risk M α s x u + dot (grad M α s x u) (v - u) +
    α / 2 * l2 (v - u) ^ 2
  gradient : ∀ x y u v,
    l2 (grad M α s x u - grad M α s x v) = α * l2 (u - v) ∧
    l2 (grad M α s x u - grad M α s y u) = α * l2 (datum M s x - datum M s y)
  retrain : ∀ x, ∃! p, IsRetrain X M α s x p

theorem promises (hne : P.Nonempty) (hc : IsCompact P) (hv : Convex ℝ P) (hb : P ⊆ cube ι)
    (M : Matching ι) (hn : 0 < Fintype.card ι)
    (hD : 0 < D) (hs : 0 < s) (hs1 : s ≤ 1) (hα : 0 < α)
    (ht : θ = D / (4 * ⌈Real.sqrt (Fintype.card ι)⌉₊)) :
    Promises (dom P θ D) M D s α := by
  obtain ⟨x, hx, y, hy, hd, -⟩ := feasible_pair hne θ hD M s
  have hb' := (theta_bounds hn hD).1
  rw [← ht] at hb'
  refine ⟨⟨hD, hs, hs1, hα⟩, ⟨x, hx⟩, compact_dom hc _ _, dom_convex hv _ _,
    fun a ha b h => (diameter_upper hb hD hb' ha h).trans (by linarith),
    ⟨x, hx, y, hy, ?_⟩, datum_lipschitz M hs.le, actual_sensitivity hne θ hD M hs.le,
    risk_expansion M α s, gradient_lengths M hα s,
    retrain_exists_unique (compact_dom hc _ _) ⟨x, hx⟩ (dom_convex hv _ _) M hα s⟩
  nlinarith [l2_nonneg (x - y)]

/-- Any one of the three tasks suffices to solve the source VI. -/
theorem answer_sound (hb : P ⊆ cube ι) (hv : Convex ℝ P) {M : Matching ι}
    (hn : 0 < Fintype.card ι) (hc : Cutoff ρ c)
    (ht : θ = D / (4 * ⌈Real.sqrt (Fintype.card ι)⌉₊))
    (h : Promises (dom P θ D) M D s α) {t : Task} {x : ι ⊕ Fin 2 → ℝ}
    (hx : Answer t (dom P θ D) M D s α c x) : SolvesVI P M ρ (decode θ x) := by
  obtain ⟨hD, hs, hs1, hα⟩ := h.pos
  obtain ⟨hc0, hlt⟩ := hc
  obtain ⟨hc1, hc2⟩ := lt_min_iff.mp hlt
  have aux := fun p (hp : IsRetrain (dom P θ D) M α s x p) =>
    perflower_sound hb hv M hn hc0 hc1 (by linarith : 2 * 128 ^ 2 * c < ρ ^ 2)
      hα hs hs1 hD ht hx.1 hp
  cases t with
  | gap =>
    obtain ⟨p, hp, -⟩ := h.retrain x
    exact ⟨(aux p hp).1, (aux p hp).2.1 hx.2⟩
  | residual =>
    obtain ⟨p, hp, hl⟩ := hx.2
    exact ⟨(aux p hp).1, (aux p hp).2.2.1 hl⟩
  | improvement =>
    obtain ⟨p, hp, hl⟩ := hx.2
    exact ⟨(aux p hp).1, (aux p hp).2.2.2 hl⟩

/-- At the zero corner there is no contribution from the extra pair. -/
theorem lift_gap (M : Matching ι) (θ D : ℝ) (hs : 0 < s) (hα : 0 < α)
    {η : ℝ} {u : ι → ℝ} (hu : ∀ v ∈ P, dot (v - u) (M.apply u) ≤ η) :
    FirstOrderLE (dom P θ D) M α s (joinPoint θ u 0) (α * s * θ ^ 2 * η) := by
  let x := joinPoint θ u 0
  rintro y ⟨⟨v, hv, he⟩, -⟩
  have hr : res (x - y) = θ • (u - v) := by
    change θ • u - res y = _
    rw [he, smul_sub]
  have hm : res ((ext M).apply x) = θ • M.apply u := by
    rw [← Matching.apply_smul]
    exact funext (ext_apply_inl M x)
  have hg : grad M α s x x = -(α * s) • (ext M).apply x := by
    funext j
    simp only [grad, datum, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Pi.add_apply]
    ring
  change dot (grad M α s x x) (x - y) ≤ _
  rw [hg, dot_smul_left, dot_sum_type, hr, hm, dot_smul_left, dot_smul_right,
    ext_apply_inr0, ext_apply_inr1, dot_comm (M.apply u), ← neg_sub v u, dot_neg_left]
  rw [show x (.inr 0) = 0 from rfl]
  linarith only [mul_le_mul_of_nonneg_left (hu v hv) (show 0 ≤ α * s * θ ^ 2 by positivity)]

/-- An unnormalized source error at most `(c²/2)s` gives a simultaneous answer.
This precision depends on the bit length of `s`, even when `D` or `α` is tiny. -/
theorem lift_answers {M : Matching ι} (h : Promises (dom P θ D) M D s α)
    (hv : Convex ℝ P) (ht : θ ^ 2 ≤ D ^ 2) (hc : 0 < c) (hc1 : c ≤ 1)
    {u : ι → ℝ} (hu : u ∈ P) (he : ∀ v ∈ P, dot (v - u) (M.apply u) ≤ c ^ 2 / 2 * s) :
    ∀ t, Answer t (dom P θ D) M D s α c (joinPoint θ u 0) := by
  obtain ⟨hD, hs, hs1, hα⟩ := h.pos
  let x := joinPoint θ u 0
  have hx : x ∈ dom P θ D := join_mem hu fun _ => ⟨le_rfl, half_pos hD |>.le⟩
  obtain ⟨p, hp, -⟩ := h.retrain x
  have hg : FirstOrderLE (dom P θ D) M α s x (α / 2 * (c * s * D) ^ 2) := by
    apply (lift_gap M θ D hs hα he).mono
    linarith only [mul_le_mul_of_nonneg_left ht (show 0 ≤ α * c ^ 2 * s ^ 2 by positivity)]
  have hi : risk M α s x x - risk M α s x p ≤ α / 2 * (c * s * D) ^ 2 := by
    have hh := risk_expansion M α s x x p
    rw [← neg_sub x p, dot_comm, dot_neg_left, dot_comm, l2_neg] at hh
    linarith only [hh, hg p hp.1, mul_nonneg hα.le (sq_nonneg (l2 (x - p)))]
  have hsmall : α / 2 * (c * s * D) ^ 2 ≤ c * α * s ^ 2 * D ^ 2 := by
    linarith only [mul_le_mul_of_nonneg_right (show c ^ 2 ≤ 2 * c by nlinarith)
      (show 0 ≤ α * s ^ 2 * D ^ 2 by positivity)]
  intro t
  refine ⟨hx, ?_⟩
  cases t with
  | gap =>
    apply hg.mono
    exact hsmall.trans (by
      rw [mul_assoc (c * α), mul_assoc (c * α)]
      gcongr; nlinarith)
  | residual =>
    refine ⟨p, hp, ?_⟩
    exact (pow_le_pow_iff_left₀ (l2_nonneg _) (by positivity) two_ne_zero).mp
      (le_of_mul_le_mul_left ((risk_ge hv M hα hx hp).trans hi) (by positivity))
  | improvement => exact ⟨p, hp, hi.trans hsmall⟩

end Lemmata.PolyhedralPPAD.Performative.Lower
