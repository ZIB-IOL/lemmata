module

public import Lemmata.PolyhedralPPAD.Applications.PerformativePrediction.EllipsoidRound
public import Lemmata.PolyhedralPPAD.Applications.PerformativePrediction.NonexpCount

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# `lem:nonexp` and `lem:monotone` with inexact cuts and rounded ellipsoids

Manuscript: Appendix `app:algorithms`, proof of `lem:nonexp` ("with an inexact cut … the
rational implementation [GLS88] applies with a retained ball of radius `ν/16`") and the last
sentence of the proof of `lem:monotone`.

Both the oracle answers and the ellipsoid updates are inexact: the cut uses answers `ṽ(q)`
accurate to `ν²/(128(ν + ‖q − c‖ + D₂))`, and every update may be replaced by any data within
`δ ≤ (ν/16)/(20d(d+1))` of the exact central cut, enlarged by `1 + 64δ/ν` (`IsRoundRun` with
`r = ν/16`).

* `nonexp_count_round`: some center among the first `2·ellCount d (D₂+ν) (ν/16)` passes the
  test `‖ṽ(q)‖ ≤ 3ν/4`, and then `‖S(Πq) − Πq‖ ≤ ν`;
* `monotone_count_round`: the same for the oracle `monoOracle` of `lem:monotone` with field
  answers `F̃`; the projected center solves the variational inequality to `η`.
-/

namespace Lemmata.PolyhedralPPAD.Performative

open Set Metric Module
open scoped RealInnerProductSpace

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- **`lem:nonexp` with inexact cuts and rounded ellipsoid updates.** -/
theorem nonexp_count_round (hd : 0 < finrank ℝ W) {X : Set W} (hcpt : IsCompact X)
    (hX : Convex ℝ X) {P : W → W} (hP : ∀ a, P a ∈ X ∧ ∀ w ∈ X, ⟪a - P a, w - P a⟫ ≤ 0)
    {c : W} {D₂ : ℝ} (hD : ∀ x ∈ X, ‖x - c‖ ≤ D₂) {S : W → W} (hS : MapsTo S X X)
    (hnx : ∀ x ∈ X, ∀ y ∈ X, ‖S x - S y‖ ≤ ‖x - y‖) {ν : ℝ} (hν : 0 < ν) {vt : W → W}
    (hacc : ∀ q, ‖vt q - (q - S (P q))‖ ≤ ν ^ 2 / (128 * (ν + ‖q - c‖ + D₂))) {δ : ℝ}
    (hδ : 0 ≤ δ) (hδr : δ ≤ ν / 16 / (20 * finrank ℝ W * (finrank ℝ W + 1)))
    {p : ℕ → W × (W →L[ℝ] W)} (hp : IsRoundRun vt c (D₂ + ν) (ν / 16) δ p) :
    ∃ k < ellCount (finrank ℝ W) (D₂ + ν) (ν / 16) * 2,
      ‖vt (p k).1‖ ≤ 3 * ν / 4 ∧ ‖S (P (p k).1) - P (p k).1‖ ≤ ν := by
  obtain ⟨z, hz, hfix⟩ := exists_fixed_nonexp hcpt hX ⟨P c, (hP c).1⟩ hS hnx
  have hU := comp_proj_nonexp hP hnx
  have hUz : S (P z) = z := by rw [proj_fix hP hz, hfix]
  have hD₂ : 0 ≤ D₂ := (norm_nonneg _).trans (hD z hz)
  obtain ⟨k, hk, hstop⟩ := ell_stop_round_count (g := vt)
    (stop := fun q => ‖vt q‖ ≤ 3 * ν / 4) (c := c) (z := z) (R := D₂ + ν) (r := ν / 16) hd
    (by positivity) (by linarith [hD z hz]) hδ hδr
    (fun q hq => by
      have hq' : 3 * ν / 4 < ‖vt q‖ := lt_of_not_ge hq
      refine ⟨fun h0 => by rw [h0, norm_zero] at hq'; linarith, fun y hy => ?_⟩
      rw [mem_closedBall, dist_eq_norm] at hy
      have := (inexact_cut (U := fun q => S (P q)) hU hUz hν (hD z hz) (hacc q) hq' hy).2
      rw [← neg_sub, inner_neg_right]
      linarith) hp
  exact ⟨k, hk, hstop, stop_good hP hS (inexact_stop hν hD₂ (hacc _) hstop)⟩

/-- **`lem:monotone` with inexact field answers and rounded ellipsoid updates.** -/
theorem monotone_count_round (hd : 0 < finrank ℝ W) {X : Set W} (hcpt : IsCompact X)
    (hX : Convex ℝ X) {P : W → W} (hP : ∀ a, P a ∈ X ∧ ∀ w ∈ X, ⟪a - P a, w - P a⟫ ≤ 0)
    {c : W} (hc : c ∈ X) {D₂ : ℝ} (hD₂ : 0 < D₂) (hD : ∀ x ∈ X, ‖x - c‖ ≤ D₂) {F : W → W}
    {K : ℝ} (hK : 0 ≤ K) (hmono : ∀ x ∈ X, ∀ y ∈ X, 0 ≤ ⟪F x - F y, x - y⟫)
    (hlip : ∀ x ∈ X, ∀ y ∈ X, ‖F x - F y‖ ≤ K * ‖x - y‖) {η : ℝ} (hη : 0 < η) {H₀ : ℝ}
    (hH₀ : ‖F c‖ ≤ H₀) {Ft : W → W}
    (hacc : ∀ q, monoStep η D₂ K * ‖Ft (P q) - F (P q)‖
      ≤ monoPrec η D₂ K H₀ ^ 2 / (128 * (monoPrec η D₂ K H₀ + ‖q - c‖ + D₂))) {δ : ℝ}
    (hδ : 0 ≤ δ)
    (hδr : δ ≤ monoPrec η D₂ K H₀ / 16 / (20 * finrank ℝ W * (finrank ℝ W + 1)))
    {p : ℕ → W × (W →L[ℝ] W)}
    (hp : IsRoundRun (monoOracle P Ft c η D₂ K) c (D₂ + monoPrec η D₂ K H₀)
      (monoPrec η D₂ K H₀ / 16) δ p) :
    ∃ k < ellCount (finrank ℝ W) (D₂ + monoPrec η D₂ K H₀) (monoPrec η D₂ K H₀ / 16) * 2,
      ‖monoOracle P Ft c η D₂ K (p k).1‖ ≤ 3 * monoPrec η D₂ K H₀ / 4 ∧ P (p k).1 ∈ X ∧
      ∀ u ∈ X, ⟪F (P (p k).1), P (p k).1 - u⟫ ≤ η := by
  have hν := monoPrec_pos (H₀ := H₀) hη hD₂ hK ((norm_nonneg _).trans hH₀)
  obtain ⟨hS, hnx⟩ := pstep_nonexp (D₂ := D₂) (c := c) hP hK hη hmono hlip
  have hl := monoStep_pos (D₂ := D₂) hη hK
  have hacc' : ∀ q, ‖monoOracle P Ft c η D₂ K q
      - (q - pstep P (vreg F (monoMu η D₂) c) (monoStep η D₂ K) (P q))‖
      ≤ monoPrec η D₂ K H₀ ^ 2 / (128 * (monoPrec η D₂ K H₀ + ‖q - c‖ + D₂)) := by
    intro q
    refine le_trans ?_ (hacc q)
    have e : monoOracle P Ft c η D₂ K q
        - (q - pstep P (vreg F (monoMu η D₂) c) (monoStep η D₂ K) (P q))
        = pstep P (vreg F (monoMu η D₂) c) (monoStep η D₂ K) (P q)
          - pstep P (vreg Ft (monoMu η D₂) c) (monoStep η D₂ K) (P q) := by
      simp only [monoOracle]; abel
    rw [e]
    refine (step_err hP hl.le).trans (le_of_eq ?_)
    rw [show vreg F (monoMu η D₂) c (P q) - vreg Ft (monoMu η D₂) c (P q) = F (P q) - Ft (P q)
      by simp only [vreg]; abel, norm_sub_rev]
  obtain ⟨k, hk, hstop, hres⟩ := nonexp_count_round hd hcpt hX hP hD hS hnx hν hacc' hδ hδr hp
  exact ⟨k, hk, hstop, (hP _).1, mono_gap hP hc hD₂ hD hK hlip hη (hP _).1 hH₀ hres⟩

end Lemmata.PolyhedralPPAD.Performative
