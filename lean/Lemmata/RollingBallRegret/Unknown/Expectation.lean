module

public import Lemmata.RollingBallRegret.Unknown.Interaction
public import Mathlib.Tactic

/-! Best comparators and finite averages for oblivious convex feedback. -/

@[expose] public section
namespace Lemmata.RollingBallRegret.Unknown
open MeasureTheory Minimax Finset
variable {n T m : ℕ} {D L r b : ℝ} {S : Type*} [MeasurableSpace S]
  {μ : Measure S} {A : RandomStrategy S n m}

namespace Oblivious
variable (e : Oblivious n T D L r)

theorem loss_diff {t : ℕ} (ht : t < T) (x y : Space n) :
    |(e.loss t).value x - (e.loss t).value y| ≤ L * ‖x - y‖ := by
  have one (u v : Space n) : (e.loss t).value u - (e.loss t).value v ≤ L * ‖u - v‖ :=
    ((e.loss t).support u v).trans ((real_inner_le_norm ..).trans
      (mul_le_mul_of_nonneg_right (e.bounded t ht u) (norm_nonneg _)))
  exact abs_sub_le_iff.mpr ⟨one x y, by simpa only [norm_sub_rev y x] using one y x⟩

theorem continuous_value {t : ℕ} (ht : t < T) : Continuous (e.loss t).value := by
  let c : NNReal := ⟨L, (norm_nonneg _).trans (e.bounded t ht 0)⟩
  apply LipschitzWith.continuous (K := c)
  exact lipschitzWith_iff_dist_le_mul.mpr fun x y => by
    rw [Real.dist_eq, dist_eq_norm]
    exact e.loss_diff ht x y

noncomputable def gap (P : Strategy (Space n) m) (u : Space n) :=
  ∑ t ∈ range T, ((e.loss t).value ((e.game m).run P t).play - (e.loss t).value u)

/-- One best comparator works for all seeds, even though the gradients
observed by different seeds may differ. -/
theorem best :
    ∃ u ∈ e.body.carrier, ∀ P : Strategy (Space n) m,
      (e.game m).regret P = e.gap P u ∧ ∀ v ∈ e.body.carrier, e.gap P v ≤ e.gap P u := by
  let f (v : Space n) := ∑ t ∈ range T, (e.loss t).value v
  have cf : Continuous f := continuous_finsetSum _ fun t ht => e.continuous_value (mem_range.mp ht)
  obtain ⟨u, hu, hm⟩ := e.body.compact.exists_isMinOn ⟨_, e.body.anchor_mem⟩ cf.continuousOn
  refine ⟨u, hu, fun P => ?_⟩
  have h (v) (hv : v ∈ e.body.carrier) : e.gap P v ≤ e.gap P u := by
    simp only [gap, sum_sub_distrib, sub_le_sub_iff_left]
    exact isMinOn_iff.mp hm v hv
  refine ⟨?_, h⟩
  unfold AdaptiveInstance.regret
  simp_rw [e.run_loss]
  change (⨆ v : e.body.carrier, e.gap P v) = e.gap P u
  let : Nonempty e.body.carrier := ⟨⟨u, hu⟩⟩
  exact le_antisymm (ciSup_le fun v => h v v.property)
    (le_ciSup_of_le ⟨_, Set.forall_mem_range.mpr (fun v => h v v.property)⟩ ⟨u, hu⟩ le_rfl)

theorem gap_le (P : Strategy (Space n) m) {u : Space n} (hu : u ∈ e.body.carrier) :
    e.gap P u ≤ (e.game m).regret P := by
  obtain ⟨v, _, h⟩ := e.best (m := m)
  exact (h P).2 u hu |>.trans_eq (h P).1.symm

theorem gap_bound (P : Strategy (Space n) m)
    (hp : ∀ t < T, ((e.game m).run P t).play ∈ e.body.carrier)
    {u : Space n} (hu : u ∈ e.body.carrier) : |e.gap P u| ≤ T * (L * D) := by
  unfold gap
  apply (abs_sum_le_sum_abs ..).trans
  apply le_trans (sum_le_card_nsmul _ _ (L * D) ?_)
  · simp
  intro t ht
  have ht' := mem_range.mp ht
  exact (e.loss_diff ht' _ _).trans (mul_le_mul_of_nonneg_left
    (e.body.diameter _ (hp t ht') _ hu) ((norm_nonneg _).trans (e.bounded t ht' u)))

theorem integrable_of_feasible [IsProbabilityMeasure μ]
    (hf : ∀ t < T, ∀ᵐ s ∂μ, ((e.game m).run (A.policy s) t).play ∈ e.body.carrier) :
    Integrable (fun s => (e.game m).regret (A.policy s)) μ := by
  obtain ⟨u, hu, h⟩ := e.best (m := m)
  simp_rw [fun P => (h P).1]
  have hm : Measurable (fun s => e.gap (A.policy s) u) := by
    exact Finset.measurable_fun_sum _ fun t ht =>
      (((e.continuous_value (mem_range.mp ht)).measurable.comp
        (e.measurable_round A t).2).sub measurable_const)
  refine ⟨hm.aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := T * (L * D)) ?_⟩
  have hf : ∀ᵐ s ∂μ, ∀ t ∈ range T, ((e.game m).run (A.policy s) t).play ∈ e.body.carrier :=
    (Finset.eventually_all (range T)).mpr fun t ht => hf t (mem_range.mp ht)
  filter_upwards [hf] with s hs
  rw [Real.norm_eq_abs]
  exact e.gap_bound _ (fun t ht => hs t (mem_range.mpr ht)) hu

theorem integrable [IsProbabilityMeasure μ] (cert : CertifiedAE μ A T D L) (hr : 0 < r) :
    Integrable (fun s => (e.game m).regret (A.policy s)) μ := by
  exact e.integrable_of_feasible (cert.feasible hr e)

end Oblivious

variable {I : Type} [Fintype I] {E : I → Oblivious n T D L r}

/-- Intersect only the finitely many events used by the distribution.
No pathwise certification assumption on all seeds is needed. -/
theorem expected_of_hull [IsProbabilityMeasure μ]
    (hh : ∀ᵐ s ∂μ, ∀ i, ∀ t < T, (((E i).game m).run (A.policy s) t).play ∈
      hull 0 (prefixReply (((E i).game m).trace (A.policy s)) (t + 1)))
    (avg : ∀ P : Strategy (Space n) m,
      (∀ i, ∀ t < T, (((E i).game m).run P t).play ∈
        hull 0 (prefixReply (((E i).game m).trace P) (t + 1))) →
      (Fintype.card I : ℝ) * b ≤ ∑ i, ((E i).game m).regret P) :
    (Fintype.card I : ℝ) * b ≤ ∑ i, (E i).expected μ A := by
  have hi (i : I) := (E i).integrable_of_feasible (μ := μ) (A := A) (by
    intro t ht
    filter_upwards [hh] with s hs
    exact hull_subset (E i).oracle ((consistent_iff _ _ _ _).mp
      (((E i).game m).consistent (A.policy s) (t + 1))) (hs i t ht))
  have he := integral_mono_ae (integrable_const _) (integrable_finsetSum _ (fun i _ => hi i))
    (hh.mono fun s hs => avg (A.policy s) hs)
  rw [integral_finsetSum _ (fun i _ => hi i)] at he
  simpa only [Oblivious.expected, integral_const, probReal_univ, one_smul] using he

theorem hard_of_hull (hr : 0 < r) (exactGeom : ∀ i, (E i).Exact)
    (avg : ∀ P : Strategy (Space n) m,
      (∀ i, ∀ t < T, (((E i).game m).run P t).play ∈
        hull 0 (prefixReply (((E i).game m).trace P) (t + 1))) →
      (Fintype.card I : ℝ) * b ≤ ∑ i, ((E i).game m).regret P) :
    Hard E m b := by
  refine ⟨exactGeom, ?_⟩
  intro S ms μ prob A cert
  exact expected_of_hull (ae_all_iff.mpr fun i => certifiedAE_iff.mp cert r hr (E i)) avg

theorem Hard.fixed [Nonempty I] (hard : Hard E m b) {S : Type} [MeasurableSpace S]
    {μ : Measure S} [IsProbabilityMeasure μ] {A : RandomStrategy S n m}
    (cert : CertifiedAE μ A T D L) : ∃ i, b ≤ (E i).expected μ A := by
  by_contra! h
  have below := sum_lt_sum_of_nonempty (s := (univ : Finset I)) univ_nonempty (fun i _ => h i)
  simp only [sum_const, card_univ, nsmul_eq_mul] at below
  exact (hard.2 S _ μ A cert).not_gt below

theorem LowerAt.mono {d d' : ℕ} {b' : ℝ} (h : LowerAt T m D L r d b)
    (hd : d ≤ d') (hb : b' ≤ b) : LowerAt T m D L r d' b' := by
  obtain ⟨n, hn, hd₀, I, fi, ne, E, geom, hard⟩ := h
  exact ⟨n, hn, hd₀.trans hd, I, fi, ne, E, geom, fun S ms μ prob A cert =>
    (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)).trans (hard S ms μ A cert)⟩

end Lemmata.RollingBallRegret.Unknown
