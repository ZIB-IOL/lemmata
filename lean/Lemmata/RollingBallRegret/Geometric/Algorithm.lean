module

public import Lemmata.RollingBallRegret.Geometric.Correction
public import Mathlib.Tactic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Algorithm 1: online gradient steps with geometric corrections

`tex/addenda/inner_radius_geometric.tex`, Algorithm 1, as a `Strategy` of the
public game in `Lemmata.RollingBallRegret.Statement`.

Rounds are indexed from `0` (the anchor round, paper round 1). Round `1`
(paper round 2) spends its first slot on the initializing query `e`, and
plays the recovered core point. Every later round runs `m` correction slots,
plays the clipping of `z` to the certified ball, and then takes one
gradient step on `z`. The strategy is a deterministic function of the
transcript; the state `(z, k)` is recomputed from it.
-/

@[expose] public section
namespace Lemmata.RollingBallRegret.Geometric

open scoped RealInnerProductSpace

variable {n m : ℕ}

abbrev State (n : ℕ) := Space n × Space n

/-- One correction slot: correct when `z` is outside the ball. -/
noncomputable def slotStep (D r : ℝ) (p : State n) (y : Space n) : State n :=
  if r < sep p then corr D r p y else p

/-- The query of one slot. Inactive slots make the dummy query `0`. -/
noncomputable def slotQuery (r : ℝ) (p : State n) : Space n :=
  if r < sep p then corrQuery p else 0

/-- The state after `j` slots, given the replies of the round. -/
noncomputable def runSlots (D r : ℝ) (p : State n) (rep : ℕ → Space n) : ℕ → State n
  | 0 => p
  | j + 1 => slotStep D r (runSlots D r p rep j) (rep j)

/-- Definition 4: the clipping of `z` to `k + r𝔹`. -/
noncomputable def clipPlay (r : ℝ) (p : State n) : Space n := p.2 + clip r (p.1 - p.2)

/-- Extend a finite list of replies by zeros. -/
def ext {E : Type*} [Zero E] {j : ℕ} (f : Fin j → E) : ℕ → E :=
  fun i => if h : i < j then f ⟨i, h⟩ else 0

/-- The state after the correction slots of round `t`, from its start state.
Round `1` instead recovers the first core point `y₀ + r e`. -/
noncomputable def roundEnd (D r : ℝ) (e : Space n) (t : ℕ) (p : State n)
    (rep : ℕ → Space n) : State n :=
  if t = 1 then (rep 0 + r • e, rep 0 + r • e) else runSlots D r p rep m

/-- The state before round `t`'s slots, recomputed from completed rounds. -/
noncomputable def start (D r η : ℝ) (e : Space n) (ω : ℕ → Round (Space n) m) : ℕ → State n
  | 0 => (0, 0)
  | t + 1 =>
    let q := roundEnd (m := m) D r e t (start D r η e ω t) (ext (ω t).1)
    (q.1 - η • (ω t).2, q.2)

theorem runSlots_congr (D r : ℝ) (p : State n) {rep rep' : ℕ → Space n} :
    ∀ j, (∀ i < j, rep i = rep' i) → runSlots D r p rep j = runSlots D r p rep' j
  | 0, _ => rfl
  | j + 1, h => by
    simp only [runSlots, runSlots_congr D r p j (fun i hi => h i (by omega)), h j (by omega)]

theorem start_congr (D r η : ℝ) (e : Space n) {ω ω' : ℕ → Round (Space n) m} :
    ∀ t, (∀ s < t, ω s = ω' s) → start D r η e ω t = start D r η e ω' t
  | 0, _ => rfl
  | t + 1, h => by
    simp only [start, start_congr D r η e t (fun s hs => h s (by omega)), h t (by omega)]

/-! ## Measurability -/

theorem measurable_corr (D r : ℝ) :
    Measurable (fun x : State n × Space n => corr D r x.1 x.2) := by
  unfold corr stepSize; fun_prop

theorem measurable_slotStep (D r : ℝ) :
    Measurable (fun x : State n × Space n => slotStep D r x.1 x.2) := by
  unfold slotStep sep
  exact Measurable.ite (measurableSet_lt measurable_const (by fun_prop))
    (measurable_corr D r) measurable_fst

theorem measurable_slotQuery (r : ℝ) : Measurable (slotQuery (n := n) r) := by
  unfold slotQuery sep corrQuery
  exact Measurable.ite (measurableSet_lt measurable_const (by fun_prop)) (by fun_prop)
    measurable_const

theorem measurable_runSlots (D r : ℝ) (j : ℕ) :
    Measurable (fun x : State n × (ℕ → Space n) => runSlots D r x.1 x.2 j) := by
  induction j with
  | zero => exact measurable_fst
  | succ j ih =>
    have h := (measurable_slotStep (n := n) D r).comp
      (ih.prodMk ((measurable_pi_apply j).comp measurable_snd))
    exact h

theorem measurable_ext {E : Type*} [Zero E] [MeasurableSpace E] {j : ℕ} :
    Measurable (ext : (Fin j → E) → ℕ → E) := by
  apply measurable_pi_iff.mpr; intro i; unfold ext
  split
  · exact measurable_pi_apply _
  · exact measurable_const

theorem measurable_roundEnd (D r : ℝ) (e : Space n) (t : ℕ) :
    Measurable (fun x : State n × (ℕ → Space n) => roundEnd (m := m) D r e t x.1 x.2) := by
  unfold roundEnd
  split
  · have : Measurable (fun x : State n × (ℕ → Space n) => x.2 0 + r • e) :=
      ((measurable_pi_apply 0).comp measurable_snd).add measurable_const
    exact this.prodMk this
  · exact measurable_runSlots D r m

theorem measurable_start (D r η : ℝ) (e : Space n) (t : ℕ) :
    Measurable (fun ω : ℕ → Round (Space n) m => start D r η e ω t) := by
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
    have hω : Measurable (fun ω : ℕ → Round (Space n) m => ω t) := measurable_pi_apply t
    have hq := (measurable_roundEnd (m := m) D r e t).comp
      (ih.prodMk (measurable_ext.comp hω.fst))
    exact (hq.fst.sub (hω.snd.const_smul η)).prodMk hq.snd

/-! ## The strategy -/

/-- Algorithm 1 with public parameters `D, r, η` and initial unit query `e`. -/
noncomputable def strategy (D r η : ℝ) (e : Space n) : Strategy (Space n) m where
  query t j x :=
    if t = 1 then (if j.val = 0 then e else 0)
    else slotQuery r (runSlots D r (start D r η e (ext x.1) t) (ext x.2) j.val)
  play t x := clipPlay r (roundEnd (m := m) D r e t (start D r η e (ext x.1) t) (ext x.2))
  measurable_query t j := by
    have hin : Measurable (fun x : (Fin t → Round (Space n) m) × (Fin j.val → Space n) =>
        (start D r η e (ext x.1) t, ext x.2)) :=
      ((measurable_start D r η e t).comp (measurable_ext.comp measurable_fst)).prodMk
        (measurable_ext.comp measurable_snd)
    split
    · exact measurable_const
    · exact (measurable_slotQuery r).comp ((measurable_runSlots D r j.val).comp hin)
  measurable_play t := by
    have hin : Measurable (fun x : (Fin t → Round (Space n) m) × (Fin m → Space n) =>
        (start D r η e (ext x.1) t, ext x.2)) :=
      ((measurable_start D r η e t).comp (measurable_ext.comp measurable_fst)).prodMk
        (measurable_ext.comp measurable_snd)
    have h := (measurable_roundEnd (m := m) D r e t).comp hin
    have hclip : Measurable (fun p : State n => clipPlay r p) := by
      unfold clipPlay clip
      refine measurable_snd.add (Measurable.ite (measurableSet_le (by fun_prop) measurable_const)
        (by fun_prop) ?_)
      exact (measurable_const.div (by fun_prop : Measurable fun p : State n => ‖p.1 - p.2‖)).smul
        (by fun_prop)
    exact hclip.comp h

/-! ## The realized trajectory -/

variable (D r η : ℝ) (e : Space n) (ω : ℕ → Round (Space n) m)

/-- The replies of round `t`, indexed by naturals. -/
def replies (t : ℕ) : ℕ → Space n := ext (ω t).1

/-- The state before round `t`'s slots. -/
noncomputable def pre (t : ℕ) : State n := start D r η e ω t

/-- The state after round `t`'s slots. -/
noncomputable def post (t : ℕ) : State n :=
  roundEnd (m := m) D r e t (pre D r η e ω t) (replies ω t)

theorem pre_succ (t : ℕ) :
    pre D r η e ω (t + 1) = ((post D r η e ω t).1 - η • (ω t).2, (post D r η e ω t).2) := rfl

private theorem ext_restrict (t : ℕ) :
    start D r η e (ext (fun s : Fin t => ω s)) t = pre D r η e ω t :=
  start_congr D r η e t fun s hs => by simp [ext, hs]

theorem position_eq {x₀ : Space n} {t : ℕ} (ht : t ≠ 0) :
    (strategy (m := m) D r η e).position x₀ ω t = clipPlay r (post D r η e ω t) := by
  simp only [Strategy.position, ht, ite_false, strategy, ext_restrict, post, replies]

/-- The consistent reply in slot `j` of a round `t ≥ 2` answers the slot query
of the state reached after the earlier slots of the same round. -/
theorem reply_eq {x₀ : Space n} {D' r' : ℝ} {C : Body x₀ D' r'} (O : Oracle C) {k t : ℕ}
    (hc : (strategy (m := m) D r η e).Consistent O ω k) (htk : t < k) (h0 : t ≠ 0) (h1 : t ≠ 1)
    {j : ℕ} (hj : j < m) :
    replies ω t j =
      O.answer (slotQuery r (runSlots D r (pre D r η e ω t) (replies ω t) j)) := by
  have h := hc t htk ⟨j, hj⟩
  simp only [h0, h1, ite_false, strategy, ext_restrict] at h
  simp only [replies, ext, hj, dite_eq_left, h]
  congr 2
  exact runSlots_congr D r _ j fun i hi => by simp [ext, hi, hi.trans hj]

theorem reply_one {x₀ : Space n} {D' r' : ℝ} {C : Body x₀ D' r'} (O : Oracle C) {k : ℕ}
    (hc : (strategy (m := m) D r η e).Consistent O ω k) (hk : 1 < k) (hm : 0 < m) :
    replies ω 1 0 = O.answer e := by
  have h := hc 1 hk ⟨0, hm⟩
  simp only [one_ne_zero, ite_false, strategy, ite_true] at h
  simp [replies, ext, hm, h]

end Lemmata.RollingBallRegret.Geometric
