module

public import Lemmata.SparseEquilibria.Experiment

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The payoff of one player (`app:score`, `eq:upper`)

Own-first notation. At each history the player with action law `a` uses a score vector `x`
(`Scorer.x`; the row player has `x = a.z`, the column player scores with `y_v` while its
sign field is `J y_v`) and also chooses `t` and `h` (`Scorer`), and for each list `ι` and full transcript `w` a
probability vector `d_w` on the cell `F_w` of opposing tables consistent with `w`. The score of
an opposing sign `χ` at address `i` is `log(1 + χ(x_i + t_i)/8) + 2c(x_i t_i − h)` with
`c = 1/256` (`signScore`, `eq:score`), and the remaining entry scores `log(|F_w| d_w(Θ))`.
`U ι Θ` sums all scores, averaged over the own table at `ι` against the fixed opposing table
`Θ`; `pairing U b` is `⟨U, b⟩_{m̄}`.

Main result `upper` (`eq:upper`): `⟨U, b⟩_{m̄} ≤ Ent(b) − c E_{a,b} Σ_v ℓ_v`, with
`ℓ(x,t,h;z) = ‖x + t − z‖_n² + 2(h − ⟨x,t⟩_n)` at the opposing field `z = b.z`, and
`Ent(b) = KL(b ‖ uniform)` (`ent_eq`: `(1/m̄) Σ b log b` for the density `b`). Only
`|x + t| ≤ 4` and `|z| ≤ 4` are used; the support inequality `eq:support` is not needed here.
-/

open Real Finset
open scoped Classical
noncomputable section
namespace Lemmata.SparseEquilibria.Exchange
open Lemmata.SparseEquilibria.Info Lemmata.SparseEquilibria.Sparse

variable {n H : ℕ}

/-- History functions without the fresh address. -/
abbrev HFun (n H : ℕ) := (k : Fin H) → (Fin k → Fin n) → (Fin k → Bool) → (Fin k → Bool) → ℝ

def HFun.at (h : HFun n H) (ι : Addr n H) (mine theirs : Signs H) (k : Fin H) : ℝ :=
  h k (pre ι k) (pre mine k) (pre theirs k)

/-- The constant `c = 1/256` of `app:score`. -/
def cS : ℝ := 1 / 256

/-- The own scoring data next to the action law `a`. -/
structure Scorer (a : ActionLaw n H) where
  x : HField n H
  t : HField n H
  h : HFun n H
  d : Addr n H → Signs H × Signs H → Table H → ℝ
  d_pos : ∀ ι w φ, 0 < d ι w φ
  d_sum : ∀ ι w, ∑ φ, chi w φ * d ι w φ = 1
  bound : ∀ k ι s o i, |x k ι s o i + t k ι s o i| ≤ 4

/-- `χ u` for a sign `χ = ±1`. -/
def sgn (σ : Bool) (u : ℝ) : ℝ := if σ then u else -u

variable {a : ActionLaw n H}

/-- The sign score `eq:score` at round `k` against the opposing sign `σ`. -/
def signScore (S : Scorer a) (ι : Addr n H) (s o : Signs H) (k : Fin H) (σ : Bool) : ℝ :=
  log (1 + sgn σ (S.x.at ι s o k + S.t.at ι s o k) / 8) +
    2 * cS * (S.x.at ι s o k * S.t.at ι s o k - S.h.at ι s o k)

/-- `|F_w|`. -/
def cardF (w : Signs H × Signs H) : ℝ := ∑ φ, chi w φ

/-- `U(ι, Θ)`: all scores, averaged over the own table at `ι`, against the opposing table. -/
def U (S : Scorer a) (ι : Addr n H) (φ : Table H) : ℝ :=
  ∑ θ, a.law ι θ * ((∑ k, signScore S ι (own θ φ) (opp θ φ) k (opp θ φ k)) +
    log (cardF (own θ φ, opp θ φ) * S.d ι (own θ φ, opp θ φ) φ))

/-- `⟨U, b⟩_{m̄}` for the density of `b` (the law times the number of tables). -/
def pairing (V : Addr n H → Table H → ℝ) (b : ActionLaw n H) : ℝ :=
  avg fun ι => ∑ φ, b.law ι φ * V ι φ

/-- `ℓ(x_v, t_v, h_v; z_v)` with `z = b.z` the opposing field. -/
def lossField (S : Scorer a) (b : ActionLaw n H) : HField n H :=
  fun k ι s o _ => (∑ i, (S.x k ι s o i + S.t k ι s o i - b.z k ι o s i) ^ 2) / n +
    2 * (S.h k ι s o - (∑ i, S.x k ι s o i * S.t k ι s o i) / n)

/-- `Ent(b) = (1/m̄) Σ b log b` for the density `b = N · law`, `N` the number of tables. -/
theorem ent_eq (b : ActionLaw n H) :
    KLlaw b (uniformLaw n H) =
      (∑ ι, ∑ φ, (Fintype.card (Table H) * b.law ι φ) * log (Fintype.card (Table H) * b.law ι φ)) /
        ((n : ℝ) ^ H * Fintype.card (Table H)) := by
  have hN : (0 : ℝ) < Fintype.card (Table H) := Nat.cast_pos.mpr card_table_pos
  unfold KLlaw avg
  rw [mul_comm ((n : ℝ) ^ H), ← div_div]
  congr 1
  rw [sum_div]
  refine Finset.sum_congr rfl fun ι _ => ?_
  unfold kl rel
  rw [sum_div]
  refine Finset.sum_congr rfl fun φ _ => ?_
  have hb := b.pos ι φ
  simp only [uniformLaw]
  rw [log_mul hN.ne' hb.ne', one_div, log_inv]
  field_simp
  ring

lemma visits_add (a b : ActionLaw n H) (F G : HField n H) :
    visits a b (fun k ι s o i => F k ι s o i + G k ι s o i) = visits a b F + visits a b G := by
  unfold visits avg HField.at
  rw [← add_div, ← sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun ι _ => ?_
  rw [← sum_add_distrib]
  refine Finset.sum_congr rfl fun θ _ => ?_
  rw [← sum_add_distrib]
  refine Finset.sum_congr rfl fun φ _ => ?_
  rw [sum_add_distrib]
  ring

lemma visits_zero (a b : ActionLaw n H) (hn : n = 0) (F : HField n H) : visits a b F = 0 := by
  subst hn
  unfold visits avg
  rcases Nat.eq_zero_or_pos H with rfl | hH
  · simp
  · have : IsEmpty (Addr 0 H) := ⟨fun ι => (ι ⟨0, hH⟩).elim0⟩
    simp

lemma logHit_self {z : ℝ} (hz : |z| ≤ 4) : logHit z z = binaryKL (prob z) (1 / 2) := by
  have h₁ := (prob_in hz).1
  have h₂ := sub_pos.mpr (prob_in hz).2
  unfold logHit binaryKL
  rw [← log_div h₁.ne' (by norm_num), ← log_div h₂.ne' (by norm_num)]
  congr 2 <;> · unfold prob; ring

/-- The expected sign score given the history is the local score of `LogScore`. -/
lemma signScore_mean (S : Scorer a) (b : ActionLaw n H) (ι : Addr n H) (s o : Signs H)
    (k : Fin H) :
    ∑ σ, signProb (prob (b.z.at ι o s k)) σ * signScore S ι s o k σ =
      localScore (b.z.at ι o s k) (S.x.at ι s o k) (S.t.at ι s o k) (S.h.at ι s o k) := by
  rw [Fintype.sum_bool]
  simp only [signProb, ↓reduceIte, Bool.false_eq_true, signScore, sgn, localScore, logHit, cS]
  rw [show 1 + -(S.x.at ι s o k + S.t.at ι s o k) / 8 = 1 - (S.x.at ι s o k + S.t.at ι s o k) / 8 by
    ring]
  ring

/-- The sign scores: expected value along the visits. -/
theorem sign_part (S : Scorer a) (b : ActionLaw n H) :
    avg (fun ι => ∑ θ, ∑ φ, a.law ι θ * b.law ι φ *
        ∑ k, signScore S ι (own θ φ) (opp θ φ) k (opp θ φ k)) =
      visits a b (fun k ι s o i => localScore (b.z k ι o s i) (S.x k ι s o i) (S.t k ι s o i)
        (S.h k ι s o)) := by
  unfold visits
  congr 1
  funext ι
  simp_rw [mul_sum]
  conv_lhs => rw [sum_swap3]
  conv_rhs => rw [sum_swap3]
  refine Finset.sum_congr rfl fun k _ => ?_
  have ht := tower (a.law ι) b ι k (fun s o σ => signScore S ι s o k σ)
    (fun s o σ => by simp only [signScore, HField.at, HFun.at, pre_canon])
  beta_reduce at ht
  rw [ht]
  refine Finset.sum_congr rfl fun θ _ => Finset.sum_congr rfl fun φ _ => ?_
  rw [signScore_mean]
  rfl

/-- The remaining entries: the expected shortfall against `b_{|w}` is a relative entropy. -/
theorem rest_part (S : Scorer a) (b : ActionLaw n H) :
    avg (fun ι => ∑ θ, ∑ φ, a.law ι θ * b.law ι φ *
        log (cardF (own θ φ, opp θ φ) * S.d ι (own θ φ, opp θ φ) φ)) ≤
      hidden a b (uniformLaw n H) := by
  unfold hidden avg
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine sum_le_sum fun ι _ => ?_
  -- regroup by transcripts
  have hre : (∑ θ, ∑ φ, a.law ι θ * b.law ι φ *
        log (cardF (own θ φ, opp θ φ) * S.d ι (own θ φ, opp θ φ) φ)) =
      ∑ w : Signs H × Signs H, reach (a.law ι) w.1 w.2 H *
        ∑ φ, chi w φ * (b.law ι φ * log (cardF w * S.d ι w φ)) := by
    have hw (θ φ : Table H) : a.law ι θ * b.law ι φ *
        log (cardF (own θ φ, opp θ φ) * S.d ι (own θ φ, opp θ φ) φ) =
        ∑ w : Signs H × Signs H, if Agrees θ w.1 w.2 H ∧ Agrees φ w.2 w.1 H then
          a.law ι θ * (b.law ι φ * log (cardF w * S.d ι w φ)) else 0 := by
      have e : ∀ w : Signs H × Signs H,
          (Agrees θ w.1 w.2 H ∧ Agrees φ w.2 w.1 H) ↔ w = (own θ φ, opp θ φ) := fun w => by
        rw [both_iff, Prod.ext_iff]
      simp_rw [e]
      rw [Fintype.sum_ite_eq']
      ring
    simp_rw [hw]
    rw [sum_swap3]
    refine Finset.sum_congr rfl fun w _ => ?_
    unfold reach chi
    rw [sum_mul_sum]
    refine Finset.sum_congr rfl fun θ _ => Finset.sum_congr rfl fun φ _ => ?_
    by_cases h1 : Agrees θ w.1 w.2 H <;> by_cases h2 : Agrees φ w.2 w.1 H <;> simp [h1, h2]
  rw [hre]
  refine sum_le_sum fun w _ => ?_
  have ha := a.reach_pos ι w.1 w.2 H le_rfl
  apply mul_le_mul_of_nonneg_left _ ha.le
  -- per transcript
  have hb := b.reach_pos ι w.2 w.1 H le_rfl
  have hN : (0 : ℝ) < Fintype.card (Table H) := Nat.cast_pos.mpr card_table_pos
  have hu : reach ((uniformLaw n H).law ι) w.2 w.1 H = cardF w / Fintype.card (Table H) := by
    unfold reach cardF chi uniformLaw
    rw [sum_div]
    exact Finset.sum_congr rfl fun φ _ => by split_ifs <;> simp
  have hF : 0 < cardF w := by
    have := (uniformLaw n H).reach_pos ι w.2 w.1 H le_rfl
    rw [hu] at this
    exact (div_pos_iff_of_pos_right hN).mp this
  set q : Table H → ℝ := fun φ => b.law ι φ / reach (b.law ι) w.2 w.1 H
  have hq (φ : Table H) : 0 < q φ := div_pos (b.pos ι φ) hb
  have hsq : ∑ φ, chi w φ * q φ = 1 := by
    simp only [q]
    simp_rw [mul_div_assoc', ← sum_div]
    rw [div_eq_one_iff_eq hb.ne']
    unfold chi reach
    exact Finset.sum_congr rfl fun φ _ => by split_ifs <;> simp
  have hd := hidden_bound (χ := chi w) (p := q) (d := S.d ι w)
    (fun φ => by unfold chi; split_ifs <;> norm_num) hq (S.d_pos ι w) hsq (S.d_sum ι w)
  have hpt (φ : Table H) :
      chi w φ * (b.law ι φ * log (cardF w * S.d ι w φ)) =
        reach (b.law ι) w.2 w.1 H * (chi w φ * rel (q φ)
          ((uniformLaw n H).law ι φ / reach ((uniformLaw n H).law ι) w.2 w.1 H)) -
        reach (b.law ι) w.2 w.1 H * (chi w φ * rel (q φ) (S.d ι w φ)) := by
    have hbq : b.law ι φ = reach (b.law ι) w.2 w.1 H * q φ := by
      simp only [q]; field_simp
    have hun : (uniformLaw n H).law ι φ / reach ((uniformLaw n H).law ι) w.2 w.1 H =
        (cardF w)⁻¹ := by
      rw [hu]; simp only [uniformLaw]; field_simp
    rw [hun, hbq]
    unfold rel
    rw [log_mul hF.ne' (S.d_pos ι w φ).ne', log_inv]
    ring
  simp_rw [hpt]
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum]
  linarith [mul_nonneg hb.le hd]

/-- `eq:upper`: `⟨U, b⟩_{m̄} ≤ Ent(b) − c E_{a,b} Σ_v ℓ_v`. -/
theorem upper (S : Scorer a) (b : ActionLaw n H) :
    pairing (U S) b ≤ KLlaw b (uniformLaw n H) - cS * visits a b (lossField S b) := by
  -- split the payoff into the sign scores and the remaining entries
  have hsplit : pairing (U S) b =
      avg (fun ι => ∑ θ, ∑ φ, a.law ι θ * b.law ι φ *
        ∑ k, signScore S ι (own θ φ) (opp θ φ) k (opp θ φ k)) +
      avg (fun ι => ∑ θ, ∑ φ, a.law ι θ * b.law ι φ *
        log (cardF (own θ φ, opp θ φ) * S.d ι (own θ φ, opp θ φ) φ)) := by
    unfold pairing avg U
    rw [← add_div, ← sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun ι _ => ?_
    beta_reduce
    simp_rw [← sum_add_distrib, ← mul_add]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun φ _ => ?_
    rw [mul_sum]
    exact Finset.sum_congr rfl fun θ _ => by ring
  rw [hsplit, sign_part, read_uniform a b]
  have hr := rest_part S b
  -- the local score bound, pointwise on histories
  have hl : visits a b (fun k ι s o i => localScore (b.z k ι o s i) (S.x k ι s o i)
      (S.t k ι s o i) (S.h k ι s o)) ≤
      visits a b (fun k ι s o i => binaryKL (prob (b.z k ι o s i)) (1 / 2) +
        (-1 / 256) * ((S.x k ι s o i + S.t k ι s o i - b.z k ι o s i) ^ 2 +
          2 * (S.h k ι s o - S.x k ι s o i * S.t k ι s o i))) := by
    apply visits_mono
    intro k ι s o i
    have := score_bound (b.z k ι o s i) (S.x k ι s o i) (S.t k ι s o i) (S.h k ι s o)
      (b.bound _ _ _ _ _) (S.bound _ _ _ _ _)
    rw [← logHit_self (b.bound _ _ _ _ _)]
    linarith
  rw [visits_add, visits_smul] at hl
  have hloss : visits a b (fun k ι s o i => (S.x k ι s o i + S.t k ι s o i - b.z k ι o s i) ^ 2 +
      2 * (S.h k ι s o - S.x k ι s o i * S.t k ι s o i)) = visits a b (lossField S b) := by
    rcases Nat.eq_zero_or_pos n with hn | hn
    · rw [visits_zero a b hn, visits_zero a b hn]
    rw [visits_fresh]
    congr 1
    funext k ι s o i
    have hn' : (n : ℝ) ≠ 0 := by positivity
    simp only [avgF, lossField]
    rw [sum_add_distrib, add_div]
    congr 1
    rw [← mul_sum, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  rw [hloss] at hl
  unfold cS
  linarith

end Lemmata.SparseEquilibria.Exchange
