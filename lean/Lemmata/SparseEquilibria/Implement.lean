module

public import Lemmata.SparseEquilibria.Attain

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Implemented scores: `eq:upper` kept and `eq:lower` (`app:score`, linear implementation)

The linear implementation of `app:score` replaces each scalar score by a variable bounded above
by finitely many affine lines that lie below the exact score (and, at tight scores, within the
approximation error of it). Here the representation is abstracted: an `Impl` next to a scorer
gives implemented sign scores `g_v(i, χ)` and remaining scores `r_w(Θ)` that are *at most* the
exact scores `eq:score` and `log(|F_w| d_w(Θ))`. `Uimpl` is `U` with these scores.

* `upper_impl`: `eq:upper` holds for every implementation (loose scores only decrease `U`);
* `impl_ge`: if every sign score is within `ε₁` and every remaining score within `ε₂` of the
  exact one, `⟨U_impl, b⟩ ≥ ⟨U, b⟩ − (H ε₁ + ε₂)`;
* `eq_lower`: with the tight scorer of `Attain.lean`, `⟨U_impl, b⟩ ≥ Ent(b) − η` whenever
  `H ε₁ + ε₂ ≤ η`. The manuscript takes `η₀ = 1/16`, error `η₀/(2H+1)` per scalar function and two
  functions per sign score, so `ε₁ = 2η₀/(2H+1)`, `ε₂ = η₀/(2H+1)` (`eq_lower_paper`).

The scaled variables (`a_v x_v`, `a_v t_v`, `a_v h_v`, `a_w d_w`, scaled scores), the lines and
the LP-duality form of `eq:support` are the representation; they are not part of this file.
-/

open Real Finset
open scoped Classical
noncomputable section
namespace Lemmata.SparseEquilibria.Exchange
open Lemmata.SparseEquilibria.Info Lemmata.SparseEquilibria.Sparse

variable {n H : ℕ}

/-- History functions with the fresh address and an opposing sign. -/
abbrev HSign (n H : ℕ) :=
  (k : Fin H) → (Fin k → Fin n) → (Fin k → Bool) → (Fin k → Bool) → Fin n → Bool → ℝ

def HSign.at (g : HSign n H) (ι : Addr n H) (mine theirs : Signs H) (k : Fin H) (σ : Bool) : ℝ :=
  g k (pre ι k) (pre mine k) (pre theirs k) (ι k) σ

variable {a : ActionLaw n H}

/-- The exact sign score `eq:score` at a history. -/
def exactSign (S : Scorer a) : HSign n H := fun k ι s o i σ =>
  log (1 + sgn σ (S.x k ι s o i + S.t k ι s o i) / 8) +
    2 * cS * (S.x k ι s o i * S.t k ι s o i - S.h k ι s o)

lemma exactSign_at (S : Scorer a) (ι : Addr n H) (s o : Signs H) (k : Fin H) (σ : Bool) :
    (exactSign S).at ι s o k σ = signScore S ι s o k σ := rfl

/-- Implemented scores next to a scorer, at most the exact ones. -/
structure Impl (S : Scorer a) where
  g : HSign n H
  r : Addr n H → Signs H × Signs H → Table H → ℝ
  g_le : ∀ k ι s o i σ, g k ι s o i σ ≤ exactSign S k ι s o i σ
  r_le : ∀ ι w φ, r ι w φ ≤ log (cardF w * S.d ι w φ)

/-- `U` with the implemented scores. -/
def Uimpl {S : Scorer a} (I : Impl S) (ι : Addr n H) (φ : Table H) : ℝ :=
  ∑ θ, a.law ι θ * ((∑ k, I.g.at ι (own θ φ) (opp θ φ) k (opp θ φ k)) +
    I.r ι (own θ φ, opp θ φ) φ)

lemma pairing_mono {V W : Addr n H → Table H → ℝ} (b : ActionLaw n H)
    (h : ∀ ι φ, V ι φ ≤ W ι φ) : pairing V b ≤ pairing W b := by
  unfold pairing avg
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact sum_le_sum fun ι _ => sum_le_sum fun φ _ =>
    mul_le_mul_of_nonneg_left (h ι φ) (b.pos ι φ).le

lemma Uimpl_le {S : Scorer a} (I : Impl S) (ι : Addr n H) (φ : Table H) :
    Uimpl I ι φ ≤ U S ι φ := by
  unfold Uimpl U
  refine sum_le_sum fun θ _ => mul_le_mul_of_nonneg_left ?_ (a.pos ι θ).le
  exact add_le_add (sum_le_sum fun k _ => I.g_le _ _ _ _ _ _) (I.r_le _ _ _)

/-- `eq:upper` for every implementation. -/
theorem upper_impl {S : Scorer a} (I : Impl S) (b : ActionLaw n H) :
    pairing (Uimpl I) b ≤ KLlaw b (uniformLaw n H) - cS * visits a b (lossField S b) :=
  le_trans (pairing_mono b (Uimpl_le I)) (upper S b)

/-- `avg 1 ≤ 1` (it is `0` when there are no lists). -/
lemma avg_one_le : avg (fun _ : Addr n H => (1 : ℝ)) ≤ 1 := by
  unfold avg
  rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, nsmul_one]
  push_cast
  exact div_self_le_one ((n : ℝ) ^ H)

/-- Subtracting a nonnegative constant pointwise costs at most the constant. -/
lemma pairing_sub_const {V W : Addr n H → Table H → ℝ} (b : ActionLaw n H) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ ι φ, V ι φ - c ≤ W ι φ) : pairing V b - c ≤ pairing W b := by
  have e : pairing (fun ι φ => V ι φ - c) b = pairing V b - c * avg (fun _ : Addr n H => (1 : ℝ)) := by
    unfold pairing avg
    have hi (ι : Addr n H) : ∑ φ, b.law ι φ * (V ι φ - c) = ∑ φ, b.law ι φ * V ι φ - c * 1 := by
      simp_rw [mul_sub]
      rw [sum_sub_distrib, ← sum_mul, b.sum_one, one_mul, mul_one]
    simp_rw [hi]
    rw [sum_sub_distrib, ← mul_sum, sub_div, mul_div_assoc]
  have h1 := pairing_mono b h
  rw [e] at h1
  have := mul_le_mul_of_nonneg_left (avg_one_le (n := n) (H := H)) hc
  linarith

/-- Implemented scores within `ε₁` (sign) and `ε₂` (remaining) of the exact ones cost at most
`H ε₁ + ε₂` in `⟨U, b⟩`. -/
theorem impl_ge {S : Scorer a} (I : Impl S) (b : ActionLaw n H) {ε₁ ε₂ : ℝ}
    (h₁ : 0 ≤ ε₁) (h₂ : 0 ≤ ε₂)
    (hg : ∀ k ι s o i σ, exactSign S k ι s o i σ - ε₁ ≤ I.g k ι s o i σ)
    (hr : ∀ ι w φ, log (cardF w * S.d ι w φ) - ε₂ ≤ I.r ι w φ) :
    pairing (U S) b - (H * ε₁ + ε₂) ≤ pairing (Uimpl I) b := by
  have hpt (ι : Addr n H) (φ : Table H) : U S ι φ - (H * ε₁ + ε₂) ≤ Uimpl I ι φ := by
    unfold U Uimpl
    have e : ∑ θ, a.law ι θ * ((∑ k, signScore S ι (own θ φ) (opp θ φ) k (opp θ φ k)) +
        log (cardF (own θ φ, opp θ φ) * S.d ι (own θ φ, opp θ φ) φ)) - (H * ε₁ + ε₂) =
        ∑ θ, a.law ι θ * ((∑ k, signScore S ι (own θ φ) (opp θ φ) k (opp θ φ k)) +
        log (cardF (own θ φ, opp θ φ) * S.d ι (own θ φ, opp θ φ) φ) - (H * ε₁ + ε₂)) := by
      simp_rw [mul_sub]
      rw [sum_sub_distrib, ← sum_mul, a.sum_one, one_mul]
    rw [e]
    refine sum_le_sum fun θ _ => mul_le_mul_of_nonneg_left ?_ (a.pos ι θ).le
    have hk : ∑ k : Fin H, signScore S ι (own θ φ) (opp θ φ) k (opp θ φ k) - H * ε₁ ≤
        ∑ k, I.g.at ι (own θ φ) (opp θ φ) k (opp θ φ k) := by
      have : ∑ k : Fin H, signScore S ι (own θ φ) (opp θ φ) k (opp θ φ k) - H * ε₁ =
          ∑ k : Fin H, (signScore S ι (own θ φ) (opp θ φ) k (opp θ φ k) - ε₁) := by
        rw [sum_sub_distrib]; simp
      rw [this]
      exact sum_le_sum fun k _ => by rw [← exactSign_at]; exact hg _ _ _ _ _ _
    linarith [hr ι (own θ φ, opp θ φ) φ]
  exact pairing_sub_const b (by positivity) hpt

/-- `eq:lower`: against `b`, the tight scorer with implemented scores within `ε₁`, `ε₂` gives
`⟨U_impl, b⟩ ≥ Ent(b) − η` whenever `H ε₁ + ε₂ ≤ η`. -/
theorem eq_lower (a b : ActionLaw n H) (x : HField n H) (I : Impl (tightScorer a b x))
    {ε₁ ε₂ η : ℝ} (h₁ : 0 ≤ ε₁) (h₂ : 0 ≤ ε₂) (hη : H * ε₁ + ε₂ ≤ η)
    (hg : ∀ k ι s o i σ, exactSign (tightScorer a b x) k ι s o i σ - ε₁ ≤ I.g k ι s o i σ)
    (hr : ∀ ι w φ, log (cardF w * (tightScorer a b x).d ι w φ) - ε₂ ≤ I.r ι w φ) :
    KLlaw b (uniformLaw n H) - η ≤ pairing (Uimpl I) b := by
  have := impl_ge I b h₁ h₂ hg hr
  rw [attain] at this
  linarith

/-- `η₀ = 1/16`. -/
def eta0 : ℝ := 1 / 16

/-- `eq:lower` with the manuscript's errors: `η₀/(2H+1)` per scalar function, two functions per
sign score and one per remaining score. -/
theorem eq_lower_paper (a b : ActionLaw n H) (x : HField n H) (I : Impl (tightScorer a b x))
    (hg : ∀ k ι s o i σ, exactSign (tightScorer a b x) k ι s o i σ - 2 * (eta0 / (2 * H + 1)) ≤
      I.g k ι s o i σ)
    (hr : ∀ ι w φ, log (cardF w * (tightScorer a b x).d ι w φ) - eta0 / (2 * H + 1) ≤ I.r ι w φ) :
    KLlaw b (uniformLaw n H) - eta0 ≤ pairing (Uimpl I) b := by
  have hH : (0 : ℝ) < 2 * H + 1 := by positivity
  refine eq_lower a b x I (by unfold eta0; positivity) (by unfold eta0; positivity) ?_ hg hr
  rw [show (H : ℝ) * (2 * (eta0 / (2 * H + 1))) + eta0 / (2 * H + 1) = eta0 by
    field_simp]

end Lemmata.SparseEquilibria.Exchange
