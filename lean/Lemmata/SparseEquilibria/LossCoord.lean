module

public import Lemmata.SparseEquilibria.Attain

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# `eq:projection` in coordinates (`app:score`)

`ℓ(x,t,h;z) = ‖x + t − z‖_n² + 2(h − ⟨x,t⟩_n)` with `⟨u,v⟩_n = (1/n) Σ u_i v_i` (`lossC`; the loss
field of a scorer is `lossC` at the own vectors and the opposing field, `lossField_eq`).

* `lossC_lower`: if `h ≥ ⟨r,t⟩_n` and `⟨x − r, z − r⟩_n ≤ 0` (the projection inequality at
  `r = Π_P(z)` for `x ∈ P`) then `ℓ(x,t,h;z) ≥ ‖x − r‖_n²`;
* `lossC_change`: if `h ≥ ⟨x,t⟩_n` then `ℓ(x,t,h;z') ≤ 2ℓ(x,t,h;z) + 2‖z' − z‖_n²`.

The hypotheses are those of the manuscript: `eq:support` gives `h ≥ max_P ⟨w,t⟩_n ≥ ⟨r,t⟩_n`
and `≥ ⟨x,t⟩_n` for `r, x ∈ P`. `visits_loss_lower` and `visits_loss_change` are the versions
along the visits (history by history). These are the coordinate forms of `Score.loss_lower` and
`Score.loss_change` (`Basic/ProjectionScore.lean`); here they are proved directly in
coordinates.
-/

open Real Finset
open scoped Classical
noncomputable section
namespace Lemmata.SparseEquilibria.Exchange
open Lemmata.SparseEquilibria.Info Lemmata.SparseEquilibria.Sparse

variable {n H : ℕ}

/-- `ℓ(x,t,h;z)` in coordinates. -/
def lossC (x t : Fin n → ℝ) (h : ℝ) (z : Fin n → ℝ) : ℝ :=
  (∑ i, (x i + t i - z i) ^ 2) / n + 2 * (h - ipn x t)

/-- `‖u − v‖_n²`. -/
def sqn (u v : Fin n → ℝ) : ℝ := (∑ i, (u i - v i) ^ 2) / n

lemma lossField_eq {a : ActionLaw n H} (S : Scorer a) (b : ActionLaw n H) (k : Fin H)
    (ι : Fin k → Fin n) (s o : Fin k → Bool) (i : Fin n) :
    lossField S b k ι s o i =
      lossC (S.x k ι s o) (S.t k ι s o) (S.h k ι s o) (b.z k ι o s) := rfl

/-- `eq:projection`, first inequality. -/
theorem lossC_lower {x t z r : Fin n → ℝ} {h : ℝ} (hr : ipn r t ≤ h)
    (hp : ipn (fun i => x i - r i) (fun i => z i - r i) ≤ 0) : sqn x r ≤ lossC x t h z := by
  have key : lossC x t h z - sqn x r =
      2 * (h - ipn r t) - 2 * ipn (fun i => x i - r i) (fun i => z i - r i) +
        (∑ i, (t i - (z i - r i)) ^ 2) / n := by
    unfold lossC sqn ipn
    have hs : (∑ i, (x i + t i - z i) ^ 2) - 2 * (∑ i, x i * t i) - (∑ i, (x i - r i) ^ 2) =
        -2 * (∑ i, r i * t i) - 2 * (∑ i, (x i - r i) * (z i - r i)) +
          (∑ i, (t i - (z i - r i)) ^ 2) := by
      simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring
    have := congrArg (· / (n : ℝ)) hs
    simp only [sub_div, add_div, mul_div_assoc] at this
    linarith
  have hsq : 0 ≤ (∑ i, (t i - (z i - r i)) ^ 2) / n :=
    div_nonneg (sum_nonneg fun i _ => sq_nonneg _) (Nat.cast_nonneg n)
  linarith

/-- `eq:projection`, second inequality. -/
theorem lossC_change {x t z z' : Fin n → ℝ} {h : ℝ} (hx : ipn x t ≤ h) :
    lossC x t h z' ≤ 2 * lossC x t h z + 2 * sqn z' z := by
  unfold lossC sqn
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h1 : (∑ i, (x i + t i - z' i) ^ 2) / n ≤
      2 * ((∑ i, (x i + t i - z i) ^ 2) / n) + 2 * ((∑ i, (z' i - z i) ^ 2) / n) := by
    rw [mul_div_assoc', mul_div_assoc', ← add_div]
    apply div_le_div_of_nonneg_right _ hn
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun i _ => by nlinarith [sq_nonneg (x i + t i - z i + (z' i - z i))]
  linarith

/-- The squared distance as a history field. -/
def sqnField (x r : HField n H) : HField n H := fun k ι s o _ => sqn (x k ι s o) (r k ι s o)

/-- `E_{a,b} Σ_v ℓ_v ≥ E_{a,b} Σ_v ‖x_v − r_v‖_n²` under the support and projection
inequalities at every history. -/
theorem visits_loss_lower {a : ActionLaw n H} (S : Scorer a) (b : ActionLaw n H) (r : HField n H)
    (hr : ∀ k ι s o, ipn (r k ι s o) (S.t k ι s o) ≤ S.h k ι s o)
    (hp : ∀ k ι s o, ipn (fun i => S.x k ι s o i - r k ι s o i)
      (fun i => b.z k ι o s i - r k ι s o i) ≤ 0) :
    visits a b (sqnField S.x r) ≤ visits a b (lossField S b) :=
  visits_mono a b fun k ι s o i => by
    rw [lossField_eq]; exact lossC_lower (hr k ι s o) (hp k ι s o)

/-- `E_{a,b} Σ_v ℓ_v(z') ≤ 2 E_{a,b} Σ_v ℓ_v(z) + 2 E_{a,b} Σ_v ‖z'_v − z_v‖_n²` for two opposing
laws `b'`, `b`, the weights being those of `a` against any `c`. -/
theorem visits_loss_change {a : ActionLaw n H} (S : Scorer a) (b b' c : ActionLaw n H)
    (hx : ∀ k ι s o, ipn (S.x k ι s o) (S.t k ι s o) ≤ S.h k ι s o) :
    visits a c (lossField S b') ≤ 2 * visits a c (lossField S b) + 2 * visits a c (sqField b' b) := by
  rw [← visits_smul, ← visits_smul, ← visits_add]
  exact visits_mono a c fun k ι s o i => by
    rw [lossField_eq, lossField_eq]
    exact lossC_change (hx k ι s o)

end Lemmata.SparseEquilibria.Exchange
