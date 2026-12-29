module

public import Mathlib

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Performative prediction: the frozen inequalities

Manuscript: Section 10, the model before `eq:frozen`, equation `eq:frozen`, and the Lipschitz
bound `‖T(x) − T(y)‖ ≤ ρ_perf ‖x − y‖` stated just before `thm:perfupper`.

The setting is a real normed space `E` (the manuscript's `ℝ^d` with an arbitrary norm `‖·‖`);
gradients live in the dual `E →L[ℝ] ℝ`, whose operator norm is the dual norm `‖·‖_*`.
A frozen model (`Model`) is a domain `X`, the frozen risk `R x u = R_x(u)` and the frozen
gradient `A x u = A_x(u) = ∇R_x(u)`.

The hypotheses (`Model.Assm α β L`) are the frozen-level forms of the manuscript's assumptions:

* `X` is convex;
* `A x u` is the derivative of `R x` at `u` within `X` (`HasFDerivWithinAt`);
* `R x` is `α`-strongly convex on `X` in first-order form;
* `A x` is `β`-Lipschitz in `u` into the dual norm;
* `A · u` is `βL`-Lipschitz in the deployment (the first inequality of `eq:frozen`).

`Loss.lean` derives the frozen inequalities under the loss-level assumptions.

Proved here:

* `Model.smono`: the second inequality of `eq:frozen` (adding two strong convexity inequalities);
* `Model.foc`: the first-order condition at a minimizer of `R_x` on `X`;
* `Model.retrain_lip`: `α ‖T(x) − T(y)‖ ≤ βL ‖x − y‖`;
* `Model.alpha_res_le`: `α r(x)² ≤ ⟨A_x(x), x − T(x)⟩`;
* `Model.reg_le`: `reg(x) ≤ ⟨A_x(x), x − T(x)⟩ − (α/2) r(x)²`.
-/

namespace Lemmata.PolyhedralPPAD.Performative

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A frozen performative model: domain, frozen risk `R_x(u)` and frozen gradient `A_x(u)`. -/
structure Model (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  /-- The domain `𝒳`. -/
  X : Set E
  /-- Frozen risk `R x u = 𝓡_x(u) = 𝔼_{ξ∼𝒟(x)} ℓ(u;ξ)`. -/
  R : E → E → ℝ
  /-- Frozen gradient `A x u = A_x(u) = ∇𝓡_x(u)`, in the dual space. -/
  A : E → E → E →L[ℝ] ℝ

namespace Model

variable (m : Model E)

/-- Frozen-level assumptions with constants `α` (strong convexity), `β` (gradient Lipschitz
constant) and `L` (sensitivity of the distribution map). -/
structure Assm (α β L : ℝ) : Prop where
  alpha_pos : 0 < α
  beta_nonneg : 0 ≤ β
  L_nonneg : 0 ≤ L
  convex : Convex ℝ m.X
  grad : ∀ x ∈ m.X, ∀ u ∈ m.X, HasFDerivWithinAt (m.R x) (m.A x u) m.X u
  scvx : ∀ x ∈ m.X, ∀ u ∈ m.X, ∀ v ∈ m.X,
    m.R x u + m.A x u (v - u) + α / 2 * ‖v - u‖ ^ 2 ≤ m.R x v
  glip : ∀ x ∈ m.X, ∀ u ∈ m.X, ∀ v ∈ m.X, ‖m.A x u - m.A x v‖ ≤ β * ‖u - v‖
  flip : ∀ x ∈ m.X, ∀ y ∈ m.X, ∀ u ∈ m.X, ‖m.A x u - m.A y u‖ ≤ β * L * ‖x - y‖

/-- `p = T(x)`: `p` minimizes the frozen risk `R_x` on `X`. -/
def IsRetrain (x p : E) : Prop := p ∈ m.X ∧ IsMinOn (m.R x) m.X p

/-- `g(x) ≤ η`: the first-order error `max_{u∈X} ⟨A_x(x), x − u⟩` is at most `η`. -/
def FOLE (x : E) (η : ℝ) : Prop := ∀ u ∈ m.X, m.A x x (x - u) ≤ η

/-- The improvement in frozen risk available by retraining, `reg(x) = R_x(x) − R_x(p)`. -/
def reg (x p : E) : ℝ := m.R x x - m.R x p

variable {m} {α β L : ℝ}

/-- `|f v| ≤ ‖f‖ ‖v‖` in the form used below. -/
lemma dual_le (f : E →L[ℝ] ℝ) (v : E) : f v ≤ ‖f‖ * ‖v‖ :=
  (le_abs_self _).trans (f.le_opNorm v)

/-- `f v ≥ −‖f‖ ‖v‖`. -/
lemma dual_ge (f : E →L[ℝ] ℝ) (v : E) : -(‖f‖ * ‖v‖) ≤ f v :=
  (neg_le_neg (f.le_opNorm v)).trans (neg_abs_le _)

/-- Second inequality of `eq:frozen`: `⟨A_x(u) − A_x(v), u − v⟩ ≥ α‖u − v‖²`. -/
theorem smono (h : m.Assm α β L) {x u v : E} (hx : x ∈ m.X) (hu : u ∈ m.X) (hv : v ∈ m.X) :
    α * ‖u - v‖ ^ 2 ≤ (m.A x u - m.A x v) (u - v) := by
  have h1 := h.scvx x hx u hu v hv
  have h2 := h.scvx x hx v hv u hu
  have e1 : v - u = -(u - v) := by abel
  rw [e1, map_neg, norm_neg] at h1
  simp only [sub_apply]
  linarith

/-- First-order condition at a minimizer: `⟨A_x(p), u − p⟩ ≥ 0` for all `u ∈ X`. -/
theorem foc (h : m.Assm α β L) {x p : E} (hx : x ∈ m.X) (hp : m.IsRetrain x p) {u : E}
    (hu : u ∈ m.X) : 0 ≤ m.A x p (u - p) :=
  hp.2.isLocalMinOn.hasFDerivWithinAt_nonneg (h.grad x hx p hp.1)
    (sub_mem_posTangentConeAt_of_segment_subset (h.convex.segment_subset hp.1 hu))

/-- The retraining map is `ρ_perf`-Lipschitz: `α ‖T(x) − T(y)‖ ≤ βL ‖x − y‖`. -/
theorem retrain_lip (h : m.Assm α β L) {x y p q : E} (hx : x ∈ m.X) (hy : y ∈ m.X)
    (hp : m.IsRetrain x p) (hq : m.IsRetrain y q) :
    α * ‖p - q‖ ≤ β * L * ‖x - y‖ := by
  have hs := smono h hx hp.1 hq.1
  have f1 := foc h hx hp hq.1
  have f2 := foc h hy hq hp.1
  have hl := dual_le (m.A y q - m.A x q) (p - q)
  have hfl := h.flip y hy x hx q hq.1
  rw [norm_sub_rev y x] at hfl
  have e : q - p = -(p - q) := by abel
  rw [e, map_neg] at f1
  simp only [sub_apply] at hs hl
  have key : α * ‖p - q‖ ^ 2 ≤ β * L * ‖x - y‖ * ‖p - q‖ := by
    have := mul_le_mul_of_nonneg_right hfl (norm_nonneg (p - q))
    nlinarith
  rcases (norm_nonneg (p - q)).eq_or_lt with h0 | h0
  · rw [← h0]; have := mul_nonneg (mul_nonneg h.beta_nonneg h.L_nonneg) (norm_nonneg (x - y))
    simpa using this
  · have : α * ‖p - q‖ * ‖p - q‖ ≤ β * L * ‖x - y‖ * ‖p - q‖ := by nlinarith
    exact le_of_mul_le_mul_right this h0

/-- `α r(x)² ≤ ⟨A_x(x), x − T(x)⟩`. -/
theorem alpha_res_le (h : m.Assm α β L) {x p : E} (hx : x ∈ m.X) (hp : m.IsRetrain x p) :
    α * ‖x - p‖ ^ 2 ≤ m.A x x (x - p) := by
  have hs := smono h hx hx hp.1
  have f := foc h hx hp hx
  simp only [sub_apply] at hs
  linarith

/-- Strong convexity at `x` towards `T(x)`: `reg(x) ≤ ⟨A_x(x), x − T(x)⟩ − (α/2) r(x)²`. -/
theorem reg_le (h : m.Assm α β L) {x p : E} (hx : x ∈ m.X) (hp : m.IsRetrain x p) :
    m.reg x p ≤ m.A x x (x - p) - α / 2 * ‖x - p‖ ^ 2 := by
  have h1 := h.scvx x hx x hx p hp.1
  have e : p - x = -(x - p) := by abel
  rw [e, map_neg, norm_neg] at h1
  unfold reg
  linarith

/-- The first-order error at a feasible point is nonnegative (take `u = x`). -/
lemma FOLE.nonneg {x : E} {η : ℝ} (hg : m.FOLE x η) (hx : x ∈ m.X) : 0 ≤ η := by
  simpa using hg x hx

end Model

end Lemmata.PolyhedralPPAD.Performative
