module

public import Lemmata.RiemannianMinMax.Defs

@[expose] public section

namespace Lemmata.RiemannianMinMax

variable {M N : Type*} [MetricSpace M] [MetricSpace N]

/-- The subsolver's relative target measured against the exact slice response. -/
def IsRABRStep (X : Set M) (Y : Set N) (f : M → N → ℝ) (μx μy : ℝ) (x x' : M) (y y' : N) : Prop :=
  x ∈ X ∧ y ∈ Y ∧ x' ∈ X ∧ y' ∈ Y ∧ ∃ a b,
    IsMinResponse X f y a ∧ IsMaxResponse Y f x' b ∧
    f x' y - f a y ≤ μx / 512 * dist x a ^ 2 ∧
    f x' b - f x' y' ≤ μy / 512 * dist y b ^ 2

/-- A finite run of alternating best responses with relative slice accuracy. -/
def IsRABRRun (X : Set M) (Y : Set N) (f : M → N → ℝ) (μx μy : ℝ) (K : ℕ)
    (x : ℕ → M) (y : ℕ → N) : Prop :=
  ∀ k < K, IsRABRStep X Y f μx μy (x k) (x (k + 1)) (y k) (y (k + 1))

/-- Weighted response bounds to the saddle responses. -/
def RABRSensitivity (X : Set M) (Y : Set N) (f : M → N → ℝ) (w : ℝ) (p : M) (q : N) : Prop :=
  (∀ y ∈ Y, ∀ a, IsMinResponse X f y a → dist a p ≤ (w / 2) * dist y q) ∧
  (∀ x ∈ X, ∀ b, IsMaxResponse Y f x b → w * dist b q ≤ dist x p / 2)

/-- The two quadratic penalties can have distinct weights, as in the nested regularizations. -/
noncomputable def regularizedPayoff (f : M → N → ℝ) (νx νy : ℝ) (a : M) (b : N) (x : M) (y : N) : ℝ :=
  f x y + νx * (dist x a ^ 2 / 2) - νy * (dist y b ^ 2 / 2)

end Lemmata.RiemannianMinMax
