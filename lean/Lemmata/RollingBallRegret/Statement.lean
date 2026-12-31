module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

/-!
# Deterministic online regret with an inner rolling radius

A strategy receives only its finite transcript. It must certify the play
on every consistent prefix before observing the current gradient. The body,
fixed selector and loss sequence are quantified after the strategy.
-/

@[expose] public section
namespace Lemmata.RollingBallRegret

open scoped RealInnerProductSpace

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The radius is a public lower bound. The diameter is a public upper bound. -/
structure Body {n : ℕ} (anchor : Space n) (D r : ℝ) where
  carrier : Set (Space n)
  compact : IsCompact carrier
  convex : Convex ℝ carrier
  anchor_mem : anchor ∈ carrier
  diameter : ∀ x ∈ carrier, ∀ y ∈ carrier, ‖x - y‖ ≤ D
  rolling : ∀ z ∈ carrier, ∀ v : Space n, ‖v‖ = 1 →
    (∀ x ∈ carrier, ⟪v, x⟫ ≤ ⟪v, z⟫) →
    ∀ b : Space n, ‖b‖ ≤ r → z - r • v + b ∈ carrier

/-- One fixed selector, including on faces with more than one minimizer. -/
structure Oracle {n : ℕ} {a : Space n} {D r : ℝ} (C : Body a D r) where
  answer : Space n → Space n
  feasible : ∀ q, answer q ∈ C.carrier
  minimizes : ∀ q, ∀ u ∈ C.carrier, ⟪q, answer q⟫ ≤ ⟪q, u⟫
  at_zero : answer 0 = a

/-- A completed round records the replies in their order, followed by its gradient. -/
abbrev Round (E : Type*) (m : ℕ) := (Fin m → E) × E

/-- A query can inspect the completed rounds and just the earlier slots in the
current round. Slots after an early stop may be filled with zero queries. -/
structure Strategy (E : Type*) (m : ℕ) [MeasurableSpace E] where
  query (t : ℕ) (j : Fin m) : ((Fin t → Round E m) × (Fin j.val → E)) → E
  play (t : ℕ) : ((Fin t → Round E m) × (Fin m → E)) → E
  measurable_query : ∀ t j, Measurable (query t j)
  measurable_play : ∀ t, Measurable (play t)

variable {n m : ℕ} {D L r : ℝ} {a : Space n}

/-- Round zero plays the public anchor and makes no queries. Its reply slots
are filled with the known anchor so that all round records have one type. -/
def Strategy.position (A : Strategy (Space n) m) (anchor : Space n)
    (ω : ℕ → Round (Space n) m) (t : ℕ) : Space n :=
  if t = 0 then anchor else A.play t (fun i => ω i, (ω t).1)

/-- Consistency of exactly the calls preceding the first `k` plays. Later
observations have no bearing on the feasibility of an earlier play. -/
def Strategy.Consistent (A : Strategy (Space n) m) {C : Body a D r} (O : Oracle C)
    (ω : ℕ → Round (Space n) m) (k : ℕ) : Prop :=
  ∀ t < k, ∀ j : Fin m, (ω t).1 j =
    if t = 0 then a else O.answer (A.query t j
      (fun s => ω s, fun i => (ω t).1 ⟨i.val, i.isLt.trans j.isLt⟩))

/-- Feasible on every body and every oracle consistent with the observed prefix. -/
def Strategy.Certified (A : Strategy (Space n) m) (a : Space n) (D r : ℝ) : Prop :=
  ∀ (C : Body a D r) (O : Oracle C) (ω : ℕ → Round (Space n) m) (t : ℕ),
    A.Consistent O ω (t + 1) → A.position a ω t ∈ C.carrier

/-- The comparator-wise form also bounds the supremum defining regret. The
loss and subgradient conditions are imposed only along the realized path, so
the quantifiers include adaptive losses. -/
def Strategy.Guarantees (A : Strategy (Space n) m) (a : Space n) (D L r : ℝ)
    (T : ℕ) (bound : ℝ) : Prop :=
  ∀ (C : Body a D r) (O : Oracle C) (ω : ℕ → Round (Space n) m),
    A.Consistent O ω T →
    ∀ f : ℕ → Space n → ℝ,
      (∀ t < T, ConvexOn ℝ C.carrier (f t)) →
      (∀ t < T, ‖(ω t).2‖ ≤ L) →
      (∀ t < T, ∀ u ∈ C.carrier,
        f t (A.position a ω t) - f t u ≤ ⟪(ω t).2, A.position a ω t - u⟫) →
      ∀ u ∈ C.carrier, ∑ t ∈ Finset.range T, (f t (A.position a ω t) - f t u) ≤ bound

/-- Known-radius regret scale. -/
noncomputable def rate (D L r : ℝ) (T m : ℕ) : ℝ :=
  let Δ := D - 2 * r
  L * (D * Real.sqrt T + min
    (Δ * (T : ℝ) ^ (3 / 4 : ℝ) * (m : ℝ) ^ (-(1 / 4 : ℝ)))
    (Δ ^ 2 / r * Real.sqrt ((T : ℝ) / m)))

end Lemmata.RollingBallRegret
