module

public import Lemmata.RiemannianAcceleration.Proof.Weights
public import Mathlib.Topology.Order.Compact

@[expose] public section

/-! # Exact runs on compact feasible sets -/

namespace Lemmata.RiemannianAcceleration

open Lemmata.Riemannian

universe u v

variable {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
  [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] [HasExpMap M T]

/-- On a compact feasible set with a continuous objective and an exponential map, there is
an exact Riemacon run from every feasible initial center. Every returned proximal point is
also the exact witness of the relative criterion. This proves existence, not an oracle cost. -/
theorem riemacon_exact_run {X : Set M} (hX : IsCompact X) {f : M → ℝ} (hf : ContinuousOn f X)
    {γ : ℝ} (hγ : 0 < γ) (D ξ : ℝ) {x₀ : M} (hx₀ : x₀ ∈ X) :
    ∃ (x y : ℕ → M) (z : ∀ k, T (y k)), x 0 = x₀ ∧ IsRiemaconRun X f γ D ξ x y y z := by
  have hprox (x : M) : ∃ q, IsProximalPoint X f γ x q := by
    have hc : ContinuousOn (proxValue f γ x) X := hf.add (by fun_prop)
    obtain ⟨q, hq, hmin⟩ := hX.exists_isMinOn ⟨x₀, hx₀⟩ hc
    exact ⟨q, hq, fun y hy => hmin hy⟩
  let P (x : M) := Classical.choose (hprox x)
  have hP (x : M) : IsProximalPoint X f γ x (P x) := Classical.choose_spec (hprox x)
  let state : ℕ → M × (Σ y : M, T y) := Nat.rec (x₀, ⟨P x₀, 0⟩) fun k old =>
    let yp := old.2.1
    let w := radialClip D old.2.2
    let a := riemaconWeight γ ξ (k + 1)
    let A := riemaconMass γ ξ k
    let x := expMap yp ((a / (A + a)) • w)
    let y := P x
    (x, ⟨y, moveDual x y (moveDual yp x w - (a / ξ) • proxDirection γ x y)⟩)
  let x (k : ℕ) := (state k).1
  let y (k : ℕ) := (state k).2.1
  let z (k : ℕ) : T (y k) := (state k).2.2
  have hy (k : ℕ) : y k = P (x k) := by cases k <;> rfl
  have htest (k : ℕ) : IsRiemaconProx X f γ (riemaconDelta k) (x k) (y k) (y k) := by
    rw [hy k]
    have hd := riemaconDelta_pos k
    exact ⟨hP _, (hP _).1, le_add_of_nonneg_right (by positivity)⟩
  refine ⟨x, y, z, rfl, hx₀, htest 0, rfl, fun k => ⟨?_, htest (k + 1), rfl⟩⟩
  let a := riemaconWeight γ ξ (k + 1)
  let A := riemaconMass γ ξ k
  change logMap (y k) (expMap (y k) ((a / (A + a)) • radialClip D (z k))) = _
  rw [logMap_expMap]

end Lemmata.RiemannianAcceleration
