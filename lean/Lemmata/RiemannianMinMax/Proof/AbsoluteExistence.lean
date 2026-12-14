module

public import Lemmata.RiemannianMinMax.AbsoluteDefs

public section

namespace Lemmata.RiemannianMinMax

open Lemmata.Riemannian Lemmata.RiemannianAcceleration

/-- On a compact set with a continuous objective and an exponential map, all proximal steps
can be chosen exact. This realizes a finite run for any nonnegative prescribed tolerance. -/
theorem riemaconSC_exact_run_aux {M : Type*} [MetricSpace M] {T : M → Type*}
    [∀ x, NormedAddCommGroup (T x)] [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T]
    [HasExpMap M T] {X : Set M} (hX : IsCompact X) {f : M → ℝ} (hf : ContinuousOn f X)
    {γ μ D ξ ε' : ℝ} (hε' : 0 ≤ ε') {x₀ : M} (hx₀ : x₀ ∈ X) (N : ℕ) :
    ∃ (x y : ℕ → M) (w : ∀ k, T (y k)), x 0 = x₀ ∧ IsRiemaconSCRun X f γ μ D ξ ε' N x y y w := by
  have hprox (x : M) : ∃ q, IsProximalPoint X f γ x q := by
    have hc : ContinuousOn (proxValue f γ x) X := hf.add (by fun_prop)
    obtain ⟨q, hq, hmin⟩ := hX.exists_isMinOn ⟨x₀, hx₀⟩ hc
    exact ⟨q, hq, fun _ hy => hmin hy⟩
  let P (x : M) := Classical.choose (hprox x)
  have hP (x : M) : IsProximalPoint X f γ x (P x) := Classical.choose_spec (hprox x)
  let K := riemaconSCCondition γ μ
  let c := riemaconSCGrowth ξ K
  let state : ℕ → M × (Σ y : M, T y) := Nat.rec (x₀, ⟨P x₀, 0⟩) fun _ old =>
    let yp := old.2.1
    let clip := radialClip D old.2.2
    let x := expMap yp ((ξ * c / (1 + ξ * c)) • clip)
    let y := P x
    let w := moveDual x y (riemaconSCMirror K c (moveDual yp x clip) (logMap x y))
    (x, ⟨y, w⟩)
  let x (k : ℕ) := (state k).1
  let y (k : ℕ) := (state k).2.1
  let w (k : ℕ) : T (y k) := (state k).2.2
  have hy (k : ℕ) : y k = P (x k) := by cases k <;> rfl
  have htest (k : ℕ) : IsAbsoluteProx X f γ ε' (x k) (y k) (y k) := by
    rw [hy k]
    exact ⟨hP _, (hP _).1, le_add_of_nonneg_right hε'⟩
  refine ⟨x, y, w, rfl, hx₀, htest 0, rfl, fun k _ => ⟨?_, htest (k + 1), rfl⟩⟩
  change logMap (y k) (expMap (y k) ((ξ * c / (1 + ξ * c)) • radialClip D (w k))) = _
  rw [logMap_expMap]

end Lemmata.RiemannianMinMax
