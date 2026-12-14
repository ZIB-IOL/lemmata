module

public import Lemmata.Riemannian.Defs.Exponential
public import Lemmata.Riemannian.Proof.Functions

@[expose] public section

/-!
# The exponential map

The exponential map at a point is the inverse of the logarithm; it maps a vector of length `r`
to a point at distance `r`, and the geodesic from `x` to `y` is `t ↦ expMap x (t • logMap x y)`.
-/

namespace Lemmata.Riemannian

universe u v

variable {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
  [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] [HasExpMap M T]

theorem logMap_expMap (x : M) (v : T x) : logMap x (expMap x v) = v :=
  HasExpMap.logMap_expMap x v

theorem expMap_logMap (x y : M) : expMap x (logMap x y) = y :=
  logMap_injective x (logMap_expMap x _)

theorem expMap_zero (x : M) : expMap x (0 : T x) = x := by
  rw [← logMap_self x, expMap_logMap]

theorem dist_expMap (x : M) (v : T x) : dist x (expMap x v) = ‖v‖ := by
  rw [← norm_logMap, logMap_expMap]

theorem expMap_injective (x : M) : Function.Injective (expMap x : T x → M) := fun v w h => by
  rw [← logMap_expMap x v, h, logMap_expMap]

theorem logMap_surjective (x : M) : Function.Surjective (logMap x : M → T x) := fun v =>
  ⟨expMap x v, logMap_expMap x v⟩

/-- The geodesic from `x` to `y` in terms of the exponential map. -/
theorem geodesic_eq_expMap (x y : M) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    geodesic x y t = expMap x (t • logMap x y) :=
  logMap_injective x (by rw [logMap_geodesic x y ht, logMap_expMap])

/-- The points `expMap x (s • v)`, `0 ≤ s ≤ 1`, form the geodesic from `x` to `expMap x v`. -/
theorem geodesic_expMap (x : M) (v : T x) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    geodesic x (expMap x v) s = expMap x (s • v) := by
  rw [geodesic_eq_expMap x _ hs, logMap_expMap]

/-- **Runs exist.** In a space with an exponential map, every rule that prescribes the
logarithm of the next point from the current point has a run from every starting point. -/
theorem exists_run (V : ℕ → ∀ x : M, T x) (x₀ : M) :
    ∃ x : ℕ → M, x 0 = x₀ ∧ ∀ t, logMap (x t) (x (t + 1)) = V t (x t) :=
  ⟨fun t => Nat.rec x₀ (fun t xt => expMap xt (V t xt)) t, rfl, fun _ => logMap_expMap _ _⟩

/-- Around an interior point, a set contains points in every direction at arbitrarily small
distances. -/
theorem exists_logMap_eq_smul_of_mem_interior {X : Set M} {x : M} (hx : x ∈ interior X)
    (v : T x) : ∀ ε > 0, ∃ t ∈ Set.Ioc (0 : ℝ) ε, ∃ y ∈ X, logMap x y = t • v := by
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  have hpos : 0 < min ε (δ / (2 * (‖v‖ + 1))) := lt_min hε (by positivity)
  refine ⟨_, ⟨hpos, min_le_left _ _⟩, expMap x (min ε (δ / (2 * (‖v‖ + 1))) • v), ?_,
    logMap_expMap _ _⟩
  apply interior_subset
  apply hball
  rw [Metric.mem_ball, dist_comm, dist_expMap, norm_smul, Real.norm_eq_abs, abs_of_pos hpos]
  have h1 : min ε (δ / (2 * (‖v‖ + 1))) * ‖v‖ ≤ δ / (2 * (‖v‖ + 1)) * ‖v‖ :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg v)
  have h2 : δ / (2 * (‖v‖ + 1)) * ‖v‖ < δ := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [norm_nonneg v]
  linarith

/-- **The gradient is unique in the interior.** In a space with an exponential map, if `f` is
convex on `X` with the field `g` and smooth with the field `g'`, the two fields agree on the
interior of `X`. -/
theorem grad_eq_of_mem_interior {X : Set M} {f : M → ℝ} {g g' : ∀ x, T x} {L : ℝ}
    (hc : GConvexOn X f g) (hs : GSmoothOn X f g' L) {x : M} (hx : x ∈ interior X) :
    g x = g' x :=
  grad_eq_of_gConvexOn_of_gSmoothOn hc hs (interior_subset hx)
    (exists_logMap_eq_smul_of_mem_interior hx _)

section Euclidean

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem euclidean_expMap (x v : E) : expMap x v = x + v := rfl

end Euclidean

end Lemmata.Riemannian
