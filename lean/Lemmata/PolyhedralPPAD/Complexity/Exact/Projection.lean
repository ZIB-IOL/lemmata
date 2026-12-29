module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Lemmata.PolyhedralPPAD.Basic.Farkas

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Finset
open scoped Classical
noncomputable section
namespace Lemmata.PolyhedralPPAD.Exact

open Real

/-- The rationals inside `ℝ`. -/
def ratS : Subfield ℝ := (Rat.castHom ℝ).fieldRange

lemma mem_ratS {x : ℝ} : x ∈ ratS ↔ ∃ q : ℚ, (q : ℝ) = x := by
  simp [ratS, RingHom.mem_fieldRange]

lemma ratCast_mem_ratS (q : ℚ) : (q : ℝ) ∈ ratS := mem_ratS.2 ⟨q, rfl⟩

lemma natCast_mem_ratS (k : ℕ) : (k : ℝ) ∈ ratS := by
  simp

variable {ι : Type*} [Fintype ι]

section Proj
variable (K : Submodule ℝ (ι → ℝ))

/-- `K` as a subspace of the Euclidean space on `ι`. -/
def eucK : Submodule ℝ (EuclideanSpace ℝ ι) := K.comap (WithLp.linearEquiv 2 ℝ (ι → ℝ)).toLinearMap

/-- The orthogonal projection onto `K` for the standard dot product. -/
def projP : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) :=
  (WithLp.linearEquiv 2 ℝ (ι → ℝ)).toLinearMap ∘ₗ ((eucK K).starProjection).toLinearMap ∘ₗ
    (WithLp.linearEquiv 2 ℝ (ι → ℝ)).symm.toLinearMap

/-- `Ψ = I − P_K` as a matrix. -/
def projΨ (i j : ι) : ℝ := (if i = j then 1 else 0) - projP K (Pi.single j 1) i

omit [Fintype ι] in
lemma single_eq_ite (j : ι) : (fun k => if j = k then (1 : ℝ) else 0) = Pi.single j 1 := by
  funext k; simp [Pi.single_apply, eq_comm]

lemma projP_apply (x : ι → ℝ) :
    projP K x = WithLp.ofLp ((eucK K).starProjection (WithLp.toLp 2 x)) := rfl

lemma projP_mem (x : ι → ℝ) : projP K x ∈ K := by
  have := (eucK K).starProjection_apply_mem (WithLp.toLp 2 x)
  exact this

lemma projP_eq_self_iff (x : ι → ℝ) : projP K x = x ↔ x ∈ K := by
  rw [projP_apply]
  have e : x ∈ K ↔ WithLp.toLp 2 x ∈ eucK K := Iff.rfl
  rw [e, ← (eucK K).starProjection_eq_self_iff]
  constructor
  · intro h; simpa using congrArg (WithLp.toLp 2) h
  · intro h; rw [h]

end Proj

/-! ### Uniqueness of the projection -/

section Proj
variable {K : Submodule ℝ (ι → ℝ)}

/-- `x − P_K x ⊥ K`. -/
lemma projP_orth (x : ι → ℝ) {k : ι → ℝ} (hk : k ∈ K) : (x - projP K x) ⬝ᵥ k = 0 := by
  have h := (eucK K).starProjection_inner_eq_zero (WithLp.toLp 2 x) (WithLp.toLp 2 k) hk
  rw [EuclideanSpace.inner_eq_star_dotProduct] at h
  simp only [star_trivial] at h
  rw [dotProduct_comm]
  exact h

/-- **Uniqueness**: `y ∈ K` and `x − y ⊥ K` give `P_K x = y`. -/
theorem projP_eq_of {x y : ι → ℝ} (hy : y ∈ K) (h : ∀ k ∈ K, (x - y) ⬝ᵥ k = 0) :
    projP K x = y := by
  rw [projP_apply]
  have := (eucK K).eq_starProjection_of_mem_of_inner_eq_zero (u := WithLp.toLp 2 x)
    (v := WithLp.toLp 2 y) hy (fun w hw => by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial]
      rw [dotProduct_comm]
      exact h _ hw)
  rw [this]

end Proj

/-- Coordinate matrix of the orthogonal projection with a uniform basis convention. -/
def projEntry {ι : Type*} [Fintype ι] (K : Submodule ℝ (ι → ℝ)) (i j : ι) : ℝ :=
  projP K (Pi.single j 1) i

variable {κ : Type*} [Fintype κ]

lemma gram_dot_ne_zero {v : κ → ι → ℝ} (hv : LinearIndependent ℝ v) :
    (Matrix.of fun k i => v i ⬝ᵥ v k).det ≠ 0 := by
  let e := (WithLp.linearEquiv 2 ℝ (ι → ℝ)).symm
  have he := hv.map' e.toLinearMap (LinearMap.ker_eq_bot.mpr e.injective)
  have heq : Matrix.of (fun k i => v i ⬝ᵥ v k) = Matrix.gram ℝ (e.toLinearMap ∘ v) := by
    ext k i
    rw [Matrix.gram_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    rfl
  rw [heq]
  exact Matrix.det_gram_ne_zero_iff_linearIndependent.mpr he

end Lemmata.PolyhedralPPAD.Exact
