module

public import Lemmata.ThreeSpaceColoring.Horizontal
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! # Product coordinates for the three-dimensional transfer theorem -/

@[expose] public section

namespace Lemmata.ThreeSpaceColoring

open MeasureTheory MeasureTheory.Measure Set

/-- Identify Euclidean three-space linearly with its horizontal and vertical coordinates. -/
noncomputable def horizontalCoordinates : Space ≃ₗ[ℝ] (ℂ × ℝ) where
  toFun x := (⟨x 0,x 1⟩,x 2)
  invFun p := horizontal p.2 p.1
  left_inv x := by ext j; fin_cases j <;> rfl
  right_inv p := by cases p; rfl
  map_add' x y := by rfl
  map_smul' r x := by
    apply Prod.ext
    · apply Complex.ext <;> simp [Complex.real_smul,Complex.mul_re,Complex.mul_im]
    · rfl

theorem coordinate_distance_sq (x y : Space) :
    dist x y ^ 2 = ‖(horizontalCoordinates x).1-(horizontalCoordinates y).1‖^2 +
      ((horizontalCoordinates x).2-(horizontalCoordinates y).2)^2 := by
  rw [dist_eq_norm,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three,Complex.sq_norm,Complex.normSq_apply]
  change ((x 0)-(y 0))^2 + ((x 1)-(y 1))^2 + ((x 2)-(y 2))^2 = _
  change _ = ((x 0)-(y 0))*((x 0)-(y 0)) + ((x 1)-(y 1))*((x 1)-(y 1)) + ((x 2)-(y 2))^2
  ring

theorem quasiMeasurePreserving_coordinates :
    QuasiMeasurePreserving horizontalCoordinates volume volume := by
  refine ⟨horizontalCoordinates.toContinuousLinearEquiv.continuous.measurable,?_⟩
  change (volume.map horizontalCoordinates) ≪ (volume : Measure ℂ).prod (volume : Measure ℝ)
  exact absolutelyContinuous_isAddHaarMeasure _ _

/-- Disjoint measurable independent cores obtained in product coordinates
pull back to disjoint Borel cores in the Euclidean metric. -/
theorem cores_from_product {k : ℕ} (A : Fin k → Set (ℂ × ℝ)) (hm : ∀ i, MeasurableSet (A i))
    (hd : Pairwise fun i j => Disjoint (A i) (A j)) (hc : volume (⋃ i, A i)ᶜ = 0)
    (hp : ∀ i, ∀ x ∈ A i, ∀ y ∈ A i, ‖x.1-y.1‖^2 + (x.2-y.2)^2 ≠ 1) : Nonempty (ColorClasses k) := by
  have H : ∀ᵐ p ∂volume, p ∈ ⋃ i, A i := ae_iff.mpr hc
  refine ⟨⟨fun i => horizontalCoordinates ⁻¹' A i,fun i => (hm i).preimage quasiMeasurePreserving_coordinates.measurable,
    fun _ _ h => (hd h).preimage _,?_,?_⟩⟩
  · exact (quasiMeasurePreserving_coordinates.ae H).mono fun x hx => (mem_iUnion.mp hx : ∃ i, horizontalCoordinates x ∈ A i)
  · intro i x hx y hy he
    apply hp i _ hx _ hy
    rw [← coordinate_distance_sq,he,one_pow]

end Lemmata.ThreeSpaceColoring
