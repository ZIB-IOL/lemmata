module

public import Lemmata.ThreeSpaceNine.UnitTriangles
public import Lemmata.ThreeSpaceNine.Finite.StateFamilies

public section

namespace Lemmata.ThreeSpaceNine.Finite

open ThreeSpaceColoring MeasureTheory Set

private theorem triangle_free_image {ι : Type*} [Fintype ι] (f : ι → State)
    (h : ∀ i j k, Disjoint (f i) (f j) → Disjoint (f i) (f k) → ¬ Disjoint (f j) (f k)) :
    ∀ a ∈ Finset.univ.image f, ∀ b ∈ Finset.univ.image f, ∀ c ∈ Finset.univ.image f,
      Disjoint a b → Disjoint a c → ¬ Disjoint b c := by
  intro a ha b hb c hc
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hc
  exact h i j k

private theorem triangle_free_cycle :
    ∀ a ∈ pentagonStates, ∀ b ∈ pentagonStates, ∀ c ∈ pentagonStates,
      Disjoint a b → Disjoint a c → ¬ Disjoint b c :=
  triangle_free_image pentagon (by decide +kernel)

private theorem triangle_free_tips :
    ∀ a ∈ tipStates, ∀ b ∈ tipStates, ∀ c ∈ tipStates,
      Disjoint a b → Disjoint a c → ¬ Disjoint b c :=
  triangle_free_image tips (by decide +kernel)

/-- The two parts of the join are triangle-free. Their preimages would give
two measurable classes both avoiding unit equilateral triangles. -/
theorem pentagonTarget_impossible : ¬ PentagonTarget := by
  rintro ⟨c,hm,hs,hd⟩
  let A := c ⁻¹' (pentagonStates : Set State)
  have hA : MeasurableSet A := pentagonStates.finite_toSet.measurableSet.preimage hm
  obtain ⟨x,y,z,hxy,hxz,hyz,hmono⟩ := monochromatic_unit_triangle A hA
  have hedge {a b : UnitSphere} (h : dist a b = 1) :
      ∀ᵐ U ∂frameLaw, Disjoint (c (rotate U a)) (c (rotate U b)) := by
    obtain ⟨V,rfl,rfl⟩ := exists_rotate_edge h
    exact (measurePreserving_mul_right frameLaw V).quasiMeasurePreserving.ae
      (p := fun W => Disjoint (c (rotate W northPole)) (c (rotate W (neighborCircle 0)))) hd
  apply hmono
  filter_upwards [hedge hxy,hedge hxz,hedge hyz,(measurePreserving_orbit x).quasiMeasurePreserving.ae hs,
    (measurePreserving_orbit y).quasiMeasurePreserving.ae hs,
    (measurePreserving_orbit z).quasiMeasurePreserving.ae hs] with U h₁ h₂ h₃ sx sy sz h
  rcases h with ⟨px,py,pz⟩ | ⟨nx,ny,nz⟩
  · exact triangle_free_cycle _ px _ py _ pz h₁ h₂ h₃
  · exact triangle_free_tips _ ((Finset.mem_union.mp sx).resolve_left nx)
      _ ((Finset.mem_union.mp sy).resolve_left ny) _ ((Finset.mem_union.mp sz).resolve_left nz) h₁ h₂ h₃

end Lemmata.ThreeSpaceNine.Finite
