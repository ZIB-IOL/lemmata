module

public import Lemmata.ThreeSpaceNine.BinaryWalk
public import Lemmata.ThreeSpaceNine.EssentialInteriors

@[expose] public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring Real Metric Filter Set MeasureTheory MeasureTheory.Measure
open scoped ENNReal RealInnerProductSpace Topology

theorem BinaryOn.symm {k : ℕ} {C : SpherePalette k} {i j : Fin k} {O : Set UnitSphere}
    (h : BinaryOn C i j O) : BinaryOn C j i O := h.mono fun _ h hu => (h hu).symm

theorem BinaryOn.pure_of_unsupported {k : ℕ} {C : SpherePalette k} {i j : Fin k} {O : Set UnitSphere}
    (h : BinaryOn C i j O) (ho : IsOpen O) {x : UnitSphere} (hx : x ∈ O) (hi : x ∉ (surface.restrict (C.carrier i)).support) :
    x ∈ essentialInterior surface (C.carrier j) := by
  apply mem_essentialInterior_of_mem_open (ho.inter Measure.isOpen_compl_support) ⟨hx,hi⟩
  have H := (ae_restrict_iff' (C.measurable i)).mp (Measure.support_mem_ae (μ := surface.restrict (C.carrier i)))
  filter_upwards [h,H] with z h₀ h₁ hz
  exact (h₀ hz.1).resolve_left (fun hm => hz.2 (h₁ hm))

theorem BinaryOn.pure_at_incident {k : ℕ} {C : SpherePalette k} {i j : Fin k} (hij : i ≠ j)
    {O P : Set UnitSphere} (ho : IsOpen O) (hp : IsOpen P) (hO : BinaryOn C i j O) (hP : BinaryOn C i j P)
    {x y : UnitSphere} (hx : x ∈ O) (hy : y ∈ P) (hd : dist x y = 1) :
    x ∈ essentialInterior surface (C.carrier i) ∪ essentialInterior surface (C.carrier j) := by
  obtain ⟨V,rfl,rfl⟩ := exists_rotate_edge hd
  by_cases hi : rotate V northPole ∈ (surface.restrict (C.carrier i)).support
  · apply Or.inl
    apply hO.symm.pure_of_unsupported ho hx
    intro hj
    let N := (fun q => rotate V (walkMid q)) ⁻¹' P ∩ (fun q => rotate V (twoStep q)) ⁻¹' O
    have hc : Continuous (rotate V) := continuous_rotate.comp (continuous_const.prodMk continuous_id)
    have hN : IsOpen N := (hp.preimage (hc.comp continuous_walkMid)).inter (ho.preimage (hc.comp continuous_twoStep))
    have hmem : (0,0) ∈ N := ⟨hy,by change rotate V (twoStep (0,0)) ∈ O; rwa [twoStep_origin]⟩
    have H := (binary_walk_from_support V ho hp hO hP hi).and (binary_walk_from_support V ho hp hO.symm hP.symm hj)
    obtain ⟨q,hq,hw⟩ := exists_mem_of_measure_ne_zero_of_ae (hN.measure_pos (angleLaw.prod angleLaw) ⟨_,hmem⟩).ne' (ae_restrict_of_ae H)
    exact disjoint_left.mp (C.disjoint hij) (hw.1 hq.1 hq.2) (hw.2 hq.1 hq.2)
  · exact Or.inr (hO.pure_of_unsupported ho hx hi)

/-- An incident pair in two open patches using the same two labels has
opposite, locally full colors at its endpoints. -/
theorem binary_patches_opposite {k : ℕ} {C : SpherePalette k} {i j : Fin k} (hij : i ≠ j)
    {O P : Set UnitSphere} (ho : IsOpen O) (hp : IsOpen P) (hO : BinaryOn C i j O) (hP : BinaryOn C i j P)
    {x y : UnitSphere} (hx : x ∈ O) (hy : y ∈ P) (hd : dist x y = 1) :
    (x ∈ essentialInterior surface (C.carrier i) ∧ y ∈ essentialInterior surface (C.carrier j)) ∨
    (x ∈ essentialInterior surface (C.carrier j) ∧ y ∈ essentialInterior surface (C.carrier i)) := by
  have h₀ := BinaryOn.pure_at_incident hij ho hp hO hP hx hy hd
  have h₁ := BinaryOn.pure_at_incident hij hp ho hP hO hy hx ((dist_comm ..).trans hd)
  rcases h₀ with h | h
  · exact Or.inl ⟨h,h₁.resolve_left (fun h' => independent_essentialInterior _ (C.independent i) h h' hd)⟩
  · exact Or.inr ⟨h,h₁.resolve_right (fun h' => independent_essentialInterior _ (C.independent j) h h' hd)⟩

end Lemmata.ThreeSpaceNine
