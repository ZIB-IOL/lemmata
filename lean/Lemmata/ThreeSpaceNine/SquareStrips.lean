module

public import Lemmata.ThreeSpaceNine.SquareStripGeometry
public import Lemmata.ThreeSpaceNine.FiniteCycleCenters
public import Lemmata.ThreeSpaceNine.SquareStates
public import Lemmata.ThreeSpaceNine.SquareContinua

@[expose] public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring Real Metric Filter Set MeasureTheory MeasureTheory.Measure TopologicalSpace
open scoped ENNReal RealInnerProductSpace Topology

theorem exists_square_strips {C : SpherePalette 5} (no : NoRainbowCircle C.carrier) :
    ∃ (B : SpherePalette 5) (V : FrameGroup), NoRainbowCircle B.carrier ∧
      (∀ i, B.carrier i ⊆ (surface.restrict (B.carrier i)).support) ∧
      HasLabeledCycle B (rotate V northPole) false ∧ Nonempty (SquareStrips B V) := by
  classical
  obtain ⟨A,hsub,hsupp⟩ := exists_supported_palette C
  have hn := no.mono hsub
  obtain ⟨p,e,a,ha,hcy,hK⟩ := exists_square_continua hn
  obtain ⟨V,rfl⟩ := exists_rotate northPole p
  let p := rotate V northPole
  let B := permuteSpherePalette A e
  have H (j : Fin 4) := hK (squareStart j) (squareEnd j) (squareEdge_mem j)
  choose K _ hc hp hf h₁ h₂ using H
  choose x hx hd using hf
  choose w q ht hq _ hlim using fun j => exists_tangent_secant (hc j).isPreconnected (hp j) (hx j) (ha.trans_le (hd j))
  choose b hb using fun j => tangent_azimuth V (w j) (ht j)
  have he (j : Fin 4) {u : UnitSphere} (hu : u ∈ straddledBy (K j)) : ∀ i ∈ squareEdge j, u ∉ B.carrier i := by
    intro i hi hmem
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact disjoint_left.mp (h₁ j) hu (hsupp _ hmem)
    · obtain rfl := Finset.mem_singleton.mp hi
      exact disjoint_left.mp (h₂ j) hu (hsupp _ hmem)
  refine ⟨B,V,hn.permute e,fun i => hsupp (e i),hcy,⟨⟨b,?_⟩⟩⟩
  intro j s t hs
  have hz : ⟪(rotate V (neighborCircle t):Space),(p:Space)⟫ = 1/2 := by
    have H := sphere_dist_sq (rotate V (neighborCircle t)) p
    rw [dist_comm,dist_rotate,dist_north_neighbor] at H
    linarith
  have H := secant_one_sided_strips (hp j) (hq j) (hlim j) hz
  have hr : 0 < sqrt (1-(1/2:ℝ)^2) := sqrt_pos_of_pos (by norm_num)
  cases s
  · have hh := H.1 (by rw [hb]; exact mul_pos hr hs)
    exact hh.mono fun u hu hi => he j (hu hi)
  · have hh := H.2 (by rw [hb]; exact mul_neg_of_pos_of_neg hr hs)
    exact hh.mono fun u hu hi => he j (hu hi)

end Lemmata.ThreeSpaceNine
