module

public import Lemmata.ThreeSpaceNine.ChargedPentagon
public import Lemmata.ThreeSpaceNine.ContinuumExclusion
public import Lemmata.ThreeSpaceNine.ChargedAnnulus

@[expose] public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring Metric Filter Set MeasureTheory TopologicalSpace
open scoped ENNReal Topology

private theorem midpoint_positive {i j : Fin 5} (h : i ≠ j) :
    0 < graphEdgePoint i j (1/2) i ∧ 0 < graphEdgePoint i j (1/2) j := by
  norm_num [graphEdgePoint_apply,h,Ne.symm h]

private theorem crossing_square {C : SpherePalette 5} (no : NoRainbowCircle C.carrier)
    {p : UnitSphere} {α : ℝ} {hcut : 5*α < 1} (hα : 20*α < 1) (D : ChargedAnnulus C p α hcut) :
    ∃ e : Equiv.Perm (Fin 5), HasLabeledCycle (permuteSpherePalette C e) p false ∧
      ∀ i j : Fin 5, {i,j} ∈ cycleEdges false →
        ∃ K : Set UnitSphere, IsCompact K ∧ IsConnected K ∧
          (∀ x ∈ K, D.map x = graphEdgePoint (e i) (e j) (1/2)) ∧
          (K ∩ sphere p D.inner).Nonempty ∧ (K ∩ sphere p D.outer).Nonempty := by
  obtain ⟨V,rfl⟩ := exists_centered_chart p
  obtain ⟨G,hcy,hG⟩ := annular_crossing_cycle V D.radii.1 D.radii.2.1.le D.radii.2.2 D.map D.charged D.graph
  have hsub : G ≤ persistentGraph C (chartSphere V 0) := by
    intro i j hij
    obtain ⟨K,_,_,hm,_,x,hx,hxo⟩ := hG i j hij
    have H := D.localGraph x (mem_sphere.mp hxo).le (fun b hb h => disjoint_left.mp (D.clear b hb) hxo (ball_subset_closedBall h))
    rw [hm x hx] at H
    exact graphRealization_positive_adj H hij.ne (midpoint_positive hij.ne).1 (midpoint_positive hij.ne).2
  obtain ⟨e,b,he⟩ := subgraph_cycle_labels C _ hsub hcy
  have H : HasLabeledCycle (permuteSpherePalette C e) (chartSphere V 0) b := fun i j h =>
    let hh := hsub (he i j h)
    ⟨fun h => hh.1 (congrArg e h),hh.2⟩
  cases b
  · exact ⟨e,H,fun i j h => hG _ _ (he i j h)⟩
  · exact (charged_pentagon_impossible no hα D e H).elim

/-- Under the no-rainbow hypothesis, a labeled square has four nontrivial
compact connected interfaces through its center. Points straddled by an
interface have neither endpoint label in essential support. -/
theorem exists_square_continua {C : SpherePalette 5} (no : NoRainbowCircle C.carrier) :
    ∃ (p : UnitSphere) (e : Equiv.Perm (Fin 5)) (a : ℝ), 0 < a ∧
      HasLabeledCycle (permuteSpherePalette C e) p false ∧ ∀ i j : Fin 5, {i,j} ∈ cycleEdges false →
        ∃ K : Set UnitSphere, IsCompact K ∧ IsConnected K ∧ p ∈ K ∧
          (∃ x ∈ K, a ≤ dist x p) ∧ Disjoint (straddledBy K) (surface.restrict (C.carrier (e i))).support ∧
            Disjoint (straddledBy K) (surface.restrict (C.carrier (e j))).support := by
  classical
  let α : ℝ := 1/40
  have hα : 0 < α := by norm_num [α]
  have hc : 5*α < 1 := by norm_num [α]
  obtain ⟨p,a,D,_,ha,houter,hinner,hscale,hsum⟩ := exists_charged_annuli no hα hc
  have H (n) := crossing_square no (by norm_num [α]) (D n)
  obtain ⟨e,he⟩ := (frequently_exists (l := (atTop : Filter ℕ))).mp (Eventually.of_forall H).frequently
  obtain ⟨f,hf,hall⟩ := extraction_of_frequently_atTop he
  refine ⟨p,e,a,ha,(hall 0).1,?_⟩
  intro i j hij
  have hne : e i ≠ e j := e.injective.ne ((hall 0).1 i j hij).1
  choose K hK hconn hm hin hout using fun n => (hall n).2 i j hij
  let L (n) : NonemptyCompacts UnitSphere := ⟨⟨K n,hK n⟩,(hconn n).nonempty⟩
  obtain ⟨S,g,hg,hlim⟩ := CompactSpace.tendsto_subseq L
  have hp := nonemptyCompacts_preconnected_limit hlim (.of_forall fun n => (hconn (g n)).isPreconnected)
  have ht := hf.tendsto_atTop.comp hg.tendsto_atTop
  have hpin : p ∈ S := by
    choose z hz hd using hin
    have he (n) : dist (z (g n)) p = (D (f (g n))).inner := hd (g n)
    exact nonemptyCompacts_mem_limit hlim (x := fun n => z (g n))
      (tendsto_iff_dist_tendsto_zero.mpr (by simpa only [he,Function.comp_def] using hinner.comp ht))
      (.of_forall fun n => hz (g n))
  have hfar := nonemptyCompacts_inter_closed_limit (isClosed_le (continuous_const (y := a)) (continuous_id.dist (continuous_const (y := p))))
    hlim (.of_forall fun n => by
      obtain ⟨x,hx,hxo⟩ := hout (g n)
      exact ⟨x,hx,(houter _).1.le.trans_eq (mem_sphere.mp hxo).symm⟩)
  have hs := (hsum.comp_injective hf.injective).comp_injective hg.injective
  have exclusion (l : Fin 5) (hl : 0 < graphEdgePoint (e i) (e j) (1/2) l) :=
    continuum_avoids_support hα (fun n => D (f (g n))) l (hscale.comp ht) hs (fun n => L (g n)) S hlim
      (fun n => (hconn _).isPreconnected) (fun n x hx => by rw [hm (g n) x hx]; exact hl)
  exact ⟨S,S.isCompact,⟨S.nonempty,hp⟩,hpin,hfar,exclusion _ (midpoint_positive hne).1,
    exclusion _ (midpoint_positive hne).2⟩

end Lemmata.ThreeSpaceNine
