module

public import Mathlib.Topology.Sets.VietorisTopology
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.MetricSpace.Closeds

/-!
Generic hyperspace lemmas adapted from OpenAI's ContinuumLimits.lean,
revision 3344da59991ed94f9ba711217b29c1d760badfa6 (Apache License 2.0).
The planar application is replaced by spherical cap limits in this entry.
-/

public section

namespace Lemmata.ThreeSpaceNine

open Set Filter Topology TopologicalSpace
universe u v

/-- Connectedness passes to a Vietoris (equivalently compact Hausdorff metric) limit. -/
theorem nonemptyCompacts_preconnected_limit {X : Type u} [TopologicalSpace X]
    [T2Space X] [NormalSpace X] {ι : Type v} {l : Filter ι} [NeBot l]
    {K : ι → NonemptyCompacts X} {L : NonemptyCompacts X}
    (hlim : Tendsto K l (𝓝 L)) (hc : ∀ᶠn in l,IsPreconnected (K n : Set X)) :
    IsPreconnected (L : Set X) := by
  apply (isPreconnected_iff_subset_of_fully_disjoint_closed L.isCompact.isClosed).mpr
  intro A B hA hB hcov hd
  by_contra hh
  push Not at hh
  obtain ⟨x,hx,hxA⟩ := Set.not_subset.mp hh.1
  obtain ⟨y,hy,hyB⟩ := Set.not_subset.mp hh.2
  have hxB := (hcov hx).resolve_left hxA
  have hyA := (hcov hy).resolve_right hyB
  obtain ⟨U,V,hU,hV,hAU,hBV,hUV⟩ := normal_separation hA hB hd
  have hL : (L : Set X)⊆U∪V := hcov.trans (union_subset_union hAU hBV)
  have hs : ∀ᶠn in l,(K n : Set X)⊆U∪V := hlim.eventually
    ((NonemptyCompacts.isOpen_subsets_of_isOpen (hU.union hV)).mem_nhds hL)
  have hu : ∀ᶠn in l,((K n : Set X)∩U).Nonempty := hlim.eventually
    ((NonemptyCompacts.isOpen_inter_nonempty_of_isOpen hU).mem_nhds ⟨y,hy,hAU hyA⟩)
  have hv : ∀ᶠn in l,((K n : Set X)∩V).Nonempty := hlim.eventually
    ((NonemptyCompacts.isOpen_inter_nonempty_of_isOpen hV).mem_nhds ⟨x,hx,hBV hxB⟩)
  obtain ⟨n,hnc,hns,hnu,hnv⟩ := (hc.and (hs.and (hu.and hv))).exists
  obtain ⟨z,_,hzU,hzV⟩ := hnc U V hU hV hns hnu hnv
  exact Set.disjoint_left.mp hUV hzU hzV

lemma nonemptyCompacts_mem_limit {X : Type u} [MetricSpace X]
    {ι : Type v} {l : Filter ι} [NeBot l]
    {K : ι → NonemptyCompacts X} {L : NonemptyCompacts X} {x : ι → X} {y : X}
    (hK : Tendsto K l (𝓝 L)) (hx : Tendsto x l (𝓝 y))
    (hm : ∀ᶠn in l,x n∈K n) : y∈L := by
  have hh := (NonemptyCompacts.lipschitz_infDist.continuous.tendsto (y,L)).comp (hx.prodMk_nhds hK)
  have h0 : (fun n => Metric.infDist (x n) (K n : Set X)) =ᶠ[l] fun _ => 0 :=
    hm.mono fun n hn => Metric.infDist_zero_of_mem hn
  have he : Metric.infDist y (L : Set X)=0 := tendsto_nhds_unique hh
    (tendsto_const_nhds.congr' h0.symm)
  exact (L.isCompact.isClosed.mem_iff_infDist_zero L.nonempty).mpr he

lemma nonemptyCompacts_inter_closed_limit {X : Type u} [TopologicalSpace X]
    {ι : Type v} {l : Filter ι} [NeBot l]
    {K : ι → NonemptyCompacts X} {L : NonemptyCompacts X} {F : Set X}
    (hF : IsClosed F) (hK : Tendsto K l (𝓝 L))
    (hm : ∀ᶠn in l,((K n : Set X)∩F).Nonempty) : ((L : Set X)∩F).Nonempty :=
  (NonemptyCompacts.isClosed_inter_nonempty_of_isClosed hF).mem_of_tendsto hK hm

/-- A finite family of nonempty compact continua in a compact metric space has
one common subsequence of connected compact limits. -/
theorem finite_continuum_subsequence {X : Type u} [MetricSpace X] [CompactSpace X]
    {J : Type v} [Finite J] (K : ℕ → J → NonemptyCompacts X)
    (hc : ∀n j,IsPreconnected (K n j : Set X)) :
    ∃L : J → NonemptyCompacts X, ∃φ : ℕ → ℕ, StrictMono φ ∧
      (∀j,Tendsto (fun n => K (φ n) j) atTop (𝓝 (L j))) ∧
      (∀j,IsPreconnected (L j : Set X)) := by
  obtain ⟨L,_,φ,hφ,hlim⟩ := (isCompact_univ : IsCompact (Set.univ : Set (J → NonemptyCompacts X))).tendsto_subseq (fun n => Set.mem_univ (K n))
  refine ⟨L,φ,hφ,?_,?_⟩
  · intro j
    exact (continuous_apply j).continuousAt.tendsto.comp hlim
  · intro j
    exact nonemptyCompacts_preconnected_limit
      ((continuous_apply j).continuousAt.tendsto.comp hlim)
      (Eventually.of_forall fun n => hc (φ n) j)

end Lemmata.ThreeSpaceNine
