module

public import Lemmata.ThreeSpaceNine.AngularBranches
public import Mathlib.MeasureTheory.Measure.Hausdorff

@[expose] public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring Real Set MeasureTheory MeasureTheory.Measure Metric Filter
open scoped ENNReal NNReal Topology

/-- On a neighborhood of a translation, the strict derivative gives uniform
inverse Lipschitz bounds for all parameter slices. -/
private theorem inverse_bound {B : CirclePair × ℝ → ℝ} {p : CirclePair} {s δ : ℝ}
    (hd : ContDiffAt ℝ 1 B (p,s)) (ht : ∀ᶠ r in 𝓝 s, B (p,r) = r+δ) :
    ∃ O ∈ 𝓝 (p,s), ∀ q r t, (q,r) ∈ O → (q,t) ∈ O →
      dist r t ≤ 2 * dist (B (q,r)) (B (q,t)) := by
  let L := fderiv ℝ B (p,s)
  have hD : HasStrictFDerivAt B L (p,s) := hd.hasStrictFDerivAt one_ne_zero
  have h₁ : HasDerivAt (fun r => B (p,r)) (L (0,1)) s :=
    (hD.hasFDerivAt.comp s (hasFDerivAt_prodMk_right p s)).hasDerivAt
  have h₂ : L (0,1) = 1 := h₁.unique (((hasDerivAt_id s).add_const δ).congr_of_eventuallyEq ht)
  have hL (u : ℝ) : L (0,u) = u := by
    have H := L.map_smul u ((0,1) : CirclePair × ℝ)
    simpa [h₂] using H
  obtain ⟨O,hO,H⟩ := hD.approximates_deriv_on_nhds (c := (1/2 : ℝ≥0)) (Or.inr (by norm_num))
  refine ⟨O,hO,fun q r t hr ht => ?_⟩
  have h := H (q,r) hr (q,t) ht
  simp only [Prod.mk_sub_mk,sub_self,hL,Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _),
    NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat] at h
  simp only [dist_eq_norm]
  linarith [norm_sub_norm_le (r-t) (B (q,r)-B (q,t)),norm_sub_rev (r-t) (B (q,r)-B (q,t))]

/-- A real branch for nearby circles. Separate source and target intervals
make it possible to use the graph in either direction. -/
structure AngularChart (p : CirclePair) (s δ : ℝ) where
  branch : CirclePair × ℝ → ℝ
  measurable_branch : Measurable branch
  params : Set CirclePair
  source : Set ℝ
  target : Set ℝ
  open_params : IsOpen params
  open_source : IsOpen source
  open_target : IsOpen target
  mem_params : p ∈ params
  mem_source : s ∈ source
  mem_target : s+δ ∈ target
  bounded_source : source ⊆ Ioo (s-1) (s+1)
  bounded_target : target ⊆ Ioo ((s+δ)-1) ((s+δ)+1)
  continuous_branch : ContinuousOn branch (params ×ˢ source)
  maps : ∀ q ∈ params, MapsTo (fun r => branch (q,r)) source target
  graph : ∀ q ∈ params, ∀ r ∈ source, ∀ t ∈ target,
    circleIncidence ((q,r),t) = 1/2 ↔ branch (q,r) = t
  translation : ∀ r ∈ source, branch (p,r) = r+δ
  inverse_lipschitz : ∀ q ∈ params, ∀ r ∈ source, ∀ t ∈ source,
    dist r t ≤ 2 * dist (branch (q,r)) (branch (q,t))

theorem open_rectangle {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {x : X} {y : Y} {W : Set (X × Y)} (h : W ∈ 𝓝 (x,y)) :
    ∃ D I, IsOpen D ∧ IsOpen I ∧ x ∈ D ∧ y ∈ I ∧ D ×ˢ I ⊆ W := by
  rw [nhds_prod_eq] at h
  obtain ⟨D,hD,I,hI,hDI⟩ := mem_prod_iff.mp h
  obtain ⟨D',hd',hod,hxd⟩ := mem_nhds_iff.mp hD
  obtain ⟨I',hi',hoi,hyi⟩ := mem_nhds_iff.mp hI
  exact ⟨D',I',hod,hoi,hxd,hyi,(prod_mono hd' hi').trans hDI⟩

theorem exists_angular_chart (U : FrameGroup) (s δ : ℝ) (hc : cos δ = 1/3) :
    let A := circleCoefficients U (1/2)
    Nonempty (AngularChart (A,A) s δ) := by
  classical
  intro A
  let p : CirclePair := (A,A)
  obtain ⟨B,hB,hval,hgraph,hbase⟩ := exists_transverse_circle_branch U s δ hc
  obtain ⟨O,hO,hinv⟩ := inverse_bound hB hbase
  obtain ⟨W,J,hoW,hoJ,hmW,hmJ,hWJ⟩ := open_rectangle hgraph
  let T := J ∩ Ioo ((s+δ)-1) ((s+δ)+1)
  have hoT : IsOpen T := hoJ.inter isOpen_Ioo
  have hmT : B (p,s) ∈ T := by rw [hval]; exact ⟨hmJ,by constructor <;> linarith⟩
  have hnear : ∀ᶠ z : CirclePair × ℝ in 𝓝 (p,s), z ∈ W ∧ z ∈ O ∧
      B z ∈ T ∧ ContinuousAt B z ∧ B (p,z.2) = z.2+δ ∧ z.2 ∈ Ioo (s-1) (s+1) := by
    have hbnd : Ioo (s-1) (s+1) ∈ 𝓝 s := Ioo_mem_nhds (by linarith) (by linarith)
    filter_upwards [hoW.mem_nhds hmW,hO,hB.continuousAt.eventually (hoT.mem_nhds hmT),
      hB.eventually (by norm_num),continuous_snd.continuousAt.eventually hbase,
      continuous_snd.continuousAt.eventually hbnd] with z h1 h2 h3 h4 h5 h6
    exact ⟨h1,h2,h3,h4.continuousAt,h5,h6⟩
  obtain ⟨D,I,hoD,hoI,hp,hs,H⟩ := open_rectangle hnear
  let V := D ×ˢ I
  let B' := V.piecewise B (fun _ => 0)
  have hV : ContinuousOn B V := fun z hz => (H hz).2.2.2.1.continuousWithinAt
  have he (z) (hz : z ∈ V) : B' z = B z := Set.piecewise_eq_of_mem _ _ _ hz
  refine ⟨⟨B',hV.measurable_piecewise continuous_const.continuousOn (hoD.prod hoI).measurableSet,
    D,I,T,hoD,hoI,hoT,hp,hs,hval ▸ hmT,fun r hr => (H (show (p,r) ∈ V from ⟨hp,hr⟩)).2.2.2.2.2,
    fun _ ht => ht.2,hV.congr he,?_,?_,?_,?_⟩⟩
  · intro q hq r hr
    change B' (q,r) ∈ T
    rw [he (q,r) ⟨hq,hr⟩]
    exact (H ⟨hq,hr⟩).2.2.1
  · intro q hq r hr t ht
    rw [he (q,r) ⟨hq,hr⟩]
    exact hWJ ⟨(H ⟨hq,hr⟩).1,ht.1⟩
  · intro r hr
    rw [he (p,r) ⟨hp,hr⟩]
    exact (H (show (p,r) ∈ V from ⟨hp,hr⟩)).2.2.2.2.1
  · intro q hq r hr t ht
    rw [he _ ⟨hq,hr⟩,he _ ⟨hq,ht⟩]
    exact hinv q r t (H ⟨hq,hr⟩).2.1 (H ⟨hq,ht⟩).2.1

end Lemmata.ThreeSpaceNine
