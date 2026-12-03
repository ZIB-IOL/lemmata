module

public import Mathlib.Analysis.Complex.BranchLogRoot
public import Mathlib.Analysis.Complex.CoveringMap
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Topology.EMetricSpace.Paracompact
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.Analysis.Convex.PartitionOfUnity
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Tactic

/-!
# The planar covering obstruction

Adapted from OpenAI's Euclidean plane coloring formalization, module
`OAI.Geometry.PlaneColoring.PlanarCovers` (Apache 2.0). This version extracts
the compact planar cover theorem and its prerequisites, updates the imports,
and places the declarations in the three-space entry's namespace.
-/

public section

namespace Lemmata.ThreeSpaceColoring

noncomputable section
open Set Filter Topology
lemma ball_simplyConnected (y : ℂ) {r : ℝ} (hr : 0 < r) :
    IsSimplyConnected (Metric.ball y r) := by
  let := (convex_ball y r).contractibleSpace (Metric.nonempty_ball.mpr hr)
  change SimplyConnectedSpace (Metric.ball y r)
  infer_instance
lemma hit_center {F : ℂ → ℂ} {y : ℂ}
    (hc : ContinuousOn F (Metric.ball y 4))
    (hb : ∀ z ∈ Metric.ball y 4, ‖F z-z‖ ≤ 2) :
    y ∈ F '' Metric.ball y 4 := by
  by_contra hn
  have hzero : 0 ∉ (fun z => F z-y) '' Metric.ball y 4 := by
    rintro ⟨z,hz,he⟩
    apply hn
    exact ⟨z,hz,sub_eq_zero.mp he⟩
  obtain ⟨L,hLc,hL⟩ := Complex.exists_continuousOn_eqOn_exp_comp
    (ball_simplyConnected y (by norm_num : (0:ℝ)<4)) Metric.isOpen_ball
    (hc.sub continuousOn_const) hzero
  let e : ℝ → ℂ := fun t => Complex.exp (t*Complex.I)
  have ec : Continuous e := by fun_prop
  have en (t : ℝ) : ‖e t‖ = 1 := by simp [e,Complex.norm_exp]
  let γ : ℝ → ℂ := fun t => y+3*e t
  have γc : Continuous γ := by fun_prop
  have γmem (t : ℝ) : γ t ∈ Metric.ball y 4 := by
    norm_num [γ,Metric.mem_ball,dist_eq_norm,en]
  let H : ℝ → ℂ := fun t => (F (γ t)-y) / e t
  have Hc : Continuous H := (hc.comp_continuous γc γmem).sub continuous_const |>.div ec (fun t => Complex.exp_ne_zero _)
  have Hnear (t : ℝ) : ‖H t-3‖ ≤ 2 := by
    have he : e t ≠ 0 := Complex.exp_ne_zero _
    have h : H t-3 = (F (γ t)-γ t)/e t := by dsimp [H,γ]; field_simp; ring
    rw [h,norm_div,en,div_one]
    exact hb _ (γmem t)
  have Hpos (t : ℝ) : 0 < (H t).re := by
    have : |(H t-3).re| ≤ 2 := (Complex.abs_re_le_norm (H t-3)).trans (Hnear t)
    have := (abs_le.mp this).1
    norm_num at this
    linarith
  have Hslit (t : ℝ) : H t ∈ Complex.slitPlane := Or.inl (Hpos t)
  have logHc : Continuous (fun t => Complex.log (H t)) :=
    Hc.clog Hslit
  let d : ℝ → ℂ := fun t => L (γ t) - Complex.log (H t) - t*Complex.I
  have dc : Continuous d := ((hLc.comp_continuous γc γmem).sub logHc).sub (by fun_prop)
  have de (t : ℝ) : Complex.exp (d t) = 1 := by
    have hH : H t ≠ 0 := fun hz => by have := Hpos t; simp [hz] at this
    have hLe : Complex.exp (L (γ t)) = F (γ t)-y := hL (γmem t)
    simp only [d,Complex.exp_sub,Complex.exp_log hH,hLe]
    change (F (γ t)-y) / ((F (γ t)-y)/e t) / e t = 1
    have hF : F (γ t)-y ≠ 0 := fun hz => hzero ⟨_,γmem t,hz⟩
    have he : e t ≠ 0 := Complex.exp_ne_zero _
    field_simp
  have hconst : d 0 = d (2*Real.pi) :=
    Complex.isCoveringMap_exp.constOn_of_comp isPreconnected_univ dc.continuousOn
      (fun a _ b _ => Subtype.ext ((de a).trans (de b).symm)) (mem_univ _) (mem_univ _)
  have e0 : e 0 = 1 := by simp [e]
  have e2 : e (2*Real.pi) = 1 := by simp [e,Complex.exp_two_pi_mul_I]
  have γeq : γ (2*Real.pi) = γ 0 := by dsimp [γ]; rw [e0,e2]
  have Heq : H (2*Real.pi) = H 0 := by dsimp [H]; rw [γeq,e0,e2]
  dsimp [d] at hconst
  rw [γeq,Heq] at hconst
  have hi := congrArg Complex.im hconst
  norm_num at hi
  nlinarith [Real.pi_pos]
end

noncomputable section
open Set MeasureTheory MeasureTheory.Measure
lemma affinePair_null (a b : ℂ) : volume (affineSpan ℝ ({a,b} : Set ℂ) : Set ℂ)=0 := by
  apply addHaar_affineSubspace volume
  intro he
  have hd : Submodule.span ℝ ({a-b} : Set ℂ)=⊤ := by
    change Submodule.span ℝ ({a -ᵥ b} : Set ℂ)=⊤
    rw [← vectorSpan_pair ℝ a b,← direction_affineSpan,he]
    exact AffineSubspace.direction_top _ _ _
  have hf := finrank_span_le_card (R := ℝ) ({a-b} : Set ℂ)
  rw [hd,finrank_top,Complex.finrank_real_complex] at hf
  norm_num at hf
lemma hit_center_subtype {Q : Set ℂ} {y : ℂ} (hQ : Metric.ball y 4 ⊆ Q)
    {F : Q → ℂ} (hc : Continuous F) (hb : ∀ z, ‖F z-z.val‖ ≤ 2) :
    y ∈ Set.range F := by
  classical
  let g : ℂ → ℂ := fun z => if hz:z∈Q then F ⟨z,hz⟩ else 0
  have ge (z : ℂ) (hz : z∈Q) : g z=F ⟨z,hz⟩ := dite_eq_left hz
  have hgc : ContinuousOn g (Metric.ball y 4) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hh := hc.comp (continuous_subtype_val.subtype_mk (fun z : Metric.ball y 4 => hQ z.property))
    convert hh using 1
    ext z
    exact ge _ (hQ z.property)
  obtain ⟨z,hz,he⟩ := hit_center hgc (fun z hz => by rw [ge _ (hQ hz)]; exact hb _)
  exact ⟨⟨z,hQ hz⟩,by rwa [ge _ (hQ hz)] at he⟩
lemma small_support_pair {ι : Type*} [DecidableEq ι] {s : Finset ι}
    (hs : s.Nonempty) (hc : s.card≤2) : ∃ a b, s ⊆ {a,b} := by
  by_cases h1 : s.card=1
  · obtain ⟨a,rfl⟩ := Finset.card_eq_one.mp h1
    exact ⟨a,a,by simp⟩
  · have h2 : s.card=2 := by have := hs.card_pos; omega
    obtain ⟨a,b,_,rfl⟩ := Finset.card_eq_two.mp h2
    exact ⟨a,b,Finset.Subset.refl _⟩
lemma barycenter_two {ι : Type*} [Fintype ι] (p : ι → ℂ) (w : ι → ℝ)
    (hn : ∀ i,0≤w i) (hs : ∑ i,w i=1)
    (hcard : (Finset.univ.filter (fun i => w i≠0)).card≤2) :
    ∑ i,w i • p i ∈ ⋃ a, ⋃ b, (affineSpan ℝ ({p a,p b} : Set ℂ) : Set ℂ) := by
  classical
  let s := Finset.univ.filter (fun i => w i≠0)
  have hsw : ∑ i ∈ s, w i = ∑ i, w i := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i _ hi
    simpa [s] using hi
  have hsv : ∑ i∈s,w i=1 := hsw.trans hs
  have hne : s.Nonempty := by
    by_contra he
    rw [Finset.not_nonempty_iff_eq_empty.mp he,Finset.sum_empty] at hsv
    exact zero_ne_one hsv
  obtain ⟨a,b,hab⟩ := small_support_pair hne hcard
  refine mem_iUnion.mpr ⟨a,mem_iUnion.mpr ⟨b,?_⟩⟩
  have hm := (affineSpan ℝ ({p a,p b} : Set ℂ)).convex.sum_mem
    (z := p) (fun i _ => hn i) hsv (fun i hi => mem_affineSpan ℝ (by
      have hh := hab hi
      simp only [Finset.mem_insert,Finset.mem_singleton] at hh
      rcases hh with rfl|rfl <;> simp))
  have hh : ∑ i ∈ s, w i • p i = ∑ i, w i • p i := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i _ hi
    have hi0 : w i = 0 := by simpa [s] using hi
    simp [hi0]
  rwa [hh] at hm
lemma finite_partition_impossible {ι : Type*} [Fintype ι] {Q : Set ℂ}
    (hQ : Metric.ball (0:ℂ) 5 ⊆ Q) (p : ι → ℂ) (w : ι → C(Q,ℝ))
    (hn : ∀ i z,0≤w i z) (hs : ∀ z,∑ i,w i z=1)
    (hm : ∀ z,(Finset.univ.filter (fun i => w i z≠0)).card≤2)
    (hd : ∀ i z, w i z≠0 → ‖p i-z.val‖≤2) : False := by
  classical
  let F : Q → ℂ := fun z => ∑ i,w i z • p i
  have Fc : Continuous F := by fun_prop
  have Fb (z : Q) : ‖F z-z.val‖≤2 := by
    have he : F z-z.val=∑ i,w i z • (p i-z.val) := by
      simp only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,hs,one_smul,F]
    rw [he]
    calc
      ‖∑ i,w i z • (p i-z.val)‖ ≤ ∑ i,‖w i z • (p i-z.val)‖ := norm_sum_le _ _
      _ ≤ ∑ i,w i z*2 := by
        apply Finset.sum_le_sum
        intro i _
        by_cases hi : w i z=0
        · simp [hi]
        · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hn i z)]
          exact mul_le_mul_of_nonneg_left (hd i z hi) (hn i z)
      _ = 2 := by rw [← Finset.sum_mul,hs]; ring
  have hsub : Metric.ball (0:ℂ) 1 ⊆ Set.range F := by
    intro y hy
    apply hit_center_subtype (F := F) ?_ Fc Fb
    intro z hz
    apply hQ
    rw [Metric.mem_ball,dist_zero_right] at hy ⊢
    have hh := norm_add_le (z-y) y
    rw [sub_add_cancel] at hh
    have hz' : ‖z-y‖<4 := by simpa [Metric.mem_ball,dist_eq_norm] using hz
    exact hh.trans_lt (by linarith)
  have hnull : volume (⋃ a, ⋃ b, (affineSpan ℝ ({p a,p b} : Set ℂ) : Set ℂ))=0 :=
    measure_iUnion_null fun a => measure_iUnion_null fun b => affinePair_null _ _
  have hfsub : Set.range F ⊆ ⋃ a, ⋃ b, (affineSpan ℝ ({p a,p b} : Set ℂ) : Set ℂ) := by
    rintro _ ⟨z,rfl⟩
    exact barycenter_two p (fun i => w i z) (fun i => hn i z) (hs z) (hm z)
  have hz := measure_mono_null (hsub.trans hfsub) hnull
  exact (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr (by norm_num : (0:ℝ)<1))).ne' hz
end

noncomputable section
open scoped Classical
open Set MeasureTheory
lemma finite_open_cover_impossible {ι : Type*} [Fintype ι] {Q : Set ℂ}
    (hQ : Metric.ball (0:ℂ) 5 ⊆ Q) (U : ι → Set Q)
    (ho : ∀ i, IsOpen (U i)) (hcov : ∀ z : Q, ∃ i, z∈U i)
    (hm : ∀ z : Q, (Finset.univ.filter (fun i => z∈U i)).card≤2)
    (hd : ∀ i, ∀ x∈U i, ∀ y∈U i, ‖x.val-y.val‖≤2) : False := by
  classical
  obtain ⟨w,hw⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ U ho (by
    intro z _
    exact mem_iUnion.mpr (hcov z))
  have hz0 : (0:ℂ)∈Q := hQ (Metric.mem_ball_self (by norm_num))
  let p : ι → Q := fun i => if h : (U i).Nonempty then h.choose else ⟨0,hz0⟩
  apply finite_partition_impossible hQ (fun i => (p i).val) w (w.nonneg) ?_ ?_ ?_
  · intro z
    simpa only [finsum_eq_sum_of_fintype] using w.sum_eq_one (mem_univ z)
  · intro z
    apply le_trans (Finset.card_le_card ?_) (hm z)
    intro i hi
    simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hi ⊢
    exact hw i (subset_closure hi)
  · intro i z hz
    have hzu : z∈U i := hw i (subset_closure hz)
    have hp : p i∈U i := by
      dsimp [p]
      rw [dite_eq_left ⟨z,hzu⟩]
      exact Classical.choose_spec _
    exact hd i _ hp z hzu
lemma compact_open_cover_impossible {ι : Type*} {Q : Set ℂ}
    (hQ : Metric.ball (0:ℂ) 5 ⊆ Q) (hQc : IsCompact Q) (U : ι → Set Q)
    (ho : ∀ i, IsOpen (U i)) (hcov : ∀ z : Q, ∃ i, z∈U i)
    (hm : ∀ z : Q, ∀ i j l, z∈U i → z∈U j → z∈U l → i=j ∨ i=l ∨ j=l)
    (hd : ∀ i, ∀ x∈U i, ∀ y∈U i, ‖x.val-y.val‖≤2) : False := by
  classical
  have : CompactSpace Q := isCompact_iff_compactSpace.mp hQc
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover U ho (by
    intro z _
    exact mem_iUnion.mpr (hcov z))
  apply finite_open_cover_impossible hQ (fun i : s => U i.val) (fun i => ho i.val) ?_ ?_ ?_
  · intro z
    rcases mem_iUnion.mp (hs (mem_univ z)) with ⟨i,hi⟩
    rcases mem_iUnion.mp hi with ⟨his,hiz⟩
    exact ⟨⟨i,his⟩,hiz⟩
  · intro z
    by_contra! hcard
    obtain ⟨i,hi,j,hj,l,hl,hij,hil,hjl⟩ := Finset.two_lt_card.mp hcard
    simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hi hj hl
    rcases hm z i.val j.val l.val hi hj hl with h|h|h
    · exact hij (Subtype.ext h)
    · exact hil (Subtype.ext h)
    · exact hjl (Subtype.ext h)
  · intro i
    exact hd i.val
end

end Lemmata.ThreeSpaceColoring
