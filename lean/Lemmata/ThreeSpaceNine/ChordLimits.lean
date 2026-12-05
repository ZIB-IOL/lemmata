module

public import Lemmata.ThreeSpaceNine.ChordCharts
public import Lemmata.ThreeSpaceNine.SphereTrace

@[expose] public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring MeasureTheory MeasureTheory.Measure Set Metric Real Filter
open scoped ENNReal Topology

/-- Heights for which the two transverse longitude branches are defined
and no truncation of the radius product takes effect. -/
def RegularHeights (ε d : ℝ) (p : ChordParameters) : Prop :=
  p.1.1 ∈ Ioo (-1 : ℝ) 1 ∧ p.1.2 ∈ Ioo (-1 : ℝ) 1 ∧
  ε < latitudeRadius p.1.1 * latitudeRadius p.1.2 ∧
  |(1+d^2)/2 + d*(p.1.2-p.1.1) - p.1.1*p.1.2| < latitudeRadius p.1.1 * latitudeRadius p.1.2

theorem regular_open (ε : ℝ) :
    IsOpen {z : ℝ × ChordParameters | RegularHeights ε z.1 z.2} := by
  simp only [RegularHeights, Set.mem_Ioo, Set.ofPred_and, latitudeRadius]
  repeat' apply IsOpen.inter
  all_goals exact isOpen_lt (by fun_prop) (by fun_prop)

private theorem regular_eventually {ε D : ℝ} {d : ℕ → ℝ} (hd : Tendsto d atTop (𝓝 D))
    {p : ChordParameters} (hp : RegularHeights ε D p) :
    ∀ᶠ n in atTop, RegularHeights ε (d n) p :=
  (hd.prodMk_nhds (tendsto_const_nhds (x := p))).eventually ((regular_open ε).mem_nhds hp)

noncomputable def chartLeft {ε : ℝ} (hε : 0 < ε) (sign : Bool) (U : FrameGroup) (d : ℝ) :
    ChordParameters → UnitSphere := rotate U ∘ leftEndpoint ∘ chordChange hε sign d

noncomputable def chartRight (U : FrameGroup) : ChordParameters → UnitSphere := rotate U ∘ rightEndpoint

theorem chartLeft_law {ε : ℝ} (hε : 0 < ε) (sign : Bool) (U : FrameGroup) (d : ℝ) :
    MeasurePreserving (chartLeft hε sign U d) chordLaw surface :=
  (measurePreserving_rotate U).comp (leftEndpoint_law.comp (chordChange_law hε sign d))

theorem chartRight_law (U : FrameGroup) : MeasurePreserving (chartRight U) chordLaw surface :=
  (measurePreserving_rotate U).comp rightEndpoint_law

theorem weak_chartLeft {ε : ℝ} (hε : 0 < ε) (sign : Bool)
    {f : ℕ → RealL2 surface} {b : RealL2 surface} (hw : WeakLimit f b)
    {M : ℝ} (hb : ∀ n, ‖f n‖ ≤ M) {U : ℕ → FrameGroup} {V : FrameGroup}
    (hU : Tendsto U atTop (𝓝 V)) {d : ℕ → ℝ} {D : ℝ} (hd : Tendsto d atTop (𝓝 D)) :
    WeakLimit (fun n => Lp.compMeasurePreserving _ (chartLeft_law hε sign (U n) (d n)) (f n))
      (Lp.compMeasurePreserving _ (chartLeft_law hε sign V D) b) := by
  have H := ((hw.rotate hb hU).pullback leftEndpoint_law).shift_longitude
    (M := M) (by intro n; simpa using hb n) hε sign hd
  simpa only [chartLeft,← Lp.compMeasurePreserving_comp_apply, Function.comp_assoc] using H

theorem weak_chartRight {f : ℕ → RealL2 surface} {b : RealL2 surface} (hw : WeakLimit f b)
    {M : ℝ} (hb : ∀ n, ‖f n‖ ≤ M) {U : ℕ → FrameGroup} {V : FrameGroup}
    (hU : Tendsto U atTop (𝓝 V)) :
    WeakLimit (fun n => Lp.compMeasurePreserving _ (chartRight_law (U n)) (f n))
      (Lp.compMeasurePreserving _ (chartRight_law V) b) := by
  simpa only [chartRight,← Lp.compMeasurePreserving_comp_apply] using (hw.rotate hb hU).pullback rightEndpoint_law

/-- On each regular height pair the two endpoint masses have disjoint support. -/
def ChartDisjoint {ε : ℝ} (hε : 0 < ε) (sign : Bool) (U : FrameGroup) (d : ℝ)
    (f g : RealL2 surface) : Prop :=
  ∀ᵐ p ∂chordLaw, RegularHeights ε d p → f (chartLeft hε sign U d p) * g (chartRight U p) = 0

private theorem chartDisjoint_iff {ε : ℝ} (hε : 0 < ε) (sign : Bool) (U : FrameGroup) (d : ℝ)
    (f g : RealL2 surface) : ChartDisjoint hε sign U d f g ↔
      ∀ᵐ p ∂chordLaw, RegularHeights ε d p →
        Lp.compMeasurePreserving _ (chartLeft_law hε sign U d) f p *
        Lp.compMeasurePreserving _ (chartRight_law U) g p = 0 := by
  apply Filter.eventually_congr
  filter_upwards [Lp.coeFn_compMeasurePreserving f (chartLeft_law hε sign U d),
    Lp.coeFn_compMeasurePreserving g (chartRight_law U)] with p hf hg
  rw [hf,hg]
  rfl

private theorem bounded_pull {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {a : X → UnitSphere} (h : MeasurePreserving a μ surface) {f : RealL2 surface}
    (hf : ∀ᵐ u ∂surface, f u ∈ Icc 0 1) :
    ∀ᵐ p ∂μ, ‖Lp.compMeasurePreserving a h f p‖ ≤ 1 ∧ 0 ≤ Lp.compMeasurePreserving a h f p := by
  filter_upwards [Lp.coeFn_compMeasurePreserving f h,h.quasiMeasurePreserving.ae hf] with p hp hv
  rw [hp]
  change ‖f (a p)‖ ≤ 1 ∧ 0 ≤ f (a p)
  rw [Real.norm_of_nonneg hv.1]
  exact ⟨hv.2,hv.1⟩

theorem ChartDisjoint.limit_left {ε : ℝ} (hε : 0 < ε) (sign : Bool)
    {f : ℕ → RealL2 surface} {b g : RealL2 surface} (hw : WeakLimit f b)
    {M : ℝ} (hb : ∀ n, ‖f n‖ ≤ M) (hf : ∀ n, ∀ᵐ u ∂surface, f n u ∈ Icc 0 1)
    (hr : ∀ᵐ u ∂surface, b u ∈ Icc 0 1)
    {U : ℕ → FrameGroup} {V : FrameGroup} (hU : Tendsto U atTop (𝓝 V))
    {d : ℕ → ℝ} {D : ℝ} (hd : Tendsto d atTop (𝓝 D))
    (h : ∀ n, ChartDisjoint hε sign (U n) (d n) (f n) g) : ChartDisjoint hε sign V D b g := by
  apply (chartDisjoint_iff ..).mpr
  have hg := (weak_chartRight (f := fun _ => g) (b := g) (fun _ => tendsto_const_nhds)
    (fun _ => le_rfl) hU).strong_of_norm_eq (by simp)
  apply (weak_chartLeft hε sign hw hb hU hd).ae_mul_zero
    (fun n => (bounded_pull (chartLeft_law hε sign (U n) (d n)) (hf n)).mono fun _ h => h.1)
    ((bounded_pull (chartLeft_law hε sign V D) hr).mono fun _ h => h.2) hg
    (((regular_open ε).preimage (continuous_const.prodMk continuous_id)).measurableSet)
  filter_upwards [ae_all_iff.mpr (fun n => (chartDisjoint_iff ..).mp (h n))] with p hp hreg
  exact (regular_eventually hd hreg).mono fun n hn => hp n hn

theorem ChartDisjoint.limit_right {ε : ℝ} (hε : 0 < ε) (sign : Bool)
    {g : ℕ → RealL2 surface} {f c : RealL2 surface} (hw : WeakLimit g c)
    {M : ℝ} (hb : ∀ n, ‖g n‖ ≤ M) (hg : ∀ n, ∀ᵐ u ∂surface, g n u ∈ Icc 0 1)
    (hr : ∀ᵐ u ∂surface, c u ∈ Icc 0 1)
    {U : ℕ → FrameGroup} {V : FrameGroup} (hU : Tendsto U atTop (𝓝 V))
    {d : ℕ → ℝ} {D : ℝ} (hd : Tendsto d atTop (𝓝 D))
    (h : ∀ n, ChartDisjoint hε sign (U n) (d n) f (g n)) : ChartDisjoint hε sign V D f c := by
  apply (chartDisjoint_iff ..).mpr
  have hf := (weak_chartLeft hε sign (f := fun _ => f) (b := f) (fun _ => tendsto_const_nhds)
    (fun _ => le_rfl) hU hd).strong_of_norm_eq (by simp)
  have he := (weak_chartRight hw hb hU).ae_mul_zero (S := {p | RegularHeights ε D p})
    (fun n => (bounded_pull (chartRight_law (U n)) (hg n)).mono fun _ h => h.1)
    ((bounded_pull (chartRight_law V) hr).mono fun _ h => h.2) hf
    (((regular_open ε).preimage (continuous_const.prodMk continuous_id)).measurableSet)
  have hz : ∀ᵐ p ∂chordLaw, RegularHeights ε D p →
      ∀ᶠ n in atTop, Lp.compMeasurePreserving _ (chartRight_law (U n)) (g n) p *
        Lp.compMeasurePreserving _ (chartLeft_law hε sign (U n) (d n)) f p = 0 := by
    filter_upwards [ae_all_iff.mpr (fun n => (chartDisjoint_iff ..).mp (h n))] with p hp hreg
    exact (regular_eventually hd hreg).mono fun n hn => (mul_comm ..).trans (hp n hn)
  filter_upwards [he hz] with p hp hreg
  exact (mul_comm ..).trans (hp hreg)

end Lemmata.ThreeSpaceNine
