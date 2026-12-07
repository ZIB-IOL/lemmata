module

public import Lemmata.ThreeSpaceColorBounds.Spheres.Flags
public import Lemmata.ThreeSpaceColorBounds.Spheres.Spherical

/-! Deleting the colors at one more simplex vertex at each spherical section. -/
@[expose] public section
namespace Lemmata.ThreeSpaceColorBounds.Spheres
open Metric Set MeasureTheory Filter
open Lemmata.ThreeSpaceColoring (AngularCircle)
open scoped Classical
noncomputable section

private theorem three_on_circle {k j : ℕ} (hj : 2 ≤ j) (B : Fin k → Set AngularCircle)
    (hm : ∀ i, MeasurableSet (B i)) (hc : ∀ᵐ t ∂volume, ∃ i, t ∈ B i)
    (hi : ∀ i t, t ∈ B i → t + (angle j : AngularCircle) ∉ B i) : 3 ≤ k := by
  by_contra! h
  have impossible (i a : Fin k) (hc' : ∀ᵐ t ∂volume, t ∈ B i ∨ t ∈ B a) : False := by
    obtain ⟨t, ht | ht⟩ := circle_monochromatic hj (hm i).nullMeasurableSet hc'
    · exact hi i t ht.1 ht.2
    · exact hi a t ht.1 ht.2
  interval_cases k
  · obtain ⟨_,i,_⟩ := hc.exists
    exact Fin.elim0 i
  · apply impossible 0 0
    filter_upwards [hc] with t ht
    obtain ⟨i,hi'⟩ := ht
    fin_cases i
    exact Or.inl hi'
  · apply impossible 0 1
    filter_upwards [hc] with t ht
    obtain ⟨i,hi'⟩ := ht
    fin_cases i
    · exact Or.inl hi'
    · exact Or.inr hi'

theorem maps_closure {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}
    (hf : Continuous f) {A : Set Y} {x : X} (hx : x ∈ closure (f ⁻¹' A)) : f x ∈ closure A :=
  closure_minimal (preimage_mono (subset_closure (s := A))) (isClosed_closure.preimage hf) hx

theorem area_covered_of_curves {k n : ℕ} (l : ℕ) (A : Fin k → Set (S (n+2)))
    (hm : ∀ i, MeasurableSet (A i)) (hc : ∀ F : Flag n, ∀ᵐ t ∂volume, ∃ i, F.curve l t ∈ A i) :
    ∀ᵐ u ∂area (n+1), ∃ i, u ∈ A i := by
  let H := (⋃ i, A i)ᶜ
  let F := Flag.canonical n
  have hnull : area (n+1) H = 0 := by
    apply surface_null_of_rotated_traces volume (F.continuous_curve l).measurable (MeasurableSet.iUnion hm).compl
    apply Eventually.of_forall
    intro U
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [hc (F.act U)] with t ht
    obtain ⟨i,hi⟩ := ht
    exact fun h => h (mem_iUnion.mpr ⟨i, (F.curve_act l U t) ▸ hi⟩)
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with u hu
  exact mem_iUnion.mp (not_not.mp hu)

/-- A spherical palette whose endpoint colors have zero length on every terminal circle needs the triangular number of labels. The initial pole is external to this sphere. -/
theorem sphere_bound_of_null_contacts {n k : ℕ} (l : ℕ) (hj : 2 ≤ l+n+1)
    (A : Fin k → Set (S (n+2))) (hm : ∀ i, MeasurableSet (A i)) (hd : Pairwise (Function.onFun Disjoint A))
    (hi : ∀ i, ∀ x ∈ A i, ∀ y ∈ A i, radius (l+1) * dist x y ≠ 1)
    (hc : ∀ F : Flag n, ∀ᵐ t ∂volume, ∃ i, F.curve l t ∈ A i)
    (hn : ∀ (F : Flag n) i (b : Fin n), F.vertex l b ∈ closure (A i) → volume ((F.curve l) ⁻¹' A i) = 0) :
    triangular (n+1) ≤ k := by
  induction n generalizing k l with
  | zero =>
    let F := Flag.canonical 0
    change 3 ≤ k
    apply three_on_circle hj (fun i => (F.curve l) ⁻¹' A i)
      (fun i => (hm i).preimage (F.continuous_curve l).measurable) (hc F)
    intro i t ht ht'
    exact hi i _ ht _ ht' (F.curve_step_unit l t)
  | succ n ih =>
    let r := radius (l+1)
    have hr : 0 < r := radius_pos (Nat.zero_lt_succ l)
    have chord (i) (x) (hx : x ∈ A i) (y) (hy : y ∈ A i) : dist x y ≠ 1/r := by
      intro he
      apply hi i x hx y hy
      change r * dist x y = 1
      rw [he]; field_simp
    obtain ⟨u,I,hI,hu⟩ := spherical_closures A hm hd (one_div_pos.mpr hr) (chord_threshold (Nat.zero_lt_succ l))
      chord (area_covered_of_curves l A hm hc)
    obtain ⟨U,hU⟩ := exists_rotate (pole (n+2)) u
    let D := Finset.univ \ I
    let e : Fin D.card ≃ D := Fintype.equivOfCardEq (by simp)
    let B (i : Fin D.card) := (chart l U) ⁻¹' A (e i).val
    have Bm (i) : MeasurableSet (B i) := (hm _).preimage (chart_continuous l U).measurable
    have Bd : Pairwise (Function.onFun Disjoint B) := fun _ _ hij =>
      (hd (fun he => hij (e.injective (Subtype.ext he)))).preimage _
    have Bi (i) (v) (hv : v ∈ B i) (w) (hw : w ∈ B i) : radius (l+2) * dist v w ≠ 1 :=
      fun he => hi _ _ hv _ hw ((chart_dist l U v w).trans he)
    have Bc (F : Flag n) : ∀ᵐ t ∂volume, ∃ i, F.curve (l+1) t ∈ B i := by
      have null (i : I) : volume (((Flag.step U F).curve l) ⁻¹' A i.val) = 0 := by
        apply hn (.step U F) i.val 0
        change rotate U (pole _) ∈ closure (A i.val)
        rw [hU]
        exact hu _ i.prop
      filter_upwards [hc (.step U F), ae_all_iff.mpr (fun i : I => measure_eq_zero_iff_ae_notMem.mp (null i))] with t ht hn'
      obtain ⟨a,ha⟩ := ht
      have haD : a ∈ D := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => hn' ⟨a,h⟩ ha⟩
      exact ⟨e.symm ⟨a,haD⟩, by simpa [B,Flag.curve] using ha⟩
    have Bn (F : Flag n) (i) (b : Fin n) (hv : F.vertex (l+1) b ∈ closure (B i)) :
        volume ((F.curve (l+1)) ⁻¹' B i) = 0 := by
      apply hn (.step U F) (e i).val b.succ
      exact maps_closure (chart_continuous l U) hv
    have hrest := ih (l+1) (by omega) B Bm Bd Bi Bc Bn
    have hsize : D.card = k-I.card := by simp [D, Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    have hle : I.card ≤ k := (Finset.card_le_card (Finset.subset_univ I)).trans_eq (by simp)
    rw [triangular_succ]
    omega

end
end Lemmata.ThreeSpaceColorBounds.Spheres
