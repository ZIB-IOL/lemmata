module

public import Lemmata.ThreeSpaceNine.PencilProfiles

@[expose] public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring Real Set MeasureTheory MeasureTheory.Measure Metric Filter
open scoped ENNReal NNReal Topology

private theorem extend_three_labels {a J : Finset (Fin 5)} (hsub : a ⊆ J) (hJ : 4 ≤ J.card) (ha : 2 < a.card) :
    ∃ e : Equiv.Perm (Fin 5), (∀ i : Fin 4, e i.castSucc ∈ J) ∧ ∀ i : Fin 3, e i.castSucc.castSucc ∈ a := by
  obtain ⟨x,y,z,hx,hy,hz,hxy,hxz,hyz⟩ := Finset.two_lt_card_iff.mp ha
  have hn : ¬ J ⊆ {x,y,z} := by
    intro h
    have hh := Finset.card_le_card h
    simp [hxy,hxz,hyz] at hh
    omega
  obtain ⟨v,hv,hv'⟩ := Finset.not_subset.mp hn
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hv'
  let f : Fin 4 → Fin 5 := ![x,y,z,v]
  have hinj : Function.Injective f := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp_all [f,Ne.symm]
  obtain ⟨e,he⟩ := Equiv.Perm.exists_extending_pair (Fin.castSucc : Fin 4 → Fin 5) f (Fin.castSucc_injective 4) hinj
  refine ⟨e,fun i => ?_,fun i => ?_⟩
  · rw [he]; fin_cases i
    exacts [hsub hx,hsub hy,hsub hz,hv]
  · rw [he]; fin_cases i
    exacts [hx,hy,hz]

private theorem ae_profile_subset {A : Fin 5 → Set ℂ} (hm : ∀ i, MeasurableSet (A i))
    {J : Finset (Fin 5)} (hz : ∀ i ∉ J, volume (A i) = 0) (p : ℂ) :
    ∀ᵐ s ∂(volume : Measure ℝ), lineProfile A p s ⊆ J := by
  have H (i) : ∀ᵐ s ∂(volume : Measure ℝ), i ∉ J → i ∉ lineProfile A p s := by
    by_cases h : i ∈ J
    · exact .of_forall fun _ hn => (hn h).elim
    · have he := (lintegral_eq_zero_iff (measurable_lineMass (hm i) p)).mp
        ((lintegral_lineMass (hm i) p).trans (hz i h))
      exact he.mono fun s hs _ hmem => (mem_lineProfile A p s i).mp hmem hs
  filter_upwards [ae_all_iff.mpr H] with s hs i hi
  exact Classical.byContradiction fun hn => hs i hn hi

/-- Four-color line exclusion for every active quadruple bounds almost
every profile of a pencil by two at a common support point of its active
labels. Labels of zero area in the window may be discarded. -/
theorem ae_profile_card_le_two {A : Fin 5 → Set ℂ} (hm : ∀ i, MeasurableSet (A i)) (hf : ∀ i, volume (A i) ≠ ⊤)
    {J : Finset (Fin 5)} (hJ : 4 ≤ J.card) (hz : ∀ i ∉ J, volume (A i) = 0)
    (hl : ∀ e : Equiv.Perm (Fin 5), (∀ i : Fin 4, e i.castSucc ∈ J) →
      ExcludesFourOnLines (fun i : Fin 4 => A (e i.castSucc)))
    {p : ℂ} (hp : ∀ i ∈ J, p ∈ (volume.restrict (A i)).support) :
    ∀ᵐ s ∂(volume : Measure ℝ), (lineProfile A p s).card ≤ 2 := by
  have H (e : Equiv.Perm (Fin 5)) : ∀ᵐ s ∂(volume : Measure ℝ), (∀ i : Fin 4, e i.castSucc ∈ J) →
      ∃ i : Fin 3, e i.castSucc.castSucc ∉ lineProfile A p s := by
    by_cases hgood : ∀ i : Fin 4, e i.castSucc ∈ J
    · filter_upwards [(hl e hgood).ae_missing_on_pencil (fun i => hm _) (fun i => hf _) (hp _ (hgood 3))] with s hs _
      obtain ⟨i,hi⟩ := hs
      exact ⟨i,by simpa only [mem_lineProfile] using hi⟩
    · exact .of_forall fun _ h => (hgood h).elim
  filter_upwards [ae_profile_subset hm hz p,ae_all_iff.mpr H] with s hs hs'
  by_contra! h
  obtain ⟨e,hJ',ha⟩ := extend_three_labels hs hJ h
  obtain ⟨i,hi⟩ := hs' e hJ'
  exact hi (ha i)

end Lemmata.ThreeSpaceNine
