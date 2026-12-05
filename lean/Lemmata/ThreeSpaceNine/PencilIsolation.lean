module

public import Lemmata.ThreeSpaceNine.PencilStars
public import Lemmata.ThreeSpaceNine.HalfWindow

@[expose] public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring Real Set MeasureTheory MeasureTheory.Measure Metric Filter Asymptotics
open scoped ENNReal NNReal Topology

private theorem positive_of_profile {A : Fin 5 → Set ℂ} (hm : ∀ i, MeasurableSet (A i))
    {p : ℂ} {a : Finset (Fin 5)} (h : ProfileOccurs A p a) {j : Fin 5} (hj : j ∈ a) :
    volume (A j) ≠ 0 := by
  intro hz
  have he : (fun s => lineMass (A j) p s) =ᵐ[volume] 0 :=
    (lintegral_eq_zero_iff (measurable_lineMass (hm j) p)).mp ((lintegral_lineMass (hm j) p).trans hz)
  obtain ⟨s,hs,hs0⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae h (ae_restrict_of_ae he)
  exact (mem_lineProfile A p s j).mp (hs.symm ▸ hj) hs0

/-- If two-label pencils with four positive-area colors accumulate, their
limiting pencil has a center label and at least three leaves with non-negligible
cubic interactions. In particular a graph of maximum degree two cannot
support such an accumulation. -/
theorem accumulating_pencils_three_interactions {A : Fin 5 → Set ℂ} (hm : ∀ i, MeasurableSet (A i))
    {Ω : Set ℂ} (ho : IsOpen Ω) (hconv : Convex ℝ Ω) (hf : volume Ω ≠ ⊤)
    (hsub : ∀ i, A i ⊆ Ω) (hpos : ∀ i : Fin 4, volume (A i.castSucc) ≠ 0)
    (hcov : ∀ᵐ z ∂(volume : Measure ℂ), z ∈ Ω → ∃ i, z ∈ A i)
    {p : ℂ} (hp : p ∈ Ω) {W : ℕ → ℂ} (hW : Tendsto W atTop (𝓝 p)) (hne : ∀ n, W n ≠ p)
    (h₁ : ∀ᵐ s ∂(volume : Measure ℝ), (lineProfile A p s).card ≤ 2)
    (h₂ : ∀ n, ∀ᵐ s ∂(volume : Measure ℝ), (lineProfile A (W n) s).card ≤ 2) :
    ∃ c : Fin 5, ∃ leaves : Finset (Fin 5), 3 ≤ leaves.card ∧ c ∉ leaves ∧ ∀ j ∈ leaves,
      ¬ (fun r => (volume.prod volume).real (pairWindow (A j) (A c) Ω r)) =o[𝓝[>] (0:ℝ)] (fun r => r^3) := by
  classical
  obtain ⟨c,L,hL,hcL,hocc,hpc,hevent⟩ := accumulating_pencils_star hm
    (fun i => measure_ne_top_of_subset (hsub i) hf) hpos hcov (ho.mem_nhds hp) hW hne h₁ h₂
  obtain ⟨n,hn⟩ := hevent.exists
  refine ⟨c,L,hL,hcL,fun j hj hsmall => ?_⟩
  have hcj : c ≠ j := fun h => hcL (h ▸ hj)
  have hr (b) (hb : b ∈ ({p,W n} : Set ℂ)) : ∀ᵐ s ∂(volume : Measure ℝ),
      ∀ᵐ t ∂(volume : Measure ℝ), ∀ᵐ u ∂(volume : Measure ℝ), rayAgreement b (A j) Ω s t u := by
    apply star_leaf_rayAgreement b hcj hm ho hconv hf hcov _ hsmall
    rcases hb with rfl | hb
    · exact hpc.and h₁
    · obtain rfl : b = W n := hb
      exact hn.and (h₂ n)
  have hposj := positive_of_profile hm (hocc j hj) (Finset.mem_insert_of_mem (Finset.mem_singleton_self j))
  rw [← inter_eq_left.mpr (hsub j)] at hposj
  have H := rayAgreement_forces_positive_lines (hne n).symm (hm j) ho hconv hp hposj hr
  have hmem : L ⊆ {j} := by
    intro l hl
    obtain ⟨s,hs,hj'⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae (hocc l hl) (ae_restrict_of_ae H)
    have h := (mem_lineProfile A p s j).mpr hj'
    change lineProfile A p s = {c,l} at hs
    rw [hs] at h
    exact Finset.mem_singleton.mpr (show j=l by simpa [hcj.symm] using h).symm
  have hcard := Finset.card_le_card hmem
  simp at hcard
  omega

end Lemmata.ThreeSpaceNine
