module

public import Lemmata.ThreeSpaceNine.ProfileCrossings
public import Lemmata.ThreeSpaceNine.Finite.ProfileStar
public import Lemmata.ThreeSpaceNine.PencilProfiles

@[expose] public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring Real Set MeasureTheory MeasureTheory.Measure Metric Filter
open scoped ENNReal NNReal Topology

theorem ae_profile_occurs {k : ℕ} (A : Fin k → Set ℂ) (p : ℂ) :
    ∀ᵐ s ∂(volume : Measure ℝ), ProfileOccurs A p (lineProfile A p s) := by
  have H (a : Finset (Fin k)) : ∀ᵐ s ∂(volume : Measure ℝ), lineProfile A p s = a → ProfileOccurs A p a := by
    by_cases h : ProfileOccurs A p a
    · exact .of_forall fun _ _ => h
    · exact (measure_eq_zero_iff_ae_notMem.mp (not_ne_iff.mp h)).mono fun _ hs he => (hs he).elim
  exact (ae_all_iff.mpr H).mono fun s hs => hs _ rfl

theorem exists_occurring_profile {k : ℕ} {A : Fin k → Set ℂ} (hm : ∀ i, MeasurableSet (A i))
    {i : Fin k} (hi : volume (A i) ≠ 0) (p : ℂ) : ∃ a, ProfileOccurs A p a ∧ i ∈ a := by
  by_contra! h
  have hn := (ae_profile_occurs A p).mono fun s H => h _ H
  have he : lineMass (A i) p =ᵐ[volume] 0 := hn.mono fun s hs => not_ne_iff.mp (mt (mem_lineProfile ..).mpr hs)
  apply hi
  rw [← lintegral_lineMass (hm i) p,lintegral_congr_ae he]; simp

private theorem occurs_meets_eventually {k : ℕ} {A : Fin k → Set ℂ} (hm : ∀ i, MeasurableSet (A i))
    {D : Set ℂ} (hcov : ∀ᵐ z ∂(volume : Measure ℂ), z ∈ D → ∃ i, z ∈ A i)
    {p : ℂ} (hp : D ∈ 𝓝 p) {W : ℕ → ℂ} (hW : Tendsto W atTop (𝓝 p)) (hne : ∀ n, W n ≠ p) :
    ∀ᶠ n in atTop, ∀ᵐ s ∂(volume : Measure ℝ), ∀ a, ProfileOccurs A p a →
      ¬ Disjoint a (lineProfile A (W n) s) := by
  have H (a : Finset (Fin k)) : ∀ᶠ n in atTop, ∀ᵐ s ∂(volume : Measure ℝ), ProfileOccurs A p a →
      ¬ Disjoint a (lineProfile A (W n) s) := by
    by_cases ha : ProfileOccurs A p a
    · obtain ⟨r,hr,H⟩ := occurs_meets_nearby hm hcov hp ha
      filter_upwards [hW.eventually (ball_mem_nhds p hr)] with n hn
      exact (H _ hn (hne n)).mono fun _ h _ => h
    · exact .of_forall fun _ => .of_forall fun _ h => (ha h).elim
  exact (eventually_all.mpr H).mono fun _ H => ae_all_iff.mpr H

private theorem profile_constraints {k : ℕ} {A : Fin k → Set ℂ} (hm : ∀ i, MeasurableSet (A i))
    (hf : ∀ i, volume (A i) ≠ ⊤) {D : Set ℂ} (hcov : ∀ᵐ z ∂(volume : Measure ℂ), z ∈ D → ∃ i, z ∈ A i)
    {p : ℂ} (hp : D ∈ 𝓝 p) {W : ℕ → ℂ} (hW : Tendsto W atTop (𝓝 p)) (hne : ∀ n, W n ≠ p)
    (h₂ : ∀ n, ∀ᵐ s ∂(volume : Measure ℝ), (lineProfile A (W n) s).card ≤ 2) :
    (∃ b : Finset (Fin k), b.card ≤ 2 ∧ ∀ a, ProfileOccurs A p a → ¬ Disjoint a b) ∧
    ∀ a b, ProfileOccurs A p a → ProfileOccurs A p b → a.card = 2 → ¬ Disjoint a b := by
  obtain ⟨φ,hφ,hp'⟩ := positive_profiles_persist A hm hf hW
  have H := hφ.tendsto_atTop.eventually (occurs_meets_eventually hm hcov hp hW hne)
  have he (a : Finset (Fin k)) : ∀ᶠ n in atTop, ProfileOccurs A p a →
      volume {s | a ⊆ lineProfile A (W (φ n)) s} ≠ 0 := by
    by_cases ha : ProfileOccurs A p a
    · exact (hp' a ha).mono fun _ h _ => h
    · exact .of_forall fun _ h => (ha h).elim
  obtain ⟨n,hmeet,hsup⟩ := (H.and (eventually_all.mpr he)).exists
  have hgood := (h₂ (φ n)).and hmeet
  constructor
  · obtain ⟨s,hs⟩ := hgood.exists
    exact ⟨_,hs⟩
  · intro a b ha hb hcard
    obtain ⟨s,hs,hs₂,hsmeet⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae (hsup a ha) (ae_restrict_of_ae hgood)
    have H := Finset.eq_of_subset_of_card_le hs (hs₂.trans hcard.ge)
    exact fun hd => hsmeet b hb (H ▸ hd.symm)

private theorem pair_containing {i : Fin 5} {a : Finset (Fin 5)} (hi : i ∈ a) (hc : a.card ≤ 2) :
    ∃ j, a = {i,j} := by
  rcases Nat.lt_or_eq_of_le hc with h | h
  · have he := Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hi) (by simp; omega)
    exact ⟨i,by simpa using he.symm⟩
  · obtain ⟨u,v,huv,rfl⟩ := Finset.card_eq_two.mp h
    rcases Finset.mem_insert.mp hi with rfl | hiv
    · exact ⟨v,rfl⟩
    · obtain rfl : i = v := Finset.mem_singleton.mp hiv
      exact ⟨u,Finset.pair_comm ..⟩

/-- At an accumulation of two-label pencils, four positive-area classes
force three recurring two-label profiles with a common center. Almost every
profile at the limiting pole and at every sufficiently late pole contains
that central label. -/
theorem accumulating_pencils_star {A : Fin 5 → Set ℂ} (hm : ∀ i, MeasurableSet (A i))
    (hf : ∀ i, volume (A i) ≠ ⊤) (hpos : ∀ i : Fin 4, volume (A i.castSucc) ≠ 0)
    {D : Set ℂ} (hcov : ∀ᵐ z ∂(volume : Measure ℂ), z ∈ D → ∃ i, z ∈ A i)
    {p : ℂ} (hp : D ∈ 𝓝 p) {W : ℕ → ℂ} (hW : Tendsto W atTop (𝓝 p)) (hne : ∀ n, W n ≠ p)
    (h₁ : ∀ᵐ s ∂(volume : Measure ℝ), (lineProfile A p s).card ≤ 2)
    (h₂ : ∀ n, ∀ᵐ s ∂(volume : Measure ℝ), (lineProfile A (W n) s).card ≤ 2) :
    ∃ c : Fin 5, ∃ leaves : Finset (Fin 5), 3 ≤ leaves.card ∧ c ∉ leaves ∧
      (∀ j ∈ leaves, ProfileOccurs A p {c,j}) ∧
      (∀ᵐ s ∂(volume : Measure ℝ), c ∈ lineProfile A p s) ∧
      ∀ᶠ n in atTop, ∀ᵐ s ∂(volume : Measure ℝ), c ∈ lineProfile A (W n) s := by
  obtain ⟨⟨b,hb,hbmeet⟩,hpairs⟩ := profile_constraints hm hf hcov hp hW hne h₂
  have small {a} (ha : ProfileOccurs A p a) : a.card ≤ 2 := by
    obtain ⟨s,hs,hc⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae ha (ae_restrict_of_ae h₁)
    exact hs ▸ hc
  choose a ha hi using fun j : Fin 4 => exists_occurring_profile hm (hpos j) p
  choose f hrep using fun j : Fin 4 => pair_containing (hi j) (small (ha j))
  have hsamp (j) : ProfileOccurs A p (Finite.sampleProfile f j) := by unfold Finite.sampleProfile; rw [← hrep j]; exact ha j
  obtain ⟨c,hc⟩ := Finite.exists_three_leaf_star f (fun i j h => hpairs _ _ (hsamp i) (hsamp j) h)
    ⟨b,hb,fun i => hbmeet _ (hsamp i)⟩
  let L := Finite.starLeaves f c
  have hL (j) (hj : j ∈ L) : j ≠ c ∧ ProfileOccurs A p {c,j} := by
    obtain ⟨h, i,hi⟩ := (Finset.mem_filter.mp hj).2
    exact ⟨h,hi ▸ hsamp i⟩
  refine ⟨c,L,hc,fun h => (hL c h).1 rfl,fun j hj => (hL j hj).2,?_,?_⟩
  · filter_upwards [ae_profile_occurs A p,h₁] with s hocc hs
    apply Finite.mem_of_meets_star hs hc
    exact fun j hj => hpairs _ _ (hL j hj).2 hocc (by simp [(hL j hj).1.symm])
  · filter_upwards [occurs_meets_eventually hm hcov hp hW hne] with n hn
    filter_upwards [hn,h₂ n] with s hs hcard
    exact Finite.mem_of_meets_star hcard hc (fun j hj => hs _ (hL j hj).2)

end Lemmata.ThreeSpaceNine
