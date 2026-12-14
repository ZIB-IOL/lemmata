module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Layer
public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Spectra

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-!
Fair conditional means, the fixed-size layer and normalization. The scaled
profile keeps the same left and right factors on every comparison row.
-/

namespace BranchingMean
open Finset BranchingSpread BranchingLists BranchingLayer BranchingPrune
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] {G I Y F : Finset V} {k r s : ℕ}

lemma ber_congr {f g : Finset V → ℝ} (h : ∀ W ⊆ G, f W = g W) (p : ℝ) :
    ber G p f = ber G p g :=
  sum_congr rfl fun _ hW => congrArg (_ * ·) (h _ (mem_powerset.mp hW))

lemma union_inter (hy : Y ⊆ I) {W : Finset V} (hw : W ⊆ G \ I) :
    (Y ∪ W) ∩ I = Y := by
  ext v
  simp only [mem_inter,mem_union]
  exact ⟨fun h => h.1.resolve_right (fun h' => (mem_sdiff.mp (hw h')).2 h.2),
    fun h => ⟨Or.inl h,hy h⟩⟩

theorem condition (hi : I ⊆ G) (hy : Y ⊆ I) (f : Finset V → ℝ) :
    BranchingLists.cond G I Y f = ber (G \ I) (1/2) (fun W => f (Y ∪ W)) := by
  rw [BranchingLists.cond,mean,half_total,half_total,← mul_assoc]
  have hc : (2:ℝ)^I.card * (1/2)^G.card = (1/2)^(G \ I).card := by
    conv => lhs; arg 2; arg 2; rw [← card_sdiff_add_card_eq_card hi]
    rw [pow_add]
    field_simp
    rw [← mul_pow]
    norm_num
  rw [hc]
  congr 1
  simp only [masked,inter_eq_left.mpr hy,← sum_filter]
  refine sum_bij' (fun Q _ => Q \ I) (fun W _ => Y ∪ W) ?_ ?_ ?_ ?_ ?_
  · intro Q hQ
    exact mem_powerset.mpr (sdiff_subset_sdiff (mem_powerset.mp (mem_filter.mp hQ).1)
      (Subset.refl _))
  · intro W hW
    have hw := mem_powerset.mp hW
    exact mem_filter.mpr ⟨mem_powerset.mpr (union_subset (hy.trans hi)
      (hw.trans sdiff_subset)),union_inter hy hw⟩
  · intro Q hQ
    have he := (mem_filter.mp hQ).2
    rw [← he]
    ext v
    simp only [mem_inter,mem_union,mem_sdiff]
    tauto
  · intro W hW
    have hw := mem_powerset.mp hW
    ext v
    simp only [mem_sdiff,mem_union]
    exact ⟨fun h => h.1.resolve_left (fun h' => h.2 (hy h')),
      fun h => ⟨Or.inr h,(mem_sdiff.mp (hw h)).2⟩⟩
  · intro Q hQ
    have he : Y ∪ (Q \ I) = Q := by
      rw [← (mem_filter.mp hQ).2]
      ext v
      simp only [mem_inter,mem_union,mem_sdiff]
      tauto
    rw [he]

lemma on_layer (m : ℕ) (hm : m ≤ G.card) (f : Finset V → ℝ) (a : ℝ)
    (h : ∀ W ⊆ G, f W = if W.card = m then a else 0) :
    ber G (1/2) f = a * bin G.card (1/2) m := by
  rw [decompose,sum_eq_single_of_mem m (mem_range.mpr (by omega))]
  · rw [mul_comm a]
    congr 1
    rw [← layer_const (G := G) hm a]
    refine le_antisymm (layer_mono ?_) (layer_mono ?_) <;>
      intro S hs <;> obtain ⟨hS,he⟩ := mem_powersetCard.mp hs <;> simp [h S hS,he]
  · intro j hj hjm
    have hj' := mem_range.mp hj
    have hz : layer G j f = 0 := by
      conv => rhs; rw [← layer_const (G := G) (s := j) (by omega) 0]
      refine le_antisymm (layer_mono ?_) (layer_mono ?_) <;>
        intro S hs <;> obtain ⟨hS,he⟩ := mem_powersetCard.mp hs <;> simp [h S hS,he,hjm]
    rw [hz,mul_zero]

def supports (H : Finset V) (s : ℕ) (u : Fin r → Finset V → ℝ) : Bank V r :=
  fun j => (H.powersetCard s).filter (fun S => 0 < u j S)

omit [DecidableEq V] in
lemma support_size (H : Finset V) (s : ℕ) (u : Fin r → Finset V → ℝ) :
    ∀ j, ∀ S ∈ supports H s u j, S.card = s :=
  fun _ _ h => (mem_powersetCard.mp (mem_filter.mp h).1).2

def peak (f : Finset V → ℝ) (F A : Finset V) :=
  (F \ A).powerset.sup' (powerset_nonempty _) (fun Q => f (A ∪ Q))

def normalized (f : Finset V → ℝ) (F A Q : Finset V) :=
  if Q ⊆ F \ A then f (A ∪ Q) / peak f F A else 0

variable {f : Finset V → ℝ}

lemma peak_place (f : Finset V → ℝ) (F A : Finset V) :
    ∃ Q ⊆ F \ A, peak f F A = f (A ∪ Q) := by
  obtain ⟨Q,hQ,h⟩ := exists_mem_eq_sup' (powerset_nonempty (F \ A)) (fun Q => f (A ∪ Q))
  exact ⟨Q,mem_powerset.mp hQ,h⟩

lemma peak_ge (f : Finset V → ℝ) (hq : Q ⊆ F \ A) : f (A ∪ Q) ≤ peak f F A :=
  le_sup' (fun R => f (A ∪ R)) (mem_powerset.mpr hq)

lemma peak_nn (hf : ∀ Q, 0 ≤ f Q) (F A : Finset V) : 0 ≤ peak f F A :=
  (hf _).trans (peak_ge f (empty_subset _))

lemma norm_nn (hf : ∀ Q, 0 ≤ f Q) (F A : Finset V) (Q : Finset V) :
    0 ≤ normalized f F A Q := by
  unfold normalized
  split
  · exact div_nonneg (hf _) (peak_nn hf _ _)
  · exact le_rfl

lemma norm_le (hf : ∀ Q, 0 ≤ f Q) (F A : Finset V) (Q : Finset V) :
    normalized f F A Q ≤ 1 := by
  unfold normalized
  split
  · rename_i hq
    rcases (peak_nn hf F A).eq_or_lt with hz | hp
    · simp [← hz]
    · exact (div_le_one hp).mpr (peak_ge f hq)
  · norm_num

lemma peak_norm (hf : ∀ Q, 0 ≤ f Q) (hq : Q ⊆ F \ A) :
    peak f F A * normalized f F A Q = f (A ∪ Q) := by
  rw [normalized,ite_eq_left hq]
  rcases (peak_nn hf F A).eq_or_lt with hz | hp
  · rw [← hz,zero_mul]
    exact le_antisymm (hf _) ((peak_ge f hq).trans hz.ge)
  · field_simp

lemma event_nn (B : Finset (Finset V)) (S : Finset V) : 0 ≤ event B S := by
  unfold event
  split <;> norm_num

end
end BranchingMean

end Lemmata.SpanningTreeXcLowerBound
