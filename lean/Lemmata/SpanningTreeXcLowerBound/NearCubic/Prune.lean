module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Bank

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-!
Prune using expectations, before any witness masks have been sampled.
Adding a rule to a bank only shrinks the comparison pool.
-/
namespace LinearLayer
open Finset Real BranchingDraw BranchingLayer BranchingSpread
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] {G S U C N H : Finset V}
  {d K s m a : ℕ} {B : Finset (Finset V)}
variable {r b : ℕ} {W : Fin r → Bank V} {A : Fin r → Family V}
  {β δ γ ρ : ℝ} {z : V}

def probUse (N : Finset V) (w : Bank V) (z : V) :=
  ber N (7/8) (fun R => test (z ∈ w.use R))

lemma prob_nn (N : Finset V) (w : Bank V) (z : V) : 0 ≤ probUse N w z :=
  ber_nonneg (by norm_num) (by norm_num) fun _ _ => test_nn _

lemma use_total {w : Bank V} (h : ∀ R, (w.use R).card ≤ K) (N H : Finset V) :
    (∑ z ∈ H, probUse N w z) ≤ (K:ℝ) := by
  unfold probUse
  rw [← ber_sum]
  refine le_trans ?_ (ber_const N (7/8) K).le
  apply ber_mono (by norm_num) (by norm_num)
  intro R _
  rw [test_count,filter_mem_eq_inter]
  exact_mod_cast (card_le_card inter_subset_right).trans (h R)

def pool (N H : Finset V) (δ : ℝ) (W : Fin r → Bank V) :=
  H.filter (fun z => ∑ j, probUse N (W j) z ≤ δ)

def Sound (W : Fin r → Bank V) (N H : Finset V) (a K : ℕ) (β δ : ℝ) (A : Fin r → Family V) :=
  ∀ j, (W j).Valid N (pool N H δ W) a K β (A j)

lemma pool_size (h : Sound W N H a K β δ A) (hd : 0 < δ) (hb : b ≤ H.card)
    (hc : (r:ℝ)*(K*(K+1):ℕ) ≤ ((H.card-b:ℕ):ℝ)*δ) :
    b ≤ (pool N H δ W).card := by
  let D := H \ pool N H δ W
  have he : D.card = H.card - (pool N H δ W).card := card_sdiff_of_subset (filter_subset _ _)
  have hl (z) (hz : z ∈ D) : δ ≤ ∑ j, probUse N (W j) z := by
    obtain ⟨hm,hn⟩ := mem_sdiff.mp hz
    exact le_of_not_ge fun hh => hn (mem_filter.mpr ⟨hm,hh⟩)
  have ht := sum_le_sum hl
  rw [sum_const,nsmul_eq_mul,sum_comm] at ht
  have hh := ht.trans (sum_le_sum (fun j _ => use_total ((h j).use_card) N D))
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  have hj : D.card ≤ H.card-b := by
    exact_mod_cast (le_of_mul_le_mul_right (hh.trans hc) hd)
  omega

def keys [Fintype V] (W : Fin r → Bank V) :=
  univ.filter (fun e : Fin r × V => e.2 ∈ (W e.1).active)

lemma with_rule {j : Fin r} (hn : z ∉ (W j).active) (h : Sound W N H a K β δ A)
    {D : Rule V} (hd : Good N (pool N H δ W) a K β (omitLabel (A j) z) D) :
    Sound (Function.update W j ((W j).add z D)) N H a K β δ A := by
  let W' := Function.update W j ((W j).add z D)
  have hsub : pool N H δ W' ⊆ pool N H δ W := by
    intro v hv
    obtain ⟨hm,hs⟩ := mem_filter.mp hv
    refine mem_filter.mpr ⟨hm,le_trans (sum_le_sum (fun i _ => ?_)) hs⟩
    by_cases he : i = j
    · subst i
      rw [show W' j = _ from Function.update_self j _ W]
      apply ber_mono (by norm_num) (by norm_num)
      exact fun R _ => test_mono (fun h => Bank.use_le _ _ _ _ hn h)
    · simp [W',he]
  intro i
  by_cases he : i = j
  · subst i
    rw [Function.update_self]
    exact ((h j).add hd).shrink hsub
  · rw [Function.update_of_ne he]
    exact (h i).shrink hsub

lemma more_keys [Fintype V] {j : Fin r} (hn : z ∉ (W j).active) (D : Rule V) :
    keys W ⊂ keys (Function.update W j ((W j).add z D)) := by
  let W' := Function.update W j ((W j).add z D)
  constructor
  · intro e he
    obtain ⟨e₁,e₂⟩ := e
    simp only [keys,mem_filter,mem_univ,true_and] at he ⊢
    by_cases h : e₁ = j
    · subst e₁
      simp [Bank.add,he]
    · simpa [h] using he
  · intro hs
    have hm : (j,z) ∈ keys W' := by
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      change z ∈ (W' j).active
      simp [W',Bank.add]
    exact hn (mem_filter.mp (hs hm)).2

theorem prune [Fintype V] (hd : 0 < δ) (hb : b ≤ H.card)
    (hc : (r:ℝ)*(K*(K+1):ℕ) ≤ ((H.card-b:ℕ):ℝ)*δ)
    (supply : ∀ G ⊆ H, b ≤ G.card → ∀ j : Fin r, ∀ z ∈ G,
      γ ≤ density G s (omitLabel (A j) z) →
      ∃ D, Good N G a K β (omitLabel (A j) z) D) :
    ∃ W : Fin r → Bank V, Sound W N H a K β δ A ∧ b ≤ (pool N H δ W).card ∧
      ∀ j : Fin r, ∀ z ∈ pool N H δ W, γ ≤ density (pool N H δ W) s (omitLabel (A j) z) →
        z ∈ (W j).active := by
  let P := (univ : Finset (Finset (Fin r × V))).filter (fun Y =>
    ∃ W : Fin r → Bank V, Sound W N H a K β δ A ∧ keys W = Y)
  let W₀ := fun _ : Fin r => Bank.empty V
  have hne : P.Nonempty :=
    ⟨keys W₀,mem_filter.mpr ⟨mem_univ _,W₀,fun _ => Bank.empty_valid _ _ _ _ _ _,rfl⟩⟩
  obtain ⟨Y,hy,hmax⟩ := exists_max_image P card hne
  obtain ⟨W,h,rfl⟩ := (mem_filter.mp hy).2
  have hh := pool_size h hd hb hc
  refine ⟨W,h,hh,?_⟩
  intro j z hz hm
  by_contra hn
  obtain ⟨D,hD⟩ := supply _ (filter_subset _ _) hh j z hz hm
  have he := with_rule hn h hD
  exact (card_lt_card (more_keys hn D)).not_ge
    (hmax _ (mem_filter.mpr ⟨mem_univ _,_,he,rfl⟩))

end
end LinearLayer

end Lemmata.SpanningTreeXcLowerBound
