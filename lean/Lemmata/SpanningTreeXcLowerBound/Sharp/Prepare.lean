module

public import Lemmata.SpanningTreeXcLowerBound.Sharp.Budget
public import Lemmata.SpanningTreeXcLowerBound.Sharp.Trim
public import Lemmata.SpanningTreeXcLowerBound.Sharp.Amplification
public import Lemmata.SpanningTreeXcLowerBound.Sharp.Stars

@[expose] public section

/-! Choose the auxiliary stars first. The remaining families can be studied on their
common complement, so that no softening of the link graph estimate is necessary. -/
namespace Lemmata.SpanningTreeXcLowerBound.Sharp
open Lemmata.SpanningTreeMinSplit Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

private lemma robust_link {A : Finset V → Prop} {Y : Finset V} {z : ℝ}
    (hr : Ready A Y z) {b a v : V} (hv : v ∈ link A z b a) (c : V) :
    ∃ S, A S ∧ a ∈ S ∧ b ∈ S ∧ v ∈ S ∧ S ⊆ {a,b,v} ∪ Y.erase c := by
  obtain ⟨_, _, h⟩ := mem_filter.mp hv
  have hcard : ({a,b,v} : Finset V).card ≤ 3 := by
    have := card_insert_le a ({b,v} : Finset V)
    have := card_insert_le b ({v} : Finset V)
    have := card_singleton v
    omega
  obtain ⟨S,hS,hI,hY⟩ := (hr {a,b,v} hcard c z (by simp) (by linarith [h.2.2.2])).1
  exact ⟨S,hS,hI (by simp),hI (by simp),hI (by simp),hY⟩

private lemma score_restrict {A : Finset V → Prop} {D Y : Finset V} {z : ℝ}
    (hd : ∀ S, A S → S ⊆ Dᶜ) (hr : Ready A Y z) :
    score A (Y \ D) z ≤ score A Y z := by
  have hsub : Y \ D ⊆ Y := sdiff_subset
  unfold score graphScore
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity))
  refine sum_le_sum fun b _ => ?_
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity))
  refine sum_le_sum fun a _ => ?_
  split_ifs with h h' h'
  · exact le_rfl
  · exfalso
    apply h'
    refine ⟨h.1.trans hsub, ?_⟩
    intro u hu v hv he
    obtain ⟨S,hS,huS,_,hvS,_⟩ := robust_link hr he a
    exact h.2 u (mem_erase.mpr ⟨(mem_erase.mp hu).1,mem_sdiff.mpr
        ⟨(mem_erase.mp hu).2,mem_compl.mp (hd S hS huS)⟩⟩) v
      (mem_erase.mpr ⟨(mem_erase.mp hv).1,mem_sdiff.mpr
        ⟨(mem_erase.mp hv).2,mem_compl.mp (hd S hS hvS)⟩⟩) he
  · positivity
  · exact le_rfl

private lemma ready_live {A : Finset V → Prop} {D Y : Finset V} {z : ℝ}
    (hd : ∀ S, A S → S ⊆ Dᶜ) (hr : Ready A Y z) {b a t : V}
    (hv : Valid (Y \ D) b a t) (h : Veto A (Y \ D) b a t) :
    Live A (Y \ D) z b a t := by
  obtain ⟨hb,ha,ht,hab,_,_⟩ := hv
  have big (I : Finset V) (hbI : b ∈ I) (haI : a ∉ I) (hi : I ⊆ Y \ D)
      (hc : I.card ≤ 3) (q : ℝ) (hq : q ∈ ({z, 2*z, 4*z} : Finset ℝ))
      (hm : 1/128 ≤ density A q I) : False := by
    obtain ⟨S,hS,hI,hY⟩ := (hr I hc a q hq hm).1
    have hsub : S ⊆ Y \ D := by
      intro v hv
      refine mem_sdiff.mpr ⟨?_,mem_compl.mp (hd S hS hv)⟩
      rcases mem_union.mp (hY hv) with he|he
      · exact (mem_sdiff.mp (hi he)).1
      · exact (mem_erase.mp he).2
    have hmem := (h.1 S hS hsub (hI hbI)).1
    exact (mem_union.mp (hY hmem)).elim haI (notMem_erase a Y)
  have small (I : Finset V) (haI : a ∈ I) (hi : ∀ v ∈ I, v = a ∨ v ∉ (Y \ D))
      (hc : I.card ≤ 3) (q : ℝ) (hq : q ∈ ({z, 2*z, 4*z} : Finset ℝ))
      (hm : 1/128 ≤ density A q I) : False := by
    obtain ⟨S,hS,hI,hY⟩ := (hr I hc b q hq hm).2
    apply h.2 S hS (hI haI)
    intro v hv
    rcases mem_union.mp (hY hv) with he|he
    · exact hi v he
    · exact Or.inr fun hx => mem_compl.mp (mem_erase.mp he).2 (mem_sdiff.mp hx).1
  refine ⟨mem_filter.mpr ⟨mem_erase.mpr ⟨hab,ha⟩,fun S hS hs hb => (h.1 S hS hs hb).1⟩,
    mem_filter.mpr ⟨ht,fun S hS hs hb => (h.1 S hS hs hb).2⟩, ?_, ?_, ?_, ?_⟩
  · exact lt_of_not_ge (small {a} (by simp) (by simp) (by simp) (4*z) (by simp))
  · exact lt_of_not_ge (big {b} (by simp) (by simp [hab]) (singleton_subset_iff.mpr hb) (by simp) (4*z) (by simp))
  · intro v hv
    by_contra hn
    have hp := (mem_filter.mp hv).2.1
    apply small {a,v} (by simp) (by simp only [mem_insert, mem_singleton]; grind) (by simp [hp.1]) (2*z) (by simp)
    linarith [hp.2]
  · intro u hu v hv he
    have hu' := mem_erase.mp hu
    have hv' := mem_erase.mp hv
    have hs : ({u,b,v} : Finset V) ⊆ Y \ D :=
      insert_subset hu'.2 (insert_subset hb (singleton_subset_iff.mpr hv'.2))
    have ht' := (mem_filter.mp he).2.2
    apply big {u,b,v} (by simp) (by simp [Ne.symm hu'.1,hab,Ne.symm hv'.1]) hs
      (by simp [ht'.1,ht'.2.1,ht'.2.2.1]) z (by simp)
    linarith [ht'.2.2.2]

variable {n r : ℕ} {L z : ℝ}

/-- Along every ordered spine, a single shallow tree plants all admissible rows.
For a rectangle using that tree, the planted rows from its row side are captures. -/
def Planted (B A : Fin r → Finset (Fin n) → Prop) (X : Finset (Fin n)) (z : ℝ) : Prop :=
  ∀ b a t, Valid X b a t → ∃ T : Tree n, RadiusTwo T ∧
    ∀ R, Fits X b a t R → subtourSlack T (WithHubs a b R) = 1 ∧
      ∀ i, B i (WithHubs a b R) → (∀ S, B i S → 0 < subtourSlack T S) →
        Capture (A i) X z b a t R

/-- The selected stars and common ground are independent of all later row choices
and thresholds. -/
theorem prepare (h : Regime n 0 L z) (hr : r ≤ n^12)
    (hground : ∀ A : Fin r → Finset (Fin n) → Prop,
      ∃ Y : Finset (Fin n), (3/4-1/L)*(n:ℝ) ≤ Y.card ∧ (∀ i, Ready (A i) Y z) ∧
        (∑ i, score (A i) Y z) ≤ (2*(3/4:ℝ)^3+1/L) * n * r)
    (B : Fin r → Finset (Fin n) → Prop) :
    ∃ A X, Prepared A X L z ∧ Planted B A X z := by
  obtain ⟨D,f,hD,hf,hs⟩ := trim h.hL h.hn h.hlog h.hz hr amplification B
  let A (i : Fin r) (S : Finset (Fin n)) :=
    onGround (B i) Dᶜ S ∧ Trimmed (onGround (B i) Dᶜ) z
  have hd (i : Fin r) (S) (hs : A i S) : S ⊆ Dᶜ := hs.1.2
  have htrim (i : Fin r) : Trimmed (A i) z := by
    by_cases hc : Trimmed (onGround (B i) Dᶜ) z
    · have he : A i = onGround (B i) Dᶜ := by funext S; simp only [A,hc,and_true]
      rwa [he]
    · have he : ∀ v, eligible (A i) z v := by
        intro v
        simp [eligible,density,Extends,prob,A,hc]
      simp [Trimmed,he]
  obtain ⟨Y,hy,hready,hbudget⟩ := hground A
  let X := Y \ D
  have hx : Disjoint X D := sdiff_disjoint
  refine ⟨A,X,⟨?_,htrim,?_⟩,?_⟩
  · have hl : 0 < L := lt_of_lt_of_le (by norm_num) h.hL
    have hc : (Y.card:ℝ) ≤ (X.card:ℝ) + D.card := by
      exact_mod_cast (card_le_card_sdiff_add_card : Y.card ≤ (Y \ D).card + D.card)
    have he := (le_div_iff₀ hl).mpr hD
    dsimp [X] at *
    linarith [show (n:ℝ)/L = 1/L*n by ring, show (2:ℝ)/L*n = 2*(1/L*n) by ring]
  · exact (sum_le_sum fun i _ => score_restrict (hd i) (hready i)).trans hbudget
  intro b a t hv
  let s : Spine n := ⟨a,b,t,hv.2.2.2.1,hv.2.2.2.2.1,hv.2.2.2.2.2⟩
  obtain ⟨T,ht,hu,hb,ha,haux⟩ := broom_with_aux X D f hf hx s hv.2.1 hv.1 hv.2.2.1
  refine ⟨T,ht,?_⟩
  intro R hR
  have hsx : WithHubs a b R ⊆ X := insert_subset hv.2.1 (insert_subset hv.1 hR.1)
  have hts : t ∉ WithHubs a b R := by
    simp [WithHubs,hv.2.2.2.2.1.symm,hv.2.2.2.2.2.symm,hR.2.2.2]
  refine ⟨hu _ hsx (by simp [s,WithHubs]) (by simp [s,WithHubs]) hts, ?_⟩
  intro i hi hpos
  have hc : Trimmed (onGround (B i) Dᶜ) z := by
    rcases hs i with ⟨S,hS,c,hc,hsub,he⟩|hs
    · exact ((hpos S hS).ne' (haux S c hc hsub he)).elim
    · simpa only [Trimmed,Fintype.card_fin] using hs
  refine ⟨ready_live (hd i) (hready i) hv ?_,⟨hi,hsx.trans (subset_compl_iff_disjoint_right.mpr hx)⟩,hc⟩
  constructor
  · intro S hS hX hbs
    have hp := (hpos S hS.1.1).ne'
    exact ⟨by_contra fun he => hp (hb S hX hbs (.inl he)), fun he => hp (hb S hX hbs (.inr he))⟩
  · intro S hS has hv
    apply (hpos S hS.1.1).ne'
    apply ha S has
    intro v hvs
    exact (hv v hvs).imp_right fun hh => ⟨hh,mem_compl.mp (hd i S hS hvs)⟩

end
end Lemmata.SpanningTreeXcLowerBound.Sharp
