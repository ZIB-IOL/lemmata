module

public import Lemmata.SpanningTreeXcLowerBound.Sharp.SharpStatement
public import Lemmata.SpanningTreeXcLowerBound.Sharp.Counting
public import Lemmata.SpanningTreeXcLowerBound.Sharp.Sparsify
public import Lemmata.SpanningTreeXcLowerBound.SelfScaled

@[expose] public section

/-! Return from the common counting argument to covers of the actual slack matrices. -/
namespace Lemmata.SpanningTreeXcLowerBound.Sharp
open Lemmata.SpanningTreeMinSplit Lemmata.ExtendedFormulations Finset
open scoped Classical
noncomputable section

variable {n k r : ℕ} {L z p : ℝ}

private lemma trivial_price (h : Regime n 0 L z) {w : ℝ} (hw : w ≤ L) :
    (n.choose 2:ℝ) * w ≤ (n:ℝ)^2*L := by
  have hn := h.large
  refine (mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg _)).trans ?_
  rw [Nat.cast_choose_two]
  exact mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)

/-- The extra logarithm for a single row size is an integral-cover phenomenon. -/
theorem one_layer (h : Regime n 0 L z) (hb : Band n k L p) :
    (⌈singleLayerBound n k⌉₊ : ℕ∞) ≤ rectangleCoverNumber (support (shallowLayerMatrix n (k+2))) := by
  obtain ⟨hl,hn⟩ := h.large
  have hlpos : 0 < L := by linarith
  have hln := Real.log_nonneg (by linarith : 1 ≤ L)
  have hkpos : (0:ℝ) < k := (pow_pos hlpos 40).trans_le hb.hk
  have hk := (Band.parameters h hb).2.2
  have hlog := Real.log_le_log hkpos (show (k:ℝ) ≤ n by exact_mod_cast (show k ≤ n by omega))
  have hprice : Real.log k - 34*Real.log L - 5 ≤ L := by linarith [h.hlog]
  refine le_iInf₂ ?_
  rintro r ⟨P,Q,hcov⟩
  apply ENat.natCast_le_natCast.mpr
  apply Nat.ceil_le.mpr
  unfold singleLayerBound
  rw [h.hlog]
  by_cases hr : (r:ℝ) ≤ (n:ℝ)^2*L
  case neg => exact (trivial_price h (by linarith)).trans (le_of_not_ge hr)
  have hr12 : r ≤ n^12 := by
    have H : (r:ℝ) ≤ (n:ℝ)^12 := by
      calc
        _ ≤ (n:ℝ)^2*L := hr
        _ ≤ (n:ℝ)^2*n := mul_le_mul_of_nonneg_left hn (sq_nonneg _)
        _ = (n:ℝ)^3 := by ring
        _ ≤ (n:ℝ)^12 := pow_le_pow_right₀ (by linarith) (by norm_num)
    exact_mod_cast H
  let B (i : Fin r) (S : Finset (Fin n)) := ∃ R ∈ P i, R.val.val = S
  obtain ⟨A,X,hx,hplant⟩ := prepare_cover h hr12 B
  have hcap : ∀ b a t, Valid X b a t → ∀ R, Fits X b a t R → R.card = k →
      ∃ i, Capture (A i) X z b a t R := by
    intro b a t hv R hR hcard
    obtain ⟨T,ht,hT⟩ := hplant b a t hv
    obtain ⟨hu,hh⟩ := hT R hR
    have hc : (WithHubs a b R).card = k+2 := by
      simp [WithHubs,card_insert_of_notMem,hv.2.2.2.1,hR.2.1,hR.2.2.1,hcard]
    let S : Layer n (k+2) := ⟨⟨WithHubs a b R,by omega,by omega⟩,hc⟩
    let T' : {T : Tree n // RadiusTwo T} := ⟨T,ht⟩
    have hp : (S,T') ∈ support (shallowLayerMatrix n (k+2)) := by
      change subtourSlack T (WithHubs a b R) ≠ 0
      rw [hu]; norm_num
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hcov.2 hp)
    refine ⟨i,hh i ⟨S,hi.1,rfl⟩ ?_⟩
    rintro _ ⟨W,hw,rfl⟩
    have hne : subtourSlack T W.val.val ≠ 0 := hcov.1 i (show (W,T') ∈ P i ×ˢ Q i from ⟨hw,hi.2⟩)
    exact lt_of_le_of_ne (TauUpper.subtour_slack_nonneg W.val T) hne.symm
  have hr' : (r:ℝ) ≤ (1+3/L) * 1 * r := by
    nlinarith [mul_nonneg (show (0:ℝ) ≤ 3/L by positivity) (Nat.cast_nonneg r : (0:ℝ) ≤ r)]
  have H := paid_lower h le_rfl hprice (Nat.cast_nonneg r) hr' (layer_paid h hb hr A X hx hcap)
  convert H using 2
  ring

private lemma positions_bound (hn : 3 ≤ n) :
    (univ : Finset (Subtour n × {T : Tree n // RadiusTwo T})).card ≤ 2^(n^3) := by
  have hS : Fintype.card (Subtour n) ≤ 2^n := by
    simpa only [Fintype.card_finset,Fintype.card_fin] using
      (Fintype.card_le_of_injective (fun s : Subtour n => s.val) Subtype.val_injective)
  have hT : Fintype.card {T : Tree n // RadiusTwo T} ≤ 2^(n*n) := by
    let f (T : {T : Tree n // RadiusTwo T}) := T.val.val.Adj
    have hi : Function.Injective f := by
      intro T U h
      exact Subtype.ext (Subtype.ext (SimpleGraph.ext h))
    simpa only [Fintype.card_fun,Fintype.card_prop,Fintype.card_fin,← pow_mul] using
      Fintype.card_le_of_injective f hi
  rw [card_univ,Fintype.card_prod]
  apply (Nat.mul_le_mul hS hT).trans
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have h1 := Nat.mul_le_mul_right (n*n) hn
  nlinarith

private lemma one_le_cost {K : Type} [Fintype K] (C : FractionalCover (shallowSubtourMatrix n) K)
    (hn : 3 ≤ n) : 1 ≤ C.cost := by
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨1,by omega⟩
  let t : Fin n := ⟨2,by omega⟩
  have hab : a ≠ b := by simp [a,b]
  have hat : a ≠ t := by simp [a,t]
  have hbt : b ≠ t := by simp [b,t]
  let s : Spine n := ⟨a,b,t,hab,hat,hbt⟩
  obtain ⟨T,ht,hu,_⟩ := broom_with_aux univ ∅ id (by simp) (by simp) s
    (mem_univ _) (mem_univ _) (mem_univ _)
  have hc : ({a,b} : Finset (Fin n)).card = 2 := by simp [hab]
  let S : Subtour n := ⟨{a,b},by omega,by omega⟩
  have hp : 0 < shallowSubtourMatrix n S ⟨T,ht⟩ := by
    change 0 < subtourSlack T {a,b}
    rw [hu _ (subset_univ _) (by simp [s]) (by simp [s]) (by simp [s,hat.symm,hbt.symm])]
    norm_num
  apply (C.cover S ⟨T,ht⟩ hp).trans
  unfold FractionalCover.cost
  apply sum_le_sum
  intro i _
  exact Set.indicator_le_self' (fun k _ => C.nonneg k) i

private lemma row_size {X : Finset (Fin n)} {a b t : Fin n} {R : Finset (Fin n)}
    (hv : Valid X b a t) (hR : Fits X b a t R) :
    2 ≤ (WithHubs a b R).card ∧ (WithHubs a b R).card < n := by
  have hcard : (WithHubs a b R).card = R.card + 2 := by
    simp [WithHubs,card_insert_of_notMem,hv.2.2.2.1,hR.2.1,hR.2.2.1]
  have ht : t ∉ WithHubs a b R := by
    simp [WithHubs,hv.2.2.2.2.1.symm,hv.2.2.2.2.2.symm,hR.2.2.2]
  have hlt : WithHubs a b R ⊂ univ := ssubset_univ_iff.mpr (fun he => ht (he ▸ mem_univ _))
  exact ⟨by omega,by simpa only [card_univ,Fintype.card_fin] using card_lt_card hlt⟩

/-- A fractional cover can first be sparsified to a polynomial multicover, allowing
the stars and the large ground to be chosen simultaneously for every sampled rectangle. -/
theorem fractional_lower (h : Regime n 0 L z) {K : Type} [Fintype K]
    (C : FractionalCover (shallowSubtourMatrix n) K) : sharpBound n ≤ C.cost := by
  obtain ⟨hl,hn⟩ := h.large
  have hn3 : 3 ≤ n := by exact_mod_cast (show (3:ℝ) ≤ n by linarith)
  have hn1 : 1 ≤ (n:ℝ) := by linarith
  have hl0 : 0 < L := by linarith
  have hln := Real.log_nonneg (by linarith : 1 ≤ L)
  unfold sharpBound
  rw [h.hlog]
  by_cases hsmall : C.cost ≤ (n:ℝ)^2*L
  case neg => exact (trivial_price h (by linarith)).trans (le_of_not_ge hsmall)
  have hcost := one_le_cost C hn3
  obtain ⟨r,f,hr,hr',hh⟩ := sparsify h C hcost hsmall univ (positions_bound hn3)
  let B (i : Fin r) (S : Finset (Fin n)) := ∃ R ∈ C.rows (f i), R.val = S
  obtain ⟨A,X,hx,hplant⟩ := prepare_cover h hr B
  have hcap : ∀ b a t, Valid X b a t → ∀ R, Fits X b a t R →
      (n:ℝ)^5 ≤ ∑ i, if Capture (A i) X z b a t R then (1:ℝ) else 0 := by
    intro b a t hv R hR
    obtain ⟨T,ht,hT⟩ := hplant b a t hv
    obtain ⟨hu,hc⟩ := hT R hR
    let S : Subtour n := ⟨WithHubs a b R,row_size hv hR⟩
    let T' : {T : Tree n // RadiusTwo T} := ⟨T,ht⟩
    have hp : 0 < shallowSubtourMatrix n S T' := by
      change 0 < subtourSlack T (WithHubs a b R)
      rw [hu]; norm_num
    refine (hh (S,T') (mem_univ _) hp).trans (sum_le_sum fun i _ => ?_)
    by_cases hi : S ∈ C.rows (f i) ∧ T' ∈ C.cols (f i)
    · have hC : Capture (A i) X z b a t R := by
        apply hc i ⟨S,hi.1,rfl⟩
        rintro _ ⟨W,hW,rfl⟩
        exact C.positive (f i) W hW T' hi.2
      simp [hi,hC]
    · simp only [hi,ite_false]
      split_ifs <;> norm_num
  have hm : 1 ≤ (n:ℝ)^5 := one_le_pow₀ hn1
  have hsize : (r:ℝ) ≤ 2*(n:ℝ)^5*(n:ℝ)^2*L := by
    have he : 1+3/L ≤ 2 := by linarith [(div_le_one hl0).mpr (show 3 ≤ L by linarith)]
    calc
      _ ≤ (1+3/L)*(n:ℝ)^5*C.cost := hr'
      _ ≤ 2*(n:ℝ)^5*((n:ℝ)^2*L) := mul_le_mul
        (mul_le_mul_of_nonneg_right he (by positivity)) hsmall (by linarith) (by positivity)
      _ = _ := by ring
  have hu : L - 60*Real.log L - 5 ≤ L := by linarith
  have H := paid_lower h hm hu (by linarith : 0 ≤ C.cost) hr'
    (global_paid h hm hr hsize A X hx hcap)
  convert H using 2
  ring

end
end Lemmata.SpanningTreeXcLowerBound.Sharp
