module

public import Lemmata.SpanningTreeXcLowerBound.Sharp.Budget
public import Lemmata.SpanningTreeXcLowerBound.Sharp.SliceChoice

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound.Sharp
open scoped Classical
noncomputable section

namespace EvadeAux

/-- The elementary range consequences used in the deletion argument. -/
theorem ranges {n r k U : ℕ} {L z p : ℝ}
    (h : Regime n r L z) (hband : Band n k L p) (hth : Threshold n U L p) :
    0 < L ∧ 1 ≤ L ∧ 96 ≤ (n : ℝ) ∧ 0 < p ∧ p ≤ 1/4 ∧
      (U : ℝ) ≤ n/32 ∧ 2/L ≤ 1/32 := by
  have hL := h.hL
  norm_num at hL
  have hL1 : 1 ≤ L := by linarith
  have hLpos : 0 < L := by linarith
  have hLn : L ≤ (n : ℝ) := (le_self_pow₀ hL1 (by decide : 100 ≠ 0)).trans h.hn
  have hn : 96 ≤ (n : ℝ) := by linarith
  have hnpos : 0 < (n : ℝ) := by linarith
  have hkpos : 0 < (k : ℝ) := (pow_pos hLpos 40).trans_le hband.hk
  have hppos : 0 < p := (mul_pos_iff_of_pos_right hnpos).mp (by
    rw [hband.hp]
    exact hkpos)
  have hp4 : p ≤ 1/4 := by
    have hpow : 4 ≤ L^20 := (show (4 : ℝ) ≤ L by linarith).trans
      (le_self_pow₀ hL1 (by decide : 20 ≠ 0))
    have hm := mul_le_mul_of_nonneg_left hpow hppos.le
    linarith [hband.hpL]
  have hU : (U : ℝ) ≤ n/32 := by
    have hpow : 32 ≤ L^28 := (show (32 : ℝ) ≤ L by linarith).trans
      (le_self_pow₀ hL1 (by decide : 28 ≠ 0))
    have hm := mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg U : (0 : ℝ) ≤ U)
    linarith [hth.hU]
  have hi : 2/L ≤ (1/32 : ℝ) := by
    apply (div_le_iff₀ hLpos).mpr
    linarith
  exact ⟨hLpos, hL1, hn, hppos, hp4, hU, hi⟩

/-- The exponentially small failures are strictly below the Harris allowance. -/
theorem cost_lt {n r k U : ℕ} {L z p : ℝ}
    (h : Regime n r L z) (hband : Band n k L p) (hth : Threshold n U L p) :
    Real.exp (-(k : ℝ)/100) + (r : ℝ)*((n : ℝ)+1)*3 *
        Real.exp (-(p*U)/(10000*L)) < Real.exp (-2*(p*U/L^3)) := by
  obtain ⟨hLpos, hL1, hn96, hppos, _, hU32, _⟩ := ranges h hband hth
  have hL := h.hL
  norm_num at hL
  have hnpos : 0 < (n : ℝ) := by linarith
  have hn1 : 1 ≤ (n : ℝ) := by linarith
  have hn7 : 7 ≤ (n : ℝ) := by linarith
  have hLn : L ≤ (n : ℝ) := (le_self_pow₀ hL1 (by decide : 100 ≠ 0)).trans h.hn
  have hr3 : (r : ℝ) ≤ (n : ℝ)^3 := by
    calc
      (r : ℝ) ≤ (n : ℝ)^2*L := h.hr
      _ ≤ (n : ℝ)^2*n := mul_le_mul_of_nonneg_left hLn (sq_nonneg _)
      _ = _ := by ring
  have hB0 : 0 ≤ p*(U : ℝ) := mul_nonneg hppos.le (Nat.cast_nonneg _)
  have hBk : p*(U : ℝ) ≤ (k : ℝ) := by
    calc
      p*(U : ℝ) ≤ p*n := mul_le_mul_of_nonneg_left (by linarith : (U : ℝ) ≤ n) hppos.le
      _ = _ := hband.hp
  have hrate : p*U/(10000*L) ≤ (k : ℝ)/100 := by
    calc
      p*U/(10000*L) ≤ p*U/100 :=
        div_le_div_of_nonneg_left hB0 (by norm_num) (by linarith)
      _ ≤ (k : ℝ)/100 := div_le_div_of_nonneg_right hBk (by norm_num)
  have hcoeff : 1 + (r : ℝ)*((n : ℝ)+1)*3 ≤ (n : ℝ)^5 := by
    calc
      1 + (r : ℝ)*((n : ℝ)+1)*3 ≤
          (n : ℝ)^4 + (n : ℝ)^3*(2*n)*3 := by
        apply add_le_add (one_le_pow₀ hn1)
        apply mul_le_mul_of_nonneg_right _ (by norm_num)
        exact mul_le_mul hr3 (by linarith) (by positivity) (by positivity)
      _ = 7*(n : ℝ)^4 := by ring
      _ ≤ (n : ℝ)*(n : ℝ)^4 := mul_le_mul_of_nonneg_right hn7 (by positivity)
      _ = _ := by ring
  have hexp : (n : ℝ)^5 = Real.exp (5*L) := by
    rw [← h.hlog]
    simpa only [Nat.cast_ofNat, Real.exp_log hnpos] using
      (Real.exp_nat_mul (Real.log (n : ℝ)) 5).symm
  have hL4 : (100000 : ℝ) < L^4 := by
    have hh := le_self_pow₀ hL1 (by decide : 4 ≠ 0)
    linarith
  have hlarge : 5*L < p*U/(20000*L) := by
    apply (lt_div_iff₀ (show 0 < 20000*L by positivity)).mpr
    calc
      5*L*(20000*L) = 100000*L^2 := by ring
      _ < L^4*L^2 := mul_lt_mul_of_pos_right hL4 (pow_pos hLpos 2)
      _ = L^6 := by ring
      _ ≤ p*U := hth.hu
  have hsmall : 2*(p*U/L^3) ≤ p*U/(20000*L) := by
    rw [← mul_div_assoc]
    apply (div_le_div_iff₀ (pow_pos hLpos 3) (show 0 < 20000*L by positivity)).mpr
    calc
      2*(p*U)*(20000*L) = 40000*(p*U*L) := by ring
      _ ≤ L^2*(p*U*L) := by
        apply mul_le_mul_of_nonneg_right _ (mul_nonneg hB0 hLpos.le)
        have hh := le_self_pow₀ hL1 (by decide : 2 ≠ 0)
        linarith
      _ = p*U*L^3 := by ring
  have hgap : 5*L - p*U/(10000*L) < -2*(p*U/L^3) := by
    have he : p*U/(10000*L) = 2*(p*U/(20000*L)) := by ring
    rw [he]
    linarith
  calc
    Real.exp (-(k : ℝ)/100) + (r : ℝ)*((n : ℝ)+1)*3 *
        Real.exp (-(p*U)/(10000*L)) ≤
        (1 + (r : ℝ)*((n : ℝ)+1)*3) * Real.exp (-(p*U)/(10000*L)) := by
      have he : Real.exp (-(k : ℝ)/100) ≤ Real.exp (-(p*U)/(10000*L)) := by
        apply Real.exp_le_exp.mpr
        simpa only [neg_div] using neg_le_neg hrate
      nlinarith
    _ ≤ Real.exp (5*L) * Real.exp (-(p*U)/(10000*L)) := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
      exact hcoeff.trans_eq hexp
    _ = Real.exp (5*L - p*U/(10000*L)) := by rw [← Real.exp_add]; congr 1; ring
    _ < Real.exp (-2*(p*U/L^3)) := Real.exp_lt_exp.mpr hgap

variable {V : Type} [Fintype V] [DecidableEq V]

theorem listSize_nonneg (A : Finset V → Prop) (X : Finset V) (z : ℝ)
    (U : ℕ) (b a t : V) : 0 ≤ listSize A X z U b a t := by
  unfold listSize
  split_ifs <;> positivity

theorem penalty_nonneg (A : Finset V → Prop) (X : Finset V) {z p : ℝ}
    (hz : 0 ≤ z) (hp : 0 ≤ p) (U : ℕ) (b a t : V) :
    0 ≤ penalty A X z p U b a t := by
  unfold penalty
  split_ifs <;> positivity

theorem request_mono (A : Finset V → Prop) (X : Finset V) (z : ℝ)
    (k U : ℕ) (b a t : V) {S T : Finset V} (hST : S ⊆ T) :
    Request A X z k U b a t S → Request A X z k U b a t T := by
  rintro ⟨hl, he, hs, R, hR, hrest⟩
  exact ⟨hl, he, hs, R, hR.trans hST, hrest⟩

theorem capture_request (A : Finset V → Prop) (X : Finset V) (z : ℝ)
    (k U : ℕ) (b a t : V) (R : Finset V) (hfit : Fits X b a t R)
    (hcap : Capture A X z b a t R) (hf : ¬Failure A X z k U b a t R)
    (hd : Disjoint R (link A z b a)) : Request A X z k U b a t R := by
  have he : (missing A X b).card ≤ U := by
    by_contra hn
    exact hf ⟨hcap, Or.inl (Nat.lt_of_not_ge hn)⟩
  have hs : Small A X U := by
    by_contra hn
    exact hf ⟨hcap, Or.inr (Or.inl hn)⟩
  have hw : rich A z a b ∨ k ≤ 100 * (R ∩ weakLabels A z a b).card := by
    by_cases hr : rich A z a b
    · exact Or.inl hr
    · apply Or.inr
      by_contra hn
      exact hf ⟨hcap, Or.inr (Or.inr ⟨hr, Nat.lt_of_not_ge hn⟩)⟩
  exact ⟨hcap.1, he, hs, R, Finset.Subset.refl _, hfit.2.1,
    hfit.2.2.1, hfit.1, hcap.2, hd, hw⟩

/-- Delete the listed labels, counting their union by their multiplicities. -/
theorem delete_labels {n r k U : ℕ} {L z p : ℝ}
    (h : Regime n r L z) (hband : Band n k L p) (hth : Threshold n U L p)
    (A : Fin r → Finset (Fin n) → Prop) (X : Finset (Fin n))
    (hx : (3/4-2/L)*(n : ℝ) ≤ X.card) (b a t : Fin n)
    (hlist : (∑ i, listSize (A i) X z U b a t) < (1-1/L)*(U : ℝ)) :
    ∃ W : Finset (Fin n), W ⊆ X ∧ a ∉ W ∧ b ∉ W ∧ t ∉ W ∧
      5*n ≤ 8*W.card ∧ ((X \ W).card : ℝ) ≤ (1-1/L)*U+3 ∧
      ∀ i, Live (A i) X z b a t → (missing (A i) X b).card ≤ U →
        Disjoint W (link (A i) z b a) := by
  obtain ⟨hLpos, _, hn96, _, _, hU32, hi⟩ := ranges h hband hth
  let labels : Fin r → Finset (Fin n) := fun i =>
    if Live (A i) X z b a t ∧ (missing (A i) X b).card ≤ U then link (A i) z b a else ∅
  let D := Finset.univ.biUnion labels
  let W := X \ (D ∪ {b,a,t})
  have hD : (D.card : ℝ) ≤ ∑ i, listSize (A i) X z U b a t := by
    have hc : D.card ≤ ∑ i, (labels i).card := Finset.card_biUnion_le
    have hr : (D.card : ℝ) ≤ ∑ i, ((labels i).card : ℝ) := by exact_mod_cast hc
    convert hr using 1
    apply Finset.sum_congr rfl
    intro i _
    simp only [labels, listSize]
    split_ifs <;> simp
  have hWX : W ⊆ X := Finset.sdiff_subset
  have ha : a ∉ W := by simp [W]
  have hb : b ∉ W := by simp [W]
  have ht : t ∉ W := by simp [W]
  have hspine : ({b,a,t} : Finset (Fin n)).card ≤ 3 := by
    have h₁ := Finset.card_insert_le b ({a,t} : Finset (Fin n))
    have h₂ := Finset.card_insert_le a ({t} : Finset (Fin n))
    simp only [Finset.card_singleton] at h₂
    omega
  have hdel : ((X \ W).card : ℝ) ≤ (D.card : ℝ)+3 := by
    have hsub : X \ W ⊆ D ∪ {b,a,t} := by
      intro v hv
      obtain ⟨hvX, hvW⟩ := Finset.mem_sdiff.mp hv
      by_contra hn
      exact hvW (Finset.mem_sdiff.mpr ⟨hvX, hn⟩)
    have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le D {b,a,t})
    have hc' : (X \ W).card ≤ D.card+3 := by omega
    exact_mod_cast hc'
  have hdel' : ((X \ W).card : ℝ) ≤ (1-1/L)*(U : ℝ)+3 := by linarith
  have hU' : (1-1/L)*(U : ℝ) ≤ U := by
    have hh := mul_nonneg (div_nonneg (by norm_num : (0 : ℝ) ≤ 1) hLpos.le)
      (Nat.cast_nonneg U : (0 : ℝ) ≤ U)
    nlinarith
  have hcard : ((X \ W).card : ℝ) + (W.card : ℝ) = X.card := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card hWX
  have hmul := mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  have hsize : 5*n ≤ 8*W.card := by
    have hr : (5 : ℝ)*n ≤ 8*(W.card : ℝ) := by nlinarith
    exact_mod_cast hr
  refine ⟨W, hWX, ha, hb, ht, hsize, hdel', ?_⟩
  intro i hl he
  apply Finset.disjoint_left.mpr
  intro v hvW hvlink
  have hvD : v ∈ D := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, by
    simpa [labels, hl, he] using hvlink⟩
  exact (Finset.mem_sdiff.mp hvW).2 (Finset.mem_union_left _ hvD)

end EvadeAux

/-- The six product-probability and slice estimates used by `evade`.
All parameters and the ambient vertex type have already been specialized. -/
structure EvadeEstimates {n r k U : ℕ} (L z p : ℝ)
    (A : Fin r → Finset (Fin n) → Prop) (X : Finset (Fin n)) (b a t : Fin n) : Prop where
  request_bound : ∀ i, prob (4*p) (Request (A i) X z k U b a t) ≤
    penalty (A i) X z p U b a t
  request_half : ∀ i, penalty (A i) X z p U b a t < p*U/L^3 →
    penalty (A i) X z p U b a t ≤ 1/2
  failure_bound : ∀ i (W : Finset (Fin n)), W ⊆ X → a ∉ W → b ∉ W →
    5*n ≤ 8*W.card → ((X \ W).card : ℝ) ≤ (1-1/L)*U+3 →
    ∀ {q : ℝ}, p ≤ q → q ≤ 2*p →
      prob q (fun Y => Failure (A i) X z k U b a t (Y ∩ W)) ≤
        3 * Real.exp (-(p*U)/(10000*L))
  harris_choice : ∀ (W : Finset (Fin n)), k ≤ W.card →
    ∀ (F : Fin r → Finset (Fin n) → Prop),
    (∀ i, ∀ ⦃s t⦄, s ⊆ t → F i s → F i t) →
    ∀ (G : Fin r → Finset (Fin n) → Prop) {q : ℝ}, 0 ≤ q → q ≤ 1 →
    (∀ i, prob q (F i) ≤ 1/2) →
    prob q (fun S => (S ∩ W).card < k) + (∑ i, sliceProb W k (G i)) <
      Real.exp (-2 * ∑ i, prob q (F i)) →
    ∃ S, S ⊆ W ∧ S.card = k ∧ ∀ i, ¬F i S ∧ ¬G i S
  slice_tilt : ∀ (W : Finset (Fin n)), 0 < k → k < W.card →
    ∀ (F : Finset (Fin n) → Prop),
      sliceProb W k F ≤ ((W.card : ℝ)+1) *
        prob ((k : ℝ)/W.card) (fun S => F (S ∩ W))
  lower_tail : ∀ (W : Finset (Fin n)) {q d : ℝ}, 0 ≤ q → q ≤ 1 → 0 ≤ d → d ≤ 1 →
    prob q (fun S => ((S ∩ W).card : ℝ) < (1-d)*q*W.card) ≤
      Real.exp (-(d^2)*q*W.card/2)

/-- Single-layer per-spine evasion: a cover must pay in listed labels or penalties. -/
theorem evade {n r k U : ℕ} {L z p : ℝ}
    (h : Regime n r L z) (hband : Band n k L p) (hth : Threshold n U L p)
    (A : Fin r → Finset (Fin n) → Prop) (X : Finset (Fin n))
    (hx : (3/4-2/L)*(n : ℝ) ≤ X.card) (b a t : Fin n) (hv : Valid X b a t)
    (hcover : ∀ R, Fits X b a t R → R.card = k → ∃ i, Capture (A i) X z b a t R)
    (est : EvadeEstimates (k := k) (U := U) L z p A X b a t) :
    (1-1/L)*(U : ℝ) ≤ (∑ i, listSize (A i) X z U b a t) +
      (L^3/p) * ∑ i, penalty (A i) X z p U b a t := by
  have _ := hv
  obtain ⟨hLpos, _, hn96, hppos, hp4, _, _⟩ := EvadeAux.ranges h hband hth
  have hzpos : 0 < z := by rw [h.hz]; positivity
  have hpen0 (i : Fin r) : 0 ≤ penalty (A i) X z p U b a t :=
    EvadeAux.penalty_nonneg _ _ hzpos.le hppos.le _ _ _ _
  have hlist0 : 0 ≤ ∑ i, listSize (A i) X z U b a t :=
    Finset.sum_nonneg (fun i _ => EvadeAux.listSize_nonneg _ _ _ _ _ _ _)
  have hsum0 : 0 ≤ ∑ i, penalty (A i) X z p U b a t :=
    Finset.sum_nonneg (fun i _ => hpen0 i)
  have hcoef : 0 < L^3/p := div_pos (pow_pos hLpos 3) hppos
  have hU' : (1-1/L)*(U : ℝ) ≤ U := by
    have hh := mul_nonneg (div_nonneg (by norm_num : (0 : ℝ) ≤ 1) hLpos.le)
      (Nat.cast_nonneg U : (0 : ℝ) ≤ U)
    nlinarith
  by_contra hn
  have hlt := lt_of_not_ge hn
  have hlist : (∑ i, listSize (A i) X z U b a t) < (1-1/L)*(U : ℝ) := by
    have hh := mul_nonneg hcoef.le hsum0
    linarith
  have hpen : (∑ i, penalty (A i) X z p U b a t) < p*U/L^3 := by
    have hh : (∑ i, penalty (A i) X z p U b a t) * (L^3/p) < (U : ℝ) := by
      nlinarith
    have hc := (lt_div_iff₀ hcoef).mpr hh
    simpa only [div_div_eq_mul_div, mul_comm (U : ℝ) p] using hc
  obtain ⟨W, hWX, ha, hb, ht, hsize, hdel, hdisj⟩ :=
    EvadeAux.delete_labels h hband hth A X hx b a t hlist
  have hWn : (W.card : ℝ) ≤ n := by
    exact_mod_cast (show W.card ≤ n by simpa using Finset.card_le_univ W)
  have hsizeR : (5 : ℝ)*n ≤ 8*(W.card : ℝ) := by exact_mod_cast hsize
  have hWpos : 0 < (W.card : ℝ) := by linarith
  have hnW : (n : ℝ) ≤ 2*(W.card : ℝ) := by linarith
  have hkposR : 0 < (k : ℝ) := (pow_pos hLpos 40).trans_le hband.hk
  have hkpos : 0 < k := by exact_mod_cast hkposR
  have hkW : k < W.card := by
    have hm := mul_le_mul_of_nonneg_right hp4 (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    have hr : (k : ℝ) < W.card := by nlinarith [hband.hp]
    exact_mod_cast hr
  have hqlo : p ≤ (k : ℝ)/W.card := by
    apply (le_div_iff₀ hWpos).mpr
    calc
      p*(W.card : ℝ) ≤ p*n := mul_le_mul_of_nonneg_left hWn hppos.le
      _ = _ := hband.hp
  have hqhi : (k : ℝ)/W.card ≤ 2*p := by
    apply (div_le_iff₀ hWpos).mpr
    have hm := mul_le_mul_of_nonneg_left hnW hppos.le
    nlinarith [hband.hp]
  have h4p0 : 0 ≤ 4*p := by positivity
  have h4p1 : 4*p ≤ 1 := by linarith
  have hhalf (i : Fin r) : prob (4*p) (Request (A i) X z k U b a t) ≤ 1/2 := by
    apply (est.request_bound i).trans
    apply est.request_half i
    exact (Finset.single_le_sum (fun j _ => hpen0 j) (Finset.mem_univ i)).trans_lt hpen
  have hrequests : (∑ i, prob (4*p) (Request (A i) X z k U b a t)) ≤
      ∑ i, penalty (A i) X z p U b a t :=
    Finset.sum_le_sum (fun i _ => est.request_bound i)
  have hmean : (k : ℝ) ≤ (1-(1/2 : ℝ))*(4*p)*W.card := by
    have hm := mul_le_mul_of_nonneg_left hnW hppos.le
    nlinarith [hband.hp]
  have htail : prob (4*p) (fun S => (S ∩ W).card < k) ≤ Real.exp (-(k : ℝ)/100) := by
    calc
      prob (4*p) (fun S => (S ∩ W).card < k) ≤
          prob (4*p) (fun S => ((S ∩ W).card : ℝ) < (1-(1/2 : ℝ))*(4*p)*W.card) := by
        apply ChoiceAux.prob_mono h4p0 h4p1
        intro S hS
        have hr : ((S ∩ W).card : ℝ) < k := by exact_mod_cast hS
        exact hr.trans_le hmean
      _ ≤ Real.exp (-((1/2 : ℝ)^2)*(4*p)*W.card/2) :=
        est.lower_tail W h4p0 h4p1 (by norm_num) (by norm_num)
      _ ≤ Real.exp (-(k : ℝ)/100) := by
        apply Real.exp_le_exp.mpr
        nlinarith
  have hslice (i : Fin r) : sliceProb W k (Failure (A i) X z k U b a t) ≤
      ((n : ℝ)+1)*3*Real.exp (-(p*U)/(10000*L)) := by
    calc
      sliceProb W k (Failure (A i) X z k U b a t) ≤
          ((W.card : ℝ)+1) * prob ((k : ℝ)/W.card)
            (fun S => Failure (A i) X z k U b a t (S ∩ W)) :=
        est.slice_tilt W hkpos hkW _
      _ ≤ ((W.card : ℝ)+1) * (3*Real.exp (-(p*U)/(10000*L))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact est.failure_bound i W hWX ha hb hsize hdel hqlo hqhi
      _ ≤ ((n : ℝ)+1) * (3*Real.exp (-(p*U)/(10000*L))) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by ring
  have hslices : (∑ i, sliceProb W k (Failure (A i) X z k U b a t)) ≤
      (r : ℝ)*((n : ℝ)+1)*3*Real.exp (-(p*U)/(10000*L)) := by
    calc
      _ ≤ ∑ _i : Fin r, ((n : ℝ)+1)*3*Real.exp (-(p*U)/(10000*L)) :=
        Finset.sum_le_sum (fun i _ => hslice i)
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
  have hcost : prob (4*p) (fun S => (S ∩ W).card < k) +
      (∑ i, sliceProb W k (Failure (A i) X z k U b a t)) <
        Real.exp (-2 * ∑ i, prob (4*p) (Request (A i) X z k U b a t)) := by
    calc
      _ ≤ Real.exp (-(k : ℝ)/100) +
          (r : ℝ)*((n : ℝ)+1)*3*Real.exp (-(p*U)/(10000*L)) := add_le_add htail hslices
      _ < Real.exp (-2*(p*U/L^3)) := EvadeAux.cost_lt h hband hth
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        linarith
  obtain ⟨S, hSW, hSk, havoid⟩ := est.harris_choice W hkW.le
    (fun i => Request (A i) X z k U b a t)
    (fun i _ _ hST => EvadeAux.request_mono (A i) X z k U b a t hST)
    (fun i => Failure (A i) X z k U b a t) h4p0 h4p1 hhalf hcost
  have hfit : Fits X b a t S :=
    ⟨hSW.trans hWX, fun hs => ha (hSW hs), fun hs => hb (hSW hs), fun hs => ht (hSW hs)⟩
  obtain ⟨i, hcap⟩ := hcover S hfit hSk
  have he : (missing (A i) X b).card ≤ U := by
    by_contra hn
    exact (havoid i).2 ⟨hcap, Or.inl (Nat.lt_of_not_ge hn)⟩
  have hd : Disjoint S (link (A i) z b a) := (hdisj i hcap.1 he).mono_left hSW
  exact (havoid i).1 (EvadeAux.capture_request (A i) X z k U b a t S hfit hcap (havoid i).2 hd)

end
end Lemmata.SpanningTreeXcLowerBound.Sharp
