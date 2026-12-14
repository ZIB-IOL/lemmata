module

public import Lemmata.SpanningTreeXcLowerBound.Sharp.Densities
public import Lemmata.SpanningTreeXcLowerBound.Cap.Bias
public import Lemmata.SpanningTreeXcLowerBound.Proof.Matching

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound.Sharp
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Probability of a family on the uniform `k`-element slice of `W`. -/
def sliceProb (W : Finset V) (k : ℕ) (F : Finset V → Prop) : ℝ :=
  (((W.powersetCard k).filter F).card : ℝ) / (W.card.choose k : ℝ)

namespace ChoiceAux
open Finset

omit [DecidableEq V] in
lemma prob_nonneg {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (F : Finset V → Prop) :
    0 ≤ prob p F := by
  apply sum_nonneg
  intro S _
  split_ifs <;> first | exact Cap.bias_nonneg hp hp1 S | exact le_rfl

omit [DecidableEq V] in
lemma prob_mono {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    {F G : Finset V → Prop} (h : ∀ S, F S → G S) : prob p F ≤ prob p G := by
  apply sum_le_sum
  intro S _
  by_cases hF : F S
  · simp [hF, h S hF]
  · simp only [hF, ite_false]
    split_ifs <;> first | exact Cap.bias_nonneg hp hp1 S | exact le_rfl

omit [DecidableEq V] in
lemma prob_true (p : ℝ) : prob (V := V) p (fun _ => True) = 1 := by
  simp [prob, Cap.bias_sum]

omit [DecidableEq V] in
lemma prob_split (p : ℝ) (D I : Finset V → Prop) :
    prob p (fun S => D S ∧ ¬I S) = prob p D - prob p (fun S => D S ∧ I S) := by
  unfold prob
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro S _
  by_cases hD : D S <;> by_cases hI : I S <;> simp [hD, hI]

lemma exp_neg_two_le {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (-2 * x) ≤ 1 - x := by
  have hpos : 0 < 1 - x := by linarith
  have hi : (1 - x)⁻¹ ≤ 1 + 2 * x := by
    apply (inv_le_iff_one_le_mul₀ hpos).mpr
    nlinarith [mul_nonneg hx (show 0 ≤ 1 - 2 * x by linarith)]
  have hl : -2 * x ≤ Real.log (1 - x) := by
    linarith [Real.one_sub_inv_le_log_of_pos hpos]
  simpa only [Real.exp_log hpos] using Real.exp_le_exp.mpr hl

omit [DecidableEq V] in
lemma harris_avoid {r : ℕ} (F : Fin r → Finset V → Prop)
    (hF : ∀ i, ∀ ⦃s t⦄, s ⊆ t → F i s → F i t)
    {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hhalf : ∀ i, prob p (F i) ≤ 1 / 2) :
    Real.exp (-2 * ∑ i, prob p (F i)) ≤ prob p (fun S => ∀ i, ¬F i S) := by
  have hind (a : Finset (Fin r)) :
      (∏ i ∈ a, (1 - prob p (F i))) ≤ prob p (fun S => ∀ i ∈ a, ¬F i S) := by
    induction a using Finset.induction_on with
    | empty => simp [prob_true]
    | @insert i a hi ih =>
      let D : Finset V → Prop := fun S => ∀ j ∈ a, ¬F j S
      have hd : ∀ ⦃s t⦄, s ⊆ t → D t → D s := by
        intro s t hst h j hj hf
        exact h j hj (hF j hst hf)
      have hh : prob p (fun S => D S ∧ F i S) ≤ prob p D * prob p (F i) := by
        convert Cap.biased_harris hp hp1 D (F i) hd (hF i) using 1
        · unfold prob
          apply sum_congr rfl
          intro S _
          by_cases hD : D S <;> by_cases hI : F i S <;> simp [hD, hI]
        · unfold prob
          congr 1
      have hs := prob_split p D (F i)
      have he : (fun S => ∀ j ∈ insert i a, ¬F j S) = (fun S => D S ∧ ¬F i S) := by
        funext S
        simp only [D, mem_insert, forall_eq_or_imp, and_comm]
      rw [prod_insert hi, he]
      have hmul := mul_le_mul_of_nonneg_right ih (show 0 ≤ 1 - prob p (F i) by
        linarith [hhalf i])
      change (∏ j ∈ a, (1 - prob p (F j))) * (1 - prob p (F i)) ≤
        prob p D * (1 - prob p (F i)) at hmul
      nlinarith
  calc
    Real.exp (-2 * ∑ i, prob p (F i)) = ∏ i, Real.exp (-2 * prob p (F i)) := by
      rw [mul_sum, Real.exp_sum]
    _ ≤ ∏ i, (1 - prob p (F i)) := by
      apply prod_le_prod₀
      · intro i _; exact (Real.exp_pos _).le
      · intro i _; exact exp_neg_two_le (prob_nonneg hp hp1 _) (hhalf i)
    _ ≤ prob p (fun S => ∀ i, ¬F i S) := by simpa using hind univ

/-- The atom of the product distribution whose coordinates are exactly `W`. -/
def atom (W : Finset V) (p : ℝ) (S : Finset V) : ℝ :=
  p ^ S.card * (1 - p) ^ (W.card - S.card)

omit [Fintype V] [DecidableEq V] in
lemma atom_nonneg (W : Finset V) {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (S : Finset V) : 0 ≤ atom W p S := by
  unfold atom
  positivity

omit [Fintype V] [DecidableEq V] in
lemma atom_sum (W : Finset V) (p : ℝ) : ∑ S ∈ W.powerset, atom W p S = 1 := by
  unfold atom
  rw [sum_pow_mul_eq_add_pow]
  simp

lemma sum_split (W : Finset V) (f : Finset V → ℝ) :
    (∑ S, f S) = ∑ S ∈ W.powerset, ∑ T ∈ Wᶜ.powerset, f (S ∪ T) := by
  rw [← sum_product']
  symm
  apply sum_bij (fun P _ => P.1 ∪ P.2)
  · intro P _; exact mem_univ _
  · intro P hP Q hQ he
    obtain ⟨hP1, hP2⟩ := mem_product.mp hP
    obtain ⟨hQ1, hQ2⟩ := mem_product.mp hQ
    simp only [mem_powerset] at hP1 hP2 hQ1 hQ2
    apply Prod.ext <;> ext x
    all_goals
      have hh := Finset.ext_iff.mp he x
      simp only [mem_union] at hh
      have p1 := @hP1 x
      have p2 := @hP2 x
      have q1 := @hQ1 x
      have q2 := @hQ2 x
      simp only [mem_compl] at p2 q2
      tauto
  · intro S _
    refine ⟨(S ∩ W, S ∩ Wᶜ), ?_, ?_⟩
    · simp only [mem_product, mem_powerset]
      exact ⟨inter_subset_right, inter_subset_right⟩
    · ext x; simp only [mem_union, mem_inter, mem_compl]; tauto
  · intro P _; rfl

lemma atom_split (W : Finset V) (p : ℝ) {S T : Finset V}
    (hS : S ⊆ W) (hT : T ⊆ Wᶜ) :
    Cap.bias p (S ∪ T) = atom W p S * atom Wᶜ p T := by
  have hd : Disjoint S T := by
    apply disjoint_left.mpr
    intro x hx hx'
    exact (mem_compl.mp (hT hx')) (hS hx)
  have hcard : Fintype.card V - (S.card + T.card) =
      (W.card - S.card) + (Wᶜ.card - T.card) := by
    have hs := card_le_card hS
    have ht := card_le_card hT
    have hw := card_le_univ W
    rw [card_compl] at ht ⊢
    omega
  simp only [Cap.bias, atom, card_union_of_disjoint hd, hcard, pow_add]
  ring

/-- Marginalizing outside `W` leaves exactly the product law on `W`. -/
lemma prob_inter (W : Finset V) (p : ℝ) (F : Finset V → Prop) :
    prob p (fun S => F (S ∩ W)) =
      ∑ S ∈ W.powerset, if F S then atom W p S else 0 := by
  unfold prob
  rw [sum_split W]
  apply sum_congr rfl
  intro S hS
  have hs := mem_powerset.mp hS
  calc
    (∑ T ∈ Wᶜ.powerset, if F ((S ∪ T) ∩ W) then Cap.bias p (S ∪ T) else 0) =
        ∑ T ∈ Wᶜ.powerset, (if F S then atom W p S else 0) * atom Wᶜ p T := by
      apply sum_congr rfl
      intro T hT
      have ht := mem_powerset.mp hT
      have he : (S ∪ T) ∩ W = S := by
        ext x
        have hs' := @hs x
        have ht' := @ht x
        simp only [mem_compl] at ht'
        simp only [mem_inter, mem_union]
        tauto
      rw [he, atom_split W p hs ht]
      split_ifs <;> simp
    _ = _ := by rw [← mul_sum, atom_sum, mul_one]

omit [Fintype V] [DecidableEq V] in
lemma slice_nonneg (W : Finset V) (k : ℕ) (F : Finset V → Prop) :
    0 ≤ sliceProb W k F := by
  unfold sliceProb
  positivity

omit [Fintype V] [DecidableEq V] in
lemma slice_mono (W : Finset V) (k : ℕ) {F G : Finset V → Prop}
    (h : ∀ S, F S → G S) : sliceProb W k F ≤ sliceProb W k G := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast card_le_card (show (W.powersetCard k).filter F ⊆
      (W.powersetCard k).filter G from fun S hS =>
    mem_filter.mpr ⟨(mem_filter.mp hS).1, h S (mem_filter.mp hS).2⟩)

omit [Fintype V] [DecidableEq V] in
lemma slice_eq_zero (W : Finset V) (k : ℕ) (F : Finset V → Prop)
    (h : ∀ S ∈ W.powersetCard k, ¬F S) : sliceProb W k F = 0 := by
  unfold sliceProb
  rw [filter_eq_empty_iff.mpr h]
  simp

omit [Fintype V] in
/-- Double counting incidences between two slices. For a decreasing family,
its density can only decrease when the slice size increases. -/
lemma slice_antitone (W : Finset V) {k j : ℕ} (hkj : k ≤ j) (hj : j ≤ W.card)
    (D : Finset V → Prop) (hd : ∀ ⦃S T⦄, S ⊆ T → D T → D S) :
    sliceProb W j D ≤ sliceProb W k D := by
  let A := (W.powersetCard j).filter D
  let B := (W.powersetCard k).filter D
  have hc : A.card * j.choose k ≤ B.card * (W.card - k).choose (j - k) := by
    apply card_mul_le_card_mul (fun S T : Finset V => T ⊆ S)
    · intro S hS
      obtain ⟨hS, hD⟩ := mem_filter.mp hS
      obtain ⟨hsW, hsj⟩ := mem_powersetCard.mp hS
      have he : bipartiteAbove (fun S T : Finset V => T ⊆ S) B S = S.powersetCard k := by
        ext T
        simp only [mem_bipartiteAbove, B, mem_filter, mem_powersetCard]
        constructor
        · rintro ⟨⟨⟨_, htk⟩, _⟩, hts⟩; exact ⟨hts, htk⟩
        · rintro ⟨hts, htk⟩; exact ⟨⟨⟨hts.trans hsW, htk⟩, hd hts hD⟩, hts⟩
      rw [he, card_powersetCard, hsj]
    · intro T hT
      obtain ⟨hT, _⟩ := mem_filter.mp hT
      obtain ⟨htW, htk⟩ := mem_powersetCard.mp hT
      calc
        (bipartiteBelow (fun S T : Finset V => T ⊆ S) A T).card ≤
            ((W.powersetCard j).filter (T ⊆ ·)).card := by
          apply card_le_card
          intro S hS
          obtain ⟨hS, hts⟩ := (mem_bipartiteBelow _).mp hS
          exact mem_filter.mpr ⟨(mem_filter.mp hS).1, hts⟩
        _ = _ := by rw [card_filter_powersetCard_subset T W j htW (by omega), htk]
  have hc' : (A.card : ℝ) * (j.choose k : ℝ) ≤
      (B.card : ℝ) * ((W.card - k).choose (j - k) : ℝ) := by exact_mod_cast hc
  have hid : (W.card.choose j : ℝ) * (j.choose k : ℝ) =
      (W.card.choose k : ℝ) * ((W.card - k).choose (j - k) : ℝ) := by
    exact_mod_cast (Nat.choose_mul (n := W.card) hkj)
  have hjpos : (0 : ℝ) < W.card.choose j := by exact_mod_cast Nat.choose_pos hj
  have hkpos : (0 : ℝ) < W.card.choose k := by exact_mod_cast Nat.choose_pos (hkj.trans hj)
  have hkjpos : (0 : ℝ) < j.choose k := by exact_mod_cast Nat.choose_pos hkj
  apply (div_le_div_iff₀ hjpos hkpos).mpr
  apply le_of_mul_le_mul_right _ hkjpos
  change (A.card : ℝ) * (W.card.choose k : ℝ) * (j.choose k : ℝ) ≤
    (B.card : ℝ) * (W.card.choose j : ℝ) * (j.choose k : ℝ)
  calc
    _ = ((A.card : ℝ) * (j.choose k : ℝ)) * (W.card.choose k : ℝ) := by ring
    _ ≤ ((B.card : ℝ) * ((W.card - k).choose (j - k) : ℝ)) *
        (W.card.choose k : ℝ) := mul_le_mul_of_nonneg_right hc' hkpos.le
    _ = _ := by rw [mul_assoc, mul_comm ((W.card - k).choose (j - k) : ℝ), ← hid]; ring

/-- The binomial mass at one cardinality. -/
def layerWeight (m : ℕ) (p : ℝ) (j : ℕ) : ℝ :=
  (m.choose j : ℝ) * p ^ j * (1 - p) ^ (m - j)

lemma layerWeight_nonneg (m : ℕ) {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (j : ℕ) :
    0 ≤ layerWeight m p j := by
  unfold layerWeight
  positivity

lemma layerWeight_sum (m : ℕ) (p : ℝ) :
    ∑ j ∈ range (m + 1), layerWeight m p j = 1 := by
  simpa [layerWeight, mul_comm, mul_left_comm, mul_assoc] using (add_pow p (1 - p) m).symm

omit [Fintype V] [DecidableEq V] in
lemma sum_layer (W : Finset V) (p : ℝ) (F : Finset V → Prop) (j : ℕ) :
    (∑ S ∈ W.powersetCard j, if F S then atom W p S else 0) =
      (((W.powersetCard j).filter F).card : ℝ) * (p ^ j * (1 - p) ^ (W.card - j)) := by
  calc
    _ = ∑ _S ∈ (W.powersetCard j).filter F, p ^ j * (1 - p) ^ (W.card - j) := by
      rw [sum_filter]
      apply sum_congr rfl
      intro S hS
      have hsj := (mem_powersetCard.mp hS).2
      by_cases hF : F S <;> simp [hF, atom, hsj]
    _ = _ := by simp

lemma prob_inter_layers (W : Finset V) (p : ℝ) (F : Finset V → Prop) :
    prob p (fun S => F (S ∩ W)) =
      ∑ j ∈ range (W.card + 1), layerWeight W.card p j * sliceProb W j F := by
  rw [prob_inter, sum_powerset]
  apply sum_congr rfl
  intro j hj
  rw [sum_layer]
  have hjm : j ≤ W.card := by simpa using mem_range.mp hj
  have hden : (W.card.choose j : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hjm).ne'
  unfold layerWeight sliceProb
  field_simp

omit [Fintype V] in
lemma slice_large (W : Finset V) {k j : ℕ} (hj : j ≤ W.card)
    (D : Finset V → Prop) (hd : ∀ ⦃S T⦄, S ⊆ T → D T → D S) :
    sliceProb W j (fun S => D S ∧ k ≤ S.card) ≤ sliceProb W k D := by
  by_cases hkj : k ≤ j
  · exact (slice_mono W j (fun _ h => h.1)).trans (slice_antitone W hkj hj D hd)
  · rw [slice_eq_zero W j _ (by
      intro S hS hD
      exact hkj ((mem_powersetCard.mp hS).2 ▸ hD.2))]
    exact slice_nonneg W k D

/-- Product measure transfers to a uniform slice after charging the lower tail.
The incidence count in `slice_antitone` is the uniform-subset splitting argument. -/
lemma downward_transfer (W : Finset V) (k : ℕ) (D : Finset V → Prop)
    (hd : ∀ ⦃S T⦄, S ⊆ T → D T → D S) {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    prob p D ≤ prob p (fun S => (S ∩ W).card < k) + sliceProb W k D := by
  have hlarge : prob p (fun S => D (S ∩ W) ∧ k ≤ (S ∩ W).card) ≤ sliceProb W k D := by
    rw [prob_inter_layers W p (fun S => D S ∧ k ≤ S.card)]
    calc
      _ ≤ ∑ j ∈ range (W.card + 1), layerWeight W.card p j * sliceProb W k D := by
        apply sum_le_sum
        intro j hj
        exact mul_le_mul_of_nonneg_left (slice_large W (by simpa using mem_range.mp hj) D hd)
          (layerWeight_nonneg _ hp hp1 _)
      _ = _ := by rw [← sum_mul, layerWeight_sum, one_mul]
  calc
    prob p D ≤ prob p (fun S => D (S ∩ W)) := prob_mono hp hp1 (fun _ h => hd inter_subset_left h)
    _ ≤ prob p (fun S => (S ∩ W).card < k) +
        prob p (fun S => D (S ∩ W) ∧ k ≤ (S ∩ W).card) := by
      unfold prob
      rw [← sum_add_distrib]
      apply sum_le_sum
      intro S _
      have hb := Cap.bias_nonneg hp hp1 S
      by_cases hD : D (S ∩ W)
      all_goals
        by_cases hcard : (S ∩ W).card < k
        · simp [hD, hcard, Nat.not_le.mpr hcard, hb]
        · simp [hD, hcard, Nat.le_of_not_gt hcard]
    _ ≤ _ := add_le_add le_rfl hlarge

omit [Fintype V] in
lemma slice_cover {r : ℕ} (W : Finset V) (k : ℕ) (hk : k ≤ W.card) (D : Finset V → Prop)
    (G : Fin r → Finset V → Prop)
    (h : ∀ S ∈ W.powersetCard k, D S → ∃ i, G i S) :
    sliceProb W k D ≤ ∑ i, sliceProb W k (G i) := by
  have hc : ((W.powersetCard k).filter D).card ≤
      ∑ i, ((W.powersetCard k).filter (G i)).card := by
    apply le_trans _ (card_biUnion_le (s := (univ : Finset (Fin r)))
      (t := fun i => (W.powersetCard k).filter (G i)))
    apply card_le_card
    intro S hS
    obtain ⟨hS, hD⟩ := mem_filter.mp hS
    obtain ⟨i, hi⟩ := h S hS hD
    exact mem_biUnion.mpr ⟨i, mem_univ _, mem_filter.mpr ⟨hS, hi⟩⟩
  unfold sliceProb
  rw [← sum_div]
  apply div_le_div_of_nonneg_right _ (le_of_lt (by exact_mod_cast Nat.choose_pos hk))
  exact_mod_cast hc

/-- At its mean, a binomial atom has mass at least `1 / (m + 1)`. -/
lemma layer_mode (m k : ℕ) (hk : 0 < k) (hk1 : k < m) :
    1 ≤ ((m : ℝ) + 1) * layerWeight m ((k : ℝ) / m) k := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hkm : (k : ℝ) < m := by exact_mod_cast hk1
  have hm0 : (m : ℝ) ≠ 0 := (hk0.trans hkm).ne'
  have hmk : (m : ℝ) - k ≠ 0 := (sub_pos.mpr hkm).ne'
  let p : ℝ := (k : ℝ) / m
  let x : ℝ := (k : ℝ) / ((m : ℝ) - k)
  have hx : 0 < x := div_pos hk0 (sub_pos.mpr hkm)
  have hp1 : p ≤ 1 := (div_le_one (hk0.trans hkm)).mpr hkm.le
  have hmean : x * m = (1 + x) * k := by
    dsimp [x]
    field_simp
    ring
  have hmode := tilted_mode_bound hx.le hmean
  have hid : (1 + x) * (1 - p) = 1 := by
    dsimp [x, p]
    field_simp [hm0, hmk]
    ring
  have hpx : p = x * (1 - p) := by
    dsimp [x, p]
    field_simp [hm0, hmk]
  have hpowers : p ^ k * (1 - p) ^ (m - k) = x ^ k * (1 - p) ^ m := by
    calc
      _ = (x * (1 - p)) ^ k * (1 - p) ^ (m - k) := by nth_rw 1 [hpx]
      _ = x ^ k * (1 - p) ^ (k + (m - k)) := by rw [mul_pow, pow_add]; ring
      _ = _ := by rw [show k + (m - k) = m by omega]
  have hmass : layerWeight m p k = (m.choose k : ℝ) * x ^ k * (1 - p) ^ m := by
    unfold layerWeight
    rw [mul_assoc, hpowers, ← mul_assoc]
  have hmul := mul_le_mul_of_nonneg_right hmode (pow_nonneg (sub_nonneg.mpr hp1) m)
  rw [← mul_pow, hid, one_pow] at hmul
  change 1 ≤ ((m : ℝ) + 1) * layerWeight m p k
  rw [hmass]
  nlinarith only [hmul]

end ChoiceAux

/-- Harris avoidance and a uniform-slice union bound produce a simultaneous choice. -/
theorem harris_choice {r k : ℕ} (W : Finset V) (hk : k ≤ W.card)
    (F : Fin r → Finset V → Prop)
    (hF : ∀ i, ∀ ⦃s t⦄, s ⊆ t → F i s → F i t)
    (G : Fin r → Finset V → Prop) {q : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (hhalf : ∀ i, prob q (F i) ≤ 1 / 2)
    (hcost : prob q (fun S => (S ∩ W).card < k) + (∑ i, sliceProb W k (G i)) <
      Real.exp (-2 * ∑ i, prob q (F i))) :
    ∃ S, S ⊆ W ∧ S.card = k ∧ ∀ i, ¬F i S ∧ ¬G i S := by
  by_contra hnone
  let D : Finset V → Prop := fun S => ∀ i, ¬F i S
  have hd : ∀ ⦃S T⦄, S ⊆ T → D T → D S := by
    intro S T hst h i hf
    exact h i (hF i hst hf)
  have hcover : sliceProb W k D ≤ ∑ i, sliceProb W k (G i) := by
    apply ChoiceAux.slice_cover W k hk D G
    intro S hS hD
    by_contra hG
    apply hnone
    obtain ⟨hsW, hsk⟩ := Finset.mem_powersetCard.mp hS
    refine ⟨S, hsW, hsk, fun i => ⟨hD i, ?_⟩⟩
    exact fun hi => hG ⟨i, hi⟩
  have hlow := ChoiceAux.harris_avoid F hF hq hq1 hhalf
  have hupp := ChoiceAux.downward_transfer W k D hd hq hq1
  have hbound := hlow.trans (hupp.trans (add_le_add le_rfl hcover))
  exact (not_le_of_gt hcost) hbound

/-- A uniform slice is dominated by the product measure at rate `k / |W|`,
with the binomial-mode factor `|W| + 1`. -/
theorem slice_tilt (W : Finset V) (k : ℕ) (hk : 0 < k) (hk1 : k < W.card)
    (F : Finset V → Prop) :
    sliceProb W k F ≤ ((W.card : ℝ) + 1) *
      prob ((k : ℝ) / W.card) (fun S => F (S ∩ W)) := by
  let p : ℝ := (k : ℝ) / W.card
  have hm : (0 : ℝ) < W.card := by exact_mod_cast (show 0 < W.card by omega)
  have hp : 0 ≤ p := div_nonneg (Nat.cast_nonneg _) hm.le
  have hp1 : p ≤ 1 := (div_le_one hm).mpr (by exact_mod_cast hk1.le)
  have hmode := ChoiceAux.layer_mode W.card k hk hk1
  have hs : 0 ≤ sliceProb W k F := ChoiceAux.slice_nonneg W k F
  have hlayer : ChoiceAux.layerWeight W.card p k * sliceProb W k F ≤
      prob p (fun S => F (S ∩ W)) := by
    rw [ChoiceAux.prob_inter_layers]
    apply Finset.single_le_sum (f := fun j => ChoiceAux.layerWeight W.card p j * sliceProb W j F) (a := k)
    · intro j _
      exact mul_nonneg (ChoiceAux.layerWeight_nonneg _ hp hp1 _) (ChoiceAux.slice_nonneg W j F)
    · exact Finset.mem_range.mpr (by omega)
  calc
    sliceProb W k F ≤ (((W.card : ℝ) + 1) * ChoiceAux.layerWeight W.card p k) * sliceProb W k F := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hmode hs
    _ = ((W.card : ℝ) + 1) * (ChoiceAux.layerWeight W.card p k * sliceProb W k F) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hlayer (by positivity)

end
end Lemmata.SpanningTreeXcLowerBound.Sharp
