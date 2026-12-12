module

public import Lemmata.SpanningTreeXcLowerBound.Sharp.Events
public import Lemmata.SpanningTreeXcLowerBound.Sharp.Concentration
public import Lemmata.SpanningTreeXcLowerBound.Sharp.PackedProbability

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound.Sharp
open scoped Classical
noncomputable section

private theorem probability_mono {V : Type} [Fintype V] {q : ℝ}
    (hq : 0 ≤ q) (hq1 : q ≤ 1) {F G : Finset V → Prop}
    (hFG : ∀ Y, F Y → G Y) : prob q F ≤ prob q G := by
  unfold prob
  apply Finset.sum_le_sum
  intro Y _
  by_cases hF : F Y
  · simp [hF, hFG Y hF]
  · simp only [hF, ite_false]
    split_ifs
    · exact Cap.bias_nonneg hq hq1 Y
    · exact le_rfl

private theorem probability_union_three {V : Type} [Fintype V] {q : ℝ}
    (hq : 0 ≤ q) (hq1 : q ≤ 1) (F G H : Finset V → Prop) :
    prob q (fun Y => F Y ∨ G Y ∨ H Y) ≤ prob q F + prob q G + prob q H := by
  unfold prob
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro Y _
  have h := Cap.bias_nonneg hq hq1 Y
  by_cases hF : F Y <;> by_cases hG : G Y <;> by_cases hH : H Y <;>
    simp [hF, hG, hH] <;> linarith

private theorem parameter_bounds {n r k U : ℕ} {L z p : ℝ}
    (h : Regime n r L z) (hband : Band n k L p) (hth : Threshold n U L p) :
    6 ≤ L ∧ 0 < p ∧ p ≤ 1/4 ∧ 6*L ≤ (U:ℝ) ∧ (U:ℝ) ≤ n := by
  have hL : (6:ℝ) ≤ L := (by norm_num : (6:ℝ) ≤ 10^20).trans h.hL
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have hp : 0 < p := by
    by_contra! hp
    have hpu := mul_nonpos_of_nonpos_of_nonneg hp (Nat.cast_nonneg U : (0:ℝ) ≤ U)
    have hpos : 0 < L^6 := pow_pos hL0 _
    linarith [hth.hu]
  have hpowers (j : ℕ) (hj : 1 ≤ j) : L ≤ L^j := by
    simpa using (pow_le_pow_right₀ hL1 hj)
  have hp4 : p ≤ 1/4 := by
    have hp20 := mul_le_mul_of_nonneg_left
      (show (4:ℝ) ≤ L^20 by linarith [hpowers 20 (by norm_num)]) hp.le
    linarith [hband.hpL]
  have h6 : 6*L ≤ L^6 := by
    calc
      6*L ≤ L^5*L := mul_le_mul_of_nonneg_right (hL.trans (hpowers 5 (by norm_num))) hL0.le
      _ = L^6 := by ring
  have hpU : p*(U:ℝ) ≤ U := mul_le_of_le_one_left (Nat.cast_nonneg U) (by linarith)
  have hUn : (U:ℝ) ≤ n := by
    calc
      (U:ℝ) ≤ (U:ℝ)*L^28 := le_mul_of_one_le_right (Nat.cast_nonneg U) (one_le_pow₀ hL1)
      _ ≤ n := hth.hU
  exact ⟨hL, hp, hp4, by linarith [hth.hu], hUn⟩

private theorem missing_on_ground {n U : ℕ} {L : ℝ}
    (A : Finset (Fin n) → Prop) (X W : Finset (Fin n)) (b : Fin n)
    (hL : 6 ≤ L) (hU : 6*L ≤ (U:ℝ))
    (hdel : ((X \ W).card:ℝ) ≤ (1-1/L)*U + 3)
    (hlarge : U < (missing A X b).card) :
    (U:ℝ)/(2*L) ≤ ((missing A X b ∩ W).card:ℝ) := by
  have hL0 : 0 < L := by linarith
  have hsub : missing A X b \ W ⊆ X \ W := by
    intro v hv
    obtain ⟨hv, hn⟩ := Finset.mem_sdiff.mp hv
    exact Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hv).1, hn⟩
  have hcard : ((missing A X b \ W).card:ℝ) ≤ (X \ W).card :=
    Nat.cast_le.mpr (Finset.card_le_card hsub)
  have hsum : ((missing A X b ∩ W).card:ℝ) + (missing A X b \ W).card =
      (missing A X b).card := by
    exact_mod_cast Finset.card_inter_add_card_sdiff (missing A X b) W
  have hlarge' : (U:ℝ) ≤ (missing A X b).card := Nat.cast_le.mpr hlarge.le
  apply (div_le_iff₀ (by positivity : (0:ℝ) < 2*L)).mpr
  have hdel' := mul_le_mul_of_nonneg_right hdel hL0.le
  have hsum' := mul_le_mul_of_nonneg_right (show (U:ℝ) ≤
      ((missing A X b ∩ W).card:ℝ) + (X \ W).card by linarith) hL0.le
  have hcancel : ((1-1/L)*(U:ℝ)+3)*L = (L-1)*U+3*L := by
    field_simp
  rw [hcancel] at hdel'
  nlinarith

private theorem weak_on_ground {n : ℕ}
    (A : Finset (Fin n) → Prop) (W : Finset (Fin n)) (z : ℝ) (a b : Fin n)
    (hsize : 5*n ≤ 8*W.card) (hnr : ¬rich A z a b) :
    n ≤ 8*(W ∩ weakLabels A z a b).card := by
  have hstrong : 2*(Finset.univ.filter (triple A z a b)).card < n := by
    simpa [rich] using hnr
  have htotal : (Finset.univ.filter (triple A z a b)).card +
      (weakLabels A z a b).card = n := by
    simpa [weakLabels] using
      (Finset.card_filter_add_card_filter_not (s := Finset.univ) (triple A z a b))
  have hsum := Finset.card_union_add_card_inter W (weakLabels A z a b)
  have hbound : (W ∪ weakLabels A z a b).card ≤ n := by
    simpa using Finset.card_le_univ (W ∪ weakLabels A z a b)
  omega

private theorem hubs_on_ground {V : Type} [DecidableEq V]
    {X W Y : Finset V} {a b : V} (ha : a ∈ X) (hb : b ∈ X) (hW : W ⊆ X) :
    WithHubs a b (Y ∩ W) ⊆ X := by
  intro v hv
  simp only [WithHubs, Finset.mem_insert] at hv
  rcases hv with rfl | rfl | hv
  · exact ha
  · exact hb
  · exact hW (Finset.mem_inter.mp hv).2

private theorem missing_failure_bound {n U : ℕ} {L z p q : ℝ}
    (A : Finset (Fin n) → Prop) (X W : Finset (Fin n)) (b a t : Fin n)
    (hv : Valid X b a t) (hW : W ⊆ X) (hL : 6 ≤ L) (hp : 0 < p)
    (hU : 6*L ≤ (U:ℝ)) (hq : p ≤ q) (hq1 : q ≤ 1/2)
    (hdel : ((X \ W).card:ℝ) ≤ (1-1/L)*U + 3) :
    prob q (fun Y => Capture A X z b a t (Y ∩ W) ∧ U < (missing A X b).card) ≤
      Real.exp (-(p*U)/(10000*L)) := by
  have hq0 : 0 ≤ q := hp.le.trans hq
  have hqle : q ≤ 1 := by linarith
  by_cases hlarge : U < (missing A X b).card
  · let M := missing A X b ∩ W
    have hM : (U:ℝ)/(2*L) ≤ (M.card:ℝ) := missing_on_ground A X W b hL hU hdel hlarge
    have hL0 : 0 < L := by linarith
    have hU0 : (0:ℝ) < U := by linarith
    have hM0 : (0:ℝ) < M.card := (div_pos hU0 (by positivity)).trans_le hM
    have hqpos : 0 < q := hp.trans_le hq
    have himp : ∀ Y, (Capture A X z b a t (Y ∩ W) ∧ U < (missing A X b).card) →
        ((Y ∩ M).card:ℝ) < (1-(1/2:ℝ))*q*M.card := by
      intro Y hY
      have hempty : Y ∩ M = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro v hvM
        obtain ⟨hvY, hvM, hvW⟩ := (by simpa [M] using hvM :
          v ∈ Y ∧ v ∈ missing A X b ∧ v ∈ W)
        have hnot := (Finset.mem_filter.mp hvM).2 (WithHubs a b (Y ∩ W)) hY.1.2
          (hubs_on_ground hv.2.1 hv.1 hW) (by simp [WithHubs])
        exact hnot (by simp [WithHubs, hvY, hvW])
      rw [hempty, Finset.card_empty, Nat.cast_zero]
      positivity
    calc
      _ ≤ prob q (fun Y => ((Y ∩ M).card:ℝ) < (1-(1/2:ℝ))*q*M.card) :=
        probability_mono hq0 hqle himp
      _ ≤ Real.exp (-((1/2:ℝ)^2)*q*M.card/2) :=
        lower_tail M hq0 hqle (by norm_num) (by norm_num)
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        have hmc : (U:ℝ) ≤ (M.card:ℝ)*(2*L) :=
          (div_le_iff₀ (by positivity : (0:ℝ) < 2*L)).mp hM
        have hquota := mul_le_mul hq hmc (Nat.cast_nonneg U : (0:ℝ) ≤ U) hq0
        have hnonneg : 0 ≤ q*(M.card:ℝ)*L := by positivity
        have hD : p*U/(10000*L) ≤ q*M.card/8 := by
          apply (div_le_iff₀ (by positivity : (0:ℝ) < 10000*L)).mpr
          nlinarith
        rw [neg_div]
        nlinarith only [hD]
  · simp only [prob, hlarge, and_false, ite_false, Finset.sum_const_zero]
    exact Real.exp_nonneg _

private theorem weak_failure_bound {n k U : ℕ} {L z p q : ℝ}
    (A : Finset (Fin n) → Prop) (W : Finset (Fin n)) (a b : Fin n)
    (hL : 6 ≤ L) (hp : 0 < p) (hq : p ≤ q) (hq1 : q ≤ 1/2)
    (hUn : (U:ℝ) ≤ n) (hband : p*n = (k:ℝ)) (hsize : 5*n ≤ 8*W.card) :
    prob q (fun Y => ¬rich A z a b ∧
      100*((Y ∩ W) ∩ weakLabels A z a b).card < k) ≤
      Real.exp (-(p*U)/(10000*L)) := by
  have hq0 : 0 ≤ q := hp.le.trans hq
  have hqle : q ≤ 1 := by linarith
  by_cases hnr : ¬rich A z a b
  · let M := W ∩ weakLabels A z a b
    have hM : (n:ℝ) ≤ 8*(M.card:ℝ) :=
      by exact_mod_cast weak_on_ground A W z a b hsize hnr
    have hmean : (k:ℝ)/8 ≤ q*M.card := by
      have hqn : p*(n:ℝ) ≤ q*(8*(M.card:ℝ)) :=
        mul_le_mul hq hM (Nat.cast_nonneg n) hq0
      rw [hband] at hqn
      linarith
    have himp : ∀ Y, (¬rich A z a b ∧
        100*((Y ∩ W) ∩ weakLabels A z a b).card < k) →
        ((Y ∩ M).card:ℝ) < (1-(1/2:ℝ))*q*M.card := by
      intro Y hY
      have hY' : 100*((Y ∩ M).card:ℝ) < k := by
        exact_mod_cast (show 100*(Y ∩ M).card < k by
          simpa only [M, Finset.inter_assoc] using hY.2)
      have hcount : (0:ℝ) ≤ (Y ∩ M).card := Nat.cast_nonneg _
      nlinarith
    calc
      _ ≤ prob q (fun Y => ((Y ∩ M).card:ℝ) < (1-(1/2:ℝ))*q*M.card) :=
        probability_mono hq0 hqle himp
      _ ≤ Real.exp (-((1/2:ℝ)^2)*q*M.card/2) :=
        lower_tail M hq0 hqle (by norm_num) (by norm_num)
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        have hbudget : p*(U:ℝ) ≤ k := by
          rw [← hband]
          exact mul_le_mul_of_nonneg_left hUn hp.le
        have hkl : (k:ℝ) ≤ (k:ℝ)*L :=
          le_mul_of_one_le_right (Nat.cast_nonneg k) (by linarith)
        have hD : p*U/(10000*L) ≤ (k:ℝ)/64 := by
          apply (div_le_iff₀ (by positivity : (0:ℝ) < 10000*L)).mpr
          nlinarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]
        rw [neg_div]
        nlinarith only [hD, hmean]
  · simp only [prob, hnr, false_and, ite_false, Finset.sum_const_zero]
    exact Real.exp_nonneg _

private theorem matching_of_not_small {n U : ℕ}
    (A : Finset (Fin n) → Prop) (X W : Finset (Fin n))
    (hdel : (X \ W).card ≤ 2*U) (hsmall : ¬Small A X U) :
    ∃ es : List (Fin n × Fin n), Packed W es ∧ U ≤ es.length ∧
      ∀ e ∈ es, e.1 ∈ W ∧ e.2 ∈ W ∧ e.2 ∈ forced A X e.1 := by
  let E := (W ×ˢ W).filter (fun e => e.2 ∈ forced A X e.1)
  have inside : ∀ e ∈ E, e.1 ∈ W ∧ e.2 ∈ W ∧ e.1 ≠ e.2 := by
    intro e he
    obtain ⟨heW, heF⟩ := Finset.mem_filter.mp he
    have heW' := Finset.mem_product.mp heW
    have hne := (Finset.mem_erase.mp (Finset.mem_filter.mp heF).1).1
    exact ⟨heW'.1, heW'.2, hne.symm⟩
  obtain ⟨es, C, hpacked, hE, _hCW, hC, hcover⟩ := matching_cover W E inside
  have hglobal : ∀ b ∈ X, ∀ a ∈ forced A X b,
      b ∈ C ∪ (X \ W) ∨ a ∈ C ∪ (X \ W) := by
    intro b hb a ha
    have haX : a ∈ X := (Finset.mem_erase.mp (Finset.mem_filter.mp ha).1).2
    by_cases hbW : b ∈ W
    · by_cases haW : a ∈ W
      · have he : (b,a) ∈ E := Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hbW,haW⟩,ha⟩
        rcases hcover (b,a) he with hbC | haC
        · exact Or.inl (Finset.mem_union_left _ hbC)
        · exact Or.inr (Finset.mem_union_left _ haC)
      · exact Or.inr (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨haX,haW⟩))
    · exact Or.inl (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hb,hbW⟩))
  have hlen : U ≤ es.length := by
    by_contra! hlen
    apply hsmall
    refine ⟨C ∪ (X \ W), ?_, hglobal⟩
    have hc := Finset.card_union_le C (X \ W)
    omega
  refine ⟨es, hpacked, hlen, ?_⟩
  intro e he
  obtain ⟨heW, heF⟩ := Finset.mem_filter.mp (hE e he)
  exact ⟨(Finset.mem_product.mp heW).1, (Finset.mem_product.mp heW).2, heF⟩

private theorem small_failure_bound {n U : ℕ} {L z p q : ℝ}
    (A : Finset (Fin n) → Prop) (X W : Finset (Fin n)) (b a t : Fin n)
    (hv : Valid X b a t) (hW : W ⊆ X) (ha : a ∉ W) (hb : b ∉ W)
    (hL : 6 ≤ L) (hp : 0 < p) (hU : 6*L ≤ (U:ℝ))
    (hq : p ≤ q) (hq1 : q ≤ 1/2)
    (hdel : ((X \ W).card:ℝ) ≤ (1-1/L)*U + 3) :
    prob q (fun Y => Capture A X z b a t (Y ∩ W) ∧ ¬Small A X U) ≤
      Real.exp (-(p*U)/(10000*L)) := by
  have hq0 : 0 ≤ q := hp.le.trans hq
  have hqle : q ≤ 1 := by linarith
  have hL0 : 0 < L := by linarith
  by_cases hsmall : Small A X U
  · simp only [prob, hsmall, not_true_eq_false, and_false, ite_false, Finset.sum_const_zero]
    exact Real.exp_nonneg _
  · have hdel₂ : (X \ W).card ≤ 2*U := by
      have hpos : 0 ≤ (1/L)*(U:ℝ) := by positivity
      have hd : ((X \ W).card:ℝ) ≤ 2*U := by nlinarith
      exact_mod_cast hd
    obtain ⟨es, hpacked, hlen, hedges⟩ := matching_of_not_small A X W hdel₂ hsmall
    have himp : ∀ Y, (Capture A X z b a t (Y ∩ W) ∧ ¬Small A X U) → Respects es Y := by
      intro Y hY e he heY
      obtain ⟨heW, hfW, hf⟩ := hedges e he
      have htail : e.1 ∈ WithHubs a b (Y ∩ W) := by simp [WithHubs, heY, heW]
      have hhead := (Finset.mem_filter.mp hf).2 (WithHubs a b (Y ∩ W)) hY.1.2
        (hubs_on_ground hv.2.1 hv.1 hW) htail
      simp only [WithHubs, Finset.mem_insert] at hhead
      rcases hhead with heq | heq | hfY
      · exact (ha (heq ▸ hfW)).elim
      · exact (hb (heq ▸ hfW)).elim
      · exact (Finset.mem_inter.mp hfY).1
    calc
      _ ≤ prob q (Respects es) := probability_mono hq0 hqle himp
      _ ≤ Real.exp (-(q/2)*es.length) := packed_respect_prob W es hpacked (hp.trans_le hq) hq1
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        have hquota : p*(U:ℝ) ≤ q*(es.length:ℝ) :=
          mul_le_mul hq (Nat.cast_le.mpr hlen) (Nat.cast_nonneg U) hq0
        have hnonneg : 0 ≤ q*(es.length:ℝ) := by positivity
        have hprod : q*(es.length:ℝ) ≤ q*(es.length:ℝ)*L :=
          le_mul_of_one_le_right hnonneg (by linarith)
        have hD : p*U/(10000*L) ≤ q*es.length/2 := by
          apply (div_le_iff₀ (by positivity : (0:ℝ) < 10000*L)).mpr
          nlinarith
        rw [neg_div]
        nlinarith only [hD]

/-- The three discarded capture events have exponentially small total probability. -/
theorem failure_bound {n r k U : ℕ} {L z p q : ℝ}
    (h : Regime n r L z) (hband : Band n k L p) (hth : Threshold n U L p)
    (A : Finset (Fin n) → Prop) (X W : Finset (Fin n)) (b a t : Fin n)
    (hv : Valid X b a t) (hW : W ⊆ X) (ha : a ∉ W) (hb : b ∉ W)
    (hsize : 5*n ≤ 8*W.card)
    (hdel : ((X \ W).card:ℝ) ≤ (1-1/L)*U + 3) (hq : p ≤ q) (hq' : q ≤ 2*p) :
    prob q (fun Y => Failure A X z k U b a t (Y ∩ W)) ≤
      3 * Real.exp (-(p*U)/(10000*L)) := by
  obtain ⟨hL, hp, hp4, hU, hUn⟩ := parameter_bounds h hband hth
  have hq0 : 0 ≤ q := hp.le.trans hq
  have hq1 : q ≤ 1/2 := by linarith
  have hqle : q ≤ 1 := by linarith
  let F₁ := fun Y => Capture A X z b a t (Y ∩ W) ∧ U < (missing A X b).card
  let F₂ := fun Y => Capture A X z b a t (Y ∩ W) ∧ ¬Small A X U
  let F₃ := fun Y => ¬rich A z a b ∧ 100*((Y ∩ W) ∩ weakLabels A z a b).card < k
  have h₁ : prob q F₁ ≤ Real.exp (-(p*U)/(10000*L)) :=
    missing_failure_bound A X W b a t hv hW hL hp hU hq hq1 hdel
  have h₂ : prob q F₂ ≤ Real.exp (-(p*U)/(10000*L)) :=
    small_failure_bound A X W b a t hv hW ha hb hL hp hU hq hq1 hdel
  have h₃ : prob q F₃ ≤ Real.exp (-(p*U)/(10000*L)) :=
    weak_failure_bound A W a b hL hp hq hq1 hUn hband.hp hsize
  have hcover : ∀ Y, Failure A X z k U b a t (Y ∩ W) → F₁ Y ∨ F₂ Y ∨ F₃ Y := by
    intro Y hY
    rcases hY with ⟨hc, hlarge | hsmall | hweak⟩
    · exact Or.inl ⟨hc,hlarge⟩
    · exact Or.inr (Or.inl ⟨hc,hsmall⟩)
    · exact Or.inr (Or.inr hweak)
  calc
    _ ≤ prob q (fun Y => F₁ Y ∨ F₂ Y ∨ F₃ Y) := probability_mono hq0 hqle hcover
    _ ≤ prob q F₁ + prob q F₂ + prob q F₃ := probability_union_three hq0 hqle F₁ F₂ F₃
    _ ≤ _ := by linarith

end
end Lemmata.SpanningTreeXcLowerBound.Sharp
