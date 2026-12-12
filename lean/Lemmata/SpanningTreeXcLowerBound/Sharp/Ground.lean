module

public import Lemmata.SpanningTreeXcLowerBound.Sharp.Veto
public import Lemmata.SpanningTreeXcLowerBound.Cap.Bias

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound.Sharp
open scoped Classical
noncomputable section

namespace GroundProof

variable {V : Type} [Fintype V]

lemma prob_nonneg {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (F : Finset V → Prop) :
    0 ≤ prob p F := by
  exact Finset.sum_nonneg fun S _ => by
    split_ifs <;> first | exact Cap.bias_nonneg hp hp1 S | rfl

lemma prob_mono {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    {F G : Finset V → Prop} (h : ∀ S, F S → G S) : prob p F ≤ prob p G := by
  apply Finset.sum_le_sum
  intro S _
  by_cases hF : F S
  · simp [hF, h S hF]
  · simp only [hF, ↓reduceIte]
    split_ifs <;> first | exact Cap.bias_nonneg hp hp1 S | rfl

lemma prob_not (p : ℝ) (F : Finset V → Prop) :
    prob p (fun S => ¬F S) = 1 - prob p F := by
  have h : prob p (fun S => ¬F S) + prob p F = 1 := by
    rw [prob, prob, ← Finset.sum_add_distrib]
    convert Cap.bias_sum (V := V) p using 1
    apply Finset.sum_congr rfl
    intro S _
    by_cases hS : F S <;> simp [hS]
  linarith

lemma prob_or {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (F G : Finset V → Prop) :
    prob p (fun S => F S ∨ G S) ≤ prob p F + prob p G := by
  rw [prob, prob, prob, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro S _
  have := Cap.bias_nonneg hp hp1 S
  by_cases hF : F S <;> by_cases hG : G S <;> simp [hF, hG, this]

lemma prob_exists {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    {ι : Type} (T : Finset ι) (F : ι → Finset V → Prop) :
    prob p (fun S => ∃ i ∈ T, F i S) ≤ ∑ i ∈ T, prob p (F i) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [prob]
  | @insert i T hi ih =>
    simp only [Finset.mem_insert, exists_eq_or_imp, Finset.sum_insert hi]
    exact (prob_or hp hp1 _ _).trans (add_le_add_right ih _)

lemma prob_exists_bound {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    {ι : Type} (T : Finset ι) (F : ι → Finset V → Prop) (e : ℝ)
    (h : ∀ i ∈ T, prob p (F i) ≤ e) :
    prob p (fun S => ∃ i ∈ T, F i S) ≤ T.card * e := by
  refine (prob_exists hp hp1 T F).trans ?_
  simpa using Finset.sum_le_sum h

variable [DecidableEq V]

omit [Fintype V] in
lemma extends_mono (A : Finset V → Prop) (I : Finset V)
    {S T : Finset V} (hST : S ⊆ T) : Extends A I S → Extends A I T := by
  rintro ⟨R, hR, hI, hS⟩
  exact ⟨R, hR, hI, hS.trans (Finset.union_subset_union_right hST)⟩

lemma link_symmetric (A : Finset V → Prop) (z : ℝ) (b : V) :
    ∀ a v, v ∈ link A z b a ↔ a ∈ link A z b v := by
  intro a v
  classical
  unfold link
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  unfold pair triple
  have h2 : ({a, v} : Finset V) = {v, a} := by ext x; simp [or_comm]
  have h3 : ({a, b, v} : Finset V) = {v, b, a} := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  rw [h2, h3]
  tauto

lemma link_irrefl (A : Finset V → Prop) (z : ℝ) (b a : V) :
    a ∉ link A z b a := by simp [link, pair]

lemma link_root (A : Finset V → Prop) (z : ℝ) (b : V) :
    link A z b b = ∅ := by
  ext a
  simp [link, triple]

lemma score_nonneg (A : Finset V → Prop) (z : ℝ) (X : Finset V) :
    0 ≤ score A X z := by
  unfold score graphScore
  positivity

lemma score_expectation {n r : ℕ} (A : Fin r → Finset (Fin n) → Prop) (z : ℝ)
    (hroot : ∀ (H : Fin n → Finset (Fin n)),
      (∀ a v, v ∈ H a ↔ a ∈ H v) → (∀ a, a ∉ H a) →
      ∀ b, H b = ∅ →
      (∑ X : Finset (Fin n), Cap.bias (3/4) X *
        (if b ∈ X then graphScore H X else 0)) ≤ 2 * (3/4 : ℝ)^3) :
    (∑ X : Finset (Fin n), Cap.bias (3/4) X * (∑ i, score (A i) X z)) ≤
      2 * (3/4 : ℝ)^3 * n * r := by
  have hscore (i : Fin r) (X : Finset (Fin n)) :
      score (A i) X z = ∑ b : Fin n, if b ∈ X then graphScore (link (A i) z b) X else 0 := by
    simp [score]
  simp_rw [hscore, Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ i : Fin r, ∑ b : Fin n, 2 * (3/4 : ℝ)^3 := by
      apply Finset.sum_le_sum
      intro i _
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum
      intro b _
      exact hroot (link (A i) z b) (link_symmetric (A i) z b)
        (link_irrefl (A i) z b) b (link_root (A i) z b)
    _ = _ := by simp; ring

/-- There are at most `4 n^3` prescribed sets of size at most three. -/
lemma small_sets_card {n : ℕ} (hn : 1 ≤ n) :
    (Finset.univ.filter (fun I : Finset (Fin n) => I.card ≤ 3)).card ≤ 4 * n^3 := by
  let T := Finset.univ.filter (fun I : Finset (Fin n) => I.card ≤ 3)
  have hT : T ⊆ (Finset.range 4).biUnion
      (fun k => Finset.powersetCard k (Finset.univ : Finset (Fin n))) := by
    intro I hI
    refine Finset.mem_biUnion.mpr ⟨I.card, ?_, ?_⟩
    · have h := (Finset.mem_filter.mp hI).2
      simpa using (show I.card < 4 by omega)
    · simp
  calc
    T.card ≤ ((Finset.range 4).biUnion
        (fun k => Finset.powersetCard k (Finset.univ : Finset (Fin n)))).card :=
      Finset.card_le_card hT
    _ ≤ ∑ k ∈ Finset.range 4, (Finset.powersetCard k
        (Finset.univ : Finset (Fin n))).card := Finset.card_biUnion_le
    _ ≤ ∑ _k ∈ Finset.range 4, n^3 := by
      apply Finset.sum_le_sum
      intro k hk
      simp only [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      exact (Nat.choose_le_pow n k).trans (pow_le_pow_right₀ hn (by simp only [Finset.mem_range] at hk; omega))
    _ = 4 * n^3 := by simp

structure Bounds (n : ℕ) (L z : ℝ) : Prop where
  hL : 1 ≤ L
  hn : 1 ≤ (n : ℝ)
  hz : 0 < z
  small : 4*z ≤ 1/256
  fast : 4*z ≤ 1/(61440*L)
  tail : 80*L^3 ≤ (n : ℝ)
  poly : 250*L ≤ (n : ℝ)^14

lemma bounds {n : ℕ} {L z : ℝ} (h : Regime n 0 L z) : Bounds n L z := by
  have hlarge : (1000000 : ℝ) ≤ L := (by norm_num : (1000000 : ℝ) ≤ 10^20).trans h.hL
  have hL : 1 ≤ L := by linarith
  have hL0 : 0 ≤ L := by linarith
  have hLp : 0 < L := by linarith
  have h5 : 0 < L^5 := by positivity
  have h14 : L ≤ L^4 := by simpa using pow_le_pow_right₀ hL (by norm_num : 1 ≤ 4)
  have h15 : L ≤ L^5 := by simpa using pow_le_pow_right₀ hL (by norm_num : 1 ≤ 5)
  have h4n : L^4 ≤ (n : ℝ) :=
    (pow_le_pow_right₀ hL (by norm_num : 4 ≤ 100)).trans h.hn
  have hn : 1 ≤ (n : ℝ) := hL.trans (h14.trans h4n)
  refine ⟨hL, hn, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h.hz]
    positivity
  · rw [h.hz, mul_one_div]
    apply (div_le_iff₀ h5).mpr
    linarith
  · rw [h.hz, mul_one_div]
    apply (div_le_div_iff₀ h5 (by positivity : 0 < 61440*L)).mpr
    have h4 : (245760 : ℝ) ≤ L^4 := by linarith
    nlinarith [mul_le_mul_of_nonneg_right h4 hL0]
  · have h80 : (80 : ℝ) ≤ L := by linarith
    have hh := mul_le_mul_of_nonneg_right h80 (pow_nonneg hL0 3)
    nlinarith
  · have h250 : (250 : ℝ) ≤ L^3 := by
      have hh : L ≤ L^3 := by simpa using pow_le_pow_right₀ hL (by norm_num : 1 ≤ 3)
      linarith
    have hh := mul_le_mul_of_nonneg_right h250 hL0
    have hnn : (n : ℝ) ≤ (n : ℝ)^14 := by
      simpa using pow_le_pow_right₀ hn (by norm_num : 1 ≤ 14)
    nlinarith

lemma exp_error {n : ℕ} {L z : ℝ} (h : Regime n 0 L z) :
    Real.exp (-30*L) = 1 / (n : ℝ)^30 := by
  have hn : 0 < (n : ℝ) := lt_of_lt_of_le zero_lt_one (bounds h).hn
  rw [show -30*L = -(30*L) by ring, Real.exp_neg, ← h.hlog]
  rw [show (30 : ℝ) = (30 : ℕ) by norm_num, Real.exp_nat_mul, Real.exp_log hn]
  simp only [one_div]

lemma rate_bounds {n : ℕ} {L z q : ℝ} (h : Regime n 0 L z)
    (hq : q ∈ ({z, 2*z, 4*z} : Finset ℝ)) :
    0 < q ∧ q ≤ 1/256 ∧ q ≤ 1/(61440*L) := by
  have B := bounds h
  have hq' : 0 < q ∧ q ≤ 4*z := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl <;> constructor <;> linarith [B.hz]
  exact ⟨hq'.1, hq'.2.trans B.small, hq'.2.trans B.fast⟩

lemma completion_failure {n : ℕ} {L z : ℝ} (h : Regime n 0 L z)
    (hamp : ∀ (F : Finset (Fin n) → Prop),
      (∀ ⦃s t⦄, s ⊆ t → F s → F t) →
      ∀ {p q : ℝ}, 0 < p → p ≤ q/2 → q ≤ 1 →
      1 - prob q F ≤ Real.exp (-(q/(2*p))*prob p F))
    (hdel : ∀ (F : Finset (Fin n) → Prop) (W : Finset (Fin n)) {p : ℝ},
      0 ≤ p → p ≤ 1 → prob p F - W.card*p ≤ prob p (fun S => F (S \ W)))
    (A : Finset (Fin n) → Prop) (I : Finset (Fin n)) (v : Fin n)
    {q t : ℝ} (hq : q ∈ ({z, 2*z, 4*z} : Finset ℝ))
    (ht : 1/4 ≤ t) (ht1 : t ≤ 1) (hd : 1/128 ≤ density A q I) :
    prob t (fun S => ¬Extends A I (S.erase v)) ≤ Real.exp (-30*L) := by
  obtain ⟨hq0, hqsmall, hqfast⟩ := rate_bounds h hq
  have hq1 : q ≤ 1 := by linarith
  have hbase : 1/256 ≤ prob q (fun S => Extends A I (S.erase v)) := by
    have hh := hdel (Extends A I) {v} hq0.le hq1
    simp only [Finset.card_singleton, Nat.cast_one, one_mul,
      Finset.sdiff_singleton_eq_erase] at hh
    change 1/128 ≤ prob q (Extends A I) at hd
    linarith
  have hmono : ∀ ⦃S T : Finset (Fin n)⦄, S ⊆ T →
      Extends A I (S.erase v) → Extends A I (T.erase v) := by
    intro S T hST
    exact extends_mono A I (Finset.erase_subset_erase v hST)
  have hh := hamp (fun S => Extends A I (S.erase v)) hmono hq0
    (by linarith : q ≤ t/2) ht1
  rw [prob_not]
  refine hh.trans (Real.exp_le_exp.mpr ?_)
  have hLp : 0 < L := lt_of_lt_of_le zero_lt_one (bounds h).hL
  have hqmul : q*(61440*L) ≤ 1 :=
    (le_div_iff₀ (by positivity : 0 < 61440*L)).mp hqfast
  have hcoeff : 30*L ≤ (t/(2*q))*(1/256) := by
    have hh : (30*L)*(2*q) ≤ t*(1/256) := by nlinarith
    have hh' := (le_div_iff₀ (by positivity : 0 < 2*q)).mpr hh
    convert hh' using 1
    ring
  have hmul := mul_le_mul_of_nonneg_left hbase
    (div_nonneg (by linarith : 0 ≤ t) (by positivity : 0 ≤ 2*q))
  nlinarith

lemma size_failure {n : ℕ} {L z : ℝ} (h : Regime n 0 L z)
    (hlower : ∀ (W : Finset (Fin n)) {p d : ℝ},
      0 ≤ p → p ≤ 1 → 0 ≤ d → d ≤ 1 →
      prob p (fun S => ((S ∩ W).card : ℝ) < (1-d)*p*W.card) ≤
        Real.exp (-(d^2)*p*W.card/2)) :
    prob (3/4) (fun Y : Finset (Fin n) =>
      (Y.card : ℝ) < (3/4-1/L)*(n : ℝ)) ≤ Real.exp (-30*L) := by
  have B := bounds h
  have hLp : 0 < L := lt_of_lt_of_le zero_lt_one B.hL
  have hd : 0 ≤ 1/L := by positivity
  have hd1 : 1/L ≤ 1 := (div_le_one hLp).mpr B.hL
  have hth : (3/4-1/L)*(n : ℝ) ≤ (1-1/L)*(3/4)*(n : ℝ) := by
    have := mul_nonneg hd (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    nlinarith
  have hh := hlower Finset.univ (p := 3/4) (d := 1/L)
    (by norm_num) (by norm_num) hd hd1
  simp only [Finset.inter_univ, Finset.card_univ, Fintype.card_fin] at hh
  refine (prob_mono (by norm_num) (by norm_num)
    (fun Y hY => lt_of_lt_of_le hY hth)).trans (hh.trans ?_)
  apply Real.exp_le_exp.mpr
  have heq : ((1/L)^2)*(3/4)*(n : ℝ)/2 = 3*(n : ℝ)/(8*L^2) := by ring
  have hmain : 30*L ≤ 3*(n : ℝ)/(8*L^2) := by
    apply (le_div_iff₀ (by positivity : 0 < 8*L^2)).mpr
    nlinarith [B.tail]
  rw [← heq] at hmain
  linarith

lemma rates_card (z : ℝ) : ({z, 2*z, 4*z} : Finset ℝ).card ≤ 3 := by
  have h₁ := Finset.card_insert_le z ({2*z, 4*z} : Finset ℝ)
  have h₂ := Finset.card_insert_le (2*z) ({4*z} : Finset ℝ)
  simp only [Finset.card_singleton] at h₂
  omega

/-- A single failed completion test, in either color. -/
def Missed {n : ℕ} (A : Finset (Fin n) → Prop) (I : Finset (Fin n))
    (v : Fin n) (q : ℝ) (Y : Finset (Fin n)) : Prop :=
  1/128 ≤ density A q I ∧
    (¬Extends A I (Y.erase v) ∨ ¬Extends A I (Yᶜ.erase v))

lemma ready_failure {n : ℕ} {L z : ℝ} (h : Regime n 0 L z)
    (hamp : ∀ (F : Finset (Fin n) → Prop),
      (∀ ⦃s t⦄, s ⊆ t → F s → F t) →
      ∀ {p q : ℝ}, 0 < p → p ≤ q/2 → q ≤ 1 →
      1 - prob q F ≤ Real.exp (-(q/(2*p))*prob p F))
    (hdel : ∀ (F : Finset (Fin n) → Prop) (W : Finset (Fin n)) {p : ℝ},
      0 ≤ p → p ≤ 1 → prob p F - W.card*p ≤ prob p (fun S => F (S \ W)))
    (hc : ∀ {p : ℝ} (F : Finset (Fin n) → Prop),
      prob p (fun S => F Sᶜ) = prob (1-p) F)
    (A : Finset (Fin n) → Prop) :
    prob (3/4) (fun Y => ¬Ready A Y z) ≤
      24*(n : ℝ)^4*Real.exp (-30*L) := by
  let e := Real.exp (-30*L)
  have he : 0 ≤ e := (Real.exp_pos _).le
  have htest (I : Finset (Fin n)) (v : Fin n) (q : ℝ)
      (hq : q ∈ ({z, 2*z, 4*z} : Finset ℝ)) :
      prob (3/4) (Missed A I v q) ≤ 2*e := by
    by_cases hd : 1/128 ≤ density A q I
    · change prob (3/4) (fun Y => 1/128 ≤ density A q I ∧
        (¬Extends A I (Y.erase v) ∨ ¬Extends A I (Yᶜ.erase v))) ≤ 2*e
      simp only [hd, true_and]
      have h₁ := completion_failure h hamp hdel A I v hq
        (t := 3/4) (by norm_num) (by norm_num) hd
      have h₂ : prob (3/4) (fun Y => ¬Extends A I (Yᶜ.erase v)) ≤ e := by
        rw [hc (fun S => ¬Extends A I (S.erase v))]
        norm_num only [show (1 : ℝ)-3/4 = 1/4 by norm_num]
        exact completion_failure h hamp hdel A I v hq (by norm_num) (by norm_num) hd
      have hh := prob_or (by norm_num : (0 : ℝ) ≤ 3/4) (by norm_num : (3/4 : ℝ) ≤ 1)
        (fun Y => ¬Extends A I (Y.erase v)) (fun Y => ¬Extends A I (Yᶜ.erase v))
      exact hh.trans (show _ ≤ 2*e by dsimp [e] at *; linarith)
    · simp only [Missed, hd, false_and, prob, ↓reduceIte, Finset.sum_const_zero]
      positivity
  have hqtest (I : Finset (Fin n)) (v : Fin n) :
      prob (3/4) (fun Y => ∃ q ∈ ({z, 2*z, 4*z} : Finset ℝ), Missed A I v q Y) ≤ 6*e := by
    refine (prob_exists_bound (by norm_num) (by norm_num) _ _ (2*e) (htest I v)).trans ?_
    have hh : ((({z, 2*z, 4*z} : Finset ℝ).card : ℝ)) ≤ 3 := by exact_mod_cast rates_card z
    nlinarith
  have hvtest (I : Finset (Fin n)) :
      prob (3/4) (fun Y => ∃ v ∈ (Finset.univ : Finset (Fin n)),
        ∃ q ∈ ({z, 2*z, 4*z} : Finset ℝ), Missed A I v q Y) ≤ (n : ℝ)*(6*e) := by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      prob_exists_bound (by norm_num : (0 : ℝ) ≤ 3/4) (by norm_num : (3/4 : ℝ) ≤ 1)
        Finset.univ _ (6*e) (fun v _ => hqtest I v)
  let T := Finset.univ.filter (fun I : Finset (Fin n) => I.card ≤ 3)
  have hIT : prob (3/4) (fun Y => ∃ I ∈ T, ∃ v ∈ (Finset.univ : Finset (Fin n)),
      ∃ q ∈ ({z, 2*z, 4*z} : Finset ℝ), Missed A I v q Y) ≤
      (T.card : ℝ)*((n : ℝ)*(6*e)) :=
    prob_exists_bound (by norm_num) (by norm_num) T _ _ (fun I _ => hvtest I)
  have hmono : prob (3/4) (fun Y => ¬Ready A Y z) ≤
      prob (3/4) (fun Y => ∃ I ∈ T, ∃ v ∈ (Finset.univ : Finset (Fin n)),
        ∃ q ∈ ({z, 2*z, 4*z} : Finset ℝ), Missed A I v q Y) := by
    apply prob_mono (by norm_num) (by norm_num)
    intro Y hY
    simp only [Ready, not_forall, not_and_or] at hY
    obtain ⟨I, hI, v, q, hq, hd, hbad⟩ := hY
    exact ⟨I, by simp [T, hI], v, Finset.mem_univ _, q, hq, hd, hbad⟩
  have hn : 1 ≤ n := by exact_mod_cast (bounds h).hn
  have hcard : (T.card : ℝ) ≤ 4*(n : ℝ)^3 := by exact_mod_cast small_sets_card hn
  calc
    _ ≤ (T.card : ℝ)*((n : ℝ)*(6*e)) := hmono.trans hIT
    _ ≤ (4*(n : ℝ)^3)*((n : ℝ)*(6*e)) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by dsimp [e]; ring

lemma error_budget {n r : ℕ} {L z : ℝ} (h : Regime n 0 L z) (hr : r ≤ n^12) :
    (1 + 24*(n : ℝ)^4*r)*Real.exp (-30*L) ≤ 1/(10*L) := by
  have B := bounds h
  have hn : 0 < (n : ℝ) := lt_of_lt_of_le zero_lt_one B.hn
  have hL : 0 < L := lt_of_lt_of_le zero_lt_one B.hL
  have hr' : (r : ℝ) ≤ (n : ℝ)^12 := by exact_mod_cast hr
  have hprod : (n : ℝ)^4*r ≤ (n : ℝ)^16 := by
    calc
      _ ≤ (n : ℝ)^4*(n : ℝ)^12 := mul_le_mul_of_nonneg_left hr' (by positivity)
      _ = _ := by ring
  have h16 : 1 ≤ (n : ℝ)^16 := one_le_pow₀ B.hn
  have hnum : 1 + 24*(n : ℝ)^4*r ≤ 25*(n : ℝ)^16 := by nlinarith
  rw [exp_error h]
  calc
    _ ≤ (25*(n : ℝ)^16) * (1/(n : ℝ)^30) :=
      mul_le_mul_of_nonneg_right hnum (by positivity)
    _ = 25/(n : ℝ)^14 := by field_simp
    _ ≤ 1/(10*L) := by
      apply (div_le_div_iff₀ (by positivity : 0 < (n : ℝ)^14)
        (by positivity : 0 < 10*L)).mpr
      nlinarith [B.poly]

lemma averaging_slack {L : ℝ} (hL : 1 ≤ L) :
    2*(3/4 : ℝ)^3 ≤ (2*(3/4 : ℝ)^3+1/L)*(1-1/(10*L)) := by
  have hLp : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hx : 0 ≤ 1/L := by positivity
  have hx1 : 1/L ≤ 1 := (div_le_one hLp).mpr hL
  rw [show 1/(10*L) = (1/L)/10 by ring]
  nlinarith [mul_nonneg hx (sub_nonneg.mpr hx1)]

omit [DecidableEq V] in
lemma select (G : Finset V → Prop) (f : Finset V → ℝ) (T : ℝ)
    (hf : ∀ Y, 0 ≤ f Y) (hG : 0 < prob (3/4) G)
    (hmean : (∑ Y : Finset V, Cap.bias (3/4) Y * f Y) ≤ T * prob (3/4) G) :
    ∃ Y, G Y ∧ f Y ≤ T := by
  let S := Finset.univ.filter G
  have hprob : (∑ Y ∈ S, Cap.bias (3/4) Y) = prob (3/4) G := by
    simp only [S, Finset.sum_filter, prob]
  have hS : S.Nonempty := by
    by_contra hh
    have hempty := Finset.not_nonempty_iff_eq_empty.mp hh
    rw [hempty, Finset.sum_empty] at hprob
    linarith
  have hsum : (∑ Y ∈ S, Cap.bias (3/4) Y * f Y) ≤
      ∑ Y ∈ S, Cap.bias (3/4) Y * T := by
    calc
      _ ≤ ∑ Y : Finset V, Cap.bias (3/4) Y * f Y :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
          (fun Y _ _ => mul_nonneg (Cap.bias_nonneg (by norm_num) (by norm_num) Y) (hf Y))
      _ ≤ T * prob (3/4) G := hmean
      _ = _ := by rw [← Finset.sum_mul, hprob]; ring
  obtain ⟨Y, hY, hle⟩ := Finset.exists_le_of_sum_le hS hsum
  have hpos : 0 < Cap.bias (3/4 : ℝ) Y := by unfold Cap.bias; positivity
  exact ⟨Y, (Finset.mem_filter.mp hY).2, le_of_mul_le_mul_left hle hpos⟩

end GroundProof

/-- A large ground simultaneously passes every dense completion test and has
small total link-graph score. The five inputs are the common graph and
product-probability estimates, specialized to `Fin n`. -/
theorem find_ground {n r : ℕ} {L z : ℝ} (h : Regime n 0 L z) (hr : r ≤ n^12)
    (A : Fin r → Finset (Fin n) → Prop)
    (hroot : ∀ (H : Fin n → Finset (Fin n)),
      (∀ a v, v ∈ H a ↔ a ∈ H v) → (∀ a, a ∉ H a) →
      ∀ b, H b = ∅ →
      (∑ X : Finset (Fin n), Cap.bias (3/4) X *
        (if b ∈ X then graphScore H X else 0)) ≤ 2 * (3/4 : ℝ)^3)
    (hamp : ∀ (F : Finset (Fin n) → Prop),
      (∀ ⦃s t⦄, s ⊆ t → F s → F t) →
      ∀ {p q : ℝ}, 0 < p → p ≤ q/2 → q ≤ 1 →
      1 - prob q F ≤ Real.exp (-(q/(2*p))*prob p F))
    (hdel : ∀ (F : Finset (Fin n) → Prop) (W : Finset (Fin n)) {p : ℝ},
      0 ≤ p → p ≤ 1 → prob p F - W.card*p ≤ prob p (fun S => F (S \ W)))
    (hlower : ∀ (W : Finset (Fin n)) {p d : ℝ},
      0 ≤ p → p ≤ 1 → 0 ≤ d → d ≤ 1 →
      prob p (fun S => ((S ∩ W).card : ℝ) < (1-d)*p*W.card) ≤
        Real.exp (-(d^2)*p*W.card/2))
    (hc : ∀ {p : ℝ} (F : Finset (Fin n) → Prop),
      prob p (fun S => F Sᶜ) = prob (1-p) F) :
    ∃ Y : Finset (Fin n), (3/4-1/L)*(n : ℝ) ≤ Y.card ∧
      (∀ i, Ready (A i) Y z) ∧
      (∑ i, score (A i) Y z) ≤ (2*(3/4 : ℝ)^3+1/L) * n * r := by
  let G : Finset (Fin n) → Prop := fun Y =>
    (3/4-1/L)*(n : ℝ) ≤ Y.card ∧ ∀ i, Ready (A i) Y z
  let T : ℝ := (2*(3/4 : ℝ)^3+1/L) * n * r
  have B := GroundProof.bounds h
  have hLp : 0 < L := lt_of_lt_of_le zero_lt_one B.hL
  have hall : prob (3/4) (fun Y => ∃ i ∈ (Finset.univ : Finset (Fin r)),
      ¬Ready (A i) Y z) ≤ (r : ℝ)*(24*(n : ℝ)^4*Real.exp (-30*L)) := by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      GroundProof.prob_exists_bound (by norm_num : (0 : ℝ) ≤ 3/4)
        (by norm_num : (3/4 : ℝ) ≤ 1) Finset.univ _ _
        (fun i _ => GroundProof.ready_failure h hamp hdel hc (A i))
  have hbad : prob (3/4) (fun Y => ¬G Y) ≤ 1/(10*L) := by
    calc
      _ = prob (3/4) (fun Y : Finset (Fin n) =>
          (Y.card : ℝ) < (3/4-1/L)*(n : ℝ) ∨
          ∃ i ∈ (Finset.univ : Finset (Fin r)), ¬Ready (A i) Y z) := by
        congr 1
        funext Y
        simp only [G, not_and_or, not_le, not_forall, Finset.mem_univ, true_and]
      _ ≤ prob (3/4) (fun Y : Finset (Fin n) => (Y.card : ℝ) < (3/4-1/L)*(n : ℝ)) +
          prob (3/4) (fun Y => ∃ i ∈ (Finset.univ : Finset (Fin r)), ¬Ready (A i) Y z) :=
        GroundProof.prob_or (by norm_num) (by norm_num) _ _
      _ ≤ Real.exp (-30*L) + (r : ℝ)*(24*(n : ℝ)^4*Real.exp (-30*L)) :=
        add_le_add (GroundProof.size_failure h hlower) hall
      _ = (1+24*(n : ℝ)^4*r)*Real.exp (-30*L) := by ring
      _ ≤ 1/(10*L) := GroundProof.error_budget h hr
  have hgood : 1-1/(10*L) ≤ prob (3/4) G := by
    rw [GroundProof.prob_not] at hbad
    linarith
  have he : 1/(10*L) ≤ 1/10 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith [B.hL] : (10 : ℝ) ≤ 10*L)
  have hgoodpos : 0 < prob (3/4) G := by linarith
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hslack : 2*(3/4 : ℝ)^3*n*r ≤ T*(1-1/(10*L)) := by
    have hh := mul_le_mul_of_nonneg_right (GroundProof.averaging_slack B.hL)
      (mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) (Nat.cast_nonneg r : (0 : ℝ) ≤ r))
    dsimp [T]
    convert hh using 1 <;> ring
  have hmean : (∑ Y : Finset (Fin n), Cap.bias (3/4) Y * (∑ i, score (A i) Y z)) ≤
      T * prob (3/4) G :=
    (GroundProof.score_expectation A z hroot).trans
      (hslack.trans (mul_le_mul_of_nonneg_left hgood hT))
  obtain ⟨Y, hY, hscore⟩ := GroundProof.select G (fun Y => ∑ i, score (A i) Y z) T
    (fun Y => Finset.sum_nonneg (fun i _ => GroundProof.score_nonneg (A i) z Y)) hgoodpos hmean
  exact ⟨Y, hY.1, hY.2, hscore⟩

end
end Lemmata.SpanningTreeXcLowerBound.Sharp
