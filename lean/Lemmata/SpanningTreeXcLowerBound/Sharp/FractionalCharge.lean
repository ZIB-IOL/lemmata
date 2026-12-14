module

public import Lemmata.SpanningTreeXcLowerBound.Sharp.Budget
public import Lemmata.SpanningTreeXcLowerBound.Cap.Bias

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound.Sharp
open scoped Classical
noncomputable section

section Elementary
variable {V : Type} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
private theorem charge_prob_mono {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    {F G : Finset V → Prop} (hFG : ∀ Y, F Y → G Y) : prob p F ≤ prob p G := by
  unfold prob
  apply Finset.sum_le_sum
  intro Y _
  have hb := Cap.bias_nonneg hp hp1 Y
  by_cases hF : F Y <;> by_cases hG : G Y <;> simp_all

omit [DecidableEq V] in
private theorem charge_prob_three {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (F G H : Finset V → Prop) :
    prob p (fun Y => F Y ∨ G Y ∨ H Y) ≤ prob p F + prob p G + prob p H := by
  unfold prob
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro Y _
  have hb := Cap.bias_nonneg hp hp1 Y
  by_cases hF : F Y <;> by_cases hG : G Y <;> by_cases hH : H Y <;>
    simp [hF, hG, hH] <;> linarith

omit [DecidableEq V] in
private theorem charge_prob_union {ι : Type} (s : Finset ι)
    {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (F : Finset V → Prop) (E : ι → Finset V → Prop)
    (hF : ∀ Y, F Y → ∃ v ∈ s, E v Y) :
    prob p F ≤ ∑ v ∈ s, prob p (E v) := by
  unfold prob
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro Y _
  have hb := Cap.bias_nonneg hp hp1 Y
  have hn (v : ι) : 0 ≤ if E v Y then Cap.bias p Y else 0 := by
    split_ifs <;> positivity
  by_cases hf : F Y
  · obtain ⟨v, hv, he⟩ := hF Y hf
    simp only [hf, ite_true]
    calc
      Cap.bias p Y = (if E v Y then Cap.bias p Y else 0) := by simp [he]
      _ ≤ ∑ v ∈ s, if E v Y then Cap.bias p Y else 0 :=
        Finset.single_le_sum (fun v _ => hn v) hv
  · simp only [hf, ite_false]
    exact Finset.sum_nonneg fun v _ => hn v

private theorem charge_hit_avoid
    (hsub : ∀ (W : Finset V) {p : ℝ}, 0 ≤ p → p ≤ 1 →
      prob p (fun S => W ⊆ S) = p ^ W.card)
    (hcompl : ∀ {p : ℝ} (F : Finset V → Prop),
      prob p (fun S => F Sᶜ) = prob (1-p) F)
    (hins : ∀ (v : V) {p : ℝ}, 0 ≤ p → p ≤ 1 → ∀ (F : Finset V → Prop),
      prob p (fun S => v ∈ S ∧ F (S.erase v)) =
        p * prob p (fun S => F (S.erase v)))
    (M : Finset V) (v : V) {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    prob p (fun Y => v ∈ Y ∧ M ⊆ Yᶜ) ≤ p * (1-p)^M.card := by
  by_cases hv : v ∈ M
  · have himp (Y : Finset V) : ¬(v ∈ Y ∧ M ⊆ Yᶜ) := by
      rintro ⟨hvY, hM⟩
      exact (Finset.mem_compl.mp (hM hv)) hvY
    simp only [prob, himp, ite_false, Finset.sum_const_zero]
    positivity
  have herase (Y : Finset V) : M ⊆ (Y.erase v)ᶜ ↔ M ⊆ Yᶜ := by
    constructor
    · intro h x hx
      apply Finset.mem_compl.mpr
      intro hxY
      have hxv : x ≠ v := by rintro rfl; exact hv hx
      exact (Finset.mem_compl.mp (h hx)) (Finset.mem_erase.mpr ⟨hxv, hxY⟩)
    · intro h x hx
      apply Finset.mem_compl.mpr
      intro hxY
      exact (Finset.mem_compl.mp (h hx)) (Finset.mem_of_mem_erase hxY)
  have hi := hins v hp hp1 (fun S => M ⊆ Sᶜ)
  simp only [herase] at hi
  rw [hi, hcompl (fun S => M ⊆ S), hsub M (by linarith) (by linarith)]

private def chargeGround (X : Finset V) (b a t : V) : Finset V := X \ {a,b,t}

omit [Fintype V] in
private theorem charge_fits (X Y : Finset V) (b a t : V) :
    Fits X b a t (Y ∩ chargeGround X b a t) := by
  refine ⟨Finset.inter_subset_right.trans Finset.sdiff_subset, ?_, ?_, ?_⟩ <;>
    simp [chargeGround]

omit [Fintype V] in
private theorem charge_row_subset {X R : Finset V} {b a t : V}
    (hv : Valid X b a t) (hR : R ⊆ X) : WithHubs a b R ⊆ X := by
  simpa only [WithHubs, Finset.insert_subset_iff] using ⟨hv.2.1, hv.1, hR⟩

private theorem charge_missing_avoided {A : Finset V → Prop} {X R : Finset V}
    {z : ℝ} {b a t v : V} (hv : Valid X b a t) (hR : R ⊆ X)
    (hc : Capture A X z b a t R) (hvM : v ∈ missing A X b) :
    v ∉ WithHubs a b R := by
  exact (Finset.mem_filter.mp hvM).2 _ hc.2 (charge_row_subset hv hR)
    (by simp [WithHubs])

private theorem charge_neighbor_bound
    (hsub : ∀ (W : Finset V) {p : ℝ}, 0 ≤ p → p ≤ 1 →
      prob p (fun S => W ⊆ S) = p ^ W.card)
    (hcompl : ∀ {p : ℝ} (F : Finset V → Prop),
      prob p (fun S => F Sᶜ) = prob (1-p) F)
    (hins : ∀ (v : V) {p : ℝ}, 0 ≤ p → p ≤ 1 → ∀ (F : Finset V → Prop),
      prob p (fun S => v ∈ S ∧ F (S.erase v)) =
        p * prob p (fun S => F (S.erase v)))
    (A : Finset V → Prop) (X : Finset V) (z : ℝ) (b a t : V)
    (hv : Valid X b a t) {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    prob p (fun Y => Capture A X z b a t (Y ∩ chargeGround X b a t) ∧
      ¬Disjoint (Y ∩ chargeGround X b a t) (link A z b a)) ≤
      kernel A X z p b a t := by
  by_cases hlive : Live A X z b a t
  · rw [kernel, ite_eq_left hlive]
    let M := (missing A X b).erase t
    have hcard : M.card = (missing A X b).card - 1 :=
      Finset.card_erase_of_mem hlive.2.1
    calc
      _ ≤ ∑ v ∈ link A z b a, prob p (fun Y => v ∈ Y ∧ M ⊆ Yᶜ) := by
        apply charge_prob_union _ hp hp1
        intro Y hY
        obtain ⟨v, hvR, hvlink⟩ := Finset.not_disjoint_iff.mp hY.2
        refine ⟨v, hvlink, (Finset.mem_inter.mp hvR).1, ?_⟩
        have hR := (charge_fits X Y b a t).1
        have haM : a ∉ missing A X b := by
          intro haM
          exact charge_missing_avoided hv hR hY.1 haM (by simp [WithHubs])
        have hbM : b ∉ missing A X b := by
          intro hbM
          exact charge_missing_avoided hv hR hY.1 hbM (by simp [WithHubs])
        intro x hx
        obtain ⟨hxt, hxM⟩ := Finset.mem_erase.mp hx
        have hxX := (Finset.mem_filter.mp hxM).1
        have hxa : x ≠ a := by rintro rfl; exact haM hxM
        have hxb : x ≠ b := by rintro rfl; exact hbM hxM
        have hxW : x ∈ chargeGround X b a t := by
          simp [chargeGround, hxX, hxa, hxb, hxt]
        apply Finset.mem_compl.mpr
        intro hxY
        exact charge_missing_avoided hv hR hY.1 hxM
          (by simp [WithHubs, hxY, hxW])
      _ ≤ ∑ _v ∈ link A z b a, p*(1-p)^M.card := by
        apply Finset.sum_le_sum
        intro v _
        exact charge_hit_avoid hsub hcompl hins M v hp hp1
      _ = _ := by simp [hcard, mul_assoc]
  · have hn (Y : Finset V) :
        ¬(Capture A X z b a t (Y ∩ chargeGround X b a t) ∧
          ¬Disjoint (Y ∩ chargeGround X b a t) (link A z b a)) := by
      intro hc
      exact hlive hc.1.1
    simp [prob, hn, kernel, hlive]

private theorem charge_request_mono (A : Finset V → Prop) (X : Finset V)
    (z : ℝ) (k U : ℕ) (b a t : V) :
    ∀ ⦃Y Z : Finset V⦄, Y ⊆ Z → Request A X z k U b a t Y →
      Request A X z k U b a t Z := by
  rintro Y Z hYZ ⟨hl, he, hs, R, hRY, hR⟩
  exact ⟨hl, he, hs, R, hRY.trans hYZ, hR⟩

private theorem charge_decomposition (A : Finset V → Prop) (X : Finset V)
    (z : ℝ) (k U : ℕ) (b a t : V) (Y : Finset V)
    (hc : Capture A X z b a t (Y ∩ chargeGround X b a t)) :
    Failure A X z k U b a t (Y ∩ chargeGround X b a t) ∨
      Request A X z k U b a t Y ∨
      (Capture A X z b a t (Y ∩ chargeGround X b a t) ∧
        ¬Disjoint (Y ∩ chargeGround X b a t) (link A z b a)) := by
  by_cases hf : Failure A X z k U b a t (Y ∩ chargeGround X b a t)
  · exact Or.inl hf
  right
  by_cases hd : Disjoint (Y ∩ chargeGround X b a t) (link A z b a)
  · left
    have he : (missing A X b).card ≤ U := by
      by_contra! he
      exact hf ⟨hc, Or.inl he⟩
    have hs : Small A X U := by
      by_contra hs
      exact hf ⟨hc, Or.inr (Or.inl hs)⟩
    have hweak : rich A z a b ∨
        k ≤ 100*((Y ∩ chargeGround X b a t) ∩ weakLabels A z a b).card := by
      by_cases hr : rich A z a b
      · exact Or.inl hr
      · right
        by_contra! hk
        exact hf ⟨hc, Or.inr (Or.inr ⟨hr, hk⟩)⟩
    have hfit := charge_fits X Y b a t
    exact ⟨hc.1, he, hs, Y ∩ chargeGround X b a t, Finset.inter_subset_left,
      hfit.2.1, hfit.2.2.1, hfit.1, hc.2, hd, hweak⟩
  · exact Or.inr ⟨hc, hd⟩

end Elementary

private theorem charge_parameters {n k : ℕ} {L z p : ℝ}
    (h : Regime n 0 L z) (hband : Band n k L p) :
    100 ≤ L ∧ (100 : ℝ) ≤ n ∧ 0 ≤ p ∧ 4*p ≤ 1 := by
  have hL : (100 : ℝ) ≤ L := (by norm_num : (100 : ℝ) ≤ 10^20).trans h.hL
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hLn : L ≤ (n : ℝ) := by
    calc
      L ≤ L^100 := by simpa using pow_le_pow_right₀ hL1 (by norm_num : 1 ≤ 100)
      _ ≤ n := h.hn
  have hk : 0 < (k : ℝ) := (pow_pos hL0 40).trans_le hband.hk
  have hp : 0 < p := pos_of_mul_pos_left (hband.hp.symm ▸ hk) (Nat.cast_nonneg n)
  have h20 : (4 : ℝ) ≤ L^20 := by
    have hpow : L ≤ L^20 := by
      simpa using pow_le_pow_right₀ hL1 (by norm_num : 1 ≤ 20)
    linarith
  have hp4 : 4*p ≤ 1 := by
    have hh := mul_le_mul_of_nonneg_left h20 hp.le
    nlinarith [hband.hpL]
  exact ⟨hL, hL.trans hLn, hp.le, hp4⟩

private theorem charge_ground_bounds {n U : ℕ} {L : ℝ}
    (hL : 100 ≤ L) (hn : (100 : ℝ) ≤ n)
    (X : Finset (Fin n)) (hx : (3/4-2/L)*(n:ℝ) ≤ X.card)
    (b a t : Fin n) (hv : Valid X b a t) :
    5*n ≤ 8*(chargeGround X b a t).card ∧
      ((X \ chargeGround X b a t).card : ℝ) ≤ (1-1/L)*U + 3 := by
  have hL0 : 0 < L := by linarith
  have h3 : ({a,b,t} : Finset (Fin n)).card = 3 := by
    simp [hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2]
  have hcard : X.card ≤ (chargeGround X b a t).card + 3 := by
    simpa [chargeGround, h3] using
      (Finset.card_le_card_sdiff_add_card (s := X) (t := {a,b,t}))
  have hcard' : (X.card : ℝ) ≤ (chargeGround X b a t).card + 3 := by
    exact_mod_cast hcard
  have hfrac : (2 : ℝ)/L ≤ 1/32 := by
    apply (div_le_iff₀ hL0).mpr
    linarith
  have hx' : (23/32 : ℝ)*n ≤ X.card := by
    have hh := mul_le_mul_of_nonneg_right
      (show (23/32 : ℝ) ≤ 3/4-2/L by linarith) (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    exact hh.trans hx
  have hsize : (5 : ℝ)*n ≤ 8*(chargeGround X b a t).card := by
    linarith
  have hdel : (X \ chargeGround X b a t).card ≤ 3 := by
    have hs : X \ chargeGround X b a t ⊆ {a,b,t} := by
      intro v hv'
      obtain ⟨hvX, hvW⟩ := Finset.mem_sdiff.mp hv'
      by_contra hv3
      exact hvW (Finset.mem_sdiff.mpr ⟨hvX, hv3⟩)
    simpa [h3] using Finset.card_le_card hs
  refine ⟨by exact_mod_cast hsize, ?_⟩
  have hcoef : 0 ≤ 1-1/L := by
    have h1 : (1 : ℝ)/L ≤ 1 := (div_le_one hL0).mpr (by linarith)
    linarith
  have hU : 0 ≤ (1-1/L)*(U : ℝ) := mul_nonneg hcoef (Nat.cast_nonneg U)
  have hdel' : ((X \ chargeGround X b a t).card : ℝ) ≤ 3 := by exact_mod_cast hdel
  linarith

private theorem charge_total_failure {n r U : ℕ} {L z p : ℝ}
    (h : Regime n 0 L z) (hth : Threshold n U L p) (hr : r ≤ n^12) :
    (r : ℝ) * (3 * Real.exp (-(p*U)/(10000*L))) ≤ 1/L := by
  have hL : (100 : ℝ) ≤ L := (by norm_num : (100 : ℝ) ≤ 10^20).trans h.hL
  have hL0 : 0 < L := by linarith
  have hn0 : (0 : ℝ) < n := (pow_pos hL0 100).trans_le h.hn
  have h4 : (140000 : ℝ) ≤ L^4 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hL 4
    norm_num at hh
    linarith
  have hrate : 14*L ≤ (p*U)/(10000*L) := by
    apply (le_div_iff₀ (by positivity : (0 : ℝ) < 10000*L)).mpr
    calc
      (14*L)*(10000*L) = 140000*L^2 := by ring
      _ ≤ L^4*L^2 := mul_le_mul_of_nonneg_right h4 (sq_nonneg L)
      _ = L^6 := by ring
      _ ≤ p*U := hth.hu
  have hexp : (r : ℝ) ≤ Real.exp (12*L) := by
    have hr' : (r : ℝ) ≤ (n : ℝ)^12 := by exact_mod_cast hr
    rw [← h.hlog]
    simpa only [show (12 : ℝ) = (12 : ℕ) by norm_num,
      Real.exp_nat_mul, Real.exp_log hn0] using hr'
  have hlarge : 3*L ≤ Real.exp (2*L) := by
    calc
      3*L ≤ (L+1)^2 := by nlinarith [sq_nonneg (L-1)]
      _ ≤ (Real.exp L)^2 := pow_le_pow_left₀ (by linarith) (Real.add_one_le_exp L) 2
      _ = Real.exp (2*L) := by simpa using (Real.exp_nat_mul L 2).symm
  calc
    (r : ℝ) * (3 * Real.exp (-(p*U)/(10000*L))) ≤
        Real.exp (12*L) * (3 * Real.exp (-(14*L))) := by
      apply mul_le_mul hexp _ (by positivity) (Real.exp_pos _).le
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Real.exp_le_exp.mpr
      simpa only [neg_div] using neg_le_neg hrate
    _ = 3 * Real.exp (-(2*L)) := by
      rw [mul_left_comm, ← Real.exp_add]
      congr 2
      ring
    _ ≤ 1/L := by
      apply (le_div_iff₀ hL0).mpr
      calc
        3 * Real.exp (-(2*L)) * L = (3*L) * Real.exp (-(2*L)) := by ring
        _ ≤ Real.exp (2*L) * Real.exp (-(2*L)) :=
          mul_le_mul_of_nonneg_right hlarge (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add]; simp

/-- Averaging the fractional cover over one spine charges each capture either to
its link kernel, its increasing request event, or the exponentially small failure
allowance. The six probability inputs are the indicated interfaces, with the
request and failure estimates specialized to the fixed regime `h`. -/
theorem charge {n r k U : ℕ} {L z p m : ℝ}
    (h : Regime n 0 L z) (hband : Band n k L p) (hth : Threshold n U L p)
    (hm : 1 ≤ m) (hr : r ≤ n^12)
    (A : Fin r → Finset (Fin n) → Prop) (X : Finset (Fin n))
    (hx : (3/4-2/L)*(n:ℝ) ≤ X.card) (b a t : Fin n) (hv : Valid X b a t)
    (hcover : ∀ R, Fits X b a t R →
      m ≤ ∑ i, if Capture (A i) X z b a t R then (1:ℝ) else 0)
    (hrequest : ∀ {k U : ℕ} {p : ℝ}, Band n k L p → Threshold n U L p →
      ∀ (A : Finset (Fin n) → Prop) (X : Finset (Fin n)) (b a t : Fin n),
      Valid X b a t → prob (4*p) (Request A X z k U b a t) ≤ penalty A X z p U b a t)
    (hfailure : ∀ {k U : ℕ} {p q : ℝ}, Band n k L p → Threshold n U L p →
      ∀ (A : Finset (Fin n) → Prop) (X W : Finset (Fin n)) (b a t : Fin n),
      Valid X b a t → W ⊆ X → a ∉ W → b ∉ W → 5*n ≤ 8*W.card →
      ((X \ W).card : ℝ) ≤ (1-1/L)*U + 3 → p ≤ q → q ≤ 2*p →
      prob q (fun Y => Failure A X z k U b a t (Y ∩ W)) ≤
        3 * Real.exp (-(p*U)/(10000*L)))
    (hmono : ∀ (F : Finset (Fin n) → Prop),
      (∀ ⦃s t⦄, s ⊆ t → F s → F t) →
      ∀ {p q : ℝ}, 0 ≤ p → p ≤ q → q ≤ 1 → prob p F ≤ prob q F)
    (hins : ∀ (v : Fin n) {p : ℝ}, 0 ≤ p → p ≤ 1 →
      ∀ (F : Finset (Fin n) → Prop),
      prob p (fun S => v ∈ S ∧ F (S.erase v)) =
        p * prob p (fun S => F (S.erase v)))
    (hsub : ∀ (W : Finset (Fin n)) {p : ℝ}, 0 ≤ p → p ≤ 1 →
      prob p (fun S => W ⊆ S) = p^W.card)
    (hcompl : ∀ {p : ℝ} (F : Finset (Fin n) → Prop),
      prob p (fun S => F Sᶜ) = prob (1-p) F) :
    (1-1/L)*m ≤ (∑ i, kernel (A i) X z p b a t) +
      ∑ i, penalty (A i) X z p U b a t := by
  obtain ⟨hL, hn, hp, hp4⟩ := charge_parameters h hband
  have hp1 : p ≤ 1 := by linarith
  have hL0 : 0 < L := by linarith
  let W := chargeGround X b a t
  have hW : W ⊆ X := Finset.sdiff_subset
  have ha : a ∉ W := by simp [W, chargeGround]
  have hb : b ∉ W := by simp [W, chargeGround]
  obtain ⟨hsize, hdel⟩ := charge_ground_bounds (U := U) hL hn X hx b a t hv
  have hf (i : Fin r) :
      prob p (fun Y => Failure (A i) X z k U b a t (Y ∩ W)) ≤
        3 * Real.exp (-(p*U)/(10000*L)) :=
    hfailure hband hth (A i) X W b a t hv hW ha hb hsize hdel le_rfl (by linarith)
  have hreq (i : Fin r) :
      prob p (Request (A i) X z k U b a t) ≤ penalty (A i) X z p U b a t := by
    calc
      _ ≤ prob (4*p) (Request (A i) X z k U b a t) :=
        hmono _ (charge_request_mono (A i) X z k U b a t) hp (by linarith) hp4
      _ ≤ _ := hrequest hband hth (A i) X b a t hv
  have hcap (i : Fin r) :
      prob p (fun Y => Capture (A i) X z b a t (Y ∩ W)) ≤
        3 * Real.exp (-(p*U)/(10000*L)) + penalty (A i) X z p U b a t +
          kernel (A i) X z p b a t := by
    calc
      _ ≤ prob p (fun Y => Failure (A i) X z k U b a t (Y ∩ W) ∨
          Request (A i) X z k U b a t Y ∨
          (Capture (A i) X z b a t (Y ∩ W) ∧
            ¬Disjoint (Y ∩ W) (link (A i) z b a))) :=
        charge_prob_mono hp hp1 (charge_decomposition (A i) X z k U b a t)
      _ ≤ prob p (fun Y => Failure (A i) X z k U b a t (Y ∩ W)) +
          prob p (Request (A i) X z k U b a t) +
          prob p (fun Y => Capture (A i) X z b a t (Y ∩ W) ∧
            ¬Disjoint (Y ∩ W) (link (A i) z b a)) :=
        charge_prob_three hp hp1 _ _ _
      _ ≤ _ := add_le_add (add_le_add (hf i) (hreq i))
        (charge_neighbor_bound hsub hcompl hins (A i) X z b a t hv hp hp1)
  have havg : m ≤ ∑ i, prob p (fun Y => Capture (A i) X z b a t (Y ∩ W)) := by
    calc
      m = ∑ Y : Finset (Fin n), Cap.bias p Y * m := by
        rw [← Finset.sum_mul, Cap.bias_sum, one_mul]
      _ ≤ ∑ Y : Finset (Fin n), Cap.bias p Y *
          (∑ i, if Capture (A i) X z b a t (Y ∩ W) then (1 : ℝ) else 0) := by
        apply Finset.sum_le_sum
        intro Y _
        exact mul_le_mul_of_nonneg_left
          (hcover _ (charge_fits X Y b a t)) (Cap.bias_nonneg hp hp1 Y)
      _ = _ := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        simp only [prob, mul_ite, mul_one, mul_zero]
  have hsum : m ≤ (r : ℝ) * (3 * Real.exp (-(p*U)/(10000*L))) +
      (∑ i, penalty (A i) X z p U b a t) + ∑ i, kernel (A i) X z p b a t := by
    calc
      m ≤ ∑ i, prob p (fun Y => Capture (A i) X z b a t (Y ∩ W)) := havg
      _ ≤ ∑ i, (3 * Real.exp (-(p*U)/(10000*L)) +
          penalty (A i) X z p U b a t + kernel (A i) X z p b a t) :=
        Finset.sum_le_sum fun i _ => hcap i
      _ = _ := by simp [Finset.sum_add_distrib]
  have hfail := charge_total_failure h hth hr
  have hscale := mul_le_mul_of_nonneg_left hm (show 0 ≤ (1 : ℝ)/L by positivity)
  nlinarith

end
end Lemmata.SpanningTreeXcLowerBound.Sharp
