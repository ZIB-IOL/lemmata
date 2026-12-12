module

public import Lemmata.SpanningTreeXcLowerBound.Sharp.Tags

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound.Sharp
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

private def errorWeight (A : Finset V → Prop) (X : Finset V) (z p : ℝ)
    (U : ℕ) (b a : V) : ℝ :=
  if eligible A z a ∧ eligible A z b then
    if 3 ≤ (forced A X b).card then (4*p)^((forced A X b).card - 1)
    else if rich A z a b then p*U
    else if exceptional A z a b then 10000*(p/z)
    else 10^10*(p/z)^2
  else 0

private def richErrors (A : Finset V → Prop) (z : ℝ) (b : V) : ℝ :=
  ∑ a : V, if eligible A z a ∧ eligible A z b ∧ rich A z a b then 1 else 0

private def exceptionalErrors (A : Finset V → Prop) (X : Finset V)
    (z : ℝ) (b : V) : ℝ :=
  if (forced A X b).card ≤ 2 then
    ∑ a ∈ forced A X b, if eligible A z a ∧ exceptional A z a b then 1 else 0
  else 0

private theorem errorWeight_nonneg (A : Finset V → Prop) (X : Finset V)
    {z p : ℝ} (U : ℕ) (hz : 0 < z) (hp : 0 < p) (b a : V) :
    0 ≤ errorWeight A X z p U b a := by
  unfold errorWeight
  split_ifs <;> positivity

private theorem richErrors_nonneg (A : Finset V → Prop) (z : ℝ) (b : V) :
    0 ≤ richErrors A z b := by
  unfold richErrors
  exact Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity

private theorem exceptionalErrors_nonneg (A : Finset V → Prop) (X : Finset V)
    (z : ℝ) (b : V) : 0 ≤ exceptionalErrors A X z b := by
  unfold exceptionalErrors
  split_ifs
  · exact Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
  · exact le_rfl

private theorem forced_subset_ground (A : Finset V → Prop) (X : Finset V) (b : V) :
    forced A X b ⊆ X :=
  (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)

private theorem penalty_le_errorWeight (A : Finset V → Prop) (X : Finset V)
    {z p : ℝ} (U : ℕ) (hz : 0 < z) (hp : 0 < p) (b a t : V) :
    penalty A X z p U b a t ≤ errorWeight A X z p U b a := by
  by_cases h : Live A X z b a t ∧ (missing A X b).card ≤ U ∧ Small A X U
  · have ha : eligible A z a := h.1.2.2.1
    have hb : eligible A z b := h.1.2.2.2.1
    simp [penalty, h, errorWeight, ha, hb]
  · simpa only [penalty, ite_eq_right h] using errorWeight_nonneg A X U hz hp b a

private theorem penalty_remove_tags (A : Finset V → Prop) (X : Finset V)
    {z p : ℝ} (U : ℕ) (hz : 0 < z) (hp : 0 < p) :
    spineSum X (penalty A X z p U) ≤
      (U : ℝ) * ∑ b ∈ X, ∑ a ∈ forced A X b, errorWeight A X z p U b a := by
  unfold spineSum
  calc
    _ ≤ ∑ b ∈ X, ∑ a ∈ X,
        if a ∈ forced A X b then (U : ℝ) * errorWeight A X z p U b a else 0 := by
      apply Finset.sum_le_sum
      intro b hb
      apply Finset.sum_le_sum
      intro a haX
      by_cases ha : a ∈ forced A X b
      · simp only [ite_eq_left ha]
        by_cases he : (missing A X b).card ≤ U
        · calc
            _ ≤ ∑ t ∈ X, if t ∈ missing A X b then errorWeight A X z p U b a else 0 := by
              apply Finset.sum_le_sum
              intro t htX
              by_cases ht : t ∈ missing A X b
              · simp only [ite_eq_left ht]
                split_ifs
                · exact penalty_le_errorWeight A X U hz hp b a t
                · exact errorWeight_nonneg A X U hz hp b a
              · simp [penalty, Live, ht]
            _ = ((missing A X b).card : ℝ) * errorWeight A X z p U b a := by
              rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr
                (show missing A X b ⊆ X from Finset.filter_subset _ _)]
              simp
            _ ≤ (U : ℝ) * errorWeight A X z p U b a :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast he)
                (errorWeight_nonneg A X U hz hp b a)
        · simpa [penalty, he] using
            mul_nonneg (Nat.cast_nonneg U) (errorWeight_nonneg A X U hz hp b a)
      · simp [penalty, Live, ha]
    _ = (U : ℝ) * ∑ b ∈ X, ∑ a ∈ forced A X b, errorWeight A X z p U b a := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b hb
      rw [Finset.sum_ite_mem,
        Finset.inter_eq_right.mpr (forced_subset_ground A X b), Finset.mul_sum]

private theorem large_forced_weight {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1/16)
    (d : ℕ) (hd : 3 ≤ d) : (d : ℝ) * (4*p)^(d-1) ≤ 100*p^2 := by
  induction d, hd using Nat.le_induction with
  | base => norm_num; nlinarith [sq_nonneg p]
  | succ d hd ih =>
    have hdR : (3 : ℝ) ≤ d := by exact_mod_cast hd
    have hstep : ((d : ℝ) + 1) * (4*p) ≤ d := by
      calc
        _ ≤ ((d : ℝ) + 1) * (1/4) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ ≤ d := by linarith
    have hpow : (4*p)^d = (4*p)^(d-1) * (4*p) := by
      conv_lhs => rw [show d = (d-1)+1 by omega]
      exact pow_succ _ _
    calc
      ((d+1 : ℕ) : ℝ) * (4*p)^(d+1-1) =
          (((d : ℝ)+1)*(4*p)) * (4*p)^(d-1) := by
        rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, hpow]
        ring
      _ ≤ (d : ℝ) * (4*p)^(d-1) :=
        mul_le_mul_of_nonneg_right hstep (by positivity)
      _ ≤ 100*p^2 := ih

private theorem low_errorWeight_le (A : Finset V → Prop) (X : Finset V)
    {z p : ℝ} (U : ℕ) (hz : 0 < z) (hp : 0 < p) (b a : V)
    (hd : ¬3 ≤ (forced A X b).card) :
    errorWeight A X z p U b a ≤
      10^10*(p/z)^2 +
        (p*U)*(if eligible A z a ∧ eligible A z b ∧ rich A z a b then 1 else 0) +
        (10000*(p/z))*(if eligible A z a ∧ exceptional A z a b then 1 else 0) := by
  have hK : 0 ≤ (10:ℝ)^10*(p/z)^2 := by positivity
  have hR : 0 ≤ p*(U:ℝ) := by positivity
  have hE : 0 ≤ 10000*(p/z) := by positivity
  by_cases he : eligible A z a ∧ eligible A z b
  · obtain ⟨ha, hb⟩ := he
    by_cases hr : rich A z a b <;> by_cases hx : exceptional A z a b
    all_goals simp [errorWeight, ha, hb, hd, hr, hx]
    all_goals linarith
  · simp only [errorWeight, ite_eq_right he]
    have hiR : 0 ≤ (if eligible A z a ∧ eligible A z b ∧ rich A z a b
        then (1:ℝ) else 0) := by split_ifs <;> norm_num
    have hiE : 0 ≤ (if eligible A z a ∧ exceptional A z a b
        then (1:ℝ) else 0) := by split_ifs <;> norm_num
    exact add_nonneg (add_nonneg hK (mul_nonneg hR hiR)) (mul_nonneg hE hiE)

private theorem errorWeight_sum_at (A : Finset V → Prop) (X : Finset V)
    {z p : ℝ} (U : ℕ) (hz : 0 < z) (hp : 0 < p) (hp1 : p ≤ 1/16) (b : V) :
    (∑ a ∈ forced A X b, errorWeight A X z p U b a) ≤
      100*p^2 + 2*(10^10*(p/z)^2) +
        (p*U)*richErrors A z b + (10000*(p/z))*exceptionalErrors A X z b := by
  have hR0 := richErrors_nonneg A z b
  have hE0 := exceptionalErrors_nonneg A X z b
  have hR : 0 ≤ (p*U)*richErrors A z b := by positivity
  have hE : 0 ≤ (10000*(p/z))*exceptionalErrors A X z b := by positivity
  by_cases hd : 3 ≤ (forced A X b).card
  · calc
      _ ≤ ∑ _a ∈ forced A X b, (4*p)^((forced A X b).card-1) := by
        apply Finset.sum_le_sum
        intro a ha
        unfold errorWeight
        split_ifs with he
        · rfl
        · positivity
      _ = ((forced A X b).card : ℝ) * (4*p)^((forced A X b).card-1) := by simp
      _ ≤ 100*p^2 := large_forced_weight hp hp1 _ hd
      _ ≤ _ := by nlinarith [sq_nonneg (p/z)]
  · have hd2 : (forced A X b).card ≤ 2 := by omega
    have hdR : ((forced A X b).card : ℝ) ≤ 2 := by exact_mod_cast hd2
    have hrich : (∑ a ∈ forced A X b,
        if eligible A z a ∧ eligible A z b ∧ rich A z a b then (1:ℝ) else 0) ≤
        richErrors A z b := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      intro a ha hna
      split_ifs <;> norm_num
    calc
      _ ≤ ∑ a ∈ forced A X b,
          (10^10*(p/z)^2 +
            (p*U)*(if eligible A z a ∧ eligible A z b ∧ rich A z a b then 1 else 0) +
            (10000*(p/z))*(if eligible A z a ∧ exceptional A z a b then 1 else 0)) := by
        exact Finset.sum_le_sum fun a _ => low_errorWeight_le A X U hz hp b a hd
      _ = ((forced A X b).card : ℝ)*(10^10*(p/z)^2) +
          (p*U)*(∑ a ∈ forced A X b,
            if eligible A z a ∧ eligible A z b ∧ rich A z a b then 1 else 0) +
          (10000*(p/z))*exceptionalErrors A X z b := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
          nsmul_eq_mul, exceptionalErrors, ite_eq_left hd2]
        ring
      _ ≤ 2*(10^10*(p/z)^2) +
          (p*U)*richErrors A z b + (10000*(p/z))*exceptionalErrors A X z b := by
        gcongr
      _ ≤ _ := by nlinarith [sq_nonneg p]

private theorem richErrors_sum (A : Finset V → Prop) (X : Finset V) (z : ℝ)
    (hrich : (∑ a : V, if eligible A z a then
      (((Finset.univ.filter fun b => eligible A z b ∧ rich A z a b).card):ℝ)
      else 0) ≤ 100/z^3) :
    (∑ b ∈ X, richErrors A z b) ≤ 100/z^3 := by
  calc
    _ ≤ ∑ b : V, richErrors A z b :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun b _ _ => richErrors_nonneg A z b)
    _ = ∑ a : V, if eligible A z a then
        (((Finset.univ.filter fun b => eligible A z b ∧ rich A z a b).card):ℝ)
        else 0 := by
      unfold richErrors
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a haV
      by_cases ha : eligible A z a <;> simp [ha]
    _ ≤ 100/z^3 := hrich

private theorem exceptionalErrors_le_two (A : Finset V → Prop) (X : Finset V)
    (z : ℝ) (b : V) : exceptionalErrors A X z b ≤ 2 := by
  unfold exceptionalErrors
  split_ifs with hd
  · calc
      _ ≤ ∑ _a ∈ forced A X b, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro a ha
        split_ifs <;> norm_num
      _ = ((forced A X b).card : ℝ) := by simp
      _ ≤ 2 := by exact_mod_cast hd
  · norm_num

private theorem exceptionalErrors_cover (A : Finset V → Prop) (X C : Finset V)
    (z : ℝ)
    (hcover : ∀ b ∈ X, ∀ a ∈ forced A X b, b ∈ C ∨ a ∈ C)
    (b : V) (hb : b ∈ X) :
    exceptionalErrors A X z b ≤ (if b ∈ C then 2 else 0) +
      ∑ a ∈ C, if eligible A z a ∧ exceptional A z a b then 1 else 0 := by
  have hnonneg : 0 ≤ ∑ a ∈ C,
      if eligible A z a ∧ exceptional A z a b then (1:ℝ) else 0 :=
    Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
  by_cases hbC : b ∈ C
  · simp only [ite_eq_left hbC]
    exact (exceptionalErrors_le_two A X z b).trans (le_add_of_nonneg_right hnonneg)
  · simp only [ite_eq_right hbC, zero_add]
    unfold exceptionalErrors
    split_ifs
    · apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro a ha
        exact (hcover b hb a ha).resolve_left hbC
      · intro a ha hna
        split_ifs <;> norm_num
    · exact hnonneg

private theorem exceptionalErrors_sum (A : Finset V → Prop) (X C : Finset V)
    {z : ℝ} (U : ℕ) (hz : 0 < z) (hz1 : z ≤ 1/4)
    (hC : C.card ≤ 8*U)
    (hcover : ∀ b ∈ X, ∀ a ∈ forced A X b, b ∈ C ∨ a ∈ C)
    (hexc : ∀ a : V, eligible A z a →
      ((Finset.univ.filter (exceptional A z a)).card : ℝ) ≤ 20/z^3) :
    (∑ b ∈ X, exceptionalErrors A X z b) ≤ 200*(U:ℝ)/z^3 := by
  have hsmall : (∑ b ∈ X, if b ∈ C then (2:ℝ) else 0) ≤ 2*(C.card : ℝ) := by
    calc
      _ ≤ ∑ b : V, if b ∈ C then (2:ℝ) else 0 := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        intro b hb hnb
        split_ifs <;> norm_num
      _ = 2*(C.card : ℝ) := by rw [Finset.sum_ite_mem]; simp [mul_comm]
  have hrow (a : V) : (∑ b ∈ X,
      if eligible A z a ∧ exceptional A z a b then (1:ℝ) else 0) ≤ 20/z^3 := by
    by_cases ha : eligible A z a
    · calc
        _ ≤ ∑ b : V, if eligible A z a ∧ exceptional A z a b then (1:ℝ) else 0 := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          intro b hb hnb
          split_ifs <;> norm_num
        _ = ((Finset.univ.filter (exceptional A z a)).card : ℝ) := by simp [ha]
        _ ≤ 20/z^3 := hexc a ha
    · simp only [ha, false_and, ite_false, Finset.sum_const_zero]
      positivity
  have hrows : (∑ a ∈ C, ∑ b ∈ X,
      if eligible A z a ∧ exceptional A z a b then (1:ℝ) else 0) ≤
      (C.card : ℝ)*(20/z^3) := by
    calc
      _ ≤ ∑ _a ∈ C, (20:ℝ)/z^3 := Finset.sum_le_sum fun a _ => hrow a
      _ = _ := by simp
  have hCR : (C.card : ℝ) ≤ 8*(U:ℝ) := by exact_mod_cast hC
  have hz3 : 0 < z^3 := by positivity
  have hz3le : z^3 ≤ 1 := pow_le_one₀ hz.le (by linarith)
  have hconst : 2+20/z^3 ≤ 25/z^3 := by
    apply (le_div_iff₀ hz3).2
    rw [add_mul, div_mul_cancel₀ _ hz3.ne']
    linarith
  calc
    _ ≤ ∑ b ∈ X, ((if b ∈ C then 2 else 0) +
        ∑ a ∈ C, if eligible A z a ∧ exceptional A z a b then 1 else 0) :=
      Finset.sum_le_sum fun b hb => exceptionalErrors_cover A X C z hcover b hb
    _ = (∑ b ∈ X, if b ∈ C then (2:ℝ) else 0) +
        ∑ a ∈ C, ∑ b ∈ X, if eligible A z a ∧ exceptional A z a b then 1 else 0 := by
      rw [Finset.sum_add_distrib, Finset.sum_comm]
    _ ≤ 2*(C.card : ℝ) + (C.card : ℝ)*(20/z^3) := add_le_add hsmall hrows
    _ = (C.card : ℝ)*(2+20/z^3) := by ring
    _ ≤ (8*(U:ℝ))*(2+20/z^3) := mul_le_mul_of_nonneg_right hCR (by positivity)
    _ ≤ (8*(U:ℝ))*(25/z^3) := mul_le_mul_of_nonneg_left hconst (by positivity)
    _ = 200*(U:ℝ)/z^3 := by ring

private theorem error_arithmetic {z p : ℝ} (n u : ℝ)
    (hn : 0 ≤ n) (hu : 0 ≤ u) (hz : 0 < z) (hz1 : z ≤ 1/4) (hp : 0 < p) :
    u * (n*(100*p^2 + 2*(10^10*(p/z)^2)) +
      (p*u)*(100/z^3) + (10000*(p/z))*(200*u/z^3)) ≤
      10^12 * (n*u*(p/z)^2 + u^2*p/z^4) := by
  have hzle : z ≤ 1 := by linarith
  have hpz : p ≤ p/z := by
    apply (le_div_iff₀ hz).2
    simpa using mul_le_mul_of_nonneg_left hzle hp.le
  have hpz2 : p^2 ≤ (p/z)^2 := by gcongr
  have hbase : 100*p^2 + 2*(10^10*(p/z)^2) ≤ 10^11*(p/z)^2 := by
    nlinarith [sq_nonneg (p/z)]
  have hz43 : z^4 ≤ z^3 := by
    calc
      z^4 = z^3*z := pow_succ _ _
      _ ≤ z^3*1 := mul_le_mul_of_nonneg_left hzle (by positivity)
      _ = z^3 := mul_one _
  have hrich : (p*u)*(100/z^3) ≤ 100*u*p/z^4 := by
    calc
      _ ≤ (p*u)*(100/z^4) := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left (by norm_num) (by positivity) hz43) (by positivity)
      _ = _ := by ring
  have hexc : (10000*(p/z))*(200*u/z^3) = 2000000*u*p/z^4 := by
    field_simp
    ring
  calc
    _ ≤ u * (n*(10^11*(p/z)^2) + 100*u*p/z^4 + 2000000*u*p/z^4) := by
      apply mul_le_mul_of_nonneg_left _ hu
      rw [hexc]
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hbase hn) hrich) le_rfl
    _ = 10^11*(n*u*(p/z)^2) + 2000100*(u^2*p/z^4) := by ring
    _ ≤ 10^12 * (n*u*(p/z)^2 + u^2*p/z^4) := by
      have hfirst : 0 ≤ n*u*(p/z)^2 := by positivity
      have hsecond : 0 ≤ u^2*p/z^4 := by positivity
      nlinarith

/-- The total small-tag penalty is controlled by the ordinary contribution and
    the exceptional/rich pairs charged to a small implication cover. -/
theorem penalty_sum (A : Finset V → Prop) (X : Finset V) {z p : ℝ} (U : ℕ)
    (hz : 0 < z) (hz1 : z ≤ 1/4) (hp : 0 < p) (hp1 : p ≤ 1/16)
    (hexc : ∀ a : V, eligible A z a →
      ((Finset.univ.filter (exceptional A z a)).card : ℝ) ≤ 20/z^3)
    (hrich : (∑ a : V, if eligible A z a then
      (((Finset.univ.filter fun b => eligible A z b ∧ rich A z a b).card):ℝ)
      else 0) ≤ 100/z^3) :
    spineSum X (penalty A X z p U) ≤ 10^12 *
      ((Fintype.card V : ℝ) * (U:ℝ) * (p/z)^2 + (U:ℝ)^2 * p / z^4) := by
  by_cases hs : Small A X U
  · obtain ⟨C, hC, hcover⟩ := hs
    have hR := richErrors_sum A X z hrich
    have hE := exceptionalErrors_sum A X C U hz hz1 hC hcover hexc
    have hX : (X.card : ℝ) ≤ (Fintype.card V : ℝ) := by
      exact_mod_cast Finset.card_le_univ X
    have hpair : (∑ b ∈ X, ∑ a ∈ forced A X b, errorWeight A X z p U b a) ≤
        (Fintype.card V : ℝ)*(100*p^2 + 2*(10^10*(p/z)^2)) +
          (p*U)*(100/z^3) + (10000*(p/z))*(200*(U:ℝ)/z^3) := by
      calc
        _ ≤ ∑ b ∈ X, (100*p^2 + 2*(10^10*(p/z)^2) +
            (p*U)*richErrors A z b + (10000*(p/z))*exceptionalErrors A X z b) :=
          Finset.sum_le_sum fun b _ => errorWeight_sum_at A X U hz hp hp1 b
        _ = (X.card : ℝ)*(100*p^2 + 2*(10^10*(p/z)^2)) +
            (p*U)*(∑ b ∈ X, richErrors A z b) +
            (10000*(p/z))*(∑ b ∈ X, exceptionalErrors A X z b) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
            nsmul_eq_mul]
          ring
        _ ≤ _ := by gcongr
    calc
      _ ≤ (U:ℝ) * ∑ b ∈ X, ∑ a ∈ forced A X b, errorWeight A X z p U b a :=
        penalty_remove_tags A X U hz hp
      _ ≤ (U:ℝ) * ((Fintype.card V : ℝ)*(100*p^2 + 2*(10^10*(p/z)^2)) +
          (p*U)*(100/z^3) + (10000*(p/z))*(200*(U:ℝ)/z^3)) :=
        mul_le_mul_of_nonneg_left hpair (Nat.cast_nonneg U)
      _ ≤ _ := error_arithmetic _ _ (Nat.cast_nonneg _) (Nat.cast_nonneg _) hz hz1 hp
  · have hzero : spineSum X (penalty A X z p U) = 0 := by
      simp [spineSum, penalty, hs]
    rw [hzero]
    positivity

end
end Lemmata.SpanningTreeXcLowerBound.Sharp
