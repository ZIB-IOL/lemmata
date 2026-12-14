module

public import Lemmata.SpanningTreeXcLowerBound.Sharp.Densities
public import Lemmata.SpanningTreeXcLowerBound.Cap.Bias
public import Lemmata.SpanningTreeXcLowerBound.Proof.Matching

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound.Sharp
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The Bernoulli mass on a specified finite ground. -/
private def boostMass (p : ℝ) (W : Finset V) (F : Finset V → Prop) : ℝ :=
  ∑ S ∈ W.powerset, if F S then p ^ S.card * (1-p) ^ (W.card-S.card) else 0

omit [DecidableEq V] in
private theorem boostMass_univ (p : ℝ) (F : Finset V → Prop) :
    boostMass p Finset.univ F = prob p F := by
  simp [boostMass, prob, Cap.bias]

omit [Fintype V] [DecidableEq V] in
private theorem boostMass_true (p : ℝ) (W : Finset V) :
    boostMass p W (fun _ => True) = 1 := by
  simp only [boostMass, ite_true]
  rw [Finset.sum_pow_mul_eq_add_pow]
  simp

omit [Fintype V] in
private theorem boostMass_insert (p : ℝ) (F : Finset V → Prop)
    {W : Finset V} {a : V} (ha : a ∉ W) :
    boostMass p (insert a W) F =
      (1-p) * boostMass p W F + p * boostMass p W (fun S => F (insert a S)) := by
  unfold boostMass
  rw [Finset.sum_powerset_insert ha, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro S hS
    have hc := Finset.card_le_card (Finset.mem_powerset.mp hS)
    have he : W.card + 1 - S.card = (W.card-S.card)+1 := by omega
    simp only [Finset.card_insert_of_notMem ha, he, pow_succ]
    split_ifs <;> ring
  · apply Finset.sum_congr rfl
    intro S hS
    have has : a ∉ S := fun h => ha (Finset.mem_powerset.mp hS h)
    simp only [Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem has,
      Nat.add_sub_add_right, pow_succ]
    split_ifs <;> ring

omit [Fintype V] in
private theorem boostMass_disjoint (p : ℝ) (W R : Finset V) :
    boostMass p W (fun S => Disjoint R S) = (1-p) ^ (W ∩ R).card := by
  induction W using Finset.induction_on with
  | empty => simp [boostMass]
  | @insert a W ha ih =>
    rw [boostMass_insert p _ ha]
    by_cases har : a ∈ R
    · have hzero : boostMass p W (fun S => Disjoint R (insert a S)) = 0 := by
        simp [boostMass, Finset.disjoint_insert_right, har]
      rw [hzero, ih, Finset.insert_inter_of_mem har,
        Finset.card_insert_of_notMem (by simp [ha]), pow_succ]
      ring
    · have heq : boostMass p W (fun S => Disjoint R (insert a S)) =
          boostMass p W (fun S => Disjoint R S) := by
        apply congrArg (boostMass p W)
        funext S
        exact propext (Finset.disjoint_insert_right.trans (and_iff_right har))
      rw [heq, ih, Finset.insert_inter_of_notMem har]
      ring

private def boostAvoid (es : List (V × V)) (S : Finset V) : Prop :=
  ∀ e ∈ es, ¬(e.1 ∈ S ∧ e.2 ∈ S)

omit [Fintype V] in
private theorem boost_endpoints {W : Finset V} {es : List (V × V)} (hm : Packed W es) :
    ∀ e ∈ es, e.1 ∈ W ∧ e.2 ∈ W := by
  induction hm with
  | nil => simp
  | add a b hab ha hb hm ih =>
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · simp
    · obtain ⟨hl, hr⟩ := ih e he
      simp [hl, hr]

omit [Fintype V] in
private theorem boost_packed_enlarge {W T : Finset V} {es : List (V × V)}
    (hm : Packed W es) (hWT : W ⊆ T) : Packed T es := by
  induction hm generalizing T with
  | nil => exact .nil _
  | @add W es a b hab ha hb hm ih =>
    have haT : a ∈ T := hWT (by simp)
    have hbT : b ∈ T := hWT (by simp)
    have hsub : W ⊆ (T.erase a).erase b := by
      intro x hx
      simp only [Finset.mem_erase]
      exact ⟨(ne_of_mem_of_not_mem hx hb), (ne_of_mem_of_not_mem hx ha),
        hWT (by simp [hx])⟩
    have H := Packed.add a b hab (by simp) (by simp) (ih hsub)
    have heq : insert a (insert b ((T.erase a).erase b)) = T := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_erase]
      grind
    rwa [heq] at H

omit [Fintype V] in
private theorem boostMass_avoid (p : ℝ) {W : Finset V} {es : List (V × V)}
    (hm : Packed W es) : boostMass p W (boostAvoid es) = (1-p^2)^es.length := by
  induction hm with
  | nil W => simpa [boostMass, boostAvoid] using boostMass_true p W
  | @add W es a b hab ha hb hm ih =>
    have old {z : V} (hz : z ∉ W) (S : Finset V) :
        boostAvoid es (insert z S) ↔ boostAvoid es S := by
      unfold boostAvoid
      have H := boost_endpoints hm
      constructor <;> intro H' e he
      all_goals
        have hlz : e.1 ≠ z := fun eq => hz (eq ▸ (H e he).1)
        have hrz : e.2 ≠ z := fun eq => hz (eq ▸ (H e he).2)
        simpa [hlz, hrz] using H' e he
    have cons (S : Finset V) :
        boostAvoid ((a,b)::es) S ↔ ¬(a ∈ S ∧ b ∈ S) ∧ boostAvoid es S := by
      simp [boostAvoid]
    have step : boostMass p (insert a (insert b W)) (boostAvoid ((a,b)::es)) =
        (1-p^2) * boostMass p W (boostAvoid es) := by
      rw [boostMass_insert p _ (by simp [ha, hab] : a ∉ insert b W)]
      rw [boostMass_insert p _ hb, boostMass_insert p _ hb]
      unfold boostMass
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro S hS
      have has : a ∉ S := fun h => ha (Finset.mem_powerset.mp hS h)
      have hbs : b ∉ S := fun h => hb (Finset.mem_powerset.mp hS h)
      simp only [cons, old ha, old hb, Finset.mem_insert, has, hbs,
        hab, Ne.symm hab]
      simp only [false_or, true_or, not_false_eq_true, not_true_eq_false,
        true_and, false_and, and_false, and_true, ite_false]
      split_ifs <;> ring
    rw [step, ih]
    simp only [List.length_cons, pow_succ]
    ring

omit [DecidableEq V] in
private theorem boost_prob_compl (p : ℝ) (F : Finset V → Prop) :
    prob p (fun S => ¬F S) = 1 - prob p F := by
  have h : prob p F + prob p (fun S => ¬F S) = 1 := by
    unfold prob
    rw [← Finset.sum_add_distrib, ← Cap.bias_sum (V := V) p]
    apply Finset.sum_congr rfl
    intro S _
    by_cases h : F S <;> simp [h]
  linarith

private theorem boost_prob_single_hit (p : ℝ) (W : Finset V) :
    prob p (fun S => ∃ a ∈ W, a ∈ S) = 1-(1-p)^W.card := by
  have h := boostMass_disjoint p (Finset.univ : Finset V) W
  rw [boostMass_univ] at h
  simp only [Finset.univ_inter] at h
  rw [← h, ← boost_prob_compl]
  congr 1
  funext S
  simp [Finset.disjoint_left]

private theorem boost_prob_matching_hit (p : ℝ) {W : Finset V} {es : List (V × V)}
    (hm : Packed W es) :
    prob p (fun S => ∃ e ∈ es, e.1 ∈ S ∧ e.2 ∈ S) = 1-(1-p^2)^es.length := by
  have h := boostMass_avoid p (boost_packed_enlarge hm (Finset.subset_univ W))
  rw [boostMass_univ] at h
  rw [← h, ← boost_prob_compl]
  congr 1
  funext S
  simp [boostAvoid]

omit [DecidableEq V] in
private theorem boost_prob_nonneg {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (F : Finset V → Prop) : 0 ≤ prob p F := by
  apply Finset.sum_nonneg
  intro S _
  split_ifs
  · exact Cap.bias_nonneg hp hp1 S
  · exact le_rfl

omit [DecidableEq V] in
private theorem boost_prob_event_mono {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (F G : Finset V → Prop) (hFG : ∀ S, F S → G S) : prob p F ≤ prob p G := by
  apply Finset.sum_le_sum
  intro S _
  by_cases hF : F S
  · simp [hF, hFG S hF]
  · simp only [hF, ite_false]
    split_ifs
    · exact Cap.bias_nonneg hp hp1 S
    · exact le_rfl

omit [Fintype V] in
private theorem boost_extends_mono (A : Finset V → Prop) (I : Finset V) :
    ∀ ⦃s t : Finset V⦄, s ⊆ t → Extends A I s → Extends A I t := by
  rintro s t hst ⟨S, hA, hI, hS⟩
  exact ⟨S, hA, hI, hS.trans (Finset.union_subset_union (by rfl) hst)⟩

omit [Fintype V] in
private theorem boost_completion (A : Finset V → Prop) {I J s t : Finset V}
    (hIJ : I ⊆ J) (hJ : J ⊆ I ∪ s) (h : Extends A J t) :
    Extends A I (s ∪ t) := by
  obtain ⟨S, hA, hJS, hS⟩ := h
  refine ⟨S, hA, hIJ.trans hJS, hS.trans ?_⟩
  rw [← Finset.union_assoc]
  exact Finset.union_subset_union hJ (by rfl)

omit [Fintype V] [DecidableEq V] in
private theorem boost_numerical (n : ℕ) {x g : ℝ} (hx1 : x ≤ 1) (hg : 0 < g)
    (hsmall : g * (1-(1-x)^n) < g/2) : (n : ℝ) * x ≤ 1 := by
  by_contra! hn
  have he : (1-x)^n ≤ Real.exp (-(n : ℝ)*x) := by
    rw [show -(n : ℝ)*x = (n : ℝ)*(-x) by ring, Real.exp_nat_mul]
    apply pow_le_pow_left₀ (by linarith) _ n
    linarith [Real.add_one_le_exp (-x)]
  have hh : (1-x)^n < 1/2 :=
    (he.trans (Real.exp_le_exp.mpr (by linarith))).trans_lt Real.exp_neg_one_lt_half
  nlinarith [mul_lt_mul_of_pos_left hh hg]

section ProbabilityLaws

variable
  (hmono : ∀ (F : Finset V → Prop),
    (∀ ⦃s t : Finset V⦄, s ⊆ t → F s → F t) →
    ∀ {p q : ℝ}, 0 ≤ p → p ≤ q → q ≤ 1 → prob p F ≤ prob q F)
  (hunion : ∀ (F : Finset V → Prop) (p q : ℝ),
    (∑ s : Finset V, Cap.bias p s * prob q (fun t => F (s ∪ t))) =
      prob (p+q-p*q) F)

include hmono hunion

/-- A successful first sample can be completed by an independent second sample. -/
private theorem boost_density_lower (A : Finset V → Prop) (I : Finset V)
    (H : Finset V → Prop) {z g : ℝ} (hz : 0 < z) (hz1 : z ≤ 1/2)
    (hH : ∀ s, H s → g ≤ prob z (fun t => Extends A I (s ∪ t))) :
    g * prob z H ≤ density A (2*z) I := by
  have hz01 : z ≤ 1 := by linarith
  calc
    g * prob z H = ∑ s : Finset V, Cap.bias z s * (if H s then g else 0) := by
      unfold prob
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      split_ifs <;> ring
    _ ≤ ∑ s : Finset V, Cap.bias z s * prob z (fun t => Extends A I (s ∪ t)) := by
      apply Finset.sum_le_sum
      intro s _
      apply mul_le_mul_of_nonneg_left _ (Cap.bias_nonneg hz.le hz01 s)
      split_ifs with hs
      · exact hH s hs
      · exact boost_prob_nonneg hz.le hz01 _
    _ = prob (z+z-z*z) (Extends A I) := hunion (Extends A I) z z
    _ ≤ density A (2*z) I := by
      apply hmono (Extends A I) (boost_extends_mono A I)
      · nlinarith [mul_nonneg hz.le (show 0 ≤ 1-z by linarith)]
      · nlinarith [sq_nonneg z]
      · linarith

/-- Many robust singleton extensions force the doubled-rate completion density up. -/
theorem boost_single (A : Finset V → Prop) (I W : Finset V) {z g : ℝ}
    (hz : 0 < z) (hz1 : z ≤ 1/2) (hg : 0 < g)
    (hall : ∀ a ∈ W, g ≤ density A z (insert a I))
    (hsmall : density A (2*z) I < g/2) : (W.card : ℝ) * z ≤ 1 := by
  have hlow := boost_density_lower hmono hunion A I
    (fun s => ∃ a ∈ W, a ∈ s) hz hz1 (by
      rintro s ⟨a, ha, has⟩
      refine (hall a ha).trans ?_
      apply boost_prob_event_mono hz.le (by linarith) (Extends A (insert a I))
        (fun t => Extends A I (s ∪ t))
      intro t ht
      exact boost_completion A (Finset.subset_insert a I)
        (Finset.insert_subset (Finset.mem_union_right I has) Finset.subset_union_left) ht)
  rw [boost_prob_single_hit] at hlow
  exact boost_numerical W.card (by linarith) hg (hlow.trans_lt hsmall)

/-- The same promotion for pairwise-disjoint pairs, with one hit costing `z^2`. -/
theorem boost_matching (A : Finset V → Prop) (I W : Finset V)
    (es : List (V × V)) (hm : Packed W es) {z g : ℝ}
    (hz : 0 < z) (hz1 : z ≤ 1/2) (hg : 0 < g)
    (hall : ∀ e ∈ es, g ≤ density A z (insert e.1 (insert e.2 I)))
    (hsmall : density A (2*z) I < g/2) : (es.length : ℝ) * z^2 ≤ 1 := by
  have hlow := boost_density_lower hmono hunion A I
    (fun s => ∃ e ∈ es, e.1 ∈ s ∧ e.2 ∈ s) hz hz1 (by
      rintro s ⟨e, he, h₁, h₂⟩
      refine (hall e he).trans ?_
      apply boost_prob_event_mono hz.le (by linarith)
        (Extends A (insert e.1 (insert e.2 I))) (fun t => Extends A I (s ∪ t))
      intro t ht
      exact boost_completion A
        ((Finset.subset_insert e.2 I).trans (Finset.subset_insert e.1 _))
        (Finset.insert_subset (Finset.mem_union_right I h₁)
          (Finset.insert_subset (Finset.mem_union_right I h₂) Finset.subset_union_left)) ht)
  rw [boost_prob_matching_hit z hm] at hlow
  exact boost_numerical es.length (by nlinarith) hg (hlow.trans_lt hsmall)

end ProbabilityLaws

end
end Lemmata.SpanningTreeXcLowerBound.Sharp
