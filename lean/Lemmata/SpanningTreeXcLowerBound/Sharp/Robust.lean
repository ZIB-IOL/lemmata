module

public import Lemmata.SpanningTreeXcLowerBound.Sharp.Densities
public import Lemmata.SpanningTreeXcLowerBound.Cap.Bias
public import Lemmata.SpanningTreeXcLowerBound.Proof.Matching

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound.Sharp
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

variable
  (hsingle : ∀ (A : Finset V → Prop) (I W : Finset V) {z g : ℝ},
    0 < z → z ≤ 1/2 → 0 < g →
    (∀ a ∈ W, g ≤ density A z (insert a I)) →
    density A (2*z) I < g/2 → (W.card : ℝ) * z ≤ 1)
  (hmatch : ∀ (A : Finset V → Prop) (I W : Finset V) (es : List (V × V)),
    Packed W es → ∀ {z g : ℝ}, 0 < z → z ≤ 1/2 → 0 < g →
    (∀ e ∈ es, g ≤ density A z (insert e.1 (insert e.2 I))) →
    density A (2*z) I < g/2 → (es.length : ℝ) * z^2 ≤ 1)
  (hmono : ∀ (F : Finset V → Prop),
    (∀ ⦃s t⦄, s ⊆ t → F s → F t) →
    ∀ {p q : ℝ}, 0 ≤ p → p ≤ q → q ≤ 1 → prob p F ≤ prob q F)

private theorem pair_swap {A : Finset V → Prop} {z : ℝ} {a b : V}
    (h : pair A z a b) : pair A z b a := by
  exact ⟨h.1.symm, by simpa only [Finset.pair_comm] using h.2⟩

private theorem triple_swap {A : Finset V → Prop} {z : ℝ} {a b c : V}
    (h : triple A z a b c) : triple A z a c b := by
  refine ⟨h.2.1, h.1, h.2.2.1.symm, ?_⟩
  simpa only [Finset.insert_comm, Finset.pair_comm] using h.2.2.2

private theorem triple_rotate {A : Finset V → Prop} {z : ℝ} {a b c : V}
    (h : triple A z a b c) : triple A z c a b := by
  refine ⟨h.2.1.symm, h.2.2.1.symm, h.1, ?_⟩
  have heq : ({c,a,b} : Finset V) = {a,b,c} := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  rw [heq]
  exact h.2.2.2

include hsingle in
private theorem pair_degree (A : Finset V → Prop) {z : ℝ}
    (hz : 0 < z) (hz1 : z ≤ 1/4) (a : V) (ha : eligible A z a) :
    ((Finset.univ.filter (pair A z a)).card : ℝ) * z ≤ 1/2 := by
  have h := hsingle A {a} (Finset.univ.filter (pair A z a))
    (z := 2*z) (g := 1/64) (by positivity) (by linarith) (by norm_num)
    (fun b hb => by
      have hp := (Finset.mem_filter.mp hb).2
      simpa only [Finset.pair_comm] using hp.2)
    (by
      have ha' : density A (4*z) {a} < 1/128 := ha
      simpa only [show (1 / (64 : ℝ)) / 2 = 1/128 by norm_num,
        show (2 : ℝ) * (2*z) = 4*z by ring] using ha')
  nlinarith

include hsingle in
private theorem nonpair_degree (A : Finset V → Prop) {z : ℝ}
    (hz : 0 < z) (hz1 : z ≤ 1/4) (a b : V) (hab : ¬pair A z a b) :
    ((Finset.univ.filter (triple A z a b)).card : ℝ) * z ≤ 1 := by
  by_cases hne : a = b
  · subst b
    have he : Finset.univ.filter (triple A z a a) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro c _ hc
      exact hc.1 rfl
    rw [he]
    norm_num
  · have hsmall : density A (2*z) {a,b} < 1/64 :=
      lt_of_not_ge (fun h => hab ⟨hne, h⟩)
    apply hsingle A {a,b} (Finset.univ.filter (triple A z a b))
      hz (by linarith) (by norm_num : (0 : ℝ) < 1/32)
    · intro c hc
      have ht := (Finset.mem_filter.mp hc).2
      have heq : insert c ({a,b} : Finset V) = {a,b,c} := by
        ext x
        simp only [Finset.mem_insert, Finset.mem_singleton]
        tauto
      rw [heq]
      exact ht.2.2.2
    · simpa only [show (1 / (32 : ℝ)) / 2 = 1/64 by norm_num] using hsmall

include hmono in
private theorem eligible_small (A : Finset V → Prop) {z : ℝ}
    (hz : 0 < z) (hz1 : z ≤ 1/4) (a : V) (ha : eligible A z a) :
    density A (2*z) {a} < 1/64 := by
  have hm : density A (2*z) {a} ≤ density A (4*z) {a} := by
    apply hmono (Extends A {a})
    · intro s t hst hs
      obtain ⟨S, hS, hI, hsub⟩ := hs
      exact ⟨S, hS, hI, hsub.trans (Finset.union_subset_union (Finset.Subset.refl _) hst)⟩
    · positivity
    · linarith
    · linarith
  have ha' : density A (4*z) {a} < 1/128 := ha
  linarith

include hmatch hmono in
private theorem triple_cover (A : Finset V → Prop) {z : ℝ}
    (hz : 0 < z) (hz1 : z ≤ 1/4) (a : V) (ha : eligible A z a)
    (W : Finset V) (E : Finset (V × V))
    (hW : ∀ e ∈ E, e.1 ∈ W ∧ e.2 ∈ W)
    (hE : ∀ e ∈ E, triple A z a e.1 e.2) :
    ∃ C : Finset V, C ⊆ W ∧ (C.card : ℝ) * z^2 ≤ 2 ∧
      ∀ e ∈ E, e.1 ∈ C ∨ e.2 ∈ C := by
  obtain ⟨es, C, hp, hes, hC, hc, hcover⟩ := matching_cover W E
    (fun e he => ⟨(hW e he).1, (hW e he).2, (hE e he).2.2.1⟩)
  have hm := hmatch A {a} W es hp hz (by linarith) (by norm_num : (0 : ℝ) < 1/32)
    (fun e he => by
      have ht := hE e (hes e he)
      have heq : insert e.1 (insert e.2 ({a} : Finset V)) = {a,e.1,e.2} := by
        ext x
        simp only [Finset.mem_insert, Finset.mem_singleton]
        tauto
      rw [heq]
      exact ht.2.2.2)
    (by
      simpa only [show (1 / (32 : ℝ)) / 2 = 1/64 by norm_num] using
        eligible_small hmono A hz hz1 a ha)
  refine ⟨C, hC, ?_, hcover⟩
  have hc' : (C.card : ℝ) ≤ 2 * es.length := by exact_mod_cast hc
  nlinarith [mul_le_mul_of_nonneg_right hc' (sq_nonneg z)]

include hsingle hmatch hmono in
/-- An eligible vertex has only cubically many exceptional partners. -/
theorem exceptional_count (A : Finset V → Prop) {z : ℝ}
    (hz : 0 < z) (hz1 : z ≤ 1/4) (a : V) (ha : eligible A z a) :
    ((Finset.univ.filter (exceptional A z a)).card : ℝ) ≤ 20/z^3 := by
  let N := Finset.univ.filter (pair A z a)
  let W := Finset.univ.filter (fun b => ¬pair A z a b)
  let T := fun b => Finset.univ.filter (triple A z a b)
  let E := (Finset.univ : Finset (V × V)).filter
    (fun e => e.1 ∈ W ∧ e.2 ∈ W ∧ triple A z a e.1 e.2)
  obtain ⟨C, hC, hc, hcover⟩ := triple_cover hmatch hmono A hz hz1 a ha W E
    (fun e he => ⟨(Finset.mem_filter.mp he).2.1, (Finset.mem_filter.mp he).2.2.1⟩)
    (fun e he => (Finset.mem_filter.mp he).2.2.2)
  have hsub : Finset.univ.filter (exceptional A z a) ⊆ N ∪ C ∪ C.biUnion T := by
    intro b hb
    have hb' := (Finset.mem_filter.mp hb).2
    by_cases hnb : pair A z a b
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnb⟩))
    · obtain h | ⟨v, ht, hnv⟩ := hb'
      · exact (hnb h).elim
      · have he : (b,v) ∈ E := by
          simp only [E, Finset.mem_filter, Finset.mem_univ, true_and, W]
          exact ⟨hnb, hnv, ht⟩
        rcases hcover (b,v) he with hbC | hvC
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ hbC)
        · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
            ⟨v, hvC, Finset.mem_filter.mpr ⟨Finset.mem_univ _, triple_swap ht⟩⟩)
  have hcard : (Finset.univ.filter (exceptional A z a)).card ≤
      N.card + C.card + ∑ c ∈ C, (T c).card := by
    calc
      _ ≤ (N ∪ C ∪ C.biUnion T).card := Finset.card_le_card hsub
      _ ≤ (N ∪ C).card + (C.biUnion T).card := Finset.card_union_le _ _
      _ ≤ (N.card + C.card) + ∑ c ∈ C, (T c).card :=
        Nat.add_le_add (Finset.card_union_le _ _) Finset.card_biUnion_le
  have hn : (N.card : ℝ) * z ≤ 1/2 := pair_degree hsingle A hz hz1 a ha
  have ht : (∑ c ∈ C, ((T c).card : ℝ)) * z ≤ C.card := by
    calc
      _ = ∑ c ∈ C, ((T c).card : ℝ) * z := Finset.sum_mul _ _ _
      _ ≤ ∑ _c ∈ C, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro c hcC
        exact nonpair_degree hsingle A hz hz1 a c (Finset.mem_filter.mp (hC hcC)).2
      _ = _ := by simp
  have hcard' : ((Finset.univ.filter (exceptional A z a)).card : ℝ) ≤
      (N.card : ℝ) + C.card + ∑ c ∈ C, ((T c).card : ℝ) := by
    exact_mod_cast hcard
  apply (le_div_iff₀ (pow_pos hz 3)).mpr
  have h1 := mul_le_mul_of_nonneg_right hn (sq_nonneg z)
  have h2 := mul_le_mul_of_nonneg_right hc hz.le
  have h3 := mul_le_mul_of_nonneg_right ht (sq_nonneg z)
  have h4 := mul_le_mul_of_nonneg_right hcard' (pow_nonneg hz.le 3)
  have hzsq : z^2 ≤ 1 := by nlinarith
  nlinarith

include hsingle in
private theorem rich_pair (A : Finset V → Prop) {z : ℝ}
    (hz : 0 < z) (hz1 : z ≤ 1/4) (hV : 4 ≤ (Fintype.card V : ℝ) * z)
    (a b : V) (hr : rich A z a b) : pair A z a b := by
  by_contra hp
  have hd := nonpair_degree hsingle A hz hz1 a b hp
  have hr' : (Fintype.card V : ℝ) ≤
      2 * ((Finset.univ.filter (triple A z a b)).card : ℝ) := by
    exact_mod_cast hr
  nlinarith [mul_le_mul_of_nonneg_right hr' hz.le]

include hsingle in
private theorem covered_pair_count (A : Finset V → Prop) {z : ℝ}
    (hz : 0 < z) (hz1 : z ≤ 1/4) (E : Finset (V × V)) (C : Finset V)
    (hE : ∀ e ∈ E, eligible A z e.1 ∧ eligible A z e.2 ∧ pair A z e.1 e.2)
    (hcover : ∀ e ∈ E, e.1 ∈ C ∨ e.2 ∈ C) :
    (E.card : ℝ) * z ≤ C.card := by
  let N := fun a => if eligible A z a then Finset.univ.filter (pair A z a) else ∅
  have hn (a : V) : ((N a).card : ℝ) * z ≤ 1/2 := by
    by_cases ha : eligible A z a
    · simpa only [N, ite_eq_left ha] using pair_degree hsingle A hz hz1 a ha
    · simp [N, ha]
  have hmem {a b : V} (ha : eligible A z a) (hp : pair A z a b) : b ∈ N a := by
    simp only [N, ite_eq_left ha, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hp
  have hsub : E ⊆ C.biUnion (fun c => ({c} ×ˢ N c) ∪ (N c ×ˢ {c})) := by
    intro e he
    obtain ⟨ha, hb, hp⟩ := hE e he
    rcases hcover e he with hc | hc
    · exact Finset.mem_biUnion.mpr ⟨e.1, hc, Finset.mem_union_left _
        (Finset.mem_product.mpr ⟨Finset.mem_singleton_self _, hmem ha hp⟩)⟩
    · exact Finset.mem_biUnion.mpr ⟨e.2, hc, Finset.mem_union_right _
        (Finset.mem_product.mpr ⟨hmem hb (pair_swap hp), Finset.mem_singleton_self _⟩)⟩
  have hcard : E.card ≤ ∑ c ∈ C, 2 * (N c).card := by
    calc
      _ ≤ (C.biUnion (fun c => ({c} ×ˢ N c) ∪ (N c ×ˢ {c}))).card :=
        Finset.card_le_card hsub
      _ ≤ ∑ c ∈ C, (({c} ×ˢ N c) ∪ (N c ×ˢ {c})).card := Finset.card_biUnion_le
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro c _
        simpa only [Finset.card_product, Finset.card_singleton, one_mul, mul_one,
          two_mul] using Finset.card_union_le ({c} ×ˢ N c) (N c ×ˢ {c})
  have hcard' : (E.card : ℝ) ≤ ∑ c ∈ C, 2 * ((N c).card : ℝ) := by
    exact_mod_cast hcard
  calc
    _ ≤ (∑ c ∈ C, 2 * ((N c).card : ℝ)) * z :=
      mul_le_mul_of_nonneg_right hcard' hz.le
    _ = ∑ c ∈ C, 2 * (((N c).card : ℝ) * z) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro c _
      ring
    _ ≤ ∑ _c ∈ C, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro c _
      linarith [hn c]
    _ = _ := by simp

include hsingle hmatch hmono in
/-- There are only cubically many ordered rich pairs with eligible endpoints. -/
theorem rich_count (A : Finset V → Prop) {z : ℝ}
    (hz : 0 < z) (hz1 : z ≤ 1/4)
    (hV : 4 ≤ (Fintype.card V : ℝ) * z)
    (hgood : 8 * (Finset.univ.filter (fun v => ¬eligible A z v)).card ≤ Fintype.card V) :
    (∑ a : V, if eligible A z a then
      (((Finset.univ.filter fun b => eligible A z b ∧ rich A z a b).card) : ℝ)
      else 0) ≤ 100/z^3 := by
  let R := (Finset.univ : Finset (V × V)).filter
    (fun e => eligible A z e.1 ∧ eligible A z e.2 ∧ rich A z e.1 e.2)
  let G := Finset.univ.filter (eligible A z)
  let B := Finset.univ.filter (fun v => ¬eligible A z v)
  let K := fun e : V × V => G.filter (triple A z e.1 e.2)
  let E := fun c => R.filter (fun e => triple A z e.1 e.2 c)
  have hR (e : V × V) (he : e ∈ R) :
      eligible A z e.1 ∧ eligible A z e.2 ∧ pair A z e.1 e.2 := by
    obtain ⟨ha, hb, hr⟩ := (Finset.mem_filter.mp he).2
    exact ⟨ha, hb, rich_pair hsingle A hz hz1 hV e.1 e.2 hr⟩
  have hu (c : V) (hc : eligible A z c) : ((E c).card : ℝ) * z^3 ≤ 2 := by
    obtain ⟨C, _, hC, hcover⟩ := triple_cover hmatch hmono A hz hz1 c hc
      Finset.univ (E c) (fun e _ => ⟨Finset.mem_univ _, Finset.mem_univ _⟩)
      (fun e he => triple_rotate (Finset.mem_filter.mp he).2)
    have hd := covered_pair_count hsingle A hz hz1 (E c) C
      (fun e he => hR e (Finset.mem_filter.mp he).1) hcover
    nlinarith [mul_le_mul_of_nonneg_right hd (sq_nonneg z)]
  have hb : (8 : ℝ) * B.card ≤ Fintype.card V := by exact_mod_cast hgood
  have hl (e : V × V) (he : e ∈ R) :
      (3/8 : ℝ) * Fintype.card V ≤ (K e).card := by
    have hr : (Fintype.card V : ℝ) ≤
        2 * ((Finset.univ.filter (triple A z e.1 e.2)).card : ℝ) := by
      exact_mod_cast (Finset.mem_filter.mp he).2.2.2
    have hsub : Finset.univ.filter (triple A z e.1 e.2) ⊆ K e ∪ B := by
      intro c hc
      have ht := (Finset.mem_filter.mp hc).2
      by_cases hg : eligible A z c
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg⟩, ht⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg⟩)
    have hcard : (Finset.univ.filter (triple A z e.1 e.2)).card ≤ (K e).card + B.card :=
      (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hcard' : ((Finset.univ.filter (triple A z e.1 e.2)).card : ℝ) ≤
        ((K e).card : ℝ) + B.card := by exact_mod_cast hcard
    linarith
  have hdouble : (∑ e ∈ R, ((K e).card : ℝ)) = ∑ c ∈ G, ((E c).card : ℝ) := by
    calc
      _ = ∑ e ∈ R, ∑ c ∈ G, if triple A z e.1 e.2 c then (1 : ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro e _
        exact (Finset.sum_boole _ _).symm
      _ = ∑ c ∈ G, ∑ e ∈ R, if triple A z e.1 e.2 c then (1 : ℝ) else 0 :=
        Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro c _
        exact Finset.sum_boole _ _
  have hlow : (R.card : ℝ) * ((3/8 : ℝ) * Fintype.card V) ≤
      ∑ e ∈ R, ((K e).card : ℝ) := by
    calc
      _ = ∑ _e ∈ R, (3/8 : ℝ) * Fintype.card V := by simp
      _ ≤ _ := Finset.sum_le_sum hl
  have hupp : (∑ e ∈ R, ((K e).card : ℝ)) * z^3 ≤ 2 * (Fintype.card V : ℝ) := by
    calc
      _ = (∑ c ∈ G, ((E c).card : ℝ)) * z^3 := by rw [hdouble]
      _ = ∑ c ∈ G, ((E c).card : ℝ) * z^3 := Finset.sum_mul _ _ _
      _ ≤ ∑ _c ∈ G, (2 : ℝ) := Finset.sum_le_sum
        (fun c hc => hu c (Finset.mem_filter.mp hc).2)
      _ = 2 * (G.card : ℝ) := by simp [mul_comm]
      _ ≤ 2 * (Fintype.card V : ℝ) := by
        have hg : G.card ≤ Fintype.card V := by
          simpa using Finset.card_filter_le (Finset.univ : Finset V) (eligible A z)
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hg) (by norm_num)
  have hn : 0 < (Fintype.card V : ℝ) := by
    by_contra! hn
    have hh := mul_nonpos_of_nonpos_of_nonneg hn hz.le
    linarith
  have hbound : (R.card : ℝ) ≤ 100/z^3 := by
    apply (le_div_iff₀ (pow_pos hz 3)).mpr
    apply (mul_le_mul_iff_right₀ hn).mp
    nlinarith [mul_le_mul_of_nonneg_right hlow (pow_nonneg hz.le 3)]
  have hcount : (∑ a : V, if eligible A z a then
      (((Finset.univ.filter fun b => eligible A z b ∧ rich A z a b).card) : ℝ)
      else 0) = (R.card : ℝ) := by
    calc
      _ = ∑ a : V, ∑ b : V,
          if eligible A z a ∧ eligible A z b ∧ rich A z a b then (1 : ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro a _
        by_cases ha : eligible A z a
        · simp only [ha, ite_true, true_and, Finset.sum_boole]
        · simp [ha]
      _ = ∑ e : V × V,
          if eligible A z e.1 ∧ eligible A z e.2 ∧ rich A z e.1 e.2 then (1 : ℝ) else 0 := by
        simpa only [Finset.univ_product_univ] using
          (Finset.sum_product (Finset.univ : Finset V) (Finset.univ : Finset V)
            (fun e => if eligible A z e.1 ∧ eligible A z e.2 ∧ rich A z e.1 e.2
              then (1 : ℝ) else 0)).symm
      _ = _ := Finset.sum_boole _ _
  exact hcount ▸ hbound

end
end Lemmata.SpanningTreeXcLowerBound.Sharp
