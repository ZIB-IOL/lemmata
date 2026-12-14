module

public import Lemmata.SpanningTreeXcLowerBound.Proof.NestedGround
public import Mathlib

@[expose] public section
/-! Large-matching discard on a uniform cardinality slice. We tilt the counting
polynomial by x=s/(m-s), so its s-th term is a mode. -/
namespace Lemmata.SpanningTreeXcLowerBound
open Finset
open scoped Classical
noncomputable section

private def coef (m : ℕ) (x : ℝ) (j : ℕ) : ℝ := m.choose j * x^j

private theorem coef_ratio {m j : ℕ} (hj : j ≤ m) (x : ℝ) :
    coef m x (j+1) * (j+1) = coef m x j * (((m:ℝ)-j)*x) := by
  have h : (m.choose (j+1):ℝ)*((j:ℝ)+1) = (m.choose j:ℝ)*((m:ℝ)-j) := by
    exact_mod_cast (show m.choose (j+1)*(j+1) = m.choose j*(m-j) from Nat.choose_succ_right_eq ..)
  unfold coef; rw [pow_succ]; linear_combination (x^j*x)*h

private theorem coef_mode {m s : ℕ} {x : ℝ} (hx : 0 ≤ x) (hmean : x*m=(1+x)*s)
    {j : ℕ} (hj : j ≤ m) : coef m x j ≤ coef m x s := by
  have cpos (i : ℕ) : 0 ≤ coef m x i := by unfold coef; positivity
  have up (i : ℕ) (hi : i < s) (him : i ≤ m) : coef m x i ≤ coef m x (i+1) := by
    have hi' : (i:ℝ)+1 ≤ s := by exact_mod_cast hi
    have h : (i:ℝ)+1 ≤ ((m:ℝ)-i)*x := by nlinarith [mul_le_mul_of_nonneg_right hi' hx]
    have h' := mul_le_mul_of_nonneg_left h (cpos i)
    rw [← coef_ratio him] at h'; exact le_of_mul_le_mul_right h' (by positivity)
  have down (i : ℕ) (hi : s ≤ i) (him : i ≤ m) : coef m x (i+1) ≤ coef m x i := by
    have hi' : (s:ℝ) ≤ i := by exact_mod_cast hi
    have h : ((m:ℝ)-i)*x ≤ (i:ℝ)+1 := by nlinarith [mul_le_mul_of_nonneg_right hi' hx]
    have h' := mul_le_mul_of_nonneg_left h (cpos i)
    rw [← coef_ratio him] at h'; exact le_of_mul_le_mul_right h' (by positivity)
  have hs : s ≤ m := by
    by_contra! h
    have h' : (m:ℝ) < s := by exact_mod_cast h
    have hspos : (0:ℝ) < s := lt_of_le_of_lt (by positivity) h'
    nlinarith [mul_le_mul_of_nonneg_left h'.le hx]
  rcases le_total j s with h | h
  · suffices ∀ i, j ≤ i → i ≤ s → coef m x j ≤ coef m x i from this s h le_rfl
    intro i hi; induction i, hi using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ i hi ih => intro his; exact (ih (by omega)).trans (up i (by omega) (by omega))
  · induction j, h using Nat.le_induction with
    | base => exact le_rfl
    | succ i hi ih => exact (down i hi (by omega)).trans (ih (by omega))

theorem tilted_mode_bound {m s : ℕ} {x : ℝ} (hx : 0 ≤ x) (hmean : x*m=(1+x)*s) :
    (1+x)^m ≤ ((m:ℝ)+1) * (m.choose s*x^s) := by
  rw [add_comm 1 x, add_pow]
  calc
    _ = ∑ j ∈ range (m+1), coef m x j := by simp [coef,mul_comm]
    _ ≤ ∑ _j ∈ range (m+1), coef m x s := sum_le_sum (fun j hj => coef_mode hx hmean (by simpa using mem_range.mp hj))
    _ = _ := by simp [coef]

variable {α : Type*} [DecidableEq α]

def Respects (es : List (α × α)) (S : Finset α) : Prop := ∀ e ∈ es, e.1 ∈ S → e.2 ∈ S

/-- Constructor records that each implication has two fresh distinct endpoints. -/
inductive Packed : Finset α → List (α × α) → Prop
  | nil (W : Finset α) : Packed W []
  | add {W : Finset α} {es : List (α × α)} (a b : α) (hab : a ≠ b)
      (ha : a ∉ W) (hb : b ∉ W) (h : Packed W es) :
      Packed (insert a (insert b W)) ((a,b)::es)

private theorem endpoints {W : Finset α} {es : List (α × α)} (h : Packed W es) :
    ∀ e ∈ es, e.1 ∈ W ∧ e.2 ∈ W := by
  induction h with
  | nil => simp
  | add a b hab ha hb h ih =>
    intro e he; rcases List.mem_cons.mp he with rfl | he
    · simp
    · obtain ⟨hl,hr⟩ := ih e he; simp [hl,hr]

def term (x : ℝ) (es : List (α × α)) (S : Finset α) : ℝ :=
  if Respects es S then x^S.card else 0

private theorem sum_pair {W : Finset α} {es : List (α × α)} (x : ℝ) (a b : α)
    (hab : a ≠ b) (ha : a ∉ W) (hb : b ∉ W) (hp : Packed W es) :
    (∑ S ∈ (insert a (insert b W)).powerset, term x ((a,b)::es) S) =
    (1+x+x^2) * ∑ S ∈ W.powerset, term x es S := by
  classical
  rw [sum_powerset_insert (by simpa [hab] using ha : a ∉ insert b W)]
  simp only [sum_powerset_insert hb, ← sum_add_distrib, mul_sum]
  apply sum_congr rfl; intro S hS
  have hw := mem_powerset.mp hS
  have has : a ∉ S := fun h => ha (hw h)
  have hbs : b ∉ S := fun h => hb (hw h)
  have old {z : α} (hz : z ∉ W) (T : Finset α) : Respects es (insert z T) ↔ Respects es T := by
    unfold Respects
    have H := endpoints hp
    constructor <;> intro H' e he
    all_goals
      have hl := (H e he).1; have hr := (H e he).2
      have hlz : e.1 ≠ z := fun eq => hz (eq ▸ hl)
      have hrz : e.2 ≠ z := fun eq => hz (eq ▸ hr)
      simpa [hlz,hrz] using H' e he
  have cons (T : Finset α) : Respects ((a,b)::es) T ↔ (a ∈ T → b ∈ T) ∧ Respects es T := by
    simp [Respects]
  have habs : a ∉ insert b S := by simp [hab,has]
  simp [term,cons,old ha,old hb,hab,Ne.symm hab,has,hbs,card_insert_of_notMem habs,
    card_insert_of_notMem hbs,pow_succ]
  split_ifs <;> ring

/-- Exact tilted count of subsets respecting a disjoint directed matching. -/
theorem packed_polynomial {W : Finset α} {es : List (α × α)} (hp : Packed W es) (x : ℝ) :
    (∑ S ∈ W.powerset, term x es S) * ((1+x)^2)^es.length =
      (1+x)^W.card * (1+x+x^2)^es.length := by
  induction hp with
  | nil W =>
    simp only [term,Respects,List.not_mem_nil,false_implies,implies_true,ite_true,List.length_nil,pow_zero,mul_one]
    rw [sum_powerset_apply_card,add_comm 1 x,add_pow]; simp [mul_comm]
  | add a b hab ha hb hp ih =>
    rw [sum_pair x a b hab ha hb hp]
    rw [card_insert_of_notMem (by simpa [hab] using ha : a ∉ insert b _),card_insert_of_notMem hb]
    simp only [List.length_cons,pow_succ]; linear_combination ((1+x+x^2)*(1+x)^2) * ih

def validCount (W : Finset α) (es : List (α × α)) (s : ℕ) : ℕ :=
  ((W.powersetCard s).filter (Respects es)).card

omit [DecidableEq α] in
private theorem slice_weight_le (W : Finset α) (es : List (α × α)) (s : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    validCount W es s * x^s ≤ ∑ S ∈ W.powerset, term x es S := by
  let V := (W.powersetCard s).filter (Respects es)
  calc
    _ = ∑ _S ∈ V, x^s := by simp [V,validCount]
    _ = ∑ S ∈ V, term x es S := by
      apply sum_congr rfl; intro S hS
      obtain ⟨hS,hv⟩ := mem_filter.mp hS
      simp [term,hv,(mem_powersetCard.mp hS).2]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (fun S h => mem_powerset.mpr (mem_powersetCard.mp (mem_filter.mp h).1).1)
      (fun S _ _ => by unfold term; split_ifs <;> positivity)

/-- The probability for a uniform s-subset, not an unconditioned iid subset. -/
theorem matching_survival {W : Finset α} {es : List (α × α)} (hp : Packed W es) {s : ℕ}
    (hs : 0 < s) (hsm : s < W.card) :
    (validCount W es s : ℝ) / W.card.choose s ≤ ((W.card:ℝ)+1) *
      Real.exp (-(es.length:ℝ) * ((s:ℝ)/W.card) * (1-(s:ℝ)/W.card)) := by
  let m : ℝ := W.card
  have h0 : (0:ℝ) < s := by exact_mod_cast hs
  have h1 : (s:ℝ) < m := by dsimp [m]; exact_mod_cast hsm
  have hm0 : m ≠ 0 := (h0.trans h1).ne'
  let x : ℝ := s/(m-s)
  have hx : 0 < x := div_pos h0 (by linarith)
  have mean : x*m=(1+x)*s := by dsimp [x]; field_simp; ring
  have mode := tilted_mode_bound (m:=W.card) hx.le mean
  have pc := packed_polynomial hp x
  have sw := slice_weight_le W es s hx.le
  have pq : 1+x+x^2 = (1+x)^2 * (1-(s:ℝ)/m * (1-(s:ℝ)/m)) := by
    dsimp [x]; field_simp [hm0]; ring
  rw [pq,mul_pow] at pc
  have hD : 0 < ((1+x)^2)^es.length := by positivity
  have poly : (∑ S ∈ W.powerset, term x es S) = (1+x)^W.card * (1-(s:ℝ)/m * (1-(s:ℝ)/m))^es.length := by
    apply mul_right_cancel₀ hD.ne'; linear_combination pc
  rw [poly] at sw
  let z : ℝ := s/m * (1-s/m)
  have hp0 : 0 ≤ (s:ℝ)/m := div_nonneg h0.le (by linarith)
  have hp1 : (s:ℝ)/m ≤ 1 := (div_le_one (by linarith)).mpr h1.le
  have hz : 0 ≤ 1-z := by dsimp [z]; nlinarith [sq_nonneg ((s:ℝ)/m)]
  have he : (1-z)^es.length ≤ Real.exp (-(es.length:ℝ)*z) := by
    rw [show -(es.length:ℝ)*z = es.length*(-z) by ring, Real.exp_nat_mul]
    apply pow_le_pow_left₀ hz _; linarith [Real.add_one_le_exp (-z)]
  have hcomp := sw.trans (mul_le_mul mode he (pow_nonneg hz _) (by positivity))
  have hc : (0:ℝ) < W.card.choose s := by exact_mod_cast Nat.choose_pos hsm.le
  apply (div_le_iff₀ hc).mpr
  apply le_of_mul_le_mul_right _ (pow_pos hx s)
  calc
    _ ≤ _ := hcomp
    _ = _ := by dsimp [z,m]; ring_nf

/-- A greedy maximal directed matching, together with a vertex cover of at most
TWICE its size. Directions are retained; loops are excluded. -/
theorem matching_cover (W : Finset α) (E : Finset (α × α))
    (inside : ∀ e ∈ E, e.1 ∈ W ∧ e.2 ∈ W ∧ e.1 ≠ e.2) :
    ∃ (es : List (α × α)) (C : Finset α), Packed W es ∧ (∀ e ∈ es, e ∈ E) ∧
      C ⊆ W ∧ C.card ≤ 2*es.length ∧ ∀ e ∈ E, e.1 ∈ C ∨ e.2 ∈ C := by
  classical
  by_cases he : E.Nonempty
  · obtain ⟨⟨a,b⟩,hab⟩ := he
    obtain ⟨ha,hb,hne⟩ := inside _ hab
    let U := (W.erase a).erase b
    let D := E.filter (fun e => e.1 ∈ U ∧ e.2 ∈ U)
    have hd : ∀ e ∈ D, e.1 ∈ U ∧ e.2 ∈ U ∧ e.1 ≠ e.2 := by
      intro e hed; obtain ⟨he,h1,h2⟩ := mem_filter.mp hed
      exact ⟨h1,h2,(inside _ he).2.2⟩
    obtain ⟨es,C,hp,hes,hs,hc,cover⟩ := matching_cover U D hd
    refine ⟨(a,b)::es,insert a (insert b C), ?_, ?_, ?_, ?_, ?_⟩
    · have hrest : insert a (insert b U) = W := by ext i; simp [U]; grind
      rw [← hrest]; apply Packed.add a b hne _ _ hp <;> simp [U]
    · intro e h; rcases List.mem_cons.mp h with rfl | h
      · exact hab
      · exact (mem_filter.mp (hes e h)).1
    · intro i hi; simp only [mem_insert] at hi
      rcases hi with rfl | rfl | h <;> first | assumption | exact erase_subset _ _ (erase_subset _ _ (hs h))
    · have h1 := card_insert_le a (insert b C); have h2 := card_insert_le b C
      simp only [List.length_cons]; omega
    · intro e he
      by_cases h : e.1 ∈ U ∧ e.2 ∈ U
      · have hh := cover e (mem_filter.mpr ⟨he,h⟩); simp only [mem_insert]; tauto
      · have h' := inside e he
        simp only [U,mem_erase] at h; simp only [mem_insert]; grind
  · refine ⟨[],∅,.nil _,by simp,by simp,by simp,?_⟩
    intro e hh; exact (he ⟨e,hh⟩).elim
termination_by W.card
decreasing_by
  have ha' := Finset.card_erase_lt_of_mem ha
  exact lt_of_le_of_lt (card_le_card (erase_subset _ _)) ha'

/-- The cap proof's large-side dichotomy, conditional on a fixed typical ground W.
For any family of accepted s-rows that respect E, either their slice probability
is tiny, or all implications are met by a small vertex cover. -/
theorem matching_discard_or_cover (W : Finset α) (E : Finset (α × α)) (A : Finset (Finset α))
    {n s : ℕ} (hm : W.card ≤ n) (hs : 0 < s) (hsm : s < W.card)
    (typ : (n:ℝ)/8 ≤ W.card-s) (hA : A ⊆ W.powersetCard s)
    (sound : ∀ S ∈ A, ∀ e ∈ E, e.1 ∈ S → e.2 ∈ S)
    (inside : ∀ e ∈ E, e.1 ∈ W ∧ e.2 ∈ W ∧ e.1 ≠ e.2) :
    (A.card:ℝ)/W.card.choose s ≤ 2/(n:ℝ)^24 ∨
    ∃ C ⊆ W, (C.card:ℝ) ≤ 400*n*Real.log n/s ∧ ∀ e ∈ E, e.1 ∈ C ∨ e.2 ∈ C := by
  obtain ⟨es,C,hp,hE,hC,card,cover⟩ := matching_cover W E inside
  have hn : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hs' : (0:ℝ)<s := by exact_mod_cast hs
  have hmm : (0:ℝ)<W.card := by exact_mod_cast (show 0<W.card by omega)
  have hm' : (W.card:ℝ) ≤ n := by exact_mod_cast hm
  by_cases large : 200*n*Real.log n ≤ (es.length:ℝ)*s
  · left
    have prob := matching_survival hp hs hsm
    have sub : A.card ≤ validCount W es s := card_le_card (fun S h => mem_filter.mpr
      ⟨hA h,fun e he => sound S h e (hE e he)⟩)
    have den : (0:ℝ) < W.card.choose s := by exact_mod_cast Nat.choose_pos hsm.le
    have hgap : (1:ℝ)/8 ≤ 1 - (s:ℝ)/W.card := by
      have hh : (s:ℝ)/W.card ≤ 7/8 := (div_le_iff₀ hmm).mpr (by linarith)
      linarith
    have hp' : (s:ℝ)/n ≤ (s:ℝ)/W.card := div_le_div_of_nonneg_left hs'.le hmm hm'
    have hl : 25*Real.log n ≤ (es.length:ℝ)*((s:ℝ)/n)*(1/8) := by
      field_simp [hn.ne']; linarith
    have hpos := mul_le_mul hp' hgap (by norm_num : (0:ℝ)≤1/8) (by positivity)
    have he : -(es.length:ℝ)*((s:ℝ)/W.card)*(1-(s:ℝ)/W.card) ≤ -25*Real.log n := by
      nlinarith [mul_le_mul_of_nonneg_left hpos (Nat.cast_nonneg es.length : 0≤(es.length:ℝ))]
    have hpow : Real.exp (-25 * Real.log n) = 1/(n:ℝ)^25 := by
      rw [show -25 * Real.log n = -((25:ℕ)*Real.log n) by norm_num,Real.exp_neg,Real.exp_nat_mul,Real.exp_log hn,one_div]
    have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1≤n by omega)
    calc
      _ ≤ (validCount W es s:ℝ)/W.card.choose s := by gcongr
      _ ≤ _ := prob
      _ ≤ (2*n) * Real.exp (-25*Real.log n) := by
        apply mul_le_mul (by linarith) (Real.exp_le_exp.mpr he) (by positivity) (by positivity)
      _ = _ := by rw [hpow]; field_simp
  · right; refine ⟨C,hC,?_,cover⟩
    have hcard : (C.card:ℝ) ≤ 2*es.length := by exact_mod_cast card
    apply (le_div_iff₀ hs').mpr
    nlinarith [mul_le_mul_of_nonneg_right hcard hs'.le]

variable [Fintype α]

/-- Instantiate the dichotomy on the actual local implication targets from §3.
The row family need not be uniform: only its s-rows inside W enter the probability. -/
theorem target_discard_or_cover (W : Finset α) (A : Finset (Finset α))
    {n s : ℕ} (hm : W.card ≤ n) (hs : 0 < s) (hsm : s < W.card)
    (typ : (n:ℝ)/8 ≤ W.card-s) :
    (((W.powersetCard s ∩ A).card:ℝ)/W.card.choose s ≤ 2/(n:ℝ)^24) ∨
    ∃ C ⊆ W, (C.card:ℝ) ≤ 400*n*Real.log n/s ∧
      ∀ b a, a ∈ targets A W b → b ∈ C ∨ a ∈ C := by
  let E := (W ×ˢ W).filter (fun e => e.2 ∈ targets A W e.1)
  have facts {b a} (h : a ∈ targets A W b) : b ∈ W ∧ a ∈ W ∧ a ≠ b ∧
      ∀ S ∈ A, b ∈ S → S ⊆ W → a ∈ S := by
    obtain ⟨hne,⟨S,hS,hb,hsub⟩,hall⟩ := (mem_filter.mp h).2
    exact ⟨hsub hb, hsub (hall S hS hb hsub),hne,hall⟩
  have inside : ∀ e ∈ E, e.1 ∈ W ∧ e.2 ∈ W ∧ e.1 ≠ e.2 := by
    intro e he; have hh := facts (mem_filter.mp he).2
    exact ⟨hh.1,hh.2.1,hh.2.2.1.symm⟩
  have sound : ∀ S ∈ (W.powersetCard s ∩ A), ∀ e ∈ E, e.1 ∈ S → e.2 ∈ S := by
    intro S hS e he hb
    exact (facts (mem_filter.mp he).2).2.2.2 S (mem_inter.mp hS).2 hb
      (mem_powersetCard.mp (mem_inter.mp hS).1).1
  rcases matching_discard_or_cover W E _ hm hs hsm typ inter_subset_left sound inside with h | ⟨C,hC,hc,h⟩
  · exact Or.inl h
  · right; refine ⟨C,hC,hc,fun b a ha => h (b,a) ?_⟩
    have hh := facts ha
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hh.1,hh.2.1⟩,ha⟩

end
end Lemmata.SpanningTreeXcLowerBound
