module

public import Lemmata.SpanningTreeXcLowerBound.Sharp.Densities

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound.Sharp
open scoped Classical
noncomputable section

private theorem trim_prob_nonneg {V : Type} [Fintype V] {p : ℝ}
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (F : Finset V → Prop) : 0 ≤ prob p F := by
  unfold prob
  exact Finset.sum_nonneg fun s _ => by
    split_ifs <;> first | exact Cap.bias_nonneg hp hp1 s | exact le_rfl

private theorem trim_prob_mono {V : Type} [Fintype V] {p : ℝ}
    (hp : 0 ≤ p) (hp1 : p ≤ 1) {F G : Finset V → Prop}
    (h : ∀ s, F s → G s) : prob p F ≤ prob p G := by
  unfold prob
  apply Finset.sum_le_sum
  intro s _
  by_cases hs : F s
  · simp [hs, h s hs]
  · simp only [hs, ↓reduceIte]
    split_ifs <;> first | exact Cap.bias_nonneg hp hp1 s | exact le_rfl

private theorem trim_prob_compl {V : Type} [Fintype V] (p : ℝ)
    (F : Finset V → Prop) : prob p (fun s => ¬F s) = 1 - prob p F := by
  have h : prob p F + prob p (fun s => ¬F s) = 1 := by
    unfold prob
    rw [← Finset.sum_add_distrib, ← Cap.bias_sum (V := V) p]
    apply Finset.sum_congr rfl
    intro s _
    by_cases hs : F s <;> simp [hs]
  linarith

/-- The first moment of the cardinality of an independent sample. -/
private theorem trim_card_moment {V : Type} [Fintype V] [DecidableEq V] (p : ℝ) :
    (∑ s : Finset V, Cap.bias p s * (s.card : ℝ)) = p * Fintype.card V := by
  have aux (W : Finset V) :
      (∑ s ∈ W.powerset, (s.card : ℝ) * p ^ s.card * (1-p) ^ (W.card-s.card)) =
        (W.card : ℝ) * p := by
    induction W using Finset.induction_on with
    | empty => simp
    | @insert a W ha ih =>
      rw [Finset.sum_powerset_insert ha, ← Finset.sum_add_distrib]
      have heq : ∀ s ∈ W.powerset,
          (s.card : ℝ) * p ^ s.card * (1-p) ^ ((insert a W).card-s.card) +
          ((insert a s).card : ℝ) * p ^ (insert a s).card *
            (1-p) ^ ((insert a W).card-(insert a s).card) =
          (s.card : ℝ) * p ^ s.card * (1-p) ^ (W.card-s.card) +
          p * (p ^ s.card * (1-p) ^ (W.card-s.card)) := by
        intro s hs
        have hsub := Finset.mem_powerset.mp hs
        have hcard := Finset.card_le_card hsub
        have has : a ∉ s := fun h => ha (hsub h)
        rw [Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem has]
        have hexp : W.card + 1 - s.card = (W.card-s.card)+1 := by omega
        simp only [hexp, Nat.add_sub_add_right, Nat.cast_add, Nat.cast_one, pow_succ]
        ring
      rw [Finset.sum_congr rfl heq, Finset.sum_add_distrib, ih,
        ← Finset.mul_sum, Finset.sum_pow_mul_eq_add_pow]
      simp [Finset.card_insert_of_notMem ha, add_mul]
  simpa [Cap.bias, mul_comm, mul_left_comm, mul_assoc] using aux (Finset.univ : Finset V)

/-- Simultaneously obtain a small sample and complete at least half a list of links.
    No uniformity or independence between the link events is required. -/
private theorem trim_sample {V I : Type} [Fintype V] [DecidableEq V]
    [DecidableEq I] (T : Finset I) (hT : T.Nonempty)
    (F : I → Finset V → Prop) {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1)
    (hV : 0 < Fintype.card V)
    (hF : ∀ i ∈ T, 1 - prob q (F i) ≤ 1/8) :
    ∃ Y : Finset V, (Y.card : ℝ) < 2*q*Fintype.card V ∧
      2 * (T.filter (fun i => ¬F i Y)).card < T.card := by
  let fail (Y : Finset V) : ℝ := ((T.filter (fun i => ¬F i Y)).card : ℝ)
  have hfail : (∑ Y : Finset V, Cap.bias q Y * fail Y) ≤ (T.card : ℝ)/8 := by
    have heq : (∑ Y : Finset V, Cap.bias q Y * fail Y) =
        ∑ i ∈ T, prob q (fun Y => ¬F i Y) := by
      simp only [fail, ← Finset.sum_boole, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      simp only [prob]
      apply Finset.sum_congr rfl
      intro Y _
      by_cases h : F i Y <;> simp [h]
    rw [heq]
    calc
      _ ≤ ∑ _i ∈ T, (1/8 : ℝ) := Finset.sum_le_sum fun i hi => by
        rw [trim_prob_compl]
        exact hF i hi
      _ = _ := by simp; ring
  let cost (Y : Finset V) : ℝ :=
    4*q*Fintype.card V*fail Y + (T.card : ℝ)*Y.card
  have hcost : (∑ Y : Finset V, Cap.bias q Y * cost Y) <
      2*(T.card : ℝ)*q*Fintype.card V := by
    have ht : (0 : ℝ) < T.card := by exact_mod_cast Finset.card_pos.mpr hT
    have hv : (0 : ℝ) < Fintype.card V := by exact_mod_cast hV
    have heq : (∑ Y : Finset V, Cap.bias q Y * cost Y) =
        4*q*Fintype.card V * (∑ Y : Finset V, Cap.bias q Y * fail Y) +
        (T.card : ℝ) * (q*Fintype.card V) := by
      simp only [cost, mul_add, Finset.sum_add_distrib]
      rw [← trim_card_moment (V := V) q]
      simp only [Finset.mul_sum]
      congr 1 <;> apply Finset.sum_congr rfl <;> intros <;> ring
    rw [heq]
    have hm := mul_le_mul_of_nonneg_left hfail (show 0 ≤ 4*q*(Fintype.card V : ℝ) by positivity)
    have hpos : 0 < (T.card : ℝ)*q*Fintype.card V := by positivity
    nlinarith
  obtain ⟨Y, hY⟩ : ∃ Y : Finset V, cost Y < 2*(T.card : ℝ)*q*Fintype.card V := by
    by_contra! h
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Finset V)))
      (fun Y _ => mul_le_mul_of_nonneg_left (h Y) (Cap.bias_nonneg hq.le hq1 Y))
    rw [← Finset.sum_mul, Cap.bias_sum, one_mul] at hsum
    linarith
  have ht : (0 : ℝ) < T.card := by exact_mod_cast Finset.card_pos.mpr hT
  have hv : (0 : ℝ) < Fintype.card V := by exact_mod_cast hV
  have hfn : 0 ≤ fail Y := by dsimp [fail]; positivity
  have hyn : (0 : ℝ) ≤ Y.card := by positivity
  refine ⟨Y, ?_, ?_⟩
  · have hnon : 0 ≤ 4*q*Fintype.card V*fail Y := by positivity
    dsimp [cost] at hY
    nlinarith
  · have hnon : 0 ≤ (T.card : ℝ)*(Y.card : ℝ) := by positivity
    have hqv : 0 < q*(Fintype.card V : ℝ) := by positivity
    have hh : 2*fail Y < T.card := by dsimp [cost] at hY; nlinarith
    dsimp [fail] at hh
    exact_mod_cast hh

/-- A family is settled if a row has already been put in one star, or its
    remaining link has few ineligible vertices. -/
private def trimGood {n r : ℕ} (A : Fin r → Finset (Fin n) → Prop)
    (z : ℝ) (D : Finset (Fin n)) (f : Fin n → Fin n) (i : Fin r) : Prop :=
  (∃ S, A i S ∧ ∃ c ∈ S, S ⊆ D ∧ ∀ v ∈ S, f v = c) ∨
    8 * (Finset.univ.filter (fun v => ¬eligible (onGround (A i) Dᶜ) z v)).card ≤ n

private def trimBad {n r : ℕ} (A : Fin r → Finset (Fin n) → Prop)
    (z : ℝ) (D : Finset (Fin n)) (f : Fin n → Fin n) : Finset (Fin r) :=
  Finset.univ.filter fun i => ¬trimGood A z D f i

private theorem trim_extends_mono {V : Type} [DecidableEq V]
    (A : Finset V → Prop) (I : Finset V) :
    ∀ ⦃s t⦄, s ⊆ t → Extends A I s → Extends A I t := by
  rintro s t hst ⟨S, hS, hI, hsub⟩
  exact ⟨S, hS, hI, hsub.trans (Finset.union_subset_union_right hst)⟩

private theorem trim_good_mono {n r : ℕ} (A : Fin r → Finset (Fin n) → Prop)
    {z : ℝ} (hz : 0 ≤ 4*z) (hz1 : 4*z ≤ 1)
    {D E : Finset (Fin n)} {f g : Fin n → Fin n}
    (hDE : D ⊆ E) (hfg : ∀ v ∈ D, g v = f v) {i : Fin r}
    (hi : trimGood A z D f i) : trimGood A z E g i := by
  rcases hi with ⟨S, hS, c, hc, hSD, hf⟩ | hi
  · exact Or.inl ⟨S, hS, c, hc, hSD.trans hDE,
      fun v hv => (hfg v (hSD hv)).trans (hf v hv)⟩
  · apply Or.inr
    apply le_trans (Nat.mul_le_mul_left 8 (Finset.card_le_card ?_)) hi
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    intro hel
    apply hv
    apply lt_of_le_of_lt (trim_prob_mono hz hz1 ?_) hel
    rintro Y ⟨S, ⟨hS, hSE⟩, hI, hSY⟩
    refine ⟨S, ⟨hS, ?_⟩, hI, hSY⟩
    exact hSE.trans (Finset.compl_subset_compl.mpr hDE)

private theorem trim_ineligible_outside {n : ℕ} (A : Finset (Fin n) → Prop)
    (D : Finset (Fin n)) (z : ℝ) {c : Fin n}
    (hc : ¬eligible (onGround A Dᶜ) z c) : c ∉ D := by
  intro hmem
  have hfalse : ∀ Y, ¬Extends (onGround A Dᶜ) {c} Y := by
    rintro Y ⟨S, ⟨_, hS⟩, hI, _⟩
    have hh := hS (hI (Finset.mem_singleton_self c))
    exact (Finset.mem_compl.mp hh) hmem
  apply hc
  simp [eligible, density, prob, hfalse]

private theorem trim_center {n r : ℕ} (B : Finset (Fin r)) (hB : B.Nonempty)
    (P : Fin r → Fin n → Prop)
    (hP : ∀ i ∈ B, n < 8 * (Finset.univ.filter (P i)).card) :
    ∃ c : Fin n, B.card < 8 * (B.filter (fun i => P i c)).card := by
  by_contra! h
  have hcount : (∑ i ∈ B, (Finset.univ.filter (P i)).card) =
      ∑ c : Fin n, (B.filter (fun i => P i c)).card := by
    exact Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow P
  have hleft := Finset.sum_lt_sum_of_nonempty hB hP
  have hright := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n)))
    (fun c _ => h c)
  simp only [Finset.sum_const, smul_eq_mul, ← Finset.mul_sum] at hleft hright
  rw [hcount] at hleft
  simp only [Finset.card_univ, Fintype.card_fin] at hright
  nlinarith

/-- One greedy star settles at least a sixteenth of the unsettled families. -/
private theorem trim_step {n r : ℕ} (hn : 0 < n)
    (A : Fin r → Finset (Fin n) → Prop) {z q : ℝ}
    (hz : 0 ≤ 4*z) (hz1 : 4*z ≤ 1) (hq : 0 < q) (hq1 : q ≤ 1)
    (hcomplete : ∀ (D : Finset (Fin n)) (i : Fin r) (c : Fin n),
      ¬eligible (onGround (A i) Dᶜ) z c →
      1 - prob q (Extends (onGround (A i) Dᶜ) {c}) ≤ 1/8)
    (D : Finset (Fin n)) (f : Fin n → Fin n)
    (hf : ∀ v ∈ D, f v ∈ D ∧ f (f v) = f v) :
    ∃ (E : Finset (Fin n)) (g : Fin n → Fin n),
      (E.card : ℝ) ≤ D.card + 2*q*n + 1 ∧
      (∀ v ∈ E, g v ∈ E ∧ g (g v) = g v) ∧
      ((trimBad A z E g).card : ℝ) ≤ (15/16 : ℝ)*(trimBad A z D f).card := by
  let B := trimBad A z D f
  by_cases hB : B.Nonempty
  · let P (i : Fin r) (v : Fin n) := ¬eligible (onGround (A i) Dᶜ) z v
    obtain ⟨c, hc⟩ := trim_center B hB P (by
      intro i hi
      have hbad := (Finset.mem_filter.mp hi).2
      exact lt_of_not_ge fun h => hbad (Or.inr (by simpa only [P] using h)))
    let T := B.filter (fun i => P i c)
    have hcT : B.card < 8*T.card := by simpa only [T, P] using hc
    have hT : T.Nonempty := Finset.card_pos.mp (by omega)
    have hcD : c ∉ D := by
      obtain ⟨i, hi⟩ := hT
      exact trim_ineligible_outside (A i) D z (Finset.mem_filter.mp hi).2
    obtain ⟨Y, hY, hfail⟩ := trim_sample T hT
      (fun i => Extends (onGround (A i) Dᶜ) {c}) hq hq1
      (by simpa using hn)
      (by intro i hi; exact hcomplete D i c (Finset.mem_filter.mp hi).2)
    simp only [Fintype.card_fin] at hY
    let E := D ∪ insert c Y
    let g (v : Fin n) := if v ∈ D then f v else c
    have hDE : D ⊆ E := Finset.subset_union_left
    have hcE : c ∈ E := by simp [E]
    have hgf : ∀ v ∈ D, g v = f v := by intro v hv; simp [g, hv]
    have hgc : g c = c := by simp [g, hcD]
    have hgood : ∀ i, trimGood A z D f i → trimGood A z E g i :=
      fun _ hi => trim_good_mono A hz hz1 hDE hgf hi
    have hfound : ∀ i, Extends (onGround (A i) Dᶜ) {c} Y → trimGood A z E g i := by
      rintro i ⟨S, ⟨hS, hSD⟩, hcs, hSY⟩
      refine Or.inl ⟨S, hS, c, hcs (Finset.mem_singleton_self c), ?_, ?_⟩
      · intro v hv
        apply Finset.mem_union_right D
        simpa only [Finset.singleton_union] using hSY hv
      · intro v hv
        simp [g, Finset.mem_compl.mp (hSD hv)]
    let K := T.filter (fun i => Extends (onGround (A i) Dᶜ) {c} Y)
    have hK : K ⊆ B := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
    have hnew : trimBad A z E g ⊆ B := by
      intro i hi
      simp only [trimBad, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => hi (hgood i h)⟩
    have hdisj : Disjoint (trimBad A z E g) K := by
      apply Finset.disjoint_left.mpr
      intro i hi hiK
      exact (Finset.mem_filter.mp hi).2 (hfound i (Finset.mem_filter.mp hiK).2)
    have hcard : (trimBad A z E g).card + K.card ≤ B.card := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact Finset.card_le_card (Finset.union_subset hnew hK)
    have hpart : K.card +
        (T.filter (fun i => ¬Extends (onGround (A i) Dᶜ) {c} Y)).card = T.card :=
      Finset.card_filter_add_card_filter_not _
    have hshrink : 16 * (trimBad A z E g).card ≤ 15 * B.card := by
      omega
    refine ⟨E, g, ?_, ?_, ?_⟩
    · have hsize := Finset.card_union_le D (insert c Y)
      have hins := Finset.card_insert_le c Y
      have hsize' : (E.card : ℝ) ≤ D.card + ((insert c Y).card : ℝ) := by
        exact_mod_cast hsize
      have hins' : ((insert c Y).card : ℝ) ≤ Y.card + 1 := by exact_mod_cast hins
      linarith
    · intro v hv
      by_cases hvD : v ∈ D
      · have hfv := hf v hvD
        rw [hgf v hvD]
        exact ⟨hDE hfv.1, (hgf (f v) hfv.1).trans hfv.2⟩
      · have hgv : g v = c := by simp [g, hvD]
        rw [hgv]
        exact ⟨hcE, hgc⟩
    · have hh : (16 : ℝ)*(trimBad A z E g).card ≤ 15*B.card := by exact_mod_cast hshrink
      change ((trimBad A z E g).card : ℝ) ≤ (15/16 : ℝ)*B.card
      linarith
  · have hzero : B = ∅ := Finset.not_nonempty_iff_eq_empty.mp hB
    refine ⟨D, f, ?_, hf, ?_⟩
    · have : 0 ≤ 2*q*(n : ℝ) := by positivity
      linarith
    · change (B.card : ℝ) ≤ (15/16 : ℝ)*B.card
      simp [hzero]

/-- Iteration of the one-step lemma, retaining all earlier stars. -/
private theorem trim_iterate {n r : ℕ} (hn : 0 < n)
    (A : Fin r → Finset (Fin n) → Prop) {z q : ℝ}
    (hz : 0 ≤ 4*z) (hz1 : 4*z ≤ 1) (hq : 0 < q) (hq1 : q ≤ 1)
    (hcomplete : ∀ (D : Finset (Fin n)) (i : Fin r) (c : Fin n),
      ¬eligible (onGround (A i) Dᶜ) z c →
      1 - prob q (Extends (onGround (A i) Dᶜ) {c}) ≤ 1/8)
    (k : ℕ) :
    ∃ (D : Finset (Fin n)) (f : Fin n → Fin n),
      (D.card : ℝ) ≤ k*(2*q*n+1) ∧
      (∀ v ∈ D, f v ∈ D ∧ f (f v) = f v) ∧
      ((trimBad A z D f).card : ℝ) ≤ (r : ℝ)*Real.exp (-(k : ℝ)/16) := by
  induction k with
  | zero =>
    refine ⟨∅, id, by simp, by simp, ?_⟩
    simpa using (show ((trimBad A z ∅ id).card : ℝ) ≤ r by
      have h := Finset.card_le_univ (trimBad A z ∅ id)
      simp only [Fintype.card_fin] at h
      exact_mod_cast h)
  | succ k ih =>
    obtain ⟨D, f, hsize, hf, hbad⟩ := ih
    obtain ⟨E, g, hsize', hg, hbad'⟩ :=
      trim_step hn A hz hz1 hq hq1 hcomplete D f hf
    refine ⟨E, g, ?_, hg, ?_⟩
    · push_cast
      nlinarith
    · have hfac : (15/16 : ℝ) ≤ Real.exp (-(1/16 : ℝ)) := by
        have := Real.add_one_le_exp (-(1/16 : ℝ))
        linarith
      calc
        ((trimBad A z E g).card : ℝ)
            ≤ (15/16 : ℝ)*(trimBad A z D f).card := hbad'
        _ ≤ (15/16 : ℝ)*((r : ℝ)*Real.exp (-(k : ℝ)/16)) :=
          mul_le_mul_of_nonneg_left hbad (by norm_num)
        _ ≤ Real.exp (-(1/16 : ℝ))*((r : ℝ)*Real.exp (-(k : ℝ)/16)) :=
          mul_le_mul_of_nonneg_right hfac (by positivity)
        _ = (r : ℝ)*Real.exp (-(↑(k+1) : ℝ)/16) := by
          rw [show -(↑(k+1) : ℝ)/16 = -(1/16 : ℝ) + -(k : ℝ)/16 by push_cast; ring,
            Real.exp_add]
          ring

private theorem trim_exp_eighth : Real.exp (-8) ≤ (1/8 : ℝ) := by
  have h := Real.add_one_le_exp 8
  have hm := mul_le_mul_of_nonneg_left h (Real.exp_pos (-8)).le
  have heq : Real.exp (-8)*Real.exp 8 = 1 := by rw [← Real.exp_add]; norm_num
  nlinarith [Real.exp_pos (-8)]

/-- Greedily build disjoint auxiliary stars for an arbitrary finite collection
of row families. The only external probabilistic input is amplification of
increasing events. In particular, no uniformity assumption on the families is
made, and the cardinality first moment is proved directly from `Cap.bias`. -/
theorem trim {n r : ℕ} {L z : ℝ}
    (hL : (10 : ℝ)^20 ≤ L) (hn : L^100 ≤ (n : ℝ))
    (hlog : Real.log n = L) (hz : z = 1/L^5)
    (hr : r ≤ n^12)
    (hamp : ∀ (F : Finset (Fin n) → Prop),
      (∀ ⦃s t⦄, s ⊆ t → F s → F t) →
      ∀ {p q : ℝ}, 0 < p → p ≤ q/2 → q ≤ 1 →
        1 - prob q F ≤ Real.exp (-(q/(2*p))*prob p F))
    (A : Fin r → Finset (Fin n) → Prop) :
    ∃ (D : Finset (Fin n)) (f : Fin n → Fin n),
      (D.card : ℝ)*L ≤ n ∧
      (∀ v ∈ D, f v ∈ D ∧ f (f v) = f v) ∧
      ∀ i, (∃ S, A i S ∧ ∃ c ∈ S, S ⊆ D ∧ ∀ v ∈ S, f v = c) ∨
        8 * (Finset.univ.filter (fun v => ¬eligible (onGround (A i) Dᶜ) z v)).card ≤ n := by
  have hLbig : (1000 : ℝ) ≤ L := le_trans (by norm_num) hL
  have hLpos : 0 < L := by linarith
  have hLone : 1 ≤ L := by linarith
  have hnpos : (0 : ℝ) < n := lt_of_lt_of_le (pow_pos hLpos 100) hn
  have hnNat : 0 < n := by exact_mod_cast hnpos
  let q : ℝ := 1/L^3
  have hq : 0 < q := by dsimp [q]; positivity
  have hq1 : q ≤ 1 := by
    dsimp [q]
    exact (div_le_one (pow_pos hLpos 3)).mpr (one_le_pow₀ hLone)
  have hp : 0 < 4*z := by rw [hz]; positivity
  have hratio : 1024 ≤ q/(2*(4*z)) := by
    have heq : q/(2*(4*z)) = L^2/8 := by
      rw [hz]
      dsimp [q]
      field_simp
      ring
    rw [heq]
    nlinarith [sq_nonneg (L-1000)]
  have hpq : 4*z ≤ q/2 := by
    have h := (le_div_iff₀ (show 0 < 2*(4*z) by positivity)).mp hratio
    linarith
  have hp1 : 4*z ≤ 1 := by linarith
  have hcomplete : ∀ (D : Finset (Fin n)) (i : Fin r) (c : Fin n),
      ¬eligible (onGround (A i) Dᶜ) z c →
      1 - prob q (Extends (onGround (A i) Dᶜ) {c}) ≤ 1/8 := by
    intro D i c hc
    let F := Extends (onGround (A i) Dᶜ) {c}
    have hden : (1/128 : ℝ) ≤ prob (4*z) F := le_of_not_gt hc
    have h := hamp F (trim_extends_mono _ _) hp hpq hq1
    have hm := mul_le_mul_of_nonneg_left hden
      (show 0 ≤ q/(2*(4*z)) by positivity)
    calc
      1 - prob q F ≤ Real.exp (-(q/(2*(4*z)))*prob (4*z) F) := h
      _ ≤ Real.exp (-8) := Real.exp_le_exp.mpr (by nlinarith)
      _ ≤ 1/8 := trim_exp_eighth
  let k : ℕ := ⌈256*L⌉₊
  have hklo : 256*L ≤ (k : ℝ) := Nat.le_ceil _
  have hkhi : (k : ℝ) ≤ 257*L := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ 256*L by positivity)
    dsimp [k]
    linarith
  have hpow : L^3 ≤ L^100 := pow_le_pow_right₀ hLone (by norm_num)
  have hqn : 1 ≤ q*(n : ℝ) := by
    dsimp [q]
    rw [one_div_mul_eq_div]
    exact (one_le_div (pow_pos hLpos 3)).mpr (hpow.trans hn)
  have hbudget : (k : ℝ)*(2*q*n+1)*L ≤ n := by
    calc
      (k : ℝ)*(2*q*n+1)*L ≤ (257*L)*(3*q*n)*L := by
        apply mul_le_mul_of_nonneg_right _ hLpos.le
        exact mul_le_mul hkhi (by linarith) (by positivity) (by positivity)
      _ = (771/L)*(n : ℝ) := by
        dsimp [q]
        field_simp
        ring
      _ ≤ (1 : ℝ)*n := mul_le_mul_of_nonneg_right
        ((div_le_one hLpos).mpr (by linarith)) (Nat.cast_nonneg n)
      _ = n := one_mul _
  have hexp : Real.exp L = (n : ℝ) := by rw [← hlog, Real.exp_log hnpos]
  have hr12 : (r : ℝ) ≤ (n : ℝ)^12 := by exact_mod_cast hr
  have hdecay : (r : ℝ)*Real.exp (-(k : ℝ)/16) < 1 := by
    calc
      (r : ℝ)*Real.exp (-(k : ℝ)/16)
          ≤ (n : ℝ)^12*Real.exp (-(k : ℝ)/16) :=
        mul_le_mul_of_nonneg_right hr12 (Real.exp_pos _).le
      _ = Real.exp (12*L)*Real.exp (-(k : ℝ)/16) := by
        have he : Real.exp (12*L) = (n : ℝ)^12 := by
          simpa only [Nat.cast_ofNat, hexp] using Real.exp_nat_mul L 12
        rw [he]
      _ = Real.exp (12*L + -(k : ℝ)/16) := (Real.exp_add _ _).symm
      _ < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  obtain ⟨D, f, hD, hf, hbad⟩ := trim_iterate hnNat A hp.le hp1 hq hq1 hcomplete k
  refine ⟨D, f, (mul_le_mul_of_nonneg_right hD hLpos.le).trans hbudget, hf, ?_⟩
  have hsmall : (trimBad A z D f).card < 1 := by
    exact_mod_cast (lt_of_le_of_lt hbad hdecay)
  have hempty : trimBad A z D f = ∅ := Finset.card_eq_zero.mp (by omega)
  intro i
  change trimGood A z D f i
  by_contra hi
  have himem : i ∈ trimBad A z D f := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
  simp [hempty] at himem

end
end Lemmata.SpanningTreeXcLowerBound.Sharp
