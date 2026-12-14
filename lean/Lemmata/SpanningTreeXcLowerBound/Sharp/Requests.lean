module

public import Lemmata.SpanningTreeXcLowerBound.Sharp.Events

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound.Sharp
open scoped Classical
noncomputable section

private theorem request_parameters {n r k : ℕ} {L z p : ℝ}
    (h : Regime n r L z) (hband : Band n k L p) :
    0 < p ∧ 0 < z ∧ 4*p ≤ z/2 ∧ z ≤ 1/2 ∧ 4*p ≤ 1 ∧
      0 ≤ p/z ∧ p/z ≤ 1/1000000 ∧ 1 ≤ L := by
  have hL : (10 : ℝ) ≤ L := by linarith [h.hL]
  have hL0 : 0 < L := by linarith
  have hk : 0 < (k : ℝ) := lt_of_lt_of_le (pow_pos hL0 40) hband.hk
  have hp : 0 < p := pos_of_mul_pos_left (hband.hp.symm ▸ hk) (Nat.cast_nonneg n)
  have hz : 0 < z := by rw [h.hz]; positivity
  have h5 : (10 : ℝ)^5 ≤ L^5 := pow_le_pow_left₀ (by norm_num) hL 5
  have h15 : (1000000 : ℝ) ≤ L^15 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 10) hL 15
    norm_num at this ⊢
    linarith
  have hratio : p/z = p*L^5 := by simp [h.hz, div_eq_mul_inv]
  have hsmall : p/z ≤ 1/1000000 := by
    rw [hratio]
    have hmul := mul_le_mul_of_nonneg_left h15 (show 0 ≤ p*L^5 by positivity)
    have heq : p*L^5*L^15 = p*L^20 := by ring
    rw [heq] at hmul
    linarith [hband.hpL]
  have hz1 : z ≤ 1/2 := by
    rw [h.hz]
    apply (div_le_iff₀ (pow_pos hL0 5)).2
    norm_num at h5
    linarith
  have h4 : 4*p ≤ z/2 := by
    have := (div_le_iff₀ hz).1 hsmall
    linarith
  exact ⟨hp, hz, h4, hz1, by linarith, by positivity, hsmall, by linarith⟩

section Elementary
variable {V : Type} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
private theorem request_prob_mono {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    {F G : Finset V → Prop} (hFG : ∀ s, F s → G s) : prob p F ≤ prob p G := by
  unfold prob
  apply Finset.sum_le_sum
  intro s _
  have hb := Cap.bias_nonneg hp hp1 s
  by_cases hf : F s
  · simp [hf, hFG s hf]
  · simp only [hf, ite_false]
    split_ifs <;> positivity

omit [DecidableEq V] in
private theorem request_prob_le_one {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (F : Finset V → Prop) : prob p F ≤ 1 := by
  rw [← Cap.bias_sum (V := V) p]
  unfold prob
  apply Finset.sum_le_sum
  intro s _
  split_ifs
  · exact le_rfl
  · exact Cap.bias_nonneg hp hp1 s

omit [DecidableEq V] in
private theorem request_prob_or {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (F G : Finset V → Prop) :
    prob p (fun s => F s ∨ G s) ≤ prob p F + prob p G := by
  unfold prob
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro s _
  have hb := Cap.bias_nonneg hp hp1 s
  by_cases hf : F s <;> by_cases hg : G s <;> simp [hf, hg, hb]

omit [DecidableEq V] in
private theorem request_prob_count {p c : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (F : Finset V → Prop) (E : V → Finset V → Prop)
    (hcount : ∀ s, F s → c ≤ ∑ v, if E v s then (1 : ℝ) else 0) :
    c * prob p F ≤ ∑ v, prob p (E v) := by
  calc
    c * prob p F ≤ ∑ s : Finset V,
        (∑ v, if E v s then (1 : ℝ) else 0) * Cap.bias p s := by
      unfold prob
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro s _
      have hb := Cap.bias_nonneg hp hp1 s
      by_cases hf : F s
      · simp only [hf, ite_true]
        exact mul_le_mul_of_nonneg_right (hcount s hf) hb
      · simp only [hf, ite_false, mul_zero]
        positivity
    _ = ∑ v, prob p (E v) := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      simp only [prob, ite_mul, one_mul, zero_mul]

omit [Fintype V] in
private theorem request_extends_mono (A : Finset V → Prop) (I : Finset V)
    {s t : Finset V} (hst : s ⊆ t) : Extends A I s → Extends A I t := by
  rintro ⟨S, hA, hI, hS⟩
  exact ⟨S, hA, hI, hS.trans (Finset.union_subset_union (Finset.Subset.refl _) hst)⟩

private theorem request_forced_subset {A : Finset V → Prop} {X : Finset V}
    {z : ℝ} {k U : ℕ} {b a t : V} (hv : Valid X b a t)
    {Y : Finset V} (hY : Request A X z k U b a t Y) :
    (forced A X b).erase a ⊆ Y := by
  rcases hY with ⟨_, _, _, R, hRY, haR, hbR, hRX, hA, _, _⟩
  have hSX : WithHubs a b R ⊆ X := by
    simpa only [WithHubs, Finset.insert_subset_iff] using ⟨hv.2.1, hv.1, hRX⟩
  intro v hvD
  have hva : v ≠ a := (Finset.mem_erase.mp hvD).1
  have hvD' := Finset.mem_filter.mp (Finset.mem_of_mem_erase hvD)
  have hvb : v ≠ b := (Finset.mem_erase.mp hvD'.1).1
  have hvS := hvD'.2 _ hA hSX (by simp [WithHubs])
  have hvR : v ∈ R := by simpa [WithHubs, hva, hvb] using hvS
  exact hRY hvR

private theorem request_completion {A : Finset V → Prop} {X : Finset V}
    {z : ℝ} {k U : ℕ} {b a t : V} {Y : Finset V}
    (hY : Request A X z k U b a t Y) :
    Extends A {a,b} (Y \ link A z b a) := by
  rcases hY with ⟨_, _, _, R, hRY, _, _, _, hA, hdisj, _⟩
  refine ⟨WithHubs a b R, hA, ?_, ?_⟩
  · simp [WithHubs]
  · intro v hv
    simp only [WithHubs, Finset.mem_insert] at hv
    rcases hv with rfl | rfl | hv
    · simp
    · simp
    · exact Finset.mem_union_right _
        (Finset.mem_sdiff.mpr ⟨hRY hv, Finset.disjoint_left.mp hdisj hv⟩)

private def requestWeakEvent (A : Finset V → Prop) (z : ℝ) (a b v : V)
    (Y : Finset V) : Prop :=
  v ≠ a ∧ v ≠ b ∧ ¬triple A z a b v ∧ v ∈ Y ∧ Extends A {a,b,v} (Y.erase v)

private theorem request_weak_count {A : Finset V → Prop} {X : Finset V}
    {z : ℝ} {k U : ℕ} {b a t : V} (hnrich : ¬rich A z a b)
    {Y : Finset V} (hY : Request A X z k U b a t Y) :
    (k : ℝ) ≤ 100 * ∑ v, if requestWeakEvent A z a b v Y then (1 : ℝ) else 0 := by
  rcases hY with ⟨_, _, _, R, hRY, haR, hbR, _, hA, _, hk⟩
  have hk' := hk.resolve_left hnrich
  have hsub : R ∩ weakLabels A z a b ⊆
      Finset.univ.filter (fun v => requestWeakEvent A z a b v Y) := by
    intro v hv
    rcases Finset.mem_inter.mp hv with ⟨hvR, hvw⟩
    have hva : v ≠ a := fun he => haR (he ▸ hvR)
    have hvb : v ≠ b := fun he => hbR (he ▸ hvR)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hva, hvb,
      (Finset.mem_filter.mp hvw).2, hRY hvR, ?_⟩
    refine ⟨WithHubs a b R, hA, ?_, ?_⟩
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> simp [WithHubs, hvR]
    · intro x hx
      simp only [WithHubs, Finset.mem_insert] at hx
      rcases hx with rfl | rfl | hx
      · simp
      · simp
      · by_cases hxv : x = v
        · subst x; simp
        · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hxv, hRY hx⟩)
  rw [Finset.sum_boole]
  exact_mod_cast hk'.trans (Nat.mul_le_mul_left 100 (Finset.card_le_card hsub))

private theorem request_weak_prob
    (hsparse : ∀ (F : Finset V → Prop),
      (∀ ⦃s t⦄, s ⊆ t → F s → F t) →
      ∀ {p q : ℝ}, 0 < p → p ≤ q/2 → q ≤ 1 → prob q F ≤ 1/32 →
        prob p F ≤ p/q)
    (hins : ∀ (v : V) {p : ℝ}, 0 ≤ p → p ≤ 1 → ∀ (F : Finset V → Prop),
      prob p (fun S => v ∈ S ∧ F (S.erase v)) =
        p * prob p (fun S => F (S.erase v)))
    {A : Finset V → Prop} {p z : ℝ} {a b : V}
    (hab : a ≠ b) (hp : 0 < p) (hpz : p ≤ z/2) (hz : z ≤ 1)
    (hp1 : p ≤ 1) (v : V) :
    prob p (requestWeakEvent A z a b v) ≤ p * (p/z) := by
  have hz0 : 0 < z := by linarith
  by_cases hv : v ≠ a ∧ v ≠ b ∧ ¬triple A z a b v
  · have hden : density A z {a,b,v} ≤ 1/32 := by
      by_contra hd
      exact hv.2.2 ⟨hab, hv.1.symm, hv.2.1.symm, le_of_lt (lt_of_not_ge hd)⟩
    have hs := hsparse (Extends A {a,b,v})
      (fun {_ _} hst hF => request_extends_mono A {a,b,v} hst hF)
      hp hpz hz hden
    calc
      prob p (requestWeakEvent A z a b v) ≤
          prob p (fun Y => v ∈ Y ∧ Extends A {a,b,v} (Y.erase v)) :=
        request_prob_mono hp.le hp1 (fun _ hY => hY.2.2.2)
      _ = p * prob p (fun Y => Extends A {a,b,v} (Y.erase v)) :=
        hins v hp.le hp1 (Extends A {a,b,v})
      _ ≤ p * prob p (Extends A {a,b,v}) := by
        apply mul_le_mul_of_nonneg_left _ hp.le
        exact request_prob_mono hp.le hp1
          (fun Y hY => request_extends_mono A _ (Finset.erase_subset v Y) hY)
      _ ≤ p * (p/z) := mul_le_mul_of_nonneg_left hs hp.le
  · have hzero : prob p (requestWeakEvent A z a b v) = 0 := by
      unfold prob
      apply Finset.sum_eq_zero
      intro Y _
      have hn : ¬requestWeakEvent A z a b v Y :=
        fun hY => hv ⟨hY.1, hY.2.1, hY.2.2.1⟩
      simp only [hn, ite_false]
    rw [hzero]
    positivity

omit [Fintype V] in
private theorem request_insert_ignored (A : Finset V → Prop) (I H : Finset V)
    (i : V) (hi : i ∈ I ∨ i ∈ H) {Y : Finset V} :
    Extends A I ((insert i Y) \ H) → Extends A I Y := by
  rintro ⟨S, hA, hI, hS⟩
  refine ⟨S, hA, hI, ?_⟩
  intro v hv
  rcases Finset.mem_union.mp (hS hv) with hvI | hvY
  · exact Finset.mem_union_left _ hvI
  · rcases Finset.mem_sdiff.mp hvY with ⟨hvY, hvH⟩
    rcases Finset.mem_insert.mp hvY with rfl | hvY
    · rcases hi with hi | hi
      · exact Finset.mem_union_left _ hi
      · exact (hvH hi).elim
    · exact Finset.mem_union_right _ hvY

omit [Fintype V] in
private theorem request_extends_insert (A : Finset V → Prop) (I : Finset V)
    (i : V) {Y : Finset V} :
    Extends A I (insert i Y) → Extends A I Y ∨ Extends A (insert i I) Y := by
  rintro ⟨S, hA, hI, hS⟩
  by_cases hi : i ∈ S
  · right
    refine ⟨S, hA, Finset.insert_subset_iff.mpr ⟨hi, hI⟩, ?_⟩
    intro v hv
    have hv' := hS hv
    simp only [Finset.mem_union, Finset.mem_insert] at hv' ⊢
    tauto
  · left
    refine ⟨S, hA, hI, ?_⟩
    intro v hv
    rcases Finset.mem_union.mp (hS hv) with hvI | hvY
    · exact Finset.mem_union_left _ hvI
    · rcases Finset.mem_insert.mp hvY with rfl | hvY
      · exact (hi hv).elim
      · exact Finset.mem_union_right _ hvY

private theorem request_good_bound
    (hmono : ∀ (F : Finset V → Prop),
      (∀ ⦃s t⦄, s ⊆ t → F s → F t) →
      ∀ {p q : ℝ}, 0 ≤ p → p ≤ q → q ≤ 1 → prob p F ≤ prob q F)
    (htwo : ∀ (F : Finset V → Prop),
      (∀ ⦃s t⦄, s ⊆ t → F s → F t) →
      ∀ {p z : ℝ}, 0 < p → p ≤ z/2 → z ≤ 1/2 →
      prob z F ≤ 1/32 →
      (∀ i : V, prob z (fun s => F (insert i s)) ≤ 1/16) →
      prob p F ≤ 1000000*(p/z)^2)
    {A : Finset V → Prop} {X : Finset V} {z p : ℝ} {k U : ℕ} {b a t : V}
    (hab : a ≠ b) (hp : 0 < p) (hpz : 4*p ≤ z/2) (hz : z ≤ 1/2)
    (hnex : ¬exceptional A z a b) :
    prob (4*p) (Request A X z k U b a t) ≤ 10^10*(p/z)^2 := by
  have hz0 : 0 < z := by linarith
  have hp1 : 4*p ≤ 1 := by linarith
  let F : Finset V → Prop := fun Y => Extends A {a,b} (Y \ link A z b a)
  have hF : ∀ ⦃s t⦄, s ⊆ t → F s → F t := by
    intro s t hst hFs
    exact request_extends_mono A {a,b}
      (Finset.sdiff_subset_sdiff hst (Finset.Subset.refl _)) hFs
  have hpair : prob z (Extends A {a,b}) ≤ 1/64 := by
    have hd : density A (2*z) {a,b} ≤ 1/64 := by
      by_contra hd
      exact hnex (Or.inl ⟨hab, le_of_lt (lt_of_not_ge hd)⟩)
    exact (hmono (Extends A {a,b})
      (fun {_ _} hst hFs => request_extends_mono A _ hst hFs)
      hz0.le (by linarith) (by linarith)).trans hd
  have h0 : prob z F ≤ 1/32 := by
    have hle : prob z F ≤ prob z (Extends A {a,b}) :=
      request_prob_mono hz0.le (by linarith)
        (fun _ hY => request_extends_mono A _ Finset.sdiff_subset hY)
    linarith
  have h1 : ∀ i : V, prob z (fun Y => F (insert i Y)) ≤ 1/16 := by
    intro i
    by_cases hi : i ∈ ({a,b} : Finset V) ∨ i ∈ link A z b a
    · have hle : prob z (fun Y => F (insert i Y)) ≤ prob z (Extends A {a,b}) :=
        request_prob_mono hz0.le (by linarith)
          (fun _ hY => request_insert_ignored A {a,b} (link A z b a) i hi hY)
      linarith
    · have hia : a ≠ i := by
        intro he; apply hi; left; simp [← he]
      have hib : b ≠ i := by
        intro he; apply hi; left; simp [← he]
      have hnt : ¬triple A z a b i := by
        intro htr
        have hpi : pair A z a i := by
          by_contra hpi
          exact hnex (Or.inr ⟨i, htr, hpi⟩)
        exact hi (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpi, htr⟩))
      have htr : prob z (Extends A {a,b,i}) ≤ 1/32 := by
        by_contra hd
        exact hnt ⟨hab, hia, hib, le_of_lt (lt_of_not_ge hd)⟩
      have hle : prob z (fun Y => F (insert i Y)) ≤
          prob z (Extends A {a,b}) + prob z (Extends A {a,b,i}) := by
        calc
          _ ≤ prob z (fun Y => Extends A {a,b} Y ∨ Extends A {a,b,i} Y) := by
            apply request_prob_mono hz0.le (by linarith)
            intro Y hY
            have hY' := request_extends_mono A {a,b} Finset.sdiff_subset hY
            have he : insert i ({a,b} : Finset V) = {a,b,i} := by
              ext v; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
            simpa only [he] using request_extends_insert A {a,b} i hY'
          _ ≤ _ := request_prob_or hz0.le (by linarith) _ _
      linarith
  have htwo' := htwo F hF (by positivity : 0 < 4*p) hpz hz h0 h1
  calc
    prob (4*p) (Request A X z k U b a t) ≤ prob (4*p) F :=
      request_prob_mono (by positivity) hp1 (fun _ hY => request_completion hY)
    _ ≤ 1000000*((4*p)/z)^2 := htwo'
    _ ≤ 10^10*(p/z)^2 := by
      have hs : 0 ≤ (p/z)^2 := sq_nonneg _
      nlinarith [show ((4*p)/z)^2 = 16*(p/z)^2 by ring]

end Elementary

private theorem request_exceptional_bound {n k U : ℕ} {p z : ℝ}
    (hsparse : ∀ (F : Finset (Fin n) → Prop),
      (∀ ⦃s t⦄, s ⊆ t → F s → F t) →
      ∀ {p q : ℝ}, 0 < p → p ≤ q/2 → q ≤ 1 → prob q F ≤ 1/32 →
        prob p F ≤ p/q)
    (hins : ∀ (v : Fin n) {p : ℝ}, 0 ≤ p → p ≤ 1 →
      ∀ (F : Finset (Fin n) → Prop),
      prob p (fun S => v ∈ S ∧ F (S.erase v)) =
        p * prob p (fun S => F (S.erase v)))
    (hp : 0 < p) (hpz : 4*p ≤ z/2) (hz : z ≤ 1) (hp1 : 4*p ≤ 1)
    (hk : 0 < (k : ℝ)) (hpn : p*n = (k : ℝ))
    (A : Finset (Fin n) → Prop) (X : Finset (Fin n)) (b a t : Fin n)
    (hab : a ≠ b) (hnrich : ¬rich A z a b) :
    prob (4*p) (Request A X z k U b a t) ≤ 1600*(p/z) := by
  have hcount := request_prob_count (by positivity : 0 ≤ 4*p) hp1
    (Request A X z k U b a t) (requestWeakEvent A z a b)
    (c := (k : ℝ)/100) (fun Y hY => by
      have hc := request_weak_count hnrich hY
      linarith)
  have hsum : (∑ v : Fin n, prob (4*p) (requestWeakEvent A z a b v)) ≤
      n * ((4*p) * ((4*p)/z)) := by
    calc
      _ ≤ ∑ _v : Fin n, (4*p) * ((4*p)/z) :=
        Finset.sum_le_sum (fun v _ => request_weak_prob hsparse hins hab
          (by positivity) hpz hz hp1 v)
      _ = _ := by simp
  have halg : (n : ℝ) * ((4*p) * ((4*p)/z)) =
      ((k : ℝ)/100) * (1600*(p/z)) := by rw [← hpn]; ring
  rw [halg] at hsum
  exact (mul_le_mul_iff_right₀ (show 0 < (k : ℝ)/100 by positivity)).mp
    (hcount.trans hsum)

/-- The increasing necessary event for an unlisted capture is bounded by its penalty.
The five probability estimates are explicit inputs, specialized to `Fin n`. -/
theorem request_bound {n r k U : ℕ} {L z p : ℝ}
    (h : Regime n r L z) (hband : Band n k L p) (hth : Threshold n U L p)
    (A : Finset (Fin n) → Prop) (X : Finset (Fin n)) (b a t : Fin n)
    (hv : Valid X b a t)
    (hmono : ∀ (F : Finset (Fin n) → Prop),
      (∀ ⦃s t⦄, s ⊆ t → F s → F t) →
      ∀ {p q : ℝ}, 0 ≤ p → p ≤ q → q ≤ 1 → prob p F ≤ prob q F)
    (hsparse : ∀ (F : Finset (Fin n) → Prop),
      (∀ ⦃s t⦄, s ⊆ t → F s → F t) →
      ∀ {p q : ℝ}, 0 < p → p ≤ q/2 → q ≤ 1 → prob q F ≤ 1/32 →
        prob p F ≤ p/q)
    (hsub : ∀ (W : Finset (Fin n)) {p : ℝ}, 0 ≤ p → p ≤ 1 →
      prob p (fun S => W ⊆ S) = p^W.card)
    (hins : ∀ (v : Fin n) {p : ℝ}, 0 ≤ p → p ≤ 1 →
      ∀ (F : Finset (Fin n) → Prop),
      prob p (fun S => v ∈ S ∧ F (S.erase v)) =
        p * prob p (fun S => F (S.erase v)))
    (htwo : ∀ (F : Finset (Fin n) → Prop),
      (∀ ⦃s t⦄, s ⊆ t → F s → F t) →
      ∀ {p z : ℝ}, 0 < p → p ≤ z/2 → z ≤ 1/2 →
      prob z F ≤ 1/32 →
      (∀ i : Fin n, prob z (fun s => F (insert i s)) ≤ 1/16) →
      prob p F ≤ 1000000*(p/z)^2) :
    prob (4*p) (Request A X z k U b a t) ≤ penalty A X z p U b a t := by
  rcases request_parameters h hband with ⟨hp, hz0, hpz, hz, hp1, hratio, _, hL⟩
  by_cases hm : Live A X z b a t ∧ (missing A X b).card ≤ U ∧ Small A X U
  · rw [penalty, ite_eq_left hm]
    by_cases hd : 3 ≤ (forced A X b).card
    · rw [ite_eq_left hd]
      calc
        prob (4*p) (Request A X z k U b a t) ≤
            prob (4*p) (fun Y => (forced A X b).erase a ⊆ Y) :=
          request_prob_mono (by positivity) hp1 (fun _ hY => request_forced_subset hv hY)
        _ = (4*p)^((forced A X b).card - 1) := by
          rw [hsub _ (by positivity) hp1, Finset.card_erase_of_mem hm.1.1]
    · rw [ite_eq_right hd]
      by_cases hr : rich A z a b
      · rw [ite_eq_left hr]
        exact (request_prob_le_one (by positivity) hp1 _).trans
          ((one_le_pow₀ hL).trans hth.hu)
      · rw [ite_eq_right hr]
        by_cases he : exceptional A z a b
        · rw [ite_eq_left he]
          have hk : 0 < (k : ℝ) := lt_of_lt_of_le (pow_pos (by linarith : 0 < L) 40) hband.hk
          have hb := request_exceptional_bound (U := U) hsparse hins hp hpz (by linarith) hp1
            hk hband.hp A X b a t hv.2.2.2.1 hr
          linarith
        · rw [ite_eq_right he]
          exact request_good_bound hmono htwo hv.2.2.2.1 hp hpz hz he
  · rw [penalty, ite_eq_right hm]
    have hzero : prob (4*p) (Request A X z k U b a t) = 0 := by
      unfold prob
      apply Finset.sum_eq_zero
      intro Y _
      have hn : ¬Request A X z k U b a t Y :=
        fun hY => hm ⟨hY.1, hY.2.1, hY.2.2.1⟩
      simp only [hn, ite_false]
    exact hzero.le

/-- A penalty below the aggregate budget is at most one half. -/
theorem request_half {n r k U : ℕ} {L z p : ℝ}
    (h : Regime n r L z) (hband : Band n k L p) (hth : Threshold n U L p)
    (A : Finset (Fin n) → Prop) (X : Finset (Fin n)) (b a t : Fin n)
    (hc : penalty A X z p U b a t < p*U / L^3) :
    penalty A X z p U b a t ≤ 1/2 := by
  rcases request_parameters h hband with ⟨hp, _, hpz, hz, hp1, hratio, hsmall, hL⟩
  unfold penalty at hc ⊢
  split_ifs at hc ⊢ with hm hd hr he
  · have hpow : (4*p)^((forced A X b).card - 1) ≤ (4*p)^1 :=
      pow_le_pow_of_le_one (by positivity) hp1 (by omega)
    simp only [pow_one] at hpow
    linarith
  · have hpu : 0 < p*(U : ℝ) :=
      lt_of_lt_of_le (pow_pos (by linarith : 0 < L) 6) hth.hu
    have hle : p*(U : ℝ)/L^3 ≤ p*U := div_le_self hpu.le (one_le_pow₀ hL)
    exact (not_lt_of_ge hle hc).elim
  · linarith
  · have hs := mul_self_le_mul_self hratio hsmall
    nlinarith
  · norm_num

end
end Lemmata.SpanningTreeXcLowerBound.Sharp
