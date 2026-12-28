module

public import Mathlib

@[expose] public section

/-!
# Prescribed endpoints for distinct subset means

The uniform strict bound from Javier Múgica's
OEIS A259545 (https://oeis.org/A259545), with the minimum fixed at 1.
The main statement is `prescribed_endpoints`.

For n at least 13, count collisions on labelled positions, using an
extra bit of savings when neither internal support contains the other.
For smaller n a single finite certificate works for all prefixes.
-/

namespace Lemmata.DistinctSubsetMeans.Endpoints

open Finset

abbrev I (m : ℕ) := Fin m ⊕ Fin 2
abbrev Pairs (m : ℕ) := Finset (I m) × Finset (I m)

/-- A middle-layer subset of two copies of the index set gives an
equal-size pair by complementing its second half. -/
theorem unequal_count (m : ℕ) :
    (univ.filter fun p : Pairs m => p.1.card ≠ p.2.card).card +
      (2 * (m + 2)).choose (m + 2) ≤ 4 ^ (m + 2) := by
  let f (s : Finset (I m ⊕ I m)) : Pairs m := (s.toLeft, s.toRightᶜ)
  have hinj : Function.Injective f := by
    intro s t h
    have hl : s.toLeft = t.toLeft := congrArg Prod.fst h
    have hr : s.toRight = t.toRight := compl_injective (congrArg Prod.snd h)
    calc
      s = s.toLeft.disjSum s.toRight := toLeft_disjSum_toRight.symm
      _ = t.toLeft.disjSum t.toRight := by rw [hl, hr]
      _ = t := toLeft_disjSum_toRight
  have hc : Fintype.card (I m) = m + 2 := by simp [I]
  have hmid :
      (powersetCard (m + 2) (univ : Finset (I m ⊕ I m))).card ≤
      (univ.filter fun p : Pairs m => ¬ p.1.card ≠ p.2.card).card := by
    refine card_le_card_of_injOn f ?_ hinj.injOn
    intro s hs
    refine mem_filter.mpr ⟨mem_univ _, not_not.mpr ?_⟩
    change s.toLeft.card = s.toRightᶜ.card
    rw [card_compl, hc]
    have h := (card_toLeft_add_card_toRight (u := s)).trans (mem_powersetCard.mp hs).2
    omega
  rw [card_powersetCard, card_univ, Fintype.card_sum, hc, ← two_mul] at hmid
  refine (Nat.add_le_add_left hmid _).trans ?_
  rw [card_filter_add_card_filter_not, card_univ]
  unfold Pairs
  rw [Fintype.card_prod, Fintype.card_finset, hc, ← mul_pow]
  exact le_rfl

private theorem ternary_encoding (α : Type) [DecidableEq α] :
    ∃ f : Finset α × Finset α → α → Fin 3,
      ∀ p q, Disjoint p.1 p.2 → Disjoint q.1 q.2 → f p = f q → p = q := by
  let f (p : Finset α × Finset α) (x : α) : Fin 3 :=
    if x ∈ p.1 then 0 else if x ∈ p.2 then 1 else 2
  have first (p : Finset α × Finset α) (x : α) : x ∈ p.1 ↔ f p x = 0 := by
    by_cases h : x ∈ p.1 <;> by_cases k : x ∈ p.2 <;> simp [f, h, k]
  have second (p : Finset α × Finset α) (h : Disjoint p.1 p.2) (x : α) :
      x ∈ p.2 ↔ f p x = 1 := by
    by_cases hx : x ∈ p.1
    · simp [f, hx, disjoint_left.mp h hx]
    · by_cases hy : x ∈ p.2 <;> simp [f, hx, hy]
  refine ⟨f, ?_⟩
  intro p q hp hq he
  apply Prod.ext
  · ext x
    rw [first p x, first q x, he]
  · ext x
    rw [second p hp x, second q hq x, he]

/-- Every label is in the first set, in the second, or in neither. -/
theorem disjoint_count (m : ℕ) :
    (univ.filter fun p : Pairs m => Disjoint p.1 p.2).card ≤ 3 ^ (m + 2) := by
  obtain ⟨f, hf⟩ := ternary_encoding (I m)
  calc
    _ ≤ (univ : Finset (I m → Fin 3)).card := by
      refine card_le_card_of_injOn f (fun _ _ => mem_univ _) ?_
      intro p hp q hq
      exact hf p q (mem_filter.mp hp).2 (mem_filter.mp hq).2
    _ = _ := by simp [I]

/-- For either inclusion on the interior, record the first set and
the complement of the second by a ternary word. The two endpoints
contribute two independent subsets of a two-element set. -/
theorem comparable_count (m : ℕ) :
    (univ.filter fun p : Pairs m =>
      (∀ i : Fin m, Sum.inl i ∈ p.1 → Sum.inl i ∈ p.2) ∨
      (∀ i : Fin m, Sum.inl i ∈ p.2 → Sum.inl i ∈ p.1)).card ≤ 32 * 3 ^ m := by
  let left (p : Pairs m) := ∀ i : Fin m, Sum.inl i ∈ p.1 → Sum.inl i ∈ p.2
  let right (p : Pairs m) := ∀ i : Fin m, Sum.inl i ∈ p.2 → Sum.inl i ∈ p.1
  obtain ⟨f, hf⟩ := ternary_encoding (Fin m)
  let internal (p : Pairs m) := (p.1.toLeft, p.2.toLeftᶜ)
  let code (p : Pairs m) := (f (internal p), p.1.toRight, p.2.toRight)
  have hd (p : Pairs m) (hp : left p) : Disjoint (internal p).1 (internal p).2 := by
    refine disjoint_left.mpr ?_
    intro x hx hy
    exact mem_compl.mp hy (mem_toLeft.mpr (hp x (mem_toLeft.mp hx)))
  have one : (univ.filter left).card ≤ 16 * 3 ^ m := by
    calc
      _ ≤ (univ : Finset ((Fin m → Fin 3) × Finset (Fin 2) × Finset (Fin 2))).card := by
        refine card_le_card_of_injOn code (fun _ _ => mem_univ _) ?_
        intro p hp q hq he
        have h := hf _ _ (hd p (mem_filter.mp hp).2) (hd q (mem_filter.mp hq).2)
          (congrArg Prod.fst he)
        have h₁ : p.1.toLeft = q.1.toLeft := congrArg Prod.fst h
        have h₂ : p.2.toLeft = q.2.toLeft := compl_injective (congrArg Prod.snd h)
        have h₃ : p.1.toRight = q.1.toRight := congrArg (fun z => z.2.1) he
        have h₄ : p.2.toRight = q.2.toRight := congrArg (fun z => z.2.2) he
        apply Prod.ext
        · exact toLeft_disjSum_toRight.symm.trans
            ((congrArg₂ Finset.disjSum h₁ h₃).trans toLeft_disjSum_toRight)
        · exact toLeft_disjSum_toRight.symm.trans
            ((congrArg₂ Finset.disjSum h₂ h₄).trans toLeft_disjSum_toRight)
      _ = _ := by simp [Fintype.card_finset]; ring
  have other : (univ.filter right).card ≤ (univ.filter left).card := by
    refine card_le_card_of_injOn Prod.swap ?_ Prod.swap_injective.injOn
    intro p hp
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).2⟩
  rw [filter_or]
  exact (card_union_le _ _).trans ((Nat.add_le_add one (other.trans one)).trans
    (le_of_eq (by ring)))

/-- From eleven interior labels onward the middle layer dominates
both exceptional counts and the constant term. -/
theorem numeric_bound (m : ℕ) (hm : 11 ≤ m) :
    32 * 3 ^ m + 2 * 3 ^ (m + 2) + 16 < (2 * (m + 2)).choose (m + 2) := by
  rw [← Nat.centralBinom_eq_two_mul_choose]
  induction m, hm using Nat.le_induction with
  | base =>
    rw [Nat.centralBinom_eq_two_mul_choose, Nat.choose_eq_factorial_div_factorial (by decide)]
    norm_num [Nat.factorial]
  | succ m _ ih =>
    have hg : 3 * (m + 2).centralBinom ≤ (m + 2 + 1).centralBinom := by
      apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos (m + 2))
      rw [Nat.succ_mul_centralBinom_succ, ← mul_assoc]
      exact Nat.mul_le_mul_right _ (by omega)
    rw [show m + 1 + 2 = m + 2 + 1 by omega, pow_succ 3 m, pow_succ 3 (m + 2)]
    exact lt_of_le_of_lt (by omega)
      ((Nat.mul_lt_mul_of_pos_left ih (by decide : 0 < 3)).trans_le hg)

end Lemmata.DistinctSubsetMeans.Endpoints

namespace Lemmata.DistinctSubsetMeans.Endpoints

open Finset

abbrev ComparablePair {m : ℕ} (p : Pairs m) : Prop :=
  (∀ i : Fin m, Sum.inl i ∈ p.1 → Sum.inl i ∈ p.2) ∨
  (∀ i : Fin m, Sum.inl i ∈ p.2 → Sum.inl i ∈ p.1)

/-- Count witnesses in both orders. For equal-size pairs it suffices to
retain disjoint witnesses. An unequal-size pair costs one unit, with one
extra unit for comparable interior sets. Each disjoint pair costs at
most two units. -/
theorem union_bound {F : Type*} [Fintype F] [Nonempty F]
    (m : ℕ) (hm : 11 ≤ m) (s : ℕ) (hs : 2 * s + 4 = 4 ^ (m + 1))
    (bad : Pairs m → Finset F)
    (hweak : ∀ p, (bad p).card * (2 * s) ≤ Fintype.card F)
    (hstrong : ∀ p, p.1.card ≠ p.2.card → ¬ ComparablePair p →
      (bad p).card * (2 * s) * 2 ≤ Fintype.card F)
    (hsymm : ∀ p, ∀ f ∈ bad p, f ∈ bad p.swap)
    (hne : ∀ p, ∀ f ∈ bad p, p.1 ≠ p.2)
    (hcancel : ∀ p, ∀ f ∈ bad p, p.1.card = p.2.card →
      ∃ q : Pairs m, Disjoint q.1 q.2 ∧ f ∈ bad q) :
    ∃ f : F, ∀ p, f ∉ bad p := by
  classical
  let used (p : Pairs m) := if p.1.card ≠ p.2.card ∨ Disjoint p.1 p.2 then bad p else ∅
  let cost (p : Pairs m) : ℕ :=
    (if p.1.card ≠ p.2.card then 1 else 0) +
    (if ComparablePair p then 1 else 0) +
    2 * (if Disjoint p.1 p.2 then 1 else 0)
  have total : (∑ p, cost p) < 4 * (2 * s) := by
    dsimp only [cost]
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← card_filter, ← card_filter, ← card_filter]
    have hpow : 4 ^ (m + 2) = 4 * (2 * s) + 16 := by
      rw [pow_succ 4 (m + 1), ← hs]
      ring
    have hu := unequal_count m
    have hc : (univ.filter fun p : Pairs m => ComparablePair p).card ≤ 32 * 3 ^ m :=
      comparable_count m
    have hd := disjoint_count m
    have hb := numeric_bound m hm
    omega
  have charge (p : Pairs m) :
      (used p).card * (2 * s) * 2 ≤ cost p * Fintype.card F := by
    by_cases hd : Disjoint p.1 p.2
    · have hcost : 2 ≤ cost p := by
        simp only [cost, ite_eq_left hd]
        omega
      rw [show used p = bad p from ite_eq_left (Or.inr hd), mul_comm _ 2]
      exact Nat.mul_le_mul hcost (hweak p)
    by_cases hu : p.1.card ≠ p.2.card
    · rw [show used p = bad p from ite_eq_left (Or.inl hu)]
      by_cases hc : ComparablePair p
      · have hcost : cost p = 2 := by simp [cost, hc, hu, hd]
        rw [hcost, mul_comm _ 2]
        exact Nat.mul_le_mul_left _ (hweak p)
      · have hcost : cost p = 1 := by simp [cost, hc, hu, hd]
        rw [hcost, one_mul]
        exact hstrong p hu hc
    · simp [used, hd, hu]
  by_contra! hall
  have twice (f : F) : 2 ≤ (univ.filter fun p => f ∈ used p).card := by
    obtain ⟨p, hp⟩ := hall f
    obtain ⟨q, hq, hkeep⟩ : ∃ q : Pairs m,
        f ∈ bad q ∧ (q.1.card ≠ q.2.card ∨ Disjoint q.1 q.2) := by
      by_cases he : p.1.card = p.2.card
      · obtain ⟨q, hd, hq⟩ := hcancel p f hp he
        exact ⟨q, hq, .inr hd⟩
      · exact ⟨p, hp, .inl he⟩
    have hswap : q.swap.1.card ≠ q.swap.2.card ∨ Disjoint q.swap.1 q.swap.2 :=
      hkeep.imp Ne.symm (fun h => h.symm)
    have hdiff : q ≠ q.swap := fun e => hne q f hq (congrArg Prod.fst e)
    have hsub : {q, q.swap} ⊆ (univ.filter fun p => f ∈ used p) := by
      intro r hr
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rcases mem_insert.mp hr with rfl | hr
      · simpa only [used, ite_eq_left hkeep] using hq
      · rw [mem_singleton.mp hr]
        simpa only [used, ite_eq_left hswap] using hsymm q f hq
    simpa only [card_pair hdiff] using card_le_card hsub
  have lower : 2 * Fintype.card F ≤ ∑ p, (used p).card := by
    calc
      _ = ∑ _ : F, 2 := by simp [mul_comm]
      _ ≤ ∑ f : F, (univ.filter fun p => f ∈ used p).card := sum_le_sum fun f _ => twice f
      _ = _ := by
        simpa only [bipartiteAbove, bipartiteBelow, filter_mem_eq_inter, univ_inter] using
          sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := univ) (t := univ)
            (fun (f : F) (p : Pairs m) => f ∈ used p)
  apply (not_le_of_gt (Nat.mul_lt_mul_of_pos_right total (Fintype.card_pos (α := F))))
  calc
    _ = 2 * Fintype.card F * (2 * s) * 2 := by ring
    _ ≤ (∑ p, (used p).card) * (2 * s) * 2 := by gcongr
    _ ≤ _ := by
      rw [sum_mul, sum_mul, sum_mul]
      exact sum_le_sum fun p _ => charge p

end Lemmata.DistinctSubsetMeans.Endpoints


namespace Lemmata.DistinctSubsetMeans.Endpoints

open Finset


def Different (s : Finset ℕ) : Prop :=
  ∀ u v : Finset ℕ, u ⊆ s → v ⊆ s → u.Nonempty → v.Nonempty →
    (∑ x ∈ u, x) * v.card = (∑ x ∈ v, x) * u.card → u = v

def Realized (n M : ℕ) : Prop :=
  ∃ s : Finset ℕ, s.card = n ∧ 1 ∈ s ∧ M ∈ s ∧
    (∀ x ∈ s, 1 ≤ x ∧ x ≤ M) ∧ Different s

def label (M : ℕ) {m s : ℕ} (f : Fin m → Fin s × Bool) : I m → ℕ
  | .inl i => 2 + 2 * (f i).1.val + (f i).2.toNat
  | .inr j => if j.val = 0 then 1 else M

def collision {m : ℕ} (w : I m → ℕ) (u v : Finset (I m)) : Prop :=
  u.Nonempty ∧ v.Nonempty ∧ u ≠ v ∧
    (∑ x ∈ u, w x) * v.card = (∑ x ∈ v, w x) * u.card

/-- A collision-free assignment also separates singleton labels. Its
image therefore realizes the required size, endpoints and subset means. -/
theorem of_labels {m s M : ℕ} (hM : 2*s+1 < M) (f : Fin m → Fin s × Bool)
    (h : ∀ u v, ¬ collision (label M f) u v) : Realized (m+2) M := by
  let w := label M f
  have hi : Function.Injective w := by
    intro i j he
    by_contra hne
    exact h {i} {j} ⟨singleton_nonempty _, singleton_nonempty _,
      fun eq => hne (singleton_inj.mp eq), by simpa only [sum_singleton, card_singleton,
        mul_one] using he⟩
  refine ⟨univ.image w, ?_, ?_, ?_, ?_, ?_⟩
  · rw [card_image_of_injective _ hi, card_univ]
    simp [I]
  · exact mem_image.mpr ⟨.inr 0, mem_univ _, rfl⟩
  · exact mem_image.mpr ⟨.inr 1, mem_univ _, rfl⟩
  · intro x hx
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    cases i with
    | inl i =>
      have ht := (f i).1.isLt
      change 1 ≤ 2 + 2 * (f i).1.val + (f i).2.toNat ∧
        2 + 2 * (f i).1.val + (f i).2.toNat ≤ M
      cases (f i).2 <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega
    | inr j =>
      simp only [w, label]
      split <;> omega
  · intro u v hu hv hnu hnv heq
    obtain ⟨p, _, rfl⟩ := subset_image_iff.mp hu
    obtain ⟨q, _, rfl⟩ := subset_image_iff.mp hv
    rw [sum_image hi.injOn, sum_image hi.injOn, card_image_of_injective _ hi,
      card_image_of_injective _ hi] at heq
    by_contra hne
    exact h p q ⟨image_nonempty.mp hnu, image_nonempty.mp hnv,
      fun eq => hne (congrArg (image w) eq), heq⟩

/-- Equal-cardinality collisions survive removing the common positions. -/
theorem cancel_equal {m : ℕ} {w : I m → ℕ} {u v : Finset (I m)}
    (h : collision w u v) (hc : u.card = v.card) :
    ∃ a b, Disjoint a b ∧ collision w a b := by
  obtain ⟨hu, _, hne, hsum⟩ := h
  rw [← hc] at hsum
  have he := Nat.eq_of_mul_eq_mul_right (card_pos.mpr hu) hsum
  have hp : (u \ v).Nonempty := by
    by_contra hn
    have hu' := sdiff_eq_empty_iff_subset.mp (not_nonempty_iff_eq_empty.mp hn)
    exact hne (eq_of_subset_of_card_le hu' hc.ge)
  have hc' : (u \ v).card = (v \ u).card := by
    have a := card_sdiff_add_card_inter u v
    have b := card_sdiff_add_card_inter v u
    rw [inter_comm v u] at b
    omega
  have hq : (v \ u).Nonempty := card_pos.mp ((card_pos.mpr hp).trans_eq hc')
  have hd : Disjoint (u \ v) (v \ u) :=
    disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hx).2 (mem_sdiff.mp hy).1
  refine ⟨u \ v, v \ u, hd, hp, hq, ?_, ?_⟩
  · intro hsame
    obtain ⟨i, hi⟩ := hp
    exact disjoint_left.mp hd hi (hsame ▸ hi)
  · have a := sum_inter_add_sum_sdiff u v w
    have b := sum_inter_add_sum_sdiff v u w
    rw [inter_comm v u] at b
    rw [hc', add_left_cancel (a.trans (he.trans b.symm))]

end Lemmata.DistinctSubsetMeans.Endpoints

namespace Lemmata.DistinctSubsetMeans.Endpoints

open Finset

abbrev Maps (m s : ℕ) := Fin m → Fin s × Bool

variable {m s M : ℕ}

open scoped Classical

noncomputable def solutions (s M : ℕ) (p : Pairs m) : Finset (Maps m s) :=
  univ.filter (fun f => collision (label M f) p.1 p.2)

private def coef (p : Pairs m) (x : I m) : ℤ :=
  (if x ∈ p.1 then (p.2.card : ℤ) else 0) -
    (if x ∈ p.2 then (p.1.card : ℤ) else 0)

private lemma coef_sum (p : Pairs m) (w : I m → ℤ) :
    ∑ x, coef p x * w x =
      (∑ x ∈ p.1, w x) * p.2.card - (∑ x ∈ p.2, w x) * p.1.card := by
  simp only [coef, sub_mul, ite_mul, zero_mul, sum_sub_distrib,
    ← sum_filter, filter_mem_eq_inter, univ_inter, ← mul_sum]
  ring

private lemma vanish {p : Pairs m} {f : Maps m s} (h : f ∈ solutions s M p) :
    ∑ x, coef p x * (label M f x : ℤ) = 0 := by
  rw [coef_sum, sub_eq_zero]
  exact_mod_cast (mem_filter.mp h).2.2.2.2

private lemma inside {p : Pairs m} {f : Maps m s} (hM : 1 < M)
    (h : f ∈ solutions s M p) : ∃ i : Fin m, coef p (.inl i) ≠ 0 := by
  by_contra! hzero
  have bal : ∑ x, coef p x = 0 := by
    simpa [mul_comm] using coef_sum p (fun _ => 1)
  have he := vanish h
  rw [Fintype.sum_sum_type, Fin.sum_univ_two] at bal he
  simp only [hzero, zero_mul, label, sum_const_zero, zero_add] at bal he
  have ha := (mem_filter.mp h).2
  have h0 : coef p (.inr 0) = 0 := by
    norm_num at he
    have hh : coef p (.inr 1) * ((M : ℤ) - 1) = 0 := by linarith
    have := (mul_eq_zero.mp hh).resolve_right (by omega)
    omega
  have h1 : coef p (.inr 1) = 0 := by omega
  have eq (x : I m) : coef p x = 0 := by
    rcases x with i | j
    · exact hzero i
    · fin_cases j
      · exact h0
      · exact h1
  apply ha.2.2.1
  ext x
  have hx := eq x
  have hl := card_pos.mpr ha.1
  have hr := card_pos.mpr ha.2.1
  unfold coef at hx
  split_ifs at hx <;> first | tauto | omega

private lemma labelled_inj {f g : Maps m s} {i : Fin m}
    (h : label M f (.inl i) = label M g (.inl i)) : f i = g i := by
  simp only [label] at h
  apply Prod.ext
  · apply Fin.ext
    have := Bool.toNat_le (f i).2
    have := Bool.toNat_le (g i).2
    omega
  · cases hf : (f i).2 <;> cases hg : (g i).2 <;>
      simp only [hf, hg, Bool.toNat_false, Bool.toNat_true] at h <;> first | rfl | omega

private lemma delta_eq {f g : Maps m s} {p : Pairs m}
    (hf : f ∈ solutions s M p) (hg : g ∈ solutions s M p) :
    ∑ k : Fin m, coef p (.inl k) *
      ((label M f (.inl k) : ℤ) - label M g (.inl k)) = 0 := by
  have h := sub_eq_zero.mpr ((vanish hf).trans (vanish hg).symm)
  rw [← sum_sub_distrib, Fintype.sum_sum_type] at h
  simpa only [label, ← mul_sub, sub_self, mul_zero, sum_const_zero, add_zero] using h

private lemma outside_eq {f g : Maps m s} {i : Fin m} (h : f i = g i) :
    (label M f (.inl i) : ℤ) - label M g (.inl i) = 0 := by
  simp [label, h]

/-- At one internal position the collision equation has nonzero coefficient.
Remember the other labels and replace that coordinate by a fresh digit. -/
theorem weak_bound (s : ℕ) (hM : 1 < M) (p : Pairs m) :
    (solutions s M p).card * (2*s) ≤ Fintype.card (Maps m s) := by
  by_cases hn : (solutions s M p).Nonempty
  · obtain ⟨f, hf⟩ := hn
    obtain ⟨i, hi⟩ := inside hM hf
    let enc : ↥(solutions s M p) × (Fin s × Bool) → Maps m s :=
      fun x k => if k = i then x.2 else x.1.val k
    have inj : Function.Injective enc := by
      rintro ⟨⟨a, ha⟩, r⟩ ⟨⟨b, hb⟩, t⟩ he
      have rt : r = t := by simpa [enc] using congrFun he i
      have hx (k : Fin m) (hk : k ≠ i) : a k = b k := by
        simpa [enc, hk] using congrFun he k
      have h := delta_eq ha hb
      rw [sum_eq_single i (fun k _ hk => by rw [outside_eq (hx k hk), mul_zero])
        (by simp)] at h
      have hl := (mul_eq_zero.mp h).resolve_left hi
      have hab : a = b := by
        funext k
        by_cases hk : k = i
        · subst k
          exact labelled_inj (M := M) (by exact_mod_cast sub_eq_zero.mp hl)
        · exact hx k hk
      subst b t
      rfl
    simpa only [Fintype.card_prod, Fintype.card_coe, Fintype.card_bool,
      Fintype.card_fin, mul_comm s 2] using Fintype.card_le_of_injective enc inj
  · simp [not_nonempty_iff_eq_empty.mp hn]

private lemma only_two {p : Pairs m} {a b : Maps m s}
    (ha : a ∈ solutions s M p) (hb : b ∈ solutions s M p)
    {i j : Fin m} (hij : i ≠ j) (hx : ∀ k, k ≠ i → k ≠ j → a k = b k) :
    coef p (.inl i) * ((label M a (.inl i) : ℤ) - label M b (.inl i)) +
      coef p (.inl j) * ((label M a (.inl j) : ℤ) - label M b (.inl j)) = 0 := by
  have h := delta_eq ha hb
  rw [← add_sum_erase _ _ (mem_univ i), sum_eq_single j] at h
  · exact h
  · intro k hk hkj
    rw [outside_eq (hx k (mem_erase.mp hk).1 hkj), mul_zero]
  · simp [hij.symm]

private lemma separated {a b x y : ℤ} (ha : 0 < |a|) (hab : |a| < |b|)
    (hx : |x| ≤ 1) (he : a*x + b*y = 0) : x = 0 ∧ y = 0 := by
  have hy : y = 0 := by
    by_contra hn
    have h1 : |a*x| ≤ |a| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right ha.le hx
    have h2 : |b| ≤ |b*y| := by
      rw [abs_mul]
      exact le_mul_of_one_le_right (abs_nonneg _) (by have := abs_pos.mpr hn; omega)
    rw [show b*y = -(a*x) by linarith, abs_neg] at h2
    exact (h2.trans h1).not_gt hab
  rw [hy, mul_zero, add_zero] at he
  exact ⟨(mul_eq_zero.mp he).resolve_left (abs_pos.mp ha), hy⟩

/-- For unequal coefficients, once the other positions and the pair of
consecutive values at i are known, the assignment is forced. -/
private theorem two_digits (s M : ℕ) (p : Pairs m) {i j : Fin m}
    (hi : 0 < |coef p (.inl i)|)
    (hj : |coef p (.inl i)| < |coef p (.inl j)|) :
    (solutions s M p).card * (2*s) * 2 ≤ Fintype.card (Maps m s) := by
  have hij : i ≠ j := by rintro rfl; exact lt_irrefl _ hj
  let enc : (↥(solutions s M p) × (Fin s × Bool)) × Bool → Maps m s :=
    fun x k => if k = j then x.1.2 else if k = i then ((x.1.1.val i).1, x.2)
      else x.1.1.val k
  have inj : Function.Injective enc := by
    rintro ⟨⟨⟨a, ha⟩, r⟩, c⟩ ⟨⟨⟨b, hb⟩, t⟩, d⟩ he
    have rt : r = t := by simpa [enc] using congrFun he j
    have hd : (a i).1 = (b i).1 ∧ c = d := by simpa [enc, hij] using congrFun he i
    have hx (k : Fin m) (hk : k ≠ i) (hl : k ≠ j) : a k = b k := by
      simpa [enc, hk, hl] using congrFun he k
    have bound : |(label M a (.inl i) : ℤ) - label M b (.inl i)| ≤ 1 := by
      rw [abs_le]
      simp only [label, hd.1]
      have := Bool.toNat_le (a i).2
      have := Bool.toNat_le (b i).2
      omega
    obtain ⟨si, sj⟩ := separated hi hj bound (only_two ha hb hij hx)
    have hab : a = b := by
      funext k
      by_cases hk : k = i
      · subst k
        exact labelled_inj (M := M) (by exact_mod_cast sub_eq_zero.mp si)
      by_cases hl : k = j
      · subst k
        exact labelled_inj (M := M) (by exact_mod_cast sub_eq_zero.mp sj)
      exact hx k hk hl
    have cd := hd.2
    subst b t d
    rfl
  simpa only [Fintype.card_prod, Fintype.card_coe, Fintype.card_bool,
    Fintype.card_fin, mul_comm s 2] using Fintype.card_le_of_injective enc inj

theorem strong_bound (s M : ℕ) (p : Pairs m)
    (hc : p.1.card ≠ p.2.card)
    (hx : ¬ ((∀ i : Fin m, Sum.inl i ∈ p.1 → Sum.inl i ∈ p.2) ∨
      (∀ i : Fin m, Sum.inl i ∈ p.2 → Sum.inl i ∈ p.1))) :
    (solutions s M p).card * (2*s) * 2 ≤ Fintype.card (Maps m s) := by
  push Not at hx
  obtain ⟨⟨i, hi, hi'⟩, j, hj, hj'⟩ := hx
  have h₁ : |coef p (.inl i)| = (p.2.card : ℤ) := by simp [coef, hi, hi']
  have h₂ : |coef p (.inl j)| = (p.1.card : ℤ) := by simp [coef, hj, hj']
  have h₃ := card_pos.mpr (show p.1.Nonempty from ⟨_, hi⟩)
  have h₄ := card_pos.mpr (show p.2.Nonempty from ⟨_, hj⟩)
  rcases lt_or_gt_of_ne hc with h | h
  · exact two_digits s M p (i := j) (j := i) (by omega) (by omega)
  · exact two_digits s M p (i := i) (j := j) (by omega) (by omega)

theorem large {n M : ℕ} (hn : 13 ≤ n) (hM : 4^(n-1) ≤ M+1) : Realized n M := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n-2, by omega⟩
  let s := 2 * 4^m - 2
  have hp : 4 ≤ 4^m := by
    simpa using Nat.pow_le_pow_right (show 0 < 4 by decide) (show 1 ≤ m by omega)
  have he : 2*s+4 = 4^(m+1) := by
    dsimp [s]
    rw [pow_succ]
    omega
  have : Nonempty (Fin s) := ⟨⟨0, by dsimp [s]; omega⟩⟩
  have hM' : 2*s+1 < M := by
    rw [show m+2-1=m+1 by omega] at hM
    omega
  have hm : 11 ≤ m := by omega
  have hs : ∀ p : Pairs m, ∀ f ∈ solutions s M p, f ∈ solutions s M p.swap := by
    intro p f hf
    obtain ⟨a,b,c,d⟩ := (mem_filter.mp hf).2
    exact mem_filter.mpr ⟨mem_univ _, b, a, Ne.symm c, d.symm⟩
  have hu : ∀ p : Pairs m, ∀ f ∈ solutions s M p, p.1 ≠ p.2 :=
    fun _ _ hf => (mem_filter.mp hf).2.2.2.1
  have hd : ∀ p : Pairs m, ∀ f ∈ solutions s M p, p.1.card = p.2.card →
      ∃ q : Pairs m, Disjoint q.1 q.2 ∧ f ∈ solutions s M q := by
    intro p f hf hc
    obtain ⟨a,b,hdis,hcol⟩ := cancel_equal (mem_filter.mp hf).2 hc
    exact ⟨(a,b), hdis, mem_filter.mpr ⟨mem_univ _, hcol⟩⟩
  obtain ⟨f, hf⟩ := union_bound m hm s he (solutions s M)
    (weak_bound s (by omega)) (strong_bound s M) hs hu hd
  refine of_labels hM' f fun u v h => hf (u,v) ?_
  exact mem_filter.mpr ⟨mem_univ _, h⟩

end Lemmata.DistinctSubsetMeans.Endpoints

namespace Lemmata.DistinctSubsetMeans.Endpoints

open Finset

private def pairs : List ℕ → List (ℕ × ℕ)
  | [] => [(0, 0)]
  | a :: xs =>
    let rows := pairs xs
    rows ++ rows.map fun v => (a + v.1, v.2 + 1)

/-- Equal means force equal keys. For this list, scaling by 32 separates
all nonempty means, and the empty subset has key zero. -/
private def key (p : ℕ × ℕ) : ℕ := p.1 * 32 / p.2

private def initial := [1, 2, 4, 8, 16, 32, 104, 321, 1010, 3056, 9477]

/-- Read the keys once, with bit i marking a previously seen key i. -/
private def fresh : List ℕ → ℕ → Bool
  | [], _ => true
  | i :: is, w => !w.testBit i && fresh is (w ||| (1 <<< i))

private theorem fresh_sound {l : List ℕ} {w : ℕ} (h : fresh l w = true) :
    l.Nodup ∧ ∀ x ∈ l, w.testBit x = false := by
  induction l generalizing w with
  | nil => simp
  | cons i l ih =>
    simp only [fresh, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨hl, hm⟩ := ih h.2
    have hi : i ∉ l := by
      intro hi
      have hh := hm i hi
      simp [Nat.testBit_shiftLeft] at hh
    refine ⟨List.nodup_cons.mpr ⟨hi, hl⟩, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1
    have hh := hm x hx
    simp only [Nat.testBit_or, Bool.or_eq_false_iff] at hh
    exact hh.1

private theorem initial_ok :
    fresh ((pairs initial).map key) 0 = true := by
  decide +kernel

private def stamp (t : Finset ℕ) : ℕ := key (∑ x ∈ t, x, t.card)

private theorem pairs_length (l : List ℕ) : (pairs l).length = 2 ^ l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [pairs, ih, pow_succ, Nat.mul_two]

private theorem pair_witness {l : List ℕ} (hl : l.Nodup) {p : ℕ × ℕ} (hp : p ∈ pairs l) :
    ∃ t : Finset ℕ, t ⊆ l.toFinset ∧ p = (∑ x ∈ t, x, t.card) := by
  induction l generalizing p with
  | nil =>
    simp [pairs] at hp
    exact ⟨∅, empty_subset _, by simpa using hp⟩
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.nodup_cons.mp hl
    rw [List.toFinset_cons]
    rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨t, ht, rfl⟩ := ih hl hp
      exact ⟨t, ht.trans (subset_insert _ _), rfl⟩
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      obtain ⟨t, ht, rfl⟩ := ih hl hq
      have hat : a ∉ t := fun h => ha (List.mem_toFinset.mp (ht h))
      exact ⟨insert a t, insert_subset_insert a ht,
        by simp only [sum_insert hat, card_insert_of_notMem hat]⟩

private theorem stamp_eq {u v : Finset ℕ} (hu : u.Nonempty) (hv : v.Nonempty)
    (h : (∑ x ∈ u, x) * v.card = (∑ x ∈ v, x) * u.card) : stamp u = stamp v := by
  let a := ∑ x ∈ u, x
  let b := ∑ x ∈ v, x
  change a * v.card = b * u.card at h
  change a * 32 / u.card = b * 32 / v.card
  calc
    _ = a * v.card * 32 / (u.card * v.card) := by
      rw [mul_right_comm a v.card 32, Nat.mul_div_mul_right _ _ (card_pos.mpr hv)]
    _ = b * u.card * 32 / (v.card * u.card) := by rw [h, mul_comm u.card v.card]
    _ = _ := by
      rw [mul_right_comm b u.card 32, Nat.mul_div_mul_right _ _ (card_pos.mpr hu)]

/-- All generated keys occur on subsets. Distinctness and the cardinality
of the powerset then imply that the key map is injective. -/
private theorem initial_different : Different initial.toFinset := by
  have hd : initial.Nodup := by decide
  have hc := (fresh_sound initial_ok).1
  have hsub : ((pairs initial).map key).toFinset ⊆ initial.toFinset.powerset.image stamp := by
    intro k hk
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hk)
    obtain ⟨t, ht, rfl⟩ := pair_witness hd hp
    exact mem_image.mpr ⟨t, mem_powerset.mpr ht, rfl⟩
  have hle := card_le_card hsub
  rw [List.toFinset_card_of_nodup hc, List.length_map, pairs_length] at hle
  have hinj : Set.InjOn stamp (↑initial.toFinset.powerset : Set (Finset ℕ)) := by
    apply card_image_iff.mp
    apply le_antisymm card_image_le
    rw [card_powerset, List.toFinset_card_of_nodup hd]
    exact hle
  intro u v hu hv hnu hnv h
  exact hinj (mem_powerset.mpr hu) (mem_powerset.mpr hv) (stamp_eq hnu hnv h)

private theorem radix_unique {a b k l M : ℕ} (ha : a < M) (hb : b < M)
    (h : a + M * k = b + M * l) : a = b ∧ k = l := by
  have he := congrArg (· % M) h
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at he
  rw [he] at h
  exact ⟨he, Nat.eq_of_mul_eq_mul_left (by omega : 0 < M) (Nat.add_left_cancel h)⟩

/-- In a cross product of sums and sizes, the old contribution is less
than M. Its value and the coefficient of M are therefore unique. -/
private theorem insert_different {s : Finset ℕ} {M : ℕ} (hs : Different s)
    (hb : (∑ x ∈ s, x) * (s.card + 1) < M) : Different (insert M s) := by
  intro u v hu hv hnu hnv h
  have hsmall {a b : Finset ℕ} (ha : a ⊆ insert M s) (hb' : b ⊆ insert M s) :
      (∑ x ∈ a.erase M, x) * b.card < M :=
    lt_of_le_of_lt (Nat.mul_le_mul (sum_le_sum_of_subset (subset_insert_iff.mp ha))
      ((card_le_card hb').trans (card_insert_le M s))) hb
  have split (t : Finset ℕ) :
      (∑ x ∈ t, x) = (∑ x ∈ t.erase M, x) + M * (if M ∈ t then 1 else 0) := by
    by_cases hM : M ∈ t
    · rw [ite_eq_left hM, mul_one, sum_erase_add _ _ hM]
    · rw [ite_eq_right hM, mul_zero, add_zero, erase_eq_of_notMem hM]
  rw [split u, split v, add_mul, add_mul, mul_assoc M, mul_assoc M] at h
  obtain ⟨he, hk⟩ := radix_unique (hsmall hu hv) (hsmall hv hu) h
  have hcu := card_pos.mpr hnu
  have hcv := card_pos.mpr hnv
  have hu' := subset_insert_iff.mp hu
  have hv' := subset_insert_iff.mp hv
  by_cases hm : M ∈ u <;> by_cases hn : M ∈ v
  · simp only [ite_eq_left hm, ite_eq_left hn, one_mul] at hk
    have hc : (u.erase M).card = (v.erase M).card := by
      rw [card_erase_of_mem hm, card_erase_of_mem hn, hk]
    have hrest : u.erase M = v.erase M := by
      by_cases hzero : (u.erase M).card = 0
      · rw [card_eq_zero.mp hzero, card_eq_zero.mp (hc.symm.trans hzero)]
      apply hs _ _ hu' hv' (card_pos.mp (by omega)) (card_pos.mp (by omega))
      rw [hk] at he
      rw [Nat.eq_of_mul_eq_mul_right hcu he, hc]
    rw [← insert_erase hm, ← insert_erase hn, hrest]
  · simp only [ite_eq_left hm, ite_eq_right hn, one_mul, zero_mul] at hk
    omega
  · simp only [ite_eq_right hm, ite_eq_left hn, one_mul, zero_mul] at hk
    omega
  · rw [erase_eq_of_notMem hm] at hu' he
    rw [erase_eq_of_notMem hn] at hv' he
    exact hs u v hu' hv' hnu hnv he

private def segment (n : ℕ) : Finset ℕ := (initial.take (n - 1)).toFinset

private theorem segment_data {n : ℕ} (hn : 2 ≤ n) (hl : n ≤ 12) :
    (segment n).card + 1 = n ∧ 1 ∈ segment n ∧
    (∑ x ∈ segment n, x) * ((segment n).card + 1) + 1 < 4 ^ (n - 1) := by
  interval_cases n <;> decide +kernel

/-- Realize both endpoints for all sizes from 2 through 12. -/
theorem small {n M : ℕ} (hn : 2 ≤ n) (hl : n ≤ 12) (hM : 4^(n-1) ≤ M+1) :
    Realized n M := by
  obtain ⟨hc, ho, hb⟩ := segment_data hn hl
  have hm : (∑ x ∈ segment n, x) * ((segment n).card + 1) < M := by omega
  have hsub : segment n ⊆ initial.toFinset := by
    intro x hx
    exact List.mem_toFinset.mpr (List.mem_of_mem_take (List.mem_toFinset.mp hx))
  have hd : Different (segment n) := by
    intro u v hu hv
    exact initial_different u v (hu.trans hsub) (hv.trans hsub)
  have hlo : ∀ x ∈ initial.toFinset, 1 ≤ x := by decide +kernel
  have hhi (x : ℕ) (hx : x ∈ segment n) : x < M := by
    have hs : x ≤ ∑ y ∈ segment n, y :=
      single_le_sum (f := fun t => t) (fun _ _ => Nat.zero_le _) hx
    exact lt_of_le_of_lt (hs.trans (Nat.le_mul_of_pos_right _ (by omega))) hm
  have hnot : M ∉ segment n := fun h => lt_irrefl M (hhi M h)
  refine ⟨insert M (segment n), ?_, mem_insert_of_mem ho, mem_insert_self _ _, ?_,
    insert_different hd hm⟩
  · rw [card_insert_of_notMem hnot, hc]
  · intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · omega
    · exact ⟨hlo _ (hsub hx), (hhi x hx).le⟩

/-- Every maximum from 4^(n-1) - 1 onward occurs with minimum 1. -/
theorem prescribed_endpoints {n M : ℕ} (hn : 2 ≤ n) (hM : 4^(n-1) ≤ M+1) :
    Realized n M := by
  by_cases hl : n ≤ 12
  · exact small hn hl hM
  · exact large (by omega) hM

end Lemmata.DistinctSubsetMeans.Endpoints
