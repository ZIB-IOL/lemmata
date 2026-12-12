module

public import Lemmata.SpanningTreeXcLowerBound.Sharp.Fractional
public import Lemmata.SpanningTreeXcLowerBound.SelfScaled
import all Lemmata.SpanningTreeMinSplit.Trees

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound.Sharp

open Lemmata.SpanningTreeMinSplit Finset SimpleGraph
open scoped Classical

noncomputable section

namespace FractionalUpper

variable {n : ℕ}

/-- Connectivity using only vertices of the row. -/
def Joined (T : Tree n) (S : Finset (Fin n)) (u v : Fin n) : Prop :=
  ∃ p : T.val.Walk u v, ∀ x ∈ p.support, x ∈ S

lemma joined_refl (T : Tree n) {S : Finset (Fin n)} {u : Fin n} (hu : u ∈ S) :
    Joined T S u u := ⟨.nil, by simpa using hu⟩

lemma joined_symm {T : Tree n} {S : Finset (Fin n)} {u v : Fin n}
    (h : Joined T S u v) : Joined T S v u := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p.reverse, by simpa using hp⟩

lemma joined_trans {T : Tree n} {S : Finset (Fin n)} {u v w : Fin n}
    (h : Joined T S u v) (h' : Joined T S v w) : Joined T S u w := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨q, hq⟩ := h'
  refine ⟨p.append q, fun x hx => ?_⟩
  exact ((p.mem_support_append_iff q).mp hx).elim (hp x) (hq x)

lemma rootWalk_eq (T : Tree n) {u v : Fin n} (p : T.val.Walk u v) (hp : p.IsPath) :
    rootWalk T u v = p :=
  (T.property.existsUnique_path u v).unique (rootWalk_isPath T u v) hp

/-- Acyclicity makes every connecting walk contain the unique path. -/
lemma support_of_joined {T : Tree n} {S : Finset (Fin n)} {u v : Fin n}
    (h : Joined T S u v) : ∀ x ∈ (rootWalk T u v).support, x ∈ S := by
  obtain ⟨p, hp⟩ := h
  rw [rootWalk_eq T p.toPath.val p.toPath.property]
  exact fun x hx => hp x (p.support_toPath_subset_support hx)

lemma missing_of_not_joined {T : Tree n} {S : Finset (Fin n)} {u v : Fin n}
    (h : ¬ Joined T S u v) : ∃ p ∈ (rootWalk T u v).support, p ∉ S := by
  by_contra! h'
  exact h ⟨rootWalk T u v, h'⟩

/-- Parent-closed sets contain every root-to-vertex path. -/
lemma support_of_parent_closed (T : Tree n) (S : Finset (Fin n))
    {u v : Fin n} (p : T.val.Walk u v) (hp : p.IsPath)
    (hu : u ∈ S) (hv : v ∈ S) (hc : ∀ w ∈ S, parent T u w ∈ S) :
    ∀ x ∈ p.support, x ∈ S := by
  induction p using SimpleGraph.Walk.concatRec with
  | Hnil => simpa using hu
  | @Hconcat u v w p h ih =>
    obtain ⟨hp', hw⟩ := (SimpleGraph.Walk.isPath_concat h).mp hp
    have hwu : w ≠ u := fun he => hw (he ▸ p.start_mem_support)
    have hpar : parent T u w = v := by
      rw [parent, ite_eq_right hwu, rootWalk_eq T (p.concat h) hp,
        SimpleGraph.Walk.penultimate_concat]
    have hv' : v ∈ S := hpar ▸ hc w hv
    intro x hx
    rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hx
    exact hx.elim (ih hp' hu hv' hc x) (fun he => he ▸ hv)

lemma positive_of_missing (S : Subtour n) (T : Tree n) {u v p : Fin n}
    (hu : u ∈ S.val) (hv : v ∈ S.val)
    (hp : p ∈ (rootWalk T u v).support) (hpS : p ∉ S.val) :
    0 < subtourMatrix n S T := by
  by_contra hpos
  have hle : subtourSlack T S.val ≤ 0 := le_of_not_gt hpos
  have hc : ∀ w ∈ S.val, parent T u w ∈ S.val := by
    intro w hw
    by_cases hwu : w = u
    · simpa [hwu] using hu
    by_contra hpar
    have hterm : (1 : ℝ) ≤ subtourSlack T S.val := by
      rw [TauUpper.rooted_slack T S.val u hu]
      calc
        (1 : ℝ) = (if parent T u w ∈ S.val then 0 else 1) := by simp [hpar]
        _ ≤ ∑ j ∈ S.val.erase u, if parent T u j ∈ S.val then (0 : ℝ) else 1 :=
          single_le_sum (f := fun j => if parent T u j ∈ S.val then (0 : ℝ) else 1)
            (fun _ _ => by positivity) (mem_erase.mpr ⟨hwu, hw⟩)
    linarith
  exact hpS (support_of_parent_closed T S.val (rootWalk T u v)
    (rootWalk_isPath T u v) hu hv hc p hp)

lemma exists_not_joined (S : Subtour n) (T : Tree n) (hpos : 0 < subtourMatrix n S T)
    {u : Fin n} (hu : u ∈ S.val) : ∃ v ∈ S.val, ¬ Joined T S.val u v := by
  by_contra! h
  have hz : subtourSlack T S.val = 0 := by
    rw [TauUpper.rooted_slack T S.val u hu]
    apply sum_eq_zero
    intro v hv
    have hv' := mem_erase.mp hv
    have hp := support_of_joined (h v hv'.2) (parent T u v)
      (parent_support T u v hv'.1)
    simp [hp]
  exact (ne_of_gt hpos) hz

/-- The unhalved mask weight on the `n-2` unmarked vertices. -/
def maskWeight (n : ℕ) (D : Finset (Fin n)) : ℝ :=
  1 / ((D.card : ℝ) * ((n - 2).choose D.card : ℝ))

lemma maskWeight_nonneg (D : Finset (Fin n)) : 0 ≤ maskWeight n D := by
  unfold maskWeight
  positivity

lemma mask_sum (S : Subtour n) (p : Fin n) (hp : p ∉ S.val) :
    (∑ D : Finset (Fin n), if Disjoint S.val D ∧ p ∈ D then maskWeight n D else 0) =
      1 / ((S.val.card : ℝ) - 1) := by
  rw [TauUpper.sum_disjoint_containing S.val p hp]
  let Y := S.valᶜ.erase p
  have hcard : Y.card + S.val.card = n - 1 := by
    have he : Y.card + 1 = S.valᶜ.card := card_erase_add_one (mem_compl.mpr hp)
    have hc : S.valᶜ.card + S.val.card = n := by
      simp only [card_compl_add_card, Fintype.card_fin]
    omega
  have hY : Y.card < n - 2 := by
    have hS := S.property.1
    omega
  calc
    _ = ∑ D ∈ Y.powerset,
        (1 : ℝ) / (((D.card : ℝ) + 1) * ((n - 2).choose (D.card + 1) : ℝ)) := by
      apply sum_congr rfl
      intro D hD
      have hpD : p ∉ D := fun h => (mem_erase.mp (mem_powerset.mp hD h)).1 rfl
      simp only [maskWeight, card_insert_of_notMem hpD, Nat.cast_add, Nat.cast_one]
    _ = 1 / (((n - 2 : ℕ) : ℝ) - Y.card) := TauUpper.mask_identity_finset Y (n - 2) hY
    _ = 1 / ((S.val.card : ℝ) - 1) := by
      have hn : 2 ≤ n := by have := S.property; omega
      have hc : (Y.card : ℝ) + (S.val.card : ℝ) = ((n - 1 : ℕ) : ℝ) := by
        exact_mod_cast hcard
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at hc
      rw [Nat.cast_sub hn, Nat.cast_ofNat]
      congr 1
      linarith

lemma pair_weight (Z : Finset (Fin n)) (hZ : Z.card = n - 2) :
    ∑ D ∈ Z.powerset, maskWeight n D = (harmonic (n - 2) : ℝ) := by
  unfold maskWeight
  rw [sum_powerset_apply_card
    (fun d => (1 : ℝ) / ((d : ℝ) * ((n - 2).choose d : ℝ)))]
  simp only [nsmul_eq_mul]
  calc
    _ = ∑ d ∈ range (Z.card + 1), (d : ℝ)⁻¹ := by
      apply sum_congr rfl
      intro d hd
      have hdN : d ≤ n - 2 := by have := mem_range.mp hd; omega
      have hB : ((n - 2).choose d : ℝ) ≠ 0 := by
        exact_mod_cast Nat.choose_ne_zero hdN
      rw [hZ, one_div, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hB, one_mul]
    _ = (harmonic (n - 2) : ℝ) := by
      rw [← hZ, harmonic, Rat.cast_sum, sum_range_succ']
      simp

/-- Ordered pairs of endpoints and masks; invalid masks have weight zero. -/
abbrev Index (n : ℕ) := Fin n × Fin n × Finset (Fin n)

def rows (n : ℕ) (k : Index n) : Set (Subtour n) :=
  {S | k.1 ∈ S.val ∧ k.2.1 ∈ S.val ∧ Disjoint S.val k.2.2}

def cols (n : ℕ) (k : Index n) : Set (Tree n) :=
  {T | ∃ p ∈ (rootWalk T k.1 k.2.1).support, p ∈ k.2.2}

def weight (n : ℕ) (k : Index n) : ℝ :=
  if k.1 ≠ k.2.1 ∧ k.1 ∉ k.2.2 ∧ k.2.1 ∉ k.2.2 then
    (1 / 2) * maskWeight n k.2.2 else 0

lemma weight_nonneg (k : Index n) : 0 ≤ weight n k := by
  unfold weight
  split_ifs
  · exact mul_nonneg (by norm_num) (maskWeight_nonneg _)
  · rfl

lemma rectangle_positive (k : Index n) (S : Subtour n) (hS : S ∈ rows n k)
    (T : Tree n) (hT : T ∈ cols n k) : 0 < subtourMatrix n S T := by
  obtain ⟨hu, hv, hD⟩ := hS
  obtain ⟨p, hp, hpD⟩ := hT
  exact positive_of_missing S T hu hv hp (fun hpS => disjoint_left.mp hD hpS hpD)

def entry (S : Subtour n) (T : Tree n) (k : Index n) : ℝ :=
  {k | S ∈ rows n k ∧ T ∈ cols n k}.indicator (weight n) k

lemma entry_nonneg (S : Subtour n) (T : Tree n) (k : Index n) : 0 ≤ entry S T k := by
  simp only [entry, Set.indicator_apply]
  split_ifs
  · exact weight_nonneg _
  · rfl

/-- Every separated ordered pair receives at least half the reciprocal of `|S|-1`.
The witness is any missing vertex of the path, not necessarily the parent of an endpoint. -/
lemma pair_mass (S : Subtour n) (T : Tree n) {u v : Fin n}
    (hu : u ∈ S.val) (hv : v ∈ S.val) (h : ¬ Joined T S.val u v) :
    (1 / 2 : ℝ) * (1 / ((S.val.card : ℝ) - 1)) ≤
      ∑ D : Finset (Fin n), entry S T (u, v, D) := by
  obtain ⟨p, hp, hpS⟩ := missing_of_not_joined h
  have huv : u ≠ v := by
    rintro rfl
    exact h (joined_refl T hu)
  rw [← mask_sum S p hpS, mul_sum]
  apply sum_le_sum
  intro D _
  by_cases hD : Disjoint S.val D ∧ p ∈ D
  · have huD : u ∉ D := disjoint_left.mp hD.1 hu
    have hvD : v ∉ D := disjoint_left.mp hD.1 hv
    have hr : S ∈ rows n (u, v, D) := ⟨hu, hv, hD.1⟩
    have hc : T ∈ cols n (u, v, D) := ⟨p, hp, hD.2⟩
    simp [entry, hr, hc, weight, huv, huD, hvD, hD]
  · simpa only [ite_eq_right hD, mul_zero] using entry_nonneg S T (u, v, D)

/-- A nontrivial component and its complement supply both orientations of at least
`|S|-1` separated unordered pairs. -/
lemma coverage (S : Subtour n) (T : Tree n) (hpos : 0 < subtourMatrix n S T) :
    1 ≤ ∑ k : Index n, entry S T k := by
  obtain ⟨u, hu⟩ := subtour_nonempty S
  obtain ⟨v, hv, huv⟩ := exists_not_joined S T hpos hu
  let A := S.val.filter (Joined T S.val u)
  let B := S.val.filter (fun w => ¬ Joined T S.val u w)
  have hA : A.Nonempty := ⟨u, mem_filter.mpr ⟨hu, joined_refl T hu⟩⟩
  have hB : B.Nonempty := ⟨v, mem_filter.mpr ⟨hv, huv⟩⟩
  have hdis : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro x hx hx'
    exact (mem_filter.mp hx').2 (mem_filter.mp hx).2
  have hcard : A.card + B.card = S.val.card := card_filter_add_card_filter_not _
  have hcross {a b : Fin n} (ha : a ∈ A) (hb : b ∈ B) :
      a ∈ S.val ∧ b ∈ S.val ∧ ¬ Joined T S.val a b := by
    obtain ⟨haS, hua⟩ := mem_filter.mp ha
    obtain ⟨hbS, hub⟩ := mem_filter.mp hb
    exact ⟨haS, hbS, fun hab => hub (joined_trans hua hab)⟩
  let P := A ×ˢ B ∪ B ×ˢ A
  have hPcard : P.card = 2 * (A.card * B.card) := by
    rw [card_union_of_disjoint (disjoint_product.mpr (Or.inl hdis)), card_product,
      card_product]
    ring
  have hsep (q : Fin n × Fin n) (hq : q ∈ P) :
      q.1 ∈ S.val ∧ q.2 ∈ S.val ∧ ¬ Joined T S.val q.1 q.2 := by
    rcases mem_union.mp hq with hq | hq
    · exact hcross (mem_product.mp hq).1 (mem_product.mp hq).2
    · obtain ⟨h₂, h₁, hnot⟩ := hcross (mem_product.mp hq).2 (mem_product.mp hq).1
      exact ⟨h₁, h₂, fun h => hnot (joined_symm h)⟩
  have hs : 0 < (S.val.card : ℝ) - 1 := by
    have := S.property.1
    have : (2 : ℝ) ≤ S.val.card := by exact_mod_cast this
    linarith
  have hab : (S.val.card : ℝ) - 1 ≤ (A.card : ℝ) * (B.card : ℝ) := by
    have ha : (1 : ℝ) ≤ A.card := by exact_mod_cast hA.card_pos
    have hb : (1 : ℝ) ≤ B.card := by exact_mod_cast hB.card_pos
    have hc : (A.card : ℝ) + (B.card : ℝ) = S.val.card := by exact_mod_cast hcard
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]
  calc
    (1 : ℝ) ≤ (P.card : ℝ) * ((1 / 2 : ℝ) * (1 / ((S.val.card : ℝ) - 1))) := by
      rw [hPcard, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
      have he : (2 : ℝ) * ((A.card : ℝ) * (B.card : ℝ)) *
          (1 / 2 * (1 / ((S.val.card : ℝ) - 1))) =
          ((A.card : ℝ) * (B.card : ℝ)) / ((S.val.card : ℝ) - 1) := by ring
      rw [he]
      exact (le_div_iff₀ hs).mpr (by simpa using hab)
    _ = ∑ _q ∈ P, ((1 / 2 : ℝ) * (1 / ((S.val.card : ℝ) - 1))) := by simp
    _ ≤ ∑ q ∈ P, ∑ D : Finset (Fin n), entry S T (q.1, q.2, D) := by
      apply sum_le_sum
      intro q hq
      obtain ⟨hq₁, hq₂, hq'⟩ := hsep q hq
      exact pair_mass S T hq₁ hq₂ hq'
    _ ≤ ∑ q : Fin n × Fin n, ∑ D : Finset (Fin n), entry S T (q.1, q.2, D) := by
      apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
      intro q _ _
      exact sum_nonneg (fun D _ => entry_nonneg S T _)
    _ = ∑ k : Index n, entry S T k := by
      simp only [Fintype.sum_prod_type]

lemma weight_pair_sum (u v : Fin n) (huv : u ≠ v) :
    (∑ D : Finset (Fin n), weight n (u, v, D)) =
      (1 / 2 : ℝ) * (harmonic (n - 2) : ℝ) := by
  let Z := ({u, v} : Finset (Fin n))ᶜ
  have hZ : Z.card = n - 2 := by
    have hc : ({u, v} : Finset (Fin n)).card = 2 := by simp [huv]
    have hz := card_compl_add_card ({u, v} : Finset (Fin n))
    simp only [hc, Fintype.card_fin] at hz
    change Z.card + 2 = n at hz
    omega
  calc
    _ = ∑ D : Finset (Fin n),
        if D ∈ Z.powerset then (1 / 2 : ℝ) * maskWeight n D else 0 := by
      apply sum_congr rfl
      intro D _
      simp only [weight, ne_eq, huv, not_false_eq_true, true_and, Z, mem_powerset,
        subset_compl_iff_disjoint_left, disjoint_insert_left, disjoint_singleton_left]
    _ = ∑ D ∈ Z.powerset, (1 / 2 : ℝ) * maskWeight n D := sum_ite_mem_eq _ _
    _ = (1 / 2 : ℝ) * (harmonic (n - 2) : ℝ) := by
      rw [← mul_sum, pair_weight Z hZ]

lemma total_weight (n : ℕ) (hn : 3 ≤ n) :
    (∑ k : Index n, weight n k) = (n.choose 2 : ℝ) * (harmonic (n - 2) : ℝ) := by
  have hroot (u : Fin n) :
      (∑ v : Fin n, ∑ D : Finset (Fin n), weight n (u, v, D)) =
        ((n : ℝ) - 1) * ((1 / 2 : ℝ) * (harmonic (n - 2) : ℝ)) := by
    calc
      _ = ∑ v ∈ (univ : Finset (Fin n)).erase u,
          ∑ D : Finset (Fin n), weight n (u, v, D) := by
        symm
        apply sum_subset (subset_univ _)
        intro v _ hv
        have hvu : v = u := by simpa using hv
        subst v
        simp [weight]
      _ = ∑ _v ∈ (univ : Finset (Fin n)).erase u,
          (1 / 2 : ℝ) * (harmonic (n - 2) : ℝ) := by
        apply sum_congr rfl
        intro v hv
        exact weight_pair_sum u v (mem_erase.mp hv).1.symm
      _ = _ := by
        simp only [sum_const, nsmul_eq_mul, card_erase_of_mem (mem_univ u),
          card_univ, Fintype.card_fin]
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  calc
    _ = ∑ u : Fin n, ∑ v : Fin n, ∑ D : Finset (Fin n), weight n (u, v, D) := by
      simp only [Fintype.sum_prod_type]
    _ = ∑ _u : Fin n, ((n : ℝ) - 1) *
        ((1 / 2 : ℝ) * (harmonic (n - 2) : ℝ)) := sum_congr rfl (fun u _ => hroot u)
    _ = (n.choose 2 : ℝ) * (harmonic (n - 2) : ℝ) := by
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_choose_two]
      ring

/-- The harmonic pair-mask fractional cover, with the two orientations weighted by one half. -/
def cover (n : ℕ) : FractionalCover (subtourMatrix n) (Index n) where
  rows := rows n
  cols := cols n
  wt := weight n
  nonneg := weight_nonneg
  positive := rectangle_positive
  cover := coverage

end FractionalUpper

/-- The fractional rectangle cover upper bound for the subtour slack matrix. -/
theorem fractional_upper (n : ℕ) (hn : 3 ≤ n) :
    ∃ (K : Type) (_ : Fintype K) (C : FractionalCover (subtourMatrix n) K),
      C.cost ≤ (n.choose 2 : ℝ) * (harmonic (n - 2) : ℝ) := by
  refine ⟨FractionalUpper.Index n, inferInstance, FractionalUpper.cover n, ?_⟩
  exact (FractionalUpper.total_weight n hn).le

end
end Lemmata.SpanningTreeXcLowerBound.Sharp
