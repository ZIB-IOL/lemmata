module

public import Lemmata.DistinctSubsetMeans.Statement
public import Lemmata.DistinctSubsetMeans.Endpoints
public import Mathlib

@[expose] public section

/-!
# The exponential growth rate of sets with distinct subset means

For the lower bound we pair the two halves of each even subset in the order
of its indices. For the upper bound we give each grid cell a label recording
both the column count and the binary encoding of its row.
-/

namespace Lemmata.DistinctSubsetMeans

open Finset

private theorem mean_eq_iff {u v : Finset ℕ} (hu : u.Nonempty) (hv : v.Nonempty) :
    mean u = mean v ↔ (∑ x ∈ u, x) * v.card = (∑ x ∈ v, x) * u.card := by
  have up : (u.card : ℚ) ≠ 0 := by exact_mod_cast (card_pos.mpr hu).ne'
  have vp : (v.card : ℚ) ≠ 0 := by exact_mod_cast (card_pos.mpr hv).ne'
  unfold mean
  rw [div_eq_div_iff up vp]
  norm_cast

private theorem hasDistinctMeans.mono {s t : Finset ℕ} (h : hasDistinctMeans s)
    (ht : t ⊆ s) : hasDistinctMeans t := by
  apply Set.InjOn.mono _ h
  exact fun _ hx => ⟨hx.1.trans ht, hx.2⟩

private theorem admissible_iff {n m : ℕ} :
    admissible n m ↔
      ∃ s : Finset ℕ, s.card = n ∧ (∀ x ∈ s, 0 < x ∧ x ≤ m) ∧ hasDistinctMeans s := by
  constructor
  · rintro ⟨s, hs, h⟩
    obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hs
    exact ⟨s, hcard, fun _ hx => mem_Icc.mp (hsub hx), h⟩
  · rintro ⟨s, hcard, hsub, h⟩
    exact ⟨s, mem_powersetCard.mpr ⟨fun _ hx => mem_Icc.mpr (hsub _ hx), hcard⟩, h⟩

section Encoding

variable {α : Type} [DecidableEq α]

/-- Equality of means in ratio two is already enough for the encoding. -/
def NoDouble (w : α → ℕ) : Prop :=
  ∀ u v : Finset α, v.card = 2 * u.card →
    v.sum w = 2 * u.sum w → u = ∅

theorem noDouble_of_distinct {s : Finset ℕ} (h : hasDistinctMeans s)
    (w : α → ℕ) (hw : Function.Injective w) (hs : ∀ i, w i ∈ s) :
    NoDouble w := by
  intro u v hc hv
  by_contra hu
  have hn : 0 < u.card := card_pos.mpr (nonempty_iff_ne_empty.mpr hu)
  have vn : 0 < v.card := by omega
  have sub (t : Finset α) : t.image w ⊆ s := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    exact hs i
  have hu' := (card_pos.mp hn).image w
  have hv' := (card_pos.mp vn).image w
  have he := h ⟨sub u, hu'⟩ ⟨sub v, hv'⟩ ((mean_eq_iff hu' hv').mpr (by
      simp only [sum_image hw.injOn, card_image_of_injective _ hw, hv, hc]
      ring))
  have eq := congrArg Finset.card he
  rw [card_image_of_injective _ hw, card_image_of_injective _ hw] at eq
  omega

/-- A column of coefficients in {-2,-1,0,1} cannot have zero weighted
and unweighted sums unless it vanishes. -/
private theorem collapse {w : α → ℕ} (h : NoDouble w) (x y z : Finset α)
    (hd : Disjoint x (y ∩ z)) (hc : x.card = y.card + z.card)
    (hs : x.sum w = y.sum w + z.sum w) :
    x = y ∪ z ∧ Disjoint y z := by
  let b := y ∪ z
  let i := y ∩ z
  have hi : i ⊆ b \ x := by
    intro a ha
    exact mem_sdiff.mpr ⟨mem_union_left _ (mem_inter.mp ha).1,
      fun ha' => disjoint_left.mp hd ha' ha⟩
  have hd' : Disjoint (x \ b) ((b \ x) \ i) := by
    exact disjoint_left.mpr fun _ hl hr => (mem_sdiff.mp hl).2
      (mem_sdiff.mp (mem_sdiff.mp hr).1).1
  have bc : b.card + i.card = x.card := (card_union_add_card_inter y z).trans hc.symm
  have bs : b.sum w + i.sum w = x.sum w :=
    (sum_union_inter (f := w) (s₁ := y) (s₂ := z)).trans hs.symm
  have lc := card_sdiff_add_card_inter x b
  have rc := card_sdiff_add_card_inter b x
  rw [inter_comm b x] at rc
  have ls := sum_inter_add_sum_sdiff x b w
  have rs := sum_inter_add_sum_sdiff b x w
  rw [inter_comm b x] at rs
  have empty := h (b \ x) ((x \ b) ∪ ((b \ x) \ i)) (by
    rw [card_union_of_disjoint hd', card_sdiff_of_subset hi]
    have := card_le_card hi
    omega) (by
    rw [sum_union hd']
    have := sum_sdiff (f := w) hi
    change (x \ b).sum w + ((b \ x) \ i).sum w = 2 * (b \ x).sum w
    change (x ∩ b).sum w + (x \ b).sum w = x.sum w at ls
    change (x ∩ b).sum w + (b \ x).sum w = b.sum w at rs
    change ((b \ x) \ i).sum w + i.sum w = (b \ x).sum w at this
    omega)
  have hc0 : (b \ x).card = 0 := by rw [empty, card_empty]
  have hi0 := card_le_card hi
  have hix : i = ∅ := card_eq_zero.mp (by omega)
  have bx : b ⊆ x := sdiff_eq_empty_iff_subset.mp empty
  exact ⟨(eq_of_subset_of_card_le bx (by omega)).symm,
    disjoint_iff_inter_eq_empty.mpr hix⟩

private theorem score_step {w : α → ℕ} (h : NoDouble w)
    (p q r t : Finset α) (hp : Disjoint p q) (hr : Disjoint r t)
    (hpt : Disjoint p t) (hpc : p.card = q.card) (hrc : r.card = t.card)
    (hs : ((p.sum w : ℕ) : ℤ) - ((q.sum w : ℕ) : ℤ) =
        ((r.sum w : ℕ) : ℤ) - ((t.sum w : ℕ) : ℤ)) :
    p ∪ q = r ∪ t := by
  have dis : Disjoint (p ∪ t) (r ∩ q) := by
    apply disjoint_left.mpr
    intro a ha hb
    rcases mem_union.mp ha with h₁ | h₂
    · exact disjoint_left.mp hp h₁ (mem_inter.mp hb).2
    · exact disjoint_left.mp hr (mem_inter.mp hb).1 h₂
  obtain ⟨he, hd⟩ := collapse h (p ∪ t) r q dis
    (by rw [card_union_of_disjoint hpt]; omega)
    (by
      rw [sum_union hpt]
      change p.sum w + t.sum w = r.sum w + q.sum w
      omega)
  ext a
  have ha : a ∈ p ∪ t ↔ a ∈ r ∪ q := by rw [he]
  simp only [mem_union] at ha ⊢
  have h₁ : a ∈ p → a ∈ q → False := fun hx => disjoint_left.mp hp hx
  have h₂ : a ∈ r → a ∈ t → False := fun hx => disjoint_left.mp hr hx
  have h₃ : a ∈ r → a ∈ q → False := fun hx => disjoint_left.mp hd hx
  have h₄ : a ∈ p → a ∈ t → False := fun hx => disjoint_left.mp hpt hx
  tauto

end Encoding

section Halves

variable {α : Type} [LinearOrder α]

structure Cut (s : Finset α) where
  low : Finset α
  high : Finset α
  union_eq : low ∪ high = s
  card_eq : low.card = high.card
  ordered : ∀ i ∈ low, ∀ j ∈ high, i < j

theorem Cut.disj {s : Finset α} (d : Cut s) : Disjoint d.low d.high :=
  disjoint_left.mpr fun i hi hi' => (lt_irrefl i) (d.ordered i hi i hi')

theorem hasCut (s : Finset α) (he : Even s.card) : Nonempty (Cut s) := by
  by_cases hn : s.card = 0
  · have hs := card_eq_zero.mp hn
    subst s
    exact ⟨⟨∅, ∅, by simp, rfl, by simp⟩⟩
  have he' := Nat.even_iff.mp he
  let c : Fin s.card := ⟨s.card / 2, by omega⟩
  let e := s.orderEmbOfFin rfl
  let p := (Iio c).image e
  have sp : p ⊆ s := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    exact s.orderEmbOfFin_mem rfl i
  have pc : p.card = s.card / 2 := by
    rw [show p = _ from rfl, card_image_of_injective _ e.injective, Fin.card_Iio]
  refine ⟨⟨p, s \ p, union_sdiff_of_subset sp, ?_, ?_⟩⟩
  · rw [card_sdiff_of_subset sp]
    omega
  · intro x hx y hy
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    obtain ⟨ys, yp⟩ := mem_sdiff.mp hy
    have hu : y ∈ univ.image e := by
      rw [s.image_orderEmbOfFin_univ rfl]
      exact ys
    obtain ⟨j, _, rfl⟩ := mem_image.mp hu
    have hj : c ≤ j := le_of_not_gt fun hj =>
      yp (mem_image.mpr ⟨j, mem_Iio.mpr hj, rfl⟩)
    exact e.strictMono (lt_of_lt_of_le (mem_Iio.mp hi) hj)

def gap (p q : Finset α) (w : α → ℕ) : ℤ :=
  (∑ i ∈ p, (w i : ℤ)) - ∑ i ∈ q, (w i : ℤ)

theorem cut_inj {w : α → ℕ} (h : NoDouble w) {s t : Finset α}
    (d : Cut s) (e : Cut t)
    (he : gap d.low d.high w = gap e.low e.high w) : s = t := by
  have he' : ((d.low.sum w : ℕ) : ℤ) - ((d.high.sum w : ℕ) : ℤ) =
      ((e.low.sum w : ℕ) : ℤ) - ((e.high.sum w : ℕ) : ℤ) := by
    simpa only [Nat.cast_sum, gap] using he
  rw [← d.union_eq, ← e.union_eq]
  by_cases hd : Disjoint d.low e.high
  · exact score_step h _ _ _ _ d.disj e.disj hd d.card_eq e.card_eq he'
  · have hd' : Disjoint e.low d.high := by
      obtain ⟨x, hx, hx'⟩ := not_disjoint_iff.mp hd
      exact disjoint_left.mpr fun y hy hy' =>
        lt_asymm (d.ordered x hx y hy') (e.ordered y hy x hx')
    exact (score_step h _ _ _ _ e.disj d.disj hd' e.card_eq d.card_eq he'.symm).symm

end Halves

/-- Among distinct integers the squares are minimised by centering
an interval of consecutive integers at zero. -/
theorem square_lower (s : Finset ℤ) :
    (s.card : ℤ)^3 - s.card ≤ 12 * ∑ x ∈ s, x^2 := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases h : 1 < s.card
    · have hn : s.Nonempty := card_pos.mp (by omega)
      let a := s.min' hn
      let b := s.max' hn
      have ha : a ∈ s := min'_mem s hn
      have hb : b ∈ s := max'_mem s hn
      have hab : a < b := s.min'_lt_max'_of_card h
      have hr : s ⊆ Icc a b :=
        fun z hz => mem_Icc.mpr ⟨s.min'_le z hz, s.le_max' z hz⟩
      have hw := card_le_card hr
      rw [Int.card_Icc] at hw
      have hw' : (s.card : ℤ) - 1 ≤ b - a := by omega
      have hs : ((s.card : ℤ) - 1)^2 ≤ (b - a)^2 :=
        pow_le_pow_left₀ (by omega) hw' 2
      have he : b ∈ s.erase a := mem_erase.mpr ⟨hab.ne', hb⟩
      let t := (s.erase a).erase b
      have sub : t ⊂ s := (erase_ssubset he).trans (erase_ssubset ha)
      have tc : (t.card : ℤ) = s.card - 2 := by
        dsimp [t]
        rw [card_erase_of_mem he, card_erase_of_mem ha]
        omega
      have ht := ih t sub
      rw [tc] at ht
      rw [← add_sum_erase _ _ ha, ← add_sum_erase _ _ he]
      change _ ≤ 12 * (a^2 + (b^2 + ∑ x ∈ t, x^2))
      nlinarith only [ht, hs, sq_nonneg (a+b)]
    · have hsmall : s.card = 0 ∨ s.card = 1 := by omega
      have hsum : 0 ≤ ∑ x ∈ s, x^2 := sum_nonneg fun x _ => sq_nonneg x
      rcases hsmall with h₀ | h₀ <;> simp only [h₀, Nat.cast_zero, Nat.cast_one] <;> linarith

section Permutations

variable {α : Type} [LinearOrder α] [Fintype α]

def pairMoment (w : α → ℕ) (a b : α) : ℤ :=
  ∑ π : Equiv.Perm α, ((w (π a) : ℤ) - w (π b)) ^ 2

def gapMoment (w : α → ℕ) (p q : Finset α) : ℤ :=
  ∑ π : Equiv.Perm α, gap p q (w ∘ π) ^ 2

theorem pairMoment_eq (w : α → ℕ) {a b i j : α} (hab : a ≠ b) (hij : i ≠ j) :
    pairMoment w i j = pairMoment w a b := by
  let σ := Equiv.swap a i
  have ha : σ a = i := Equiv.swap_apply_left a i
  have hi : i ≠ σ b := ha ▸ σ.injective.ne hab
  let τ : Equiv.Perm α := σ.trans (Equiv.swap (σ b) j)
  have h₁ : τ a = i := by
    change Equiv.swap (σ b) j (σ a) = i
    rw [ha, Equiv.swap_apply_of_ne_of_ne hi hij]
  have h₂ : τ b = j := Equiv.swap_apply_left (σ b) j
  have h := Equiv.sum_comp (Equiv.mulRight τ)
    (fun π : Equiv.Perm α => ((w (π a) : ℤ) - w (π b))^2)
  simpa only [pairMoment, Equiv.coe_mulRight, Equiv.Perm.mul_apply, h₁, h₂] using h

omit [Fintype α] in
private theorem fixed_sum (w : α → ℕ) {a b : α} {s : Finset α}
    (ha : a ∉ s) (hb : b ∉ s) (π : Equiv.Perm α) :
    (∑ i ∈ s, (w (π (Equiv.swap a b i)) : ℤ)) = ∑ i ∈ s, (w (π i) : ℤ) := by
  apply sum_congr rfl
  intro i hi
  rw [Equiv.swap_apply_of_ne_of_ne (show i ≠ a by rintro rfl; contradiction)
    (show i ≠ b by rintro rfl; contradiction)]

private theorem orthogonal_pair (w : α → ℕ) {a b : α} {p q : Finset α}
    (ha : a ∉ p) (hb : b ∉ p) (hc : a ∉ q) (hd : b ∉ q) :
    (∑ π : Equiv.Perm α, gap p q (w ∘ π) * ((w (π a) : ℤ) - w (π b))) = 0 := by
  let f (π : Equiv.Perm α) := gap p q (w ∘ π) * ((w (π a) : ℤ) - w (π b))
  have neg (π : Equiv.Perm α) : f (π * Equiv.swap a b) = -f π := by
    simp only [f, gap, Function.comp_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_left,
      Equiv.swap_apply_right, fixed_sum w ha hb, fixed_sum w hc hd]
    ring
  have h := Equiv.sum_comp (Equiv.mulRight (Equiv.swap a b)) f
  simp only [Equiv.coe_mulRight, neg, sum_neg_distrib] at h
  change (∑ π, f π) = 0
  omega

theorem gapMoment_eq (w : α → ℕ) {a b : α} (hab : a ≠ b)
    (p q : Finset α) (hd : Disjoint p q) (hc : p.card = q.card) :
    gapMoment w p q = p.card * pairMoment w a b := by
  induction p using Finset.induction_on generalizing q with
  | empty =>
    have hq : q = ∅ := card_eq_zero.mp hc.symm
    simp [hq, gapMoment, gap]
  | @insert i p hi ih =>
    have hn : q.Nonempty := card_pos.mp (by rw [← hc, card_insert_of_notMem hi]; omega)
    obtain ⟨j, hj⟩ := hn
    have hij : i ≠ j := by
      intro h
      subst j
      exact disjoint_left.mp hd (mem_insert_self _ _) hj
    have hjp : j ∉ p := fun hjp => disjoint_left.mp hd (mem_insert_of_mem hjp) hj
    have hiq : i ∉ q.erase j := fun hiq =>
      disjoint_left.mp hd (mem_insert_self _ _) (mem_erase.mp hiq).2
    have hjq : j ∉ q.erase j := notMem_erase j q
    have sub : Disjoint p (q.erase j) :=
      hd.mono (subset_insert i p) (erase_subset j q)
    have hcard : p.card = (q.erase j).card := by
      rw [card_erase_of_mem hj, ← hc, card_insert_of_notMem hi]
      omega
    have hrec := ih (q.erase j) sub hcard
    have eq (π : Equiv.Perm α) :
        gap (insert i p) q (w ∘ π)^2 =
        gap p (q.erase j) (w ∘ π)^2 + ((w (π i) : ℤ) - w (π j))^2 +
        2 * (gap p (q.erase j) (w ∘ π) * ((w (π i) : ℤ) - w (π j))) := by
      simp only [gap, sum_insert hi, Function.comp_apply]
      rw [← add_sum_erase q (fun k => (w (π k) : ℤ)) hj]
      ring
    unfold gapMoment
    simp_rw [eq]
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum,
      orthogonal_pair w hi hjp hiq hjq]
    change gapMoment w p (q.erase j) + pairMoment w i j + 2 * 0 = _
    rw [hrec, pairMoment_eq w hab hij, card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
    ring

end Permutations

section Averages

variable {α : Type} [LinearOrder α] [Fintype α]

omit [LinearOrder α] in
private theorem all_pairs (x : α → ℕ) {m : ℕ} (hm : ∀ i, 1 ≤ x i ∧ x i ≤ m) :
    (∑ i, ∑ j, 2 * ((x i : ℤ) - x j)^2) ≤ (Fintype.card α : ℤ)^2 * (m-1 : ℤ)^2 := by
  let v (i : α) := 2 * (x i : ℤ) - (m + 1 : ℤ)
  have sq (i : α) : v i ^ 2 ≤ (m-1 : ℤ)^2 := by
    have hl : 0 ≤ (x i : ℤ) - 1 := by have := hm i; omega
    have hu : 0 ≤ (m : ℤ) - x i := by have := hm i; omega
    dsimp [v]
    nlinarith only [mul_nonneg hl hu]
  calc
    _ ≤ ∑ i, ∑ j, ((m-1 : ℤ)^2 - v i * v j) := by
      apply sum_le_sum
      intro i _
      apply sum_le_sum
      intro j _
      have h := sq i
      have g := sq j
      dsimp [v] at h g ⊢
      nlinarith only [h, g]
    _ = (Fintype.card α : ℤ)^2 * (m-1 : ℤ)^2 - (∑ i, v i)^2 := by
      simp only [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum, ← sum_mul]
      ring
    _ ≤ _ := sub_le_self _ (sq_nonneg _)

theorem pairMoment_bound (w : α → ℕ) {m : ℕ} (hm : ∀ i, 1 ≤ w i ∧ w i ≤ m)
    {a b : α} (hab : a ≠ b) :
    2 * ((Fintype.card α : ℤ) - 1) * pairMoment w a b ≤
      (Fintype.card (Equiv.Perm α) : ℤ) * Fintype.card α * (m - 1 : ℤ)^2 := by
  let n : ℤ := Fintype.card α
  have hn : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨a⟩
  have hn' : 0 < n := by dsimp [n]; exact_mod_cast hn
  have row (i : α) : (∑ j, pairMoment w i j) = (n-1) * pairMoment w a b := by
    rw [← sum_erase_add _ _ (mem_univ i), show pairMoment w i i = 0 by simp [pairMoment],
      add_zero]
    trans ∑ _j ∈ univ.erase i, pairMoment w a b
    · exact sum_congr rfl fun j hj => pairMoment_eq w hab (mem_erase.mp hj).1.symm
    rw [sum_const, nsmul_eq_mul, card_erase_of_mem (mem_univ _), card_univ,
      Nat.cast_sub hn, Nat.cast_one]
  apply le_of_mul_le_mul_left _ hn'
  calc
    _ = ∑ i, ∑ j, 2 * pairMoment w i j := by
      simp only [← mul_sum, row, sum_const, nsmul_eq_mul, card_univ]
      dsimp [n]
      ring
    _ = ∑ π : Equiv.Perm α, ∑ i, ∑ j, 2 * ((w (π i) : ℤ) - w (π j))^2 := by
      simp only [pairMoment, mul_sum]
      rw [sum_comm (s := (univ : Finset (Equiv.Perm α)))]
      exact sum_congr rfl fun i _ => sum_comm
    _ ≤ ∑ _π : Equiv.Perm α, n^2 * (m - 1 : ℤ)^2 :=
      sum_le_sum fun π _ => all_pairs (w ∘ π) fun i => hm (π i)
    _ = _ := by
      simp only [sum_const, nsmul_eq_mul, card_univ]
      dsimp [n]
      ring

end Averages

section Supports

variable {α : Type} [DecidableEq α]

def evens (s : Finset α) : Finset (Finset α) := s.powerset.filter fun t => Even t.card

theorem evens_card {s : Finset α} (hs : s.Nonempty) :
    ((evens s).card : ℤ) = 2^(s.card-1) := by
  induction s using Finset.induction_on with
  | empty => simp at hs
  | @insert a s ha _ =>
    rw [card_insert_of_notMem ha, Nat.add_sub_cancel]
    calc
      _ = ∑ t ∈ (insert a s).powerset, if Even t.card then (1 : ℤ) else 0 := by
        rw [← sum_filter]
        simp [evens]
      _ = ∑ _t ∈ s.powerset, (1 : ℤ) := by
        rw [sum_powerset_insert ha, ← sum_add_distrib]
        apply sum_congr rfl
        intro t ht
        rw [card_insert_of_notMem (notMem_mono (mem_powerset.mp ht) ha)]
        simp only [Nat.even_iff]
        split_ifs <;> omega
      _ = _ := by simp

private theorem powerset_card_sum (s : Finset α) :
    2 * (∑ t ∈ s.powerset, (t.card : ℤ)) = (s.card : ℤ) * 2^s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_powerset_insert ha, card_insert_of_notMem ha, pow_succ]
    have h : (∑ t ∈ s.powerset, ((insert a t).card : ℤ)) =
        ∑ t ∈ s.powerset, ((t.card : ℤ) + 1) := by
      apply sum_congr rfl
      intro t ht
      rw [card_insert_of_notMem (notMem_mono (mem_powerset.mp ht) ha)]
      simp
    rw [h, sum_add_distrib]
    simp only [sum_const, nsmul_eq_mul, card_powerset, Nat.cast_add, Nat.cast_one,
      Nat.cast_pow, Nat.cast_ofNat]
    linarith

theorem evens_card_sum {s : Finset α} (hs : 1 < s.card) :
    2 * (∑ t ∈ evens s, (t.card : ℤ)) = (s.card : ℤ) * (evens s).card := by
  induction s using Finset.induction_on with
  | empty => simp at hs
  | @insert a s ha _ =>
    rw [evens_card (insert_nonempty _ _), card_insert_of_notMem ha, Nat.add_sub_cancel]
    rw [card_insert_of_notMem ha] at hs
    have hn : s.Nonempty := card_pos.mp (by omega)
    have hpow : 2 * ((evens s).card : ℤ) = 2 ^ s.card := by
      rw [evens_card hn, mul_comm, ← pow_succ, Nat.sub_add_cancel (card_pos.mpr hn)]
    calc
      _ = ∑ t ∈ (insert a s).powerset, if Even t.card then 2 * (t.card : ℤ) else 0 := by
        rw [← sum_filter, ← mul_sum]
        rfl
      _ = ∑ t ∈ s.powerset, (2 * (t.card : ℤ) + 2 - if Even t.card then 2 else 0) := by
        rw [sum_powerset_insert ha, ← sum_add_distrib]
        apply sum_congr rfl
        intro t ht
        rw [card_insert_of_notMem (notMem_mono (mem_powerset.mp ht) ha)]
        simp only [Nat.even_iff]
        split_ifs <;> omega
      _ = _ := by
        rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, powerset_card_sum, ← sum_filter]
        simp only [sum_const, nsmul_eq_mul, card_powerset, Nat.cast_add, Nat.cast_one,
          Nat.cast_pow, Nat.cast_ofNat]
        unfold evens at hpow
        linarith

end Supports

private theorem combine {r n p q d : ℤ} (hr : 0 < r) (hn : 1 < n) (hp : 0 < p)
    (lo : p * (r^3 - r) ≤ 3 * n * r * q)
    (hi : 2 * (n - 1) * q ≤ p * n * d^2) :
    2 * (n-1) * (r^2-1) ≤ 3 * n^2 * d^2 := by
  have hn' : 0 < n := by omega
  have h₁ := mul_le_mul_of_nonneg_left lo (show 0 ≤ 2 * (n-1) by omega)
  have h₂ := mul_le_mul_of_nonneg_left hi (show 0 ≤ 3 * n * r by positivity)
  apply le_of_mul_le_mul_left _ (mul_pos hp hr)
  linarith only [h₁, h₂]

private theorem indexed_bound {α : Type} [LinearOrder α] [Fintype α]
    {s : Finset ℕ} {m : ℕ} (h : hasDistinctMeans s)
    (hm : ∀ i ∈ s, 0 < i ∧ i ≤ m) (w : α → ℕ)
    (hw : Function.Injective w) (hmem : ∀ i, w i ∈ s)
    (hn : 1 < Fintype.card α) :
    2 * ((Fintype.card α : ℤ)-1) * ((4 : ℤ)^(Fintype.card α-1)-1) ≤
      3 * (Fintype.card α : ℤ)^2 * (m-1 : ℤ)^2 := by
  let E := evens (univ : Finset α)
  let r : ℤ := E.card
  let p : ℤ := Fintype.card (Equiv.Perm α)
  have hN : 1 < (univ : Finset α).card := by simpa using hn
  have hE : r = (2 : ℤ)^((Fintype.card α)-1) := by
    change ((evens (univ : Finset α)).card : ℤ) = _
    rw [evens_card (card_pos.mp (by omega)), card_univ]
  have hr : 0 < r := hE ▸ by positivity
  have hp : 0 < p := by
    dsimp [p]
    exact_mod_cast Fintype.card_pos
  obtain ⟨a, _, b, _, hab⟩ := one_lt_card.mp hN
  let d : ∀ t : E, Cut t.val := fun t =>
    Classical.choice (hasCut t.val (mem_filter.mp t.property).2)
  let f (π : Equiv.Perm α) (t : E) := gap (d t).low (d t).high (w ∘ π)
  have inj (π : Equiv.Perm α) : Function.Injective (f π) := by
    have nd := noDouble_of_distinct h (w ∘ π)
      (hw.comp π.injective) (fun i => hmem (π i))
    intro t u he
    exact Subtype.ext (cut_inj nd (d t) (d u) he)
  have low (π : Equiv.Perm α) :
      r^3-r ≤ 12 * ∑ t : E, f π t ^ 2 := by
    have hsq := square_lower (univ.image (f π))
    rw [card_image_of_injective _ (inj π), sum_image (inj π).injOn,
      card_univ, Fintype.card_coe] at hsq
    exact hsq
  have total : p * (r^3-r) ≤ 12 * ∑ t : E, gapMoment w (d t).low (d t).high := by
    have hh := sum_le_sum (s := (univ : Finset (Equiv.Perm α))) (fun π _ => low π)
    rw [sum_const, nsmul_eq_mul, card_univ, ← mul_sum, sum_comm] at hh
    exact hh
  have tmass : 2 * (∑ t : E, (t.val.card : ℤ)) = (Fintype.card α) * r := by
    have he := evens_card_sum hN
    rw [card_univ] at he
    change 2 * (∑ t ∈ E.attach, (t.val.card : ℤ)) = _
    rw [sum_attach E (fun t => (t.card : ℤ))]
    exact he
  have step (t : E) :
      4 * gapMoment w (d t).low (d t).high = 2 * t.val.card * pairMoment w a b := by
    rw [gapMoment_eq w hab _ _ (d t).disj (d t).card_eq]
    have hc : t.val.card = (d t).low.card + (d t).high.card :=
      (congrArg Finset.card (d t).union_eq.symm).trans (card_union_of_disjoint (d t).disj)
    rw [← (d t).card_eq] at hc
    rw [hc, Nat.cast_add]
    ring
  have all : 4 * (∑ t : E, gapMoment w (d t).low (d t).high) =
      (Fintype.card α) * r * pairMoment w a b := by
    rw [mul_sum]
    simp_rw [step]
    rw [← sum_mul, ← mul_sum, tmass]
  have lower : p * (r^3-r) ≤ 3 * ((Fintype.card α) : ℤ) * r * pairMoment w a b := by
    linarith only [total, all]
  have upper := pairMoment_bound w (m := m) (fun i => hm _ (hmem i)) hab
  have ans := combine hr (by exact_mod_cast hn) hp lower upper
  rw [hE, ← pow_mul, mul_comm ((Fintype.card α)-1), pow_mul] at ans
  exact ans

theorem means_bound {s : Finset ℕ} {m : ℕ} (h : hasDistinctMeans s)
    (hm : ∀ i ∈ s, 0 < i ∧ i ≤ m) (hn : 1 < s.card) :
    2 * ((s.card : ℤ)-1) * ((4 : ℤ)^(s.card-1)-1) ≤
      3 * (s.card : ℤ)^2 * (m-1 : ℤ)^2 := by
  simpa only [Fintype.card_coe] using
    indexed_bound h hm (fun i : ↥s => i.val) Subtype.val_injective
      (fun i => i.property) (by simpa using hn)

/-! ## A construction from binary rows and column counts -/

def digits (b n : ℕ) (f : ℕ → ℕ) : ℕ := ∑ i ∈ range n, f i * b^i

lemma split_digits {u v p q b : ℕ} (hu : u < b) (hv : v < b)
    (he : u + b*p = v + b*q) : u = v ∧ p = q := by
  have huv := congrArg (· % b) he
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hv] at huv
  subst v
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_left_cancel he)⟩

lemma digits_succ (b n : ℕ) (f : ℕ → ℕ) :
    digits b (n+1) f = f 0 + b * digits b n (fun i => f (i+1)) := by
  unfold digits
  rw [sum_range_succ', pow_zero, mul_one, add_comm, mul_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [pow_succ]
  ring

lemma digits_mul (b n : ℕ) (f : ℕ → ℕ) (p : ℕ) :
    p * digits b n f = digits b n (fun i => p * f i) := by
  unfold digits
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm

lemma digits_lt {b n : ℕ} {f : ℕ → ℕ} (hf : ∀ i < n, f i < b) :
    digits b n f < b^n := by
  induction n with
  | zero => simp [digits]
  | succ n ih =>
    unfold digits
    rw [sum_range_succ, pow_succ']
    change digits b n f + f n * b^n < b * b^n
    calc
      _ < b^n + f n * b^n :=
        Nat.add_lt_add_right (ih (fun i hi => hf i (by omega))) _
      _ = (f n+1)*b^n := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (hf n (by omega))

lemma digits_inj {b n : ℕ} {f g : ℕ → ℕ} (hf : ∀ i < n, f i < b)
    (hg : ∀ i < n, g i < b) (he : digits b n f = digits b n g) :
    ∀ i < n, f i = g i := by
  induction n generalizing f g with
  | zero => simp
  | succ n ih =>
    rw [digits_succ, digits_succ] at he
    obtain ⟨h₀, h₁⟩ := split_digits (hf 0 (by omega)) (hg 0 (by omega)) he
    intro i hi
    cases i with
    | zero => exact h₀
    | succ i =>
      exact ih (fun j hj => hf (j+1) (by omega)) (fun j hj => hg (j+1) (by omega))
        h₁ i (by omega)

private lemma zero_column {p q h : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hodd : p%2 = 1 ∨ q%2 = 1) (hne : p ≠ q)
    {u v : ℕ → ℕ} (hu : ∀ i < h, u i < 2) (hv : ∀ i < h, v i < 2)
    (hc : p * (∑ i ∈ range h, u i) = q * ∑ i ∈ range h, v i)
    (hpar : ∀ i < h, (p*u i)%2 = (q*v i)%2) :
    ∀ i < h, u i = 0 ∧ v i = 0 := by
  have hsum : (p%2) * (∑ i ∈ range h, u i) = (q%2) * ∑ i ∈ range h, v i := by
    rw [mul_sum, mul_sum]
    apply sum_congr rfl
    intro i hi
    have hh := mem_range.mp hi
    have hz := hpar i hh
    rcases (show u i = 0 ∨ u i = 1 by have := hu i hh; omega) with f | f <;>
      rcases (show v i = 0 ∨ v i = 1 by have := hv i hh; omega) with g | g <;>
      simp only [f, g, mul_zero, mul_one, Nat.zero_mod] at hz ⊢ <;> exact hz
  have z : (∑ i ∈ range h, u i) = 0 ∧ (∑ i ∈ range h, v i) = 0 := by
    by_cases pe : p%2 = 0
    · rw [pe, hodd.resolve_left (by omega), zero_mul, one_mul] at hsum
      rw [← hsum, mul_zero] at hc
      exact ⟨(mul_eq_zero.mp hc).resolve_left hp.ne', hsum.symm⟩
    by_cases qe : q%2 = 0
    · rw [qe, hodd.resolve_right (by omega), zero_mul, one_mul] at hsum
      rw [hsum, mul_zero] at hc
      exact ⟨hsum, (mul_eq_zero.mp hc.symm).resolve_left hq.ne'⟩
    rw [show p%2 = 1 by omega, show q%2 = 1 by omega, one_mul, one_mul] at hsum
    rw [hsum] at hc ⊢
    by_cases h0 : (∑ i ∈ range h, v i) = 0
    · exact ⟨h0, h0⟩
    · exact False.elim (hne (Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero h0) hc))
  intro i hi
  have hu' := single_le_sum (f := u) (fun _ _ => Nat.zero_le _) (mem_range.mpr hi)
  have hv' := single_le_sum (f := v) (fun _ _ => Nat.zero_le _) (mem_range.mpr hi)
  omega

/-- Proportional binary row values and proportional column counts, with the
same ratio in both, force the two binary matrices to be equal. -/
theorem binary_rigidity {p q h d : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hodd : p%2 = 1 ∨ q%2 = 1) {u v : ℕ → ℕ → ℕ}
    (hu : ∀ i < h, ∀ j < d, u i j < 2) (hv : ∀ i < h, ∀ j < d, v i j < 2)
    (hc : ∀ j < d, p * (∑ i ∈ range h, u i j) = q * ∑ i ∈ range h, v i j)
    (hr : ∀ i < h, p * digits 2 d (u i) = q * digits 2 d (v i)) :
    ∀ i < h, ∀ j < d, u i j = v i j := by
  by_cases he : p = q
  · subst q
    intro i hi
    exact digits_inj (hu i hi) (hv i hi) (Nat.eq_of_mul_eq_mul_left hp (hr i hi))
  induction d generalizing u v with
  | zero => simp
  | succ d ih =>
    have hpar (i : ℕ) (hi : i < h) : (p * u i 0)%2 = (q * v i 0)%2 := by
      have hh := hr i hi
      rw [digits_succ, digits_succ, mul_add, mul_add q, mul_left_comm p 2,
        mul_left_comm q 2] at hh
      omega
    have hz := zero_column hp hq hodd he (fun i hi => hu i hi 0 (by omega))
      (fun i hi => hv i hi 0 (by omega)) (hc 0 (by omega)) hpar
    have htail (i : ℕ) (hi : i < h) :
        p * digits 2 d (fun j => u i (j+1)) = q * digits 2 d (fun j => v i (j+1)) := by
      have hh := hr i hi
      rw [digits_succ, digits_succ, (hz i hi).1, (hz i hi).2, zero_add, zero_add,
        mul_left_comm p 2, mul_left_comm q 2] at hh
      exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hh
    intro i hi j hj
    cases j with
    | zero => exact (hz i hi).1.trans (hz i hi).2.symm
    | succ j =>
      exact ih (u := fun i j => u i (j+1)) (v := fun i j => v i (j+1))
        (fun i hi c h => hu i hi _ (by omega)) (fun i hi c h => hv i hi _ (by omega))
        (fun c h => hc (c+1) (by omega)) htail i hi j (by omega)

def grid (d : ℕ) := range d ×ˢ range d

def bit (u : Finset (ℕ × ℕ)) (i j : ℕ) : ℕ := if (i,j) ∈ u then 1 else 0

def column (d : ℕ) (u : Finset (ℕ × ℕ)) (j : ℕ) : ℕ :=
  ∑ i ∈ range d, bit u i j

def row (d : ℕ) (u : Finset (ℕ × ℕ)) (i : ℕ) : ℕ :=
  digits 2 d (bit u i)

def colBase (d : ℕ) := (d+1)^3
def rowBase (d : ℕ) := (d+1)^2 * 2^d
def place (d : ℕ) := colBase d ^ d

def weight (d : ℕ) (x : ℕ × ℕ) :=
  colBase d ^ x.2 + place d * (2^x.2 * rowBase d ^ x.1)

private lemma bit_lt (u : Finset (ℕ × ℕ)) (i j : ℕ) : bit u i j < 2 := by
  unfold bit
  split <;> decide

private lemma column_lt {d p : ℕ} (hp : p ≤ d^2) (u : Finset (ℕ × ℕ)) (j : ℕ) :
    p * column d u j < colBase d := by
  have hc : column d u j ≤ d := by
    have h := sum_le_card_nsmul (range d) (fun i => bit u i j) 1
      (fun i _ => Nat.le_of_lt_succ (bit_lt u i j))
    simpa [column] using h
  exact (Nat.mul_le_mul hp hc).trans_lt (by
    rw [← pow_succ]
    exact Nat.pow_lt_pow_left (Nat.lt_succ_self _) (by decide : 3 ≠ 0))

private lemma row_lt {d p : ℕ} (hp : p ≤ d^2) (u : Finset (ℕ × ℕ)) (i : ℕ) :
    p * row d u i < rowBase d := by
  have hp' := hp.trans (Nat.pow_le_pow_left (Nat.le_succ d) 2)
  exact Nat.mul_lt_mul_of_le_of_lt hp' (digits_lt (fun j _ => bit_lt u i j)) (by positivity)

private lemma encoded_sum {d : ℕ} {u : Finset (ℕ × ℕ)} (hu : u ⊆ grid d) (p : ℕ) :
    p * (∑ x ∈ u, weight d x) =
      digits (colBase d) d (fun j => p * column d u j) +
      place d * digits (rowBase d) d (fun i => p * row d u i) := by
  have expand : (∑ x ∈ u, weight d x) =
      ∑ x ∈ grid d, bit u x.1 x.2 * weight d x := by
    trans ∑ x ∈ u, bit u x.1 x.2 * weight d x
    · exact sum_congr rfl fun x hx => by simp [bit, hx]
    · exact sum_subset hu fun x _ hx => by simp [bit, hx]
  rw [expand, ← digits_mul, ← digits_mul, mul_left_comm (place d) p, ← mul_add]
  congr 1
  unfold grid
  rw [sum_product]
  simp only [weight, mul_add, sum_add_distrib]
  congr 1
  · rw [sum_comm]
    unfold digits column
    simp only [sum_mul]
  · unfold digits row
    simp only [digits, mul_sum, sum_mul]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    ring

private lemma grid_inj_odd {d p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hp' : p ≤ d^2) (hq' : q ≤ d^2) (hodd : p%2 = 1 ∨ q%2 = 1)
    {u v : Finset (ℕ × ℕ)} (hu : u ⊆ grid d) (hv : v ⊆ grid d)
    (he : p * (∑ x ∈ u, weight d x) = q * ∑ x ∈ v, weight d x) : u = v := by
  rw [encoded_sum hu, encoded_sum hv] at he
  obtain ⟨hl, hr⟩ := split_digits (digits_lt (fun j _ => column_lt hp' u j))
    (digits_lt (fun j _ => column_lt hq' v j)) he
  have hc := digits_inj (fun j _ => column_lt hp' u j) (fun j _ => column_lt hq' v j) hl
  have hw := digits_inj (fun i _ => row_lt hp' u i) (fun i _ => row_lt hq' v i) hr
  have hbits := binary_rigidity (h := d) (d := d) (u := bit u) (v := bit v)
    hp hq hodd (fun i _ j _ => bit_lt u i j) (fun i _ j _ => bit_lt v i j) hc hw
  ext ⟨i,j⟩
  by_cases hh : (i,j) ∈ grid d
  · obtain ⟨hi, hj⟩ := mem_product.mp hh
    have h := hbits i (mem_range.mp hi) j (mem_range.mp hj)
    by_cases h₁ : (i,j) ∈ u <;> by_cases h₂ : (i,j) ∈ v <;> simp [bit, h₁, h₂] at h ⊢
  · exact iff_of_false (fun h => hh (hu h)) (fun h => hh (hv h))

theorem grid_inj {d p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hp' : p ≤ d^2) (hq' : q ≤ d^2)
    {u v : Finset (ℕ × ℕ)} (hu : u ⊆ grid d) (hv : v ⊆ grid d)
    (he : p * (∑ x ∈ u, weight d x) = q * ∑ x ∈ v, weight d x) : u = v := by
  induction p using Nat.strong_induction_on generalizing q with
  | h p ih =>
    by_cases hodd : p%2 = 1 ∨ q%2 = 1
    · exact grid_inj_odd hp hq hp' hq' hodd hu hv he
    have hp₂ : p = 2*(p/2) := by omega
    have hq₂ : q = 2*(q/2) := by omega
    rw [hp₂, hq₂, mul_assoc, mul_assoc] at he
    exact ih (p/2) (by omega) (q := q/2) (by omega) (by omega) (by omega) (by omega)
      (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) he)

private lemma weight_lt {d : ℕ} (hd : 0 < d) {x : ℕ × ℕ} (hx : x ∈ grid d) :
    weight d x < place d * rowBase d ^ d := by
  have hp := pow_pos hd 2
  have hu : ({x} : Finset (ℕ × ℕ)) ⊆ grid d := singleton_subset_iff.mpr hx
  have h₁ : digits (colBase d) d (fun j => 1 * column d {x} j) < place d :=
    digits_lt fun j _ => column_lt hp {x} j
  have h₂ : digits (rowBase d) d (fun i => 1 * row d {x} i) < rowBase d ^ d :=
    digits_lt fun i _ => row_lt hp {x} i
  have h₃ := encoded_sum hu 1
  rw [sum_singleton, one_mul] at h₃
  rw [h₃]
  calc
    _ < place d + place d * digits (rowBase d) d (fun i => 1 * row d {x} i) :=
      Nat.add_lt_add_right h₁ _
    _ = place d * (digits (rowBase d) d (fun i => 1 * row d {x} i) + 1) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ h₂

theorem grid_witness {d : ℕ} (hd : 0 < d) :
    ∃ s : Finset ℕ, s.card = d^2 ∧
      (∀ x ∈ s, 0 < x ∧ x ≤ 2^(d^2)*(d+1)^(5*d)) ∧ hasDistinctMeans s := by
  have hc : (grid d).card = d^2 := by simp [grid, pow_two]
  have hi : Set.InjOn (weight d) ↑(grid d) := by
    intro x hx y hy he
    have hg := grid_inj (d := d) (p := 1) (q := 1) (by decide) (by decide)
      (pow_pos hd 2) (pow_pos hd 2) (singleton_subset_iff.mpr hx) (singleton_subset_iff.mpr hy)
      (by simp [he])
    exact singleton_inj.mp hg
  have hs : ((grid d).image (weight d)).card = d^2 := (card_image_of_injOn hi).trans hc
  refine ⟨(grid d).image (weight d), hs, ?_, ?_⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    have eq : place d * rowBase d ^ d = 2^(d^2)*(d+1)^(5*d) := by
      unfold place colBase rowBase
      rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, pow_two d]
      ring
    refine ⟨?_, (weight_lt hd hx).le.trans_eq eq⟩
    unfold weight colBase
    positivity
  · rintro u ⟨hu, hnu⟩ v ⟨hv, hnv⟩ heq
    have he := (mean_eq_iff hnu hnv).mp heq
    have hpu := (card_le_card hu).trans_eq hs
    have hpv := (card_le_card hv).trans_eq hs
    obtain ⟨r, hr, rfl⟩ := subset_image_iff.mp hu
    obtain ⟨t, ht, rfl⟩ := subset_image_iff.mp hv
    rw [sum_image (hi.mono hr), sum_image (hi.mono ht), mul_comm, mul_comm _ (r.image _).card] at he
    have e := grid_inj (card_pos.mpr hnv) (card_pos.mpr hnu) hpv hpu hr ht he
    rw [e]

/-! ## Bounds on a(n) and the limiting exponential rate -/

theorem admissible_exists (n : ℕ) : ∃ m, admissible n m := by
  obtain ⟨s, hs, hp, hm⟩ := grid_witness (Nat.succ_pos n)
  have hn : n ≤ s.card := by rw [hs]; nlinarith
  obtain ⟨t, ht, hc⟩ := exists_subset_card_eq hn
  exact ⟨_, admissible_iff.mpr ⟨t, hc, fun x hx => hp x (ht hx), hm.mono ht⟩⟩

theorem attained (n : ℕ) : admissible n (a n) :=
  Nat.sInf_mem (s := {m : ℕ | admissible n m}) (admissible_exists n)

theorem a_le {n m : ℕ} (h : admissible n m) : a n ≤ m :=
  Nat.sInf_le (s := {u : ℕ | admissible n u}) h

theorem a_pos {n : ℕ} (hn : 0 < n) : 0 < a n := by
  obtain ⟨s, hs, hsa, _⟩ := admissible_iff.mp (attained n)
  obtain ⟨x, hx⟩ := card_pos.mp (hn.trans_eq hs.symm)
  exact (hsa x hx).1.trans_le (hsa x hx).2

theorem a_mono : Monotone a := by
  intro i j hij
  obtain ⟨s, hs, hp, hm⟩ := admissible_iff.mp (attained j)
  obtain ⟨t, ht, hc⟩ := exists_subset_card_eq (hij.trans_eq hs.symm)
  exact a_le (admissible_iff.mpr ⟨t, hc, fun x hx => hp x (ht hx), hm.mono ht⟩)

theorem lower_estimate {n : ℕ} (hn : 1 < n) :
    2 * ((n : ℤ)-1) * ((4 : ℤ)^(n-1)-1) ≤ 3 * (n : ℤ)^2 * (a n - 1 : ℤ)^2 := by
  obtain ⟨s, hs, hp, hm⟩ := admissible_iff.mp (attained n)
  simpa only [hs] using means_bound hm hp (show 1 < s.card by omega)

theorem upper_estimate {d : ℕ} (hd : 0 < d) :
    a (d^2) ≤ 2^(d^2)*(d+1)^(5*d) := a_le (admissible_iff.mpr (grid_witness hd))

private lemma coarse_lower {n : ℕ} (hn : 1 < n) :
    2^n ≤ 4*n*a n := by
  have ha := a_pos (show 0 < n by omega)
  have h₁ : 0 ≤ (4 : ℤ)^(n-1) - 1 := by
    exact sub_nonneg.mpr (one_le_pow₀ (by decide))
  have h₂ : (4 : ℤ)^(n-1)-1 ≤ 3 * (n : ℤ)^2 * (a n : ℤ)^2 := by
    calc
      _ ≤ 2 * ((n : ℤ)-1) * (4^(n-1)-1) :=
        le_mul_of_one_le_left h₁ (by omega)
      _ ≤ _ := (lower_estimate hn).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by omega) (by omega) 2) (by positivity))
  have h₃ : ((2 : ℤ)^n)^2 = 4 * (4 : ℤ)^(n-1) := by
    rw [← pow_mul, mul_comm n 2, pow_mul, mul_comm 4, ← pow_succ,
      Nat.sub_add_cancel (show 1 ≤ n by omega)]
    norm_num
  have h₄ : (1 : ℤ) ≤ (n : ℤ)^2*(a n : ℤ)^2 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by omega)) (one_le_pow₀ (by omega))
  have h₅ : ((2 : ℤ)^n)^2 ≤ (4*n*(a n : ℤ))^2 := by
    rw [h₃]
    linarith only [h₂, h₄]
  have h₆ : (2 : ℤ)^n ≤ 4*n*(a n : ℤ) := by
    nlinarith only [h₅, show (0 : ℤ) ≤ 4*n*(a n : ℤ) by positivity]
  exact_mod_cast h₆

private lemma coarse_upper {n k : ℕ} (hk : 2 ≤ k) (hl : k^2 ≤ n) (hu : n < (k+1)^2) :
    a n ≤ 2^n*k^(28*k) := by
  have hstep : (k+1)^2 ≤ n + 2*(k+1) := by nlinarith
  have hbase : k+2 ≤ k^2 := by nlinarith
  calc
    _ ≤ 2^((k+1)^2)*(k+2)^(5*(k+1)) :=
      (a_mono hu.le).trans (upper_estimate (Nat.succ_pos k))
    _ ≤ 2^(n+2*(k+1))*(k+2)^(5*(k+1)) := by gcongr
    _ = 2^n*(2^(2*(k+1))*(k+2)^(5*(k+1))) := by rw [pow_add, mul_assoc]
    _ ≤ 2^n*((k+2)^(2*(k+1))*(k+2)^(5*(k+1))) := by gcongr; omega
    _ = 2^n*(k+2)^(7*(k+1)) := by rw [← pow_add]; ring
    _ ≤ 2^n*(k^2)^(14*k) := Nat.mul_le_mul_left _
      ((Nat.pow_le_pow_left hbase (7*(k+1))).trans
        (Nat.pow_le_pow_right (by nlinarith) (by omega : 7*(k+1) ≤ 14*k)))
    _ = 2^n*k^(28*k) := by rw [← pow_mul]; ring

private lemma log_lower {n : ℕ} (hn : 1 < n) :
    Real.log 2 - (Real.log 4 / n + Real.log n / n) ≤ Real.log (a n) / n := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have ha : 0 < (a n : ℝ) := by exact_mod_cast (a_pos (show 0 < n by omega))
  have hc : (2 : ℝ)^n ≤ 4*n*(a n : ℝ) := by exact_mod_cast coarse_lower hn
  have h := Real.log_le_log (by positivity) hc
  rw [Real.log_pow, Real.log_mul (by positivity) ha.ne',
    Real.log_mul (by norm_num) hn'.ne'] at h
  field_simp
  linarith

private lemma log_upper {n k : ℕ} (hk : 2 ≤ k) (hl : k^2 ≤ n) (hu : n < (k+1)^2) :
    Real.log (a n) / n ≤ Real.log 2 + 28 * (Real.log k / k) := by
  have hn : 0 < n := by nlinarith
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hk' : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have ha : 0 < (a n : ℝ) := by exact_mod_cast a_pos hn
  have hc : (a n : ℝ) ≤ 2^n*(k : ℝ)^(28*k) := by exact_mod_cast coarse_upper hk hl hu
  have h := Real.log_le_log ha hc
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h
  push_cast at h
  have hl' : (k : ℝ)^2 ≤ n := by exact_mod_cast hl
  have hz : 0 ≤ Real.log k := Real.log_nonneg (by exact_mod_cast (show 1 ≤ k by omega))
  have h₁ := mul_le_mul_of_nonneg_right h hk'.le
  have h₂ := mul_le_mul_of_nonneg_right hl' hz
  field_simp
  linarith only [h₁, h₂]

open Filter Topology

theorem tendsto_log :
    Tendsto (fun n : ℕ => Real.log (a n) / n) atTop (𝓝 (Real.log 2)) := by
  have hs : Tendsto Nat.sqrt atTop atTop := by
    exact tendsto_atTop.mpr fun k => (eventually_ge_atTop (k^2)).mono
      fun _ hn => Nat.le_sqrt'.mpr hn
  have h₁ : Tendsto (fun n : ℕ => Real.log 4 / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h₂ : Tendsto (fun n : ℕ => Real.log n / n) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hlow := (h₁.add h₂).const_sub (Real.log 2)
  have hhigh := ((h₂.comp hs).const_mul (28 : ℝ)).const_add (Real.log 2)
  rw [add_zero, sub_zero] at hlow
  rw [mul_zero, add_zero] at hhigh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_
  · exact (eventually_gt_atTop 1).mono fun _ hn => log_lower hn
  · exact (hs.eventually (eventually_ge_atTop 2)).mono
      fun n hn => log_upper hn (Nat.sqrt_le' n) (Nat.lt_succ_sqrt' n)

private theorem limit_estimate :
    Tendsto (fun n : ℕ => (a n : ℝ) ^ ((n : ℝ)⁻¹)) atTop (𝓝 2) := by
  have h := Real.continuous_exp.continuousAt.tendsto.comp tendsto_log
  rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hp : 0 < (a n : ℝ) := by exact_mod_cast a_pos hn
  simp only [Function.comp_apply, Real.rpow_def_of_pos hp, div_eq_mul_inv]

private theorem endpoint_estimate : EndpointBound := by
  intro n M hn hM
  obtain ⟨s, hc, h₁, hmax, hall, hd⟩ := Endpoints.prescribed_endpoints hn hM
  refine ⟨s, mem_powersetCard.mpr ⟨fun x hx => mem_Icc.mpr (hall x hx), hc⟩, h₁, hmax, ?_⟩
  intro u hu v hv he
  exact hd u v hu.1 hv.1 hu.2 hv.2 ((mean_eq_iff hu.2 hv.2).mp he)

-- DOCS_BEGIN_MAIN
/-- The second moment of the differences of ordered halves gives the lower bound. -/
theorem lower_bound : LowerBound := fun _ hn => lower_estimate hn

/-- A square array of binary rows and column counts gives the upper bound. -/
theorem upper_bound : UpperBound := fun _ hd => upper_estimate hd

/-- The nth roots of OEIS A259544 tend to two. -/
theorem tendsto_root : RootLimit := limit_estimate

/-- Prescribing both endpoints still allows every maximum from 4^(n-1)-1 onward. -/
theorem prescribed_endpoints : EndpointBound := endpoint_estimate
-- DOCS_END_MAIN

end Lemmata.DistinctSubsetMeans
