module

public import Lemmata.SpanningTreeXcLowerBound.Sharp.Tags

@[expose] public section
namespace Lemmata.SpanningTreeXcLowerBound.Sharp
open scoped Classical
noncomputable section
variable {V : Type}

namespace GraphProof

/- On a finite ground, Bernoulli-`3/4` weights are `3^|X| / 4^|A|`.
   This form makes the coordinate-factorization lemmas elementary. -/
private def avg (A : Finset V) (f : Finset V → ℝ) : ℝ :=
  (∑ X ∈ A.powerset, (3 : ℝ)^X.card * f X) / (4 : ℝ)^A.card

private lemma avg_congr {A : Finset V} {f g : Finset V → ℝ}
    (h : ∀ X ⊆ A, f X = g X) : avg A f = avg A g := by
  unfold avg
  congr 1
  apply Finset.sum_congr rfl
  intro X hX
  rw [h X (Finset.mem_powerset.mp hX)]

private lemma avg_nonneg {A : Finset V} {f : Finset V → ℝ}
    (h : ∀ X ⊆ A, 0 ≤ f X) : 0 ≤ avg A f := by
  apply div_nonneg _ (by positivity)
  exact Finset.sum_nonneg fun X hX => mul_nonneg (by positivity) (h X (Finset.mem_powerset.mp hX))

private lemma avg_mono {A : Finset V} {f g : Finset V → ℝ}
    (h : ∀ X ⊆ A, f X ≤ g X) : avg A f ≤ avg A g := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact Finset.sum_le_sum fun X hX => mul_le_mul_of_nonneg_left (h X (Finset.mem_powerset.mp hX)) (by positivity)

private lemma avg_add (A : Finset V) (f g : Finset V → ℝ) :
    avg A (fun X => f X + g X) = avg A f + avg A g := by
  simp [avg, mul_add, Finset.sum_add_distrib, add_div]

private lemma avg_mul (A : Finset V) (r : ℝ) (f : Finset V → ℝ) :
    avg A (fun X => r * f X) = r * avg A f := by
  unfold avg
  rw [← mul_div_assoc, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro X _
  ring

private lemma avg_sum {ι : Type*} (A : Finset V) (s : Finset ι) (f : ι → Finset V → ℝ) :
    avg A (fun X => ∑ i ∈ s, f i X) = ∑ i ∈ s, avg A (f i) := by
  simp only [avg, Finset.mul_sum, Finset.sum_div]
  exact Finset.sum_comm

private lemma avg_empty (f : Finset V → ℝ) : avg ∅ f = f ∅ := by simp [avg]

private lemma avg_insert {A : Finset V} {a : V} (ha : a ∉ A) (f : Finset V → ℝ) :
    avg (insert a A) f = (1/4 : ℝ) * avg A f + (3/4 : ℝ) * avg A (fun X => f (insert a X)) := by
  unfold avg
  rw [Finset.sum_powerset_insert ha, Finset.card_insert_of_notMem ha, pow_succ]
  have h : (∑ X ∈ A.powerset, (3 : ℝ)^(insert a X).card * f (insert a X)) =
      3 * ∑ X ∈ A.powerset, (3 : ℝ)^X.card * f (insert a X) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro X hX
    have hx : a ∉ X := fun hx => ha (Finset.mem_powerset.mp hX hx)
    rw [Finset.card_insert_of_notMem hx, pow_succ]
    ring
  rw [h]
  ring

private lemma avg_const (A : Finset V) (r : ℝ) : avg A (fun _ => r) = r := by
  induction A using Finset.induction_on with
  | empty => exact avg_empty _
  | @insert a A ha ih => rw [avg_insert ha, ih]; ring

private lemma avg_union {A B : Finset V} (h : Disjoint A B) (f : Finset V → ℝ) :
    avg (A ∪ B) f = avg A (fun X => avg B (fun Y => f (X ∪ Y))) := by
  induction A using Finset.induction_on generalizing f with
  | empty => simp [avg_empty]
  | @insert a A ha ih =>
    have hab : a ∉ B := (Finset.disjoint_insert_left.mp h).1
    have hAB := (Finset.disjoint_insert_left.mp h).2
    rw [Finset.insert_union, avg_insert (by simp [ha, hab]), avg_insert ha,
      ih hAB f, ih hAB (fun X => f (insert a X))]
    simp only [Finset.insert_union]

private lemma avg_split {A B : Finset V} (h : B ⊆ A) (f : Finset V → ℝ) :
    avg A f = avg B (fun X => avg (A \ B) (fun Y => f (X ∪ Y))) := by
  have hd : Disjoint B (A \ B) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact (Finset.mem_sdiff.mp hy).2 hx
  have hu : B ∪ (A \ B) = A := by ext x; simp; grind
  rw [← hu, avg_union hd]
  simp only [hu]

private lemma avg_full (A : Finset V) (r : ℝ) :
    avg A (fun X => if A ⊆ X then r else 0) = (3/4 : ℝ)^A.card * r := by
  unfold avg
  have he : (∑ X ∈ A.powerset, (3 : ℝ)^X.card * (if A ⊆ X then r else 0)) = 3^A.card * r := by
    rw [Finset.sum_eq_single A]
    · simp
    · intro X hX hne
      have hn : ¬ A ⊆ X := fun h => hne (Finset.Subset.antisymm (Finset.mem_powerset.mp hX) h)
      simp [hn]
    · simp
  rw [he, div_pow]
  ring

private lemma avg_void (A : Finset V) (r : ℝ) :
    avg A (fun X => if X = ∅ then r else 0) = (1/4 : ℝ)^A.card * r := by
  unfold avg
  have he : (∑ X ∈ A.powerset, (3 : ℝ)^X.card * (if X = ∅ then r else 0)) = r := by simp
  rw [he, div_pow, one_pow]
  ring

/- Force all coordinates of `I` present and all coordinates of `O` absent;
   the coordinates on the remaining ground retain their product law. -/
private lemma avg_mask {A I O : Finset V} (hI : I ⊆ A) (hO : O ⊆ A)
    (hd : Disjoint I O) (f : Finset V → ℝ) :
    avg A (fun X => if I ⊆ X ∧ Disjoint O X then f (X \ (I ∪ O)) else 0) =
      (3/4 : ℝ)^I.card * (1/4 : ℝ)^O.card * avg (A \ (I ∪ O)) f := by
  rw [avg_split (Finset.union_subset hI hO), avg_union hd]
  have he : ∀ X ⊆ I, ∀ Y ⊆ O, ∀ Z ⊆ A \ (I ∪ O),
      (if I ⊆ X ∪ Y ∪ Z ∧ Disjoint O (X ∪ Y ∪ Z)
       then f ((X ∪ Y ∪ Z) \ (I ∪ O)) else 0) =
      if I ⊆ X then (if Y = ∅ then f Z else 0) else 0 := by
    intro X hX Y hY Z hZ
    have hd' := Finset.disjoint_left.mp hd
    have hz : ∀ z ∈ Z, z ∉ I ∧ z ∉ O := by
      intro z hz; have := Finset.mem_sdiff.mp (hZ hz); simpa using this.2
    have hsub : I ⊆ X ∪ Y ∪ Z ↔ I ⊆ X := by
      constructor
      · intro hs i hi
        have := hs hi
        simp only [Finset.mem_union] at this
        rcases this with (hx | hy) | hz'
        · exact hx
        · exact False.elim (hd' hi (hY hy))
        · exact False.elim ((hz i hz').1 hi)
      · exact fun hs => hs.trans (by intro x hx; simp [hx])
    have hdis : Disjoint O (X ∪ Y ∪ Z) ↔ Y = ∅ := by
      rw [Finset.disjoint_left]
      constructor
      · intro hs; apply Finset.eq_empty_iff_forall_notMem.mpr
        intro y hy; exact hs (hY hy) (by simp [hy])
      · intro hy o ho hx
        simp only [Finset.mem_union] at hx
        rcases hx with (hx | hy') | hz'
        · exact hd' (hX hx) ho
        · simp [hy] at hy'
        · exact (hz o hz').2 ho
    have hs : (X ∪ Y ∪ Z) \ (I ∪ O) = Z := by
      ext z; simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨(hx | hy) | hz', hn⟩
        · exact False.elim (hn (Or.inl (hX hx)))
        · exact False.elim (hn (Or.inr (hY hy)))
        · exact hz'
      · intro hz'; exact ⟨Or.inr hz', by simpa using hz z hz'⟩
    simp only [hsub, hdis, hs, ite_and]
  calc
    _ = avg I (fun X => avg O (fun Y => avg (A \ (I ∪ O))
        (fun Z => if I ⊆ X then (if Y = ∅ then f Z else 0) else 0))) := by
      apply avg_congr; intro X hX
      apply avg_congr; intro Y hY
      apply avg_congr; intro Z hZ
      simpa [Finset.union_assoc] using he X hX Y hY Z hZ
    _ = _ := by
      simp only [show ∀ (P : Prop) [Decidable P] (B : Finset V) (g : Finset V → ℝ),
        avg B (fun Z => if P then g Z else 0) = if P then avg B g else 0 from
        fun P _ B g => by by_cases h : P <;> simp [h, avg_const]]
      rw [avg_void, avg_full]
      ring

private lemma avg_event_le {A I O : Finset V} (hI : I ⊆ A) (hO : O ⊆ A) :
    avg A (fun X => if I ⊆ X ∧ Disjoint O X then (1 : ℝ) else 0) ≤
      (3/4 : ℝ)^I.card * (1/4 : ℝ)^O.card := by
  by_cases hd : Disjoint I O
  · rw [avg_mask hI hO hd (fun _ => 1), avg_const, mul_one]
  · have hz : avg A (fun X => if I ⊆ X ∧ Disjoint O X then (1 : ℝ) else 0) = 0 := by
      trans avg A (fun _ => 0)
      · apply avg_congr; intro X _
        have hn : ¬ (I ⊆ X ∧ Disjoint O X) := by
          rintro ⟨hi, ho⟩
          exact hd (ho.symm.mono_left hi)
        simp [hn]
      · exact avg_const _ _
    rw [hz]; positivity

private lemma avg_sub (A : Finset V) (f g : Finset V → ℝ) :
    avg A (fun X => f X - g X) = avg A f - avg A g := by
  simp [avg, mul_sub, Finset.sum_sub_distrib, sub_div]

private lemma avg_mul_right (A : Finset V) (f : Finset V → ℝ) (r : ℝ) :
    avg A (fun X => f X * r) = avg A f * r := by
  simpa only [mul_comm] using avg_mul A r f

/- Scores for the graph induced on `A`; expectations only evaluate `X ⊆ A`. -/
private def nb (H : V → Finset V) (A : Finset V) (a : V) := H a ∩ A
private def Good (H : V → Finset V) (A : Finset V) (a : V) (X : Finset V) :=
  a ∈ X ∧ nb H A a ⊆ X ∧ Independent H (X.erase a)
private def term (H : V → Finset V) (A : Finset V) (a : V) (X : Finset V) : ℝ :=
  if Good H A a X then (nb H A a).card else 0
private def score (H : V → Finset V) (A X : Finset V) : ℝ :=
  ∑ a ∈ A, term H A a X
private def ind (H : V → Finset V) (X : Finset V) : ℝ :=
  if Independent H X then 1 else 0

private lemma independent_mono {H : V → Finset V} {X Y : Finset V}
    (h : X ⊆ Y) (hi : Independent H Y) : Independent H X := by
  intro a ha v hv
  exact hi a (h ha) v (h hv)

private lemma term_nonneg (H : V → Finset V) (A : Finset V) (a : V) (X : Finset V) :
    0 ≤ term H A a X := by unfold term; split_ifs <;> positivity

private lemma score_nonneg (H : V → Finset V) (A X : Finset V) : 0 ≤ score H A X :=
  Finset.sum_nonneg fun a _ => term_nonneg H A a X

private lemma ind_nonneg (H : V → Finset V) (X : Finset V) : 0 ≤ ind H X := by
  unfold ind; split_ifs <;> norm_num

private lemma avg_ind_le_one (H : V → Finset V) (A : Finset V) : avg A (ind H) ≤ 1 := by
  rw [← avg_const A 1]
  apply avg_mono; intro X _
  unfold ind; split_ifs <;> norm_num

private lemma term_expect_le (H : V → Finset V) (hirr : ∀ a, a ∉ H a)
    {A O : Finset V} {a : V} (ha : a ∈ A) (hO : O ⊆ A)
    (he : ∀ X ⊆ A, Good H A a X → Disjoint O X) :
    avg A (term H A a) ≤
      (nb H A a).card * (3/4 : ℝ)^((nb H A a).card + 1) * (1/4 : ℝ)^O.card := by
  let I := insert a (nb H A a)
  have hI : I ⊆ A := by simp only [I, Finset.insert_subset_iff]; exact ⟨ha, Finset.inter_subset_right⟩
  have hic : I.card = (nb H A a).card + 1 := by
    apply Finset.card_insert_of_notMem
    simp [nb, hirr]
  calc
    _ ≤ avg A (fun X => (nb H A a).card *
        (if I ⊆ X ∧ Disjoint O X then (1 : ℝ) else 0)) := by
      apply avg_mono; intro X hX
      by_cases hg : Good H A a X
      · have hi : I ⊆ X := Finset.insert_subset hg.1 hg.2.1
        simp [term, hg, hi, he X hX hg]
      · simp only [term, ite_eq_right_iff.mpr (fun hg' => (hg hg').elim)]
        positivity
    _ = (nb H A a).card * avg A (fun X => if I ⊆ X ∧ Disjoint O X then (1 : ℝ) else 0) := avg_mul _ _ _
    _ ≤ (nb H A a).card * ((3/4 : ℝ)^I.card * (1/4 : ℝ)^O.card) :=
      mul_le_mul_of_nonneg_left (avg_event_le hI hO) (by positivity)
    _ = _ := by rw [hic]; ring

private lemma neighbor_expect_le (H : V → Finset V)
    (hsymm : ∀ a v, v ∈ H a ↔ a ∈ H v) (hirr : ∀ a, a ∉ H a)
    {A : Finset V} {c a : V} (hc : c ∈ A) (ha : a ∈ nb H A c) :
    avg A (term H A a) ≤ (nb H A a).card * (3/4 : ℝ)^((nb H A a).card + 1) *
      (1/4 : ℝ)^((nb H A c).card - 1) := by
  have haa : a ∈ A := (Finset.mem_inter.mp ha).2
  have hac : a ∈ H c := (Finset.mem_inter.mp ha).1
  have hca : c ∈ nb H A a := Finset.mem_inter.mpr ⟨(hsymm c a).mp hac, hc⟩
  have hne : c ≠ a := by intro he; subst a; exact hirr c hac
  have hh := term_expect_le H hirr haa
    (show (nb H A c).erase a ⊆ A from (Finset.erase_subset _ _).trans Finset.inter_subset_right)
    (O := (nb H A c).erase a) (by
      intro X _ hg
      apply Finset.disjoint_left.mpr
      intro v hv hvX
      have hv' := Finset.mem_erase.mp hv
      exact hg.2.2 c (Finset.mem_erase.mpr ⟨hne, hg.2.1 hca⟩) v
        (Finset.mem_erase.mpr ⟨hv'.1, hvX⟩) (Finset.mem_inter.mp hv'.2).1)
  simpa only [Finset.card_erase_of_mem ha] using hh

private lemma center_expect_le (H : V → Finset V) (hirr : ∀ a, a ∉ H a)
    {A : Finset V} {c v w : V} (hc : c ∈ A)
    (hv : v ∈ nb H A c) (hw : w ∈ nb H A v) (hwc : w ≠ c) :
    avg A (term H A c) ≤
      (nb H A c).card * (3/4 : ℝ)^((nb H A c).card + 1) * (1/4 : ℝ) := by
  have hvc : v ≠ c := by intro he; subst v; exact hirr c (Finset.mem_inter.mp hv).1
  have hh := term_expect_le H hirr hc
    (show ({w} : Finset V) ⊆ A by simpa using (Finset.mem_inter.mp hw).2)
    (O := {w}) (by
      intro X _ hg
      rw [Finset.disjoint_singleton_left]
      intro hwX
      exact hg.2.2 v (Finset.mem_erase.mpr ⟨hvc, hg.2.1 hv⟩) w
        (Finset.mem_erase.mpr ⟨hwc, hwX⟩) (Finset.mem_inter.mp hw).1)
  simpa using hh

/- The one-vertex estimate and the two elementary geometric estimates used
   in the non-star and star cases. -/
private lemma degree_bound (n : ℕ) : (n : ℝ) * (3/4 : ℝ)^(n+1) ≤ 243/256 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    by_cases hn : n < 3
    · interval_cases n <;> norm_num
    · have hn' : (3 : ℝ) ≤ n := by exact_mod_cast (by omega : 3 ≤ n)
      have hp : 0 ≤ (3/4 : ℝ)^(n+1) := by positivity
      rw [show n + 1 + 1 = (n+1)+1 from rfl, pow_succ]
      push_cast
      nlinarith

private lemma quarter_degree_bound (n : ℕ) (hn : 2 ≤ n) :
    (n : ℝ) * (1/4 : ℝ)^(n-1) ≤ 1/2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction k with
  | zero => norm_num
  | succ k ih =>
    have hk : (0 : ℝ) ≤ k := by positivity
    have hp : 0 ≤ (1/4 : ℝ)^(k+1) := by positivity
    have he : 2 + (k+1) - 1 = (k+1)+1 := by omega
    have he' : 2+k-1 = k+1 := by omega
    rw [he, pow_succ]
    rw [he'] at ih
    push_cast at *
    nlinarith

private lemma star_numeric (d : ℕ) (hd : 1 ≤ d) :
    (d : ℝ) * (3/4 : ℝ)^(d+1) + (d : ℝ) * (3/4 : ℝ)^2 * (1/4 : ℝ)^(d-1) ≤ 9/8 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd
  clear hd
  induction k with
  | zero => norm_num
  | succ k ih =>
    by_cases hk : k < 2
    · interval_cases k <;> norm_num
    · have hk' : (2 : ℝ) ≤ k := by exact_mod_cast (by omega : 2 ≤ k)
      have hp : 0 ≤ (3/4 : ℝ)^(k+2) := by positivity
      have hq : 0 ≤ (1/4 : ℝ)^k := by positivity
      have h1 : 1 + k + 1 = k+2 := by omega
      have h2 : 1 + (k+1) + 1 = (k+2)+1 := by omega
      have h3 : 1+k-1 = k := by omega
      have h4 : 1+(k+1)-1 = k+1 := by omega
      rw [h1, h3] at ih
      rw [h2, h4, pow_succ (3/4 : ℝ), pow_succ (1/4 : ℝ)]
      push_cast at *
      nlinarith [mul_nonneg (by linarith : 0 ≤ (k:ℝ)-2) hp,
        mul_nonneg (by linarith : 0 ≤ (3:ℝ)*k+2) hq]

private lemma term_restrict {H : V → Finset V} {A B X Y : Finset V} {a : V}
    (hBA : B ⊆ A) (hYB : Y ⊆ B) (hYX : Y ⊆ X)
    (h : Good H A a X → a ∈ Y ∧ nb H A a ⊆ Y) :
    term H A a X ≤ term H B a Y := by
  by_cases hg : Good H A a X
  · obtain ⟨ha, hn⟩ := h hg
    have he : nb H A a = nb H B a := by
      apply Finset.Subset.antisymm
      · intro v hv; exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hv).1, hYB (hn hv)⟩
      · intro v hv
        exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hv).1, hBA (Finset.mem_inter.mp hv).2⟩
    have hg' : Good H B a Y := ⟨ha, he ▸ hn,
      independent_mono (Finset.erase_subset_erase a hYX) hg.2.2⟩
    simp [term, hg, hg', he]
  · simp only [term, hg, ite_false]
    exact term_nonneg _ _ _ _

private lemma score_restrict {H : V → Finset V} {A B X : Finset V}
    (hBA : B ⊆ A) (hXB : X ⊆ B) : score H A X ≤ score H B X := by
  calc
    _ = ∑ a ∈ B, term H A a X := by
      symm
      apply Finset.sum_subset hBA
      intro a _ ha
      have hn : ¬ Good H A a X := fun hg => ha (hXB hg.1)
      simp [term, hn]
    _ ≤ _ := Finset.sum_le_sum fun a _ => term_restrict hBA hXB (Finset.Subset.refl _)
      (fun hg => ⟨hg.1, hg.2.1⟩)

private lemma independent_union (H : V → Finset V)
    (hsymm : ∀ a v, v ∈ H a ↔ a ∈ H v) {X Y : Finset V}
    (hcross : ∀ a ∈ X, ∀ v ∈ Y, v ∉ H a) :
    Independent H (X ∪ Y) ↔ Independent H X ∧ Independent H Y := by
  constructor
  · intro hi
    exact ⟨independent_mono Finset.subset_union_left hi,
      independent_mono Finset.subset_union_right hi⟩
  · rintro ⟨hx, hy⟩ a ha v hv
    rcases Finset.mem_union.mp ha with ha | ha <;>
      rcases Finset.mem_union.mp hv with hv | hv
    · exact hx a ha v hv
    · exact hcross a ha v hv
    · exact fun he => hcross v hv a ha ((hsymm a v).mp he)
    · exact hy a ha v hv

private lemma nb_component {H : V → Finset V} {B C : Finset V} {a : V}
    (ha : a ∈ B) (hcross : ∀ b ∈ B, ∀ c ∈ C, c ∉ H b) :
    nb H (B ∪ C) a = nb H B a := by
  ext v
  simp only [nb, Finset.mem_inter, Finset.mem_union]
  constructor
  · rintro ⟨hv, hb | hc⟩
    · exact ⟨hv, hb⟩
    · exact False.elim (hcross a ha v hc hv)
  · rintro ⟨hv, hb⟩; exact ⟨hv, Or.inl hb⟩

private lemma term_component (H : V → Finset V)
    (hsymm : ∀ a v, v ∈ H a ↔ a ∈ H v) {B C X Y : Finset V} {a : V}
    (hd : Disjoint B C) (hcross : ∀ b ∈ B, ∀ c ∈ C, c ∉ H b)
    (hX : X ⊆ B) (hY : Y ⊆ C) (ha : a ∈ B) :
    term H (B ∪ C) a (X ∪ Y) = term H B a X * ind H Y := by
  have hn := nb_component ha hcross
  have hay : a ∉ Y := fun h => Finset.disjoint_left.mp hd ha (hY h)
  have hm : a ∈ X ∪ Y ↔ a ∈ X := by simp [hay]
  have hs : nb H B a ⊆ X ∪ Y ↔ nb H B a ⊆ X := by
    constructor
    · intro hs v hv
      rcases Finset.mem_union.mp (hs hv) with hx | hy
      · exact hx
      · exact False.elim (Finset.disjoint_left.mp hd (Finset.mem_inter.mp hv).2 (hY hy))
    · exact fun hs => hs.trans Finset.subset_union_left
  have hi : Independent H ((X ∪ Y).erase a) ↔
      Independent H (X.erase a) ∧ Independent H Y := by
    have he : (X ∪ Y).erase a = X.erase a ∪ Y := by
      ext v
      simp only [Finset.mem_erase, Finset.mem_union]
      grind
    rw [he]
    exact independent_union H hsymm fun b hb c hc =>
      hcross b (hX (Finset.mem_of_mem_erase hb)) c (hY hc)
  have hg : Good H (B ∪ C) a (X ∪ Y) ↔ Good H B a X ∧ Independent H Y := by
    simp only [Good, hn, hm, hs, hi]
    tauto
  by_cases hgood : Good H B a X <;> by_cases hind : Independent H Y <;>
    simp [term, ind, hg, hgood, hind, hn]

private lemma score_component (H : V → Finset V)
    (hsymm : ∀ a v, v ∈ H a ↔ a ∈ H v) {B C X Y : Finset V}
    (hd : Disjoint B C) (hcross : ∀ b ∈ B, ∀ c ∈ C, c ∉ H b)
    (hX : X ⊆ B) (hY : Y ⊆ C) :
    score H (B ∪ C) (X ∪ Y) = score H B X * ind H Y + ind H X * score H C Y := by
  have hcross' : ∀ c ∈ C, ∀ b ∈ B, b ∉ H c := by
    intro c hc b hb he; exact hcross b hb c hc ((hsymm c b).mp he)
  unfold score
  rw [Finset.sum_union hd, Finset.sum_mul, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro a ha
    exact term_component H hsymm hd hcross hX hY ha
  · apply Finset.sum_congr rfl
    intro a ha
    rw [Finset.union_comm B C, Finset.union_comm X Y,
      term_component H hsymm hd.symm hcross' hY hX ha, mul_comm]

/- Across disconnected components, each score is multiplied by the other
   component's independence probability. -/
private lemma avg_component (H : V → Finset V)
    (hsymm : ∀ a v, v ∈ H a ↔ a ∈ H v) {B C : Finset V}
    (hd : Disjoint B C) (hcross : ∀ b ∈ B, ∀ c ∈ C, c ∉ H b) :
    avg (B ∪ C) (score H (B ∪ C)) =
      avg B (score H B) * avg C (ind H) + avg B (ind H) * avg C (score H C) := by
  rw [avg_union hd]
  trans avg B (fun X => avg C (fun Y => score H B X * ind H Y + ind H X * score H C Y))
  · apply avg_congr; intro X hX
    apply avg_congr; intro Y hY
    exact score_component H hsymm hd hcross hX hY
  · simp only [avg_add, avg_mul, avg_mul_right]

private lemma avg_ind_edge (H : V → Finset V) (hirr : ∀ a, a ∉ H a)
    {A : Finset V} {a b : V} (ha : a ∈ A) (hb : b ∈ A) (he : b ∈ H a) :
    avg A (ind H) ≤ 7/16 := by
  have hab : a ≠ b := by intro h; subst b; exact hirr a he
  let I : Finset V := {a,b}
  have hI : I ⊆ A := by simp [I, Finset.insert_subset_iff, ha, hb]
  have hic : I.card = 2 := by simp [I, hab]
  have hi : avg A (fun X => if I ⊆ X then (1 : ℝ) else 0) = 9/16 := by
    have hm := avg_mask hI (Finset.empty_subset A) (by simp : Disjoint I ∅) (fun _ => (1 : ℝ))
    norm_num [hic, avg_const] at hm
    exact hm
  calc
    _ ≤ avg A (fun X => 1 - (if I ⊆ X then (1 : ℝ) else 0)) := by
      apply avg_mono; intro X _
      by_cases hix : I ⊆ X
      · have hn : ¬ Independent H X := by
          intro h
          exact h a (hix (by simp [I])) b (hix (by simp [I])) he
        simp [ind, hn, hix]
      · simp only [hix, ite_false, sub_zero]
        unfold ind; split_ifs <;> norm_num
    _ = 7/16 := by rw [avg_sub, avg_const, hi]; norm_num

private lemma score_eq_zero {H : V → Finset V} {A : Finset V}
    (hi : Independent H A) (X : Finset V) : score H A X = 0 := by
  apply Finset.sum_eq_zero
  intro a ha
  have hn : nb H A a = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro v hv
    exact hi a ha v (Finset.mem_inter.mp hv).2 (Finset.mem_inter.mp hv).1
  simp [term, hn]

private lemma sum_closed {H : V → Finset V} {A : Finset V} {c : V}
    (hc : c ∈ A) (hirr : ∀ a, a ∉ H a) (f : V → ℝ) :
    ∑ a ∈ A, f a = f c + ∑ a ∈ nb H A c, f a + ∑ a ∈ A \ insert c (nb H A c), f a := by
  have hs : insert c (nb H A c) ⊆ A := Finset.insert_subset hc Finset.inter_subset_right
  have hn : c ∉ nb H A c := by simp [nb, hirr]
  have h := Finset.sum_sdiff (f := f) hs
  rw [Finset.sum_insert hn] at h
  linarith

private lemma star_expect_bound (H : V → Finset V)
    (hsymm : ∀ a v, v ∈ H a ↔ a ∈ H v) (hirr : ∀ a, a ∉ H a)
    {A : Finset V} {c : V} (hc : c ∈ A) (hd : 1 ≤ (nb H A c).card)
    (hground : A = insert c (nb H A c))
    (hstar : ∀ a ∈ nb H A c, nb H A a = {c}) :
    avg A (score H A) ≤ 9/8 := by
  have hcenter : avg A (term H A c) ≤ (nb H A c).card * (3/4 : ℝ)^((nb H A c).card+1) := by
    have h := term_expect_le H hirr hc (Finset.empty_subset A)
      (O := ∅) (fun _ _ _ => by simp)
    simpa using h
  have hleaves : (∑ a ∈ nb H A c, avg A (term H A a)) ≤
      (nb H A c).card * (3/4 : ℝ)^2 * (1/4 : ℝ)^((nb H A c).card-1) := by
    calc
      _ ≤ ∑ _a ∈ nb H A c, (3/4 : ℝ)^2 * (1/4 : ℝ)^((nb H A c).card-1) := by
        apply Finset.sum_le_sum
        intro a ha
        simpa [hstar a ha] using neighbor_expect_le H hsymm hirr hc ha
      _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]; ring
  have hsum : avg A (score H A) = avg A (term H A c) + ∑ a ∈ nb H A c, avg A (term H A a) := by
    change avg A (fun X => ∑ a ∈ A, term H A a X) = _
    rw [avg_sum, sum_closed hc hirr]
    have he : A \ insert c (nb H A c) = ∅ := by rw [← hground]; exact Finset.sdiff_self _
    simp only [he, Finset.sum_empty, add_zero]
  rw [hsum]
  exact (add_le_add hcenter hleaves).trans (star_numeric _ hd)

/- Split on the center coordinate. When it is present, contributions outside
   its closed neighborhood force every neighbor absent; the remaining score
   is bounded by the score on the smaller induced ground. -/
private lemma score_delete_bound (H : V → Finset V)
    (hsymm : ∀ a v, v ∈ H a ↔ a ∈ H v) (hirr : ∀ a, a ∉ H a)
    {A X : Finset V} {c : V} (hc : c ∈ A) (hX : X ⊆ A) :
    score H A X ≤
      (if c ∉ X then score H (A.erase c) (X.erase c) else 0) +
      term H A c X + (∑ a ∈ nb H A c, term H A a X) +
      (if ({c} : Finset V) ⊆ X ∧ Disjoint (nb H A c) X then
        score H (A \ insert c (nb H A c)) (X \ insert c (nb H A c)) else 0) := by
  let B := A \ insert c (nb H A c)
  let Y := X \ insert c (nb H A c)
  have hBA : B ⊆ A := Finset.sdiff_subset
  have hYB : Y ⊆ B := by
    intro v hv
    exact Finset.mem_sdiff.mpr ⟨hX (Finset.mem_sdiff.mp hv).1, (Finset.mem_sdiff.mp hv).2⟩
  by_cases hcX : c ∈ X
  · have hout : (∑ a ∈ B, term H A a X) ≤
        if Disjoint (nb H A c) X then score H B Y else 0 := by
      calc
        _ ≤ ∑ a ∈ B, if Disjoint (nb H A c) X then term H B a Y else 0 := by
          apply Finset.sum_le_sum
          intro a ha
          have haA : a ∈ A := hBA ha
          have haS : a ∉ insert c (nb H A c) := (Finset.mem_sdiff.mp ha).2
          have hac : a ≠ c := fun he => haS (by simp [he])
          have han : a ∉ nb H A c := fun he => haS (by simp [he])
          by_cases hg : Good H A a X
          · have hd : Disjoint (nb H A c) X := by
              apply Finset.disjoint_left.mpr
              intro v hv hvX
              have hva : v ≠ a := by intro he; subst v; exact han hv
              exact hg.2.2 c (Finset.mem_erase.mpr ⟨hac.symm, hcX⟩) v
                (Finset.mem_erase.mpr ⟨hva, hvX⟩) (Finset.mem_inter.mp hv).1
            simp only [hd, ite_true]
            apply term_restrict hBA hYB Finset.sdiff_subset
            intro hg'
            refine ⟨Finset.mem_sdiff.mpr ⟨hg'.1, haS⟩, ?_⟩
            intro v hv
            refine Finset.mem_sdiff.mpr ⟨hg'.2.1 hv, ?_⟩
            intro hvS
            rcases Finset.mem_insert.mp hvS with he | hvN
            · subst v
              exact han (Finset.mem_inter.mpr ⟨(hsymm a c).mp (Finset.mem_inter.mp hv).1, haA⟩)
            · exact Finset.disjoint_left.mp hd hvN (hg'.2.1 hv)
          · have ht : term H A a X = 0 := by simp [term, hg]
            rw [ht]
            split_ifs
            · exact term_nonneg _ _ _ _
            · exact le_rfl
        _ = _ := by simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, score]
    have hs := sum_closed (H := H) hc hirr (fun a => term H A a X)
    change score H A X = term H A c X + (∑ a ∈ nb H A c, term H A a X) +
      ∑ a ∈ B, term H A a X at hs
    simp only [hcX, not_true_eq_false, ite_false, Finset.singleton_subset_iff,
      true_and, zero_add]
    rw [hs]
    exact add_le_add (le_refl _) hout
  · have hXB : X ⊆ A.erase c := Finset.subset_erase.mpr ⟨hX, hcX⟩
    have hr := score_restrict (H := H) (Finset.erase_subset c A) hXB
    have ht := term_nonneg H A c X
    have hn : 0 ≤ ∑ a ∈ nb H A c, term H A a X :=
      Finset.sum_nonneg fun a _ => term_nonneg _ _ _ _
    simp only [hcX, not_false_eq_true, ite_true, Finset.singleton_subset_iff,
      false_and, ite_false, add_zero, Finset.erase_eq_of_notMem hcX]
    linarith

private lemma avg_delete_bound (H : V → Finset V)
    (hsymm : ∀ a v, v ∈ H a ↔ a ∈ H v) (hirr : ∀ a, a ∉ H a)
    {A : Finset V} {c : V} (hc : c ∈ A) :
    avg A (score H A) ≤
      (1/4 : ℝ) * avg (A.erase c) (score H (A.erase c)) +
      avg A (term H A c) + (∑ a ∈ nb H A c, avg A (term H A a)) +
      (3/4 : ℝ) * (1/4 : ℝ)^(nb H A c).card *
        avg (A \ insert c (nb H A c)) (score H (A \ insert c (nb H A c))) := by
  have h0 : avg A (fun X => if c ∉ X then score H (A.erase c) (X.erase c) else 0) =
      (1/4 : ℝ) * avg (A.erase c) (score H (A.erase c)) := by
    have hm := avg_mask (Finset.empty_subset A)
      (show ({c} : Finset V) ⊆ A by simpa using hc)
      (by simp : Disjoint (∅ : Finset V) {c}) (score H (A.erase c))
    simpa [Finset.sdiff_singleton_eq_erase] using hm
  have h1 : avg A (fun X =>
        if ({c} : Finset V) ⊆ X ∧ Disjoint (nb H A c) X then
        score H (A \ insert c (nb H A c)) (X \ insert c (nb H A c)) else 0) =
      (3/4 : ℝ) * (1/4 : ℝ)^(nb H A c).card *
        avg (A \ insert c (nb H A c)) (score H (A \ insert c (nb H A c))) := by
    have hm := avg_mask (show ({c} : Finset V) ⊆ A by simpa using hc)
      (show nb H A c ⊆ A from Finset.inter_subset_right)
      (by simp [nb, hirr] : Disjoint ({c} : Finset V) (nb H A c))
      (score H (A \ insert c (nb H A c)))
    simpa using hm
  calc
    _ ≤ avg A (fun X =>
      (if c ∉ X then score H (A.erase c) (X.erase c) else 0) +
      term H A c X + (∑ a ∈ nb H A c, term H A a X) +
      (if ({c} : Finset V) ⊆ X ∧ Disjoint (nb H A c) X then
        score H (A \ insert c (nb H A c)) (X \ insert c (nb H A c)) else 0)) :=
      avg_mono fun X hX => score_delete_bound H hsymm hirr hc hX
    _ = _ := by rw [avg_add, avg_add, avg_add, avg_sum, h0, h1]

private lemma nonstar_bound (H : V → Finset V)
    (hsymm : ∀ a v, v ∈ H a ↔ a ∈ H v) (hirr : ∀ a, a ∉ H a)
    {A : Finset V} {c v w : V} (hc : c ∈ A) (hd : 2 ≤ (nb H A c).card)
    (hv : v ∈ nb H A c) (hw : w ∈ nb H A v) (hwc : w ≠ c)
    (ih0 : avg (A.erase c) (score H (A.erase c)) ≤ 9/8)
    (ih1 : avg (A \ insert c (nb H A c)) (score H (A \ insert c (nb H A c))) ≤ 9/8) :
    avg A (score H A) ≤ 9/8 := by
  have hcenter : avg A (term H A c) ≤ 243/1024 := by
    have h := center_expect_le H hirr hc hv hw hwc
    have hdeg := degree_bound (nb H A c).card
    linarith
  have hleaves : (∑ a ∈ nb H A c, avg A (term H A a)) ≤ 243/512 := by
    have hh : (∑ a ∈ nb H A c, avg A (term H A a)) ≤
        (nb H A c).card * ((243/256 : ℝ) * (1/4 : ℝ)^((nb H A c).card-1)) := by
      calc
        _ ≤ ∑ _a ∈ nb H A c, (243/256 : ℝ) * (1/4 : ℝ)^((nb H A c).card-1) := by
          apply Finset.sum_le_sum
          intro a ha
          exact (neighbor_expect_le H hsymm hirr hc ha).trans
            (mul_le_mul_of_nonneg_right (degree_bound _) (by positivity))
        _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]
    have hdeg := quarter_degree_bound (nb H A c).card hd
    nlinarith
  have hpow : (1/4 : ℝ)^(nb H A c).card ≤ 1/16 := by
    have h := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1/4)
      (by norm_num : (1/4 : ℝ) ≤ 1) hd
    norm_num at h ⊢
    exact h
  have hrest : (3/4 : ℝ) * (1/4 : ℝ)^(nb H A c).card *
        avg (A \ insert c (nb H A c)) (score H (A \ insert c (nb H A c))) ≤ 27/512 := by
    have hh := mul_le_mul_of_nonneg_left ih1
      (show 0 ≤ (3/4 : ℝ) * (1/4 : ℝ)^(nb H A c).card by positivity)
    nlinarith
  have hrec := avg_delete_bound H hsymm hirr hc
  linarith

private lemma star_component_bound (H : V → Finset V)
    (hsymm : ∀ a v, v ∈ H a ↔ a ∈ H v) (hirr : ∀ a, a ∉ H a)
    {A : Finset V} {c : V} (hc : c ∈ A) (hd : 1 ≤ (nb H A c).card)
    (hstar : ∀ a ∈ nb H A c, nb H A a = {c})
    (ih : avg (A \ insert c (nb H A c)) (score H (A \ insert c (nb H A c))) ≤ 9/8) :
    avg A (score H A) ≤ 9/8 := by
  let S := insert c (nb H A c)
  let B := A \ S
  have hcS : c ∈ S := by simp [S]
  have hSA : S ⊆ A := Finset.insert_subset hc Finset.inter_subset_right
  have hBA : B ⊆ A := Finset.sdiff_subset
  have hSB : Disjoint S B := Finset.disjoint_sdiff
  have hu : S ∪ B = A := Finset.union_sdiff_of_subset hSA
  have hcross : ∀ s ∈ S, ∀ b ∈ B, b ∉ H s := by
    intro s hs b hb he
    have hbS : b ∉ S := (Finset.mem_sdiff.mp hb).2
    rcases Finset.mem_insert.mp hs with hsc | hsN
    · subst s
      exact hbS (Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨he, hBA hb⟩))
    · have hbn : b ∈ nb H A s := Finset.mem_inter.mpr ⟨he, hBA hb⟩
      rw [hstar s hsN] at hbn
      have hbc := Finset.mem_singleton.mp hbn
      exact hbS (hbc ▸ hcS)
  have hnb : ∀ s ∈ S, nb H A s = nb H S s := by
    intro s hs
    simpa only [hu] using nb_component (H := H) hs hcross
  have hNc : nb H S c = nb H A c := (hnb c hcS).symm
  have hstarS : ∀ a ∈ nb H S c, nb H S a = {c} := by
    intro a ha
    rw [hNc] at ha
    rw [← hnb a (Finset.mem_insert_of_mem ha), hstar a ha]
  have hsbound : avg S (score H S) ≤ 9/8 :=
    star_expect_bound H hsymm hirr hcS (hNc ▸ hd)
      (by rw [hNc]) hstarS
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (show 0 < (nb H A c).card by omega)
  have his : avg S (ind H) ≤ 7/16 := avg_ind_edge H hirr hcS
    (Finset.mem_insert_of_mem hv) (Finset.mem_inter.mp hv).1
  have heq : avg A (score H A) =
      avg S (score H S) * avg B (ind H) + avg S (ind H) * avg B (score H B) := by
    simpa only [hu] using avg_component H hsymm hSB hcross
  rw [heq]
  by_cases hi : Independent H B
  · have hz : avg B (score H B) = 0 := by
      trans avg B (fun _ => 0)
      · exact avg_congr fun X _ => score_eq_zero hi X
      · exact avg_const _ _
    rw [hz, mul_zero, add_zero]
    exact (mul_le_of_le_one_right (avg_nonneg fun X _ => score_nonneg H S X)
      (avg_ind_le_one H B)).trans hsbound
  · have hedge : ∃ a ∈ B, ∃ b ∈ B, b ∈ H a := by
      simpa only [Independent, not_forall, not_imp, not_not, exists_prop] using hi
    obtain ⟨a, ha, b, hb, hab⟩ := hedge
    have hib := avg_ind_edge H hirr ha hb hab
    have hleft := mul_le_mul hsbound hib
      (avg_nonneg fun X _ => ind_nonneg H X) (by norm_num : (0 : ℝ) ≤ 9/8)
    have hright := mul_le_mul his ih
      (avg_nonneg fun X _ => score_nonneg H B X) (by norm_num : (0 : ℝ) ≤ 7/16)
    linarith

/- Strong induction on the ground. A maximum-degree vertex either belongs
   to an isolated star component, or starts a length-two walk with distinct
   endpoints. The latter forces an extra absent coordinate for its score. -/
private theorem bound_aux (H : V → Finset V)
    (hsymm : ∀ a v, v ∈ H a ↔ a ∈ H v) (hirr : ∀ a, a ∉ H a)
    (A : Finset V) : avg A (score H A) ≤ 9/8 := by
  refine Finset.strongInductionOn A (fun A ih => ?_)
  · by_cases hi : Independent H A
    · have hz : avg A (score H A) = 0 := by
        trans avg A (fun _ => 0)
        · exact avg_congr fun X _ => score_eq_zero hi X
        · exact avg_const _ _
      rw [hz]; norm_num
    · have hedge : ∃ a ∈ A, ∃ b ∈ A, b ∈ H a := by
        simpa only [Independent, not_forall, not_imp, not_not, exists_prop] using hi
      obtain ⟨u, hu, t, ht, hut⟩ := hedge
      obtain ⟨c, hc, hmax⟩ := Finset.exists_max_image A (fun a => (nb H A a).card) ⟨u, hu⟩
      have hdu : 1 ≤ (nb H A u).card := Finset.card_pos.mpr
        ⟨t, Finset.mem_inter.mpr ⟨hut, ht⟩⟩
      have hd : 1 ≤ (nb H A c).card := hdu.trans (hmax u hu)
      have hS : insert c (nb H A c) ⊆ A := Finset.insert_subset hc Finset.inter_subset_right
      have ih0 := ih (A.erase c) (Finset.erase_ssubset hc)
      have ih1 := ih (A \ insert c (nb H A c))
        (Finset.sdiff_ssubset hS ⟨c, by simp⟩)
      by_cases hstar : ∀ a ∈ nb H A c, nb H A a = {c}
      · exact star_component_bound H hsymm hirr hc hd hstar ih1
      · have hpath : ∃ v ∈ nb H A c, ∃ w ∈ nb H A v, w ≠ c := by
          by_contra! hh
          apply hstar
          intro a ha
          apply Finset.Subset.antisymm
          · intro w hw; exact Finset.mem_singleton.mpr (hh a ha w hw)
          · intro w hw
            have hwc := Finset.mem_singleton.mp hw
            subst w
            exact Finset.mem_inter.mpr ⟨(hsymm c a).mp (Finset.mem_inter.mp ha).1, hc⟩
        obtain ⟨v, hv, w, hw, hwc⟩ := hpath
        have hcv : c ∈ nb H A v :=
          Finset.mem_inter.mpr ⟨(hsymm c v).mp (Finset.mem_inter.mp hv).1, hc⟩
        have hpair : ({c,w} : Finset V) ⊆ nb H A v := by
          simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
          exact ⟨hcv, hw⟩
        have hdv : 2 ≤ (nb H A v).card := by
          have h := Finset.card_le_card hpair
          simpa only [Finset.card_pair hwc.symm] using h
        have hdc : 2 ≤ (nb H A c).card := hdv.trans (hmax v (Finset.mem_inter.mp hv).2)
        exact nonstar_bound H hsymm hirr hc hdc hv hw hwc ih0 ih1

private lemma isolated_score_le (H : V → Finset V)
    (hsymm : ∀ a v, v ∈ H a ↔ a ∈ H v) (b : V) (hb : H b = ∅)
    {A X : Finset V} (hX : X ⊆ A) :
    score H A X ≤ score H (A.erase b) (X.erase b) := by
  have hzero : term H A b X = 0 := by simp [term, nb, hb]
  calc
    _ = ∑ a ∈ A.erase b, term H A a X := by
      symm
      apply Finset.sum_subset (Finset.erase_subset b A)
      intro a ha hn
      have hab : a = b := by
        by_contra he
        exact hn (Finset.mem_erase.mpr ⟨he, ha⟩)
      simpa only [hab] using hzero
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro a ha
      apply term_restrict (Finset.erase_subset b A)
        (Finset.erase_subset_erase b hX) (Finset.erase_subset b X)
      intro hg
      refine ⟨Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp ha).1, hg.1⟩, ?_⟩
      intro v hv
      refine Finset.mem_erase.mpr ⟨?_, hg.2.1 hv⟩
      intro he
      subst v
      have hab := (hsymm a b).mp (Finset.mem_inter.mp hv).1
      simp [hb] at hab

private lemma rooted_bound_aux (H : V → Finset V)
    (hsymm : ∀ a v, v ∈ H a ↔ a ∈ H v) (hirr : ∀ a, a ∉ H a)
    (b : V) (hb : H b = ∅) {A : Finset V} (hbA : b ∈ A) :
    avg A (fun X => if b ∈ X then score H A X else 0) ≤ 27/32 := by
  have hfactor : avg A (fun X => if b ∈ X then score H (A.erase b) (X.erase b) else 0) =
      (3/4 : ℝ) * avg (A.erase b) (score H (A.erase b)) := by
    have hm := avg_mask (show ({b} : Finset V) ⊆ A by simpa using hbA)
      (Finset.empty_subset A) (by simp : Disjoint ({b} : Finset V) ∅)
      (score H (A.erase b))
    simpa [Finset.sdiff_singleton_eq_erase] using hm
  calc
    _ ≤ avg A (fun X => if b ∈ X then score H (A.erase b) (X.erase b) else 0) := by
      apply avg_mono; intro X hX
      split_ifs
      · exact isolated_score_le H hsymm b hb hX
      · exact le_rfl
    _ = _ := hfactor
    _ ≤ (3/4 : ℝ) * (9/8) :=
      mul_le_mul_of_nonneg_left (bound_aux H hsymm hirr _) (by norm_num)
    _ = _ := by norm_num

private lemma avg_univ [Fintype V] (f : Finset V → ℝ) :
    avg Finset.univ f = ∑ X : Finset V, Cap.bias (3/4) X * f X := by
  unfold avg
  rw [Finset.powerset_univ, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro X _
  have hc : X.card ≤ Fintype.card V := Finset.card_le_univ X
  have hw : Cap.bias (3/4) X = (3 : ℝ)^X.card / (4 : ℝ)^(Fintype.card V) := by
    unfold Cap.bias
    rw [show (1 - (3/4 : ℝ)) = 1/4 by norm_num, div_pow, div_pow,
      one_pow, div_mul_div_comm, mul_one, ← pow_add, Nat.add_sub_of_le hc]
  rw [hw, Finset.card_univ]
  ring

private lemma score_univ [Fintype V] [DecidableEq V] (H : V → Finset V) (X : Finset V) :
    score H Finset.univ X = graphScore H X := by
  calc
    _ = ∑ a ∈ X, term H Finset.univ a X := by
      symm
      apply Finset.sum_subset (Finset.subset_univ X)
      intro a _ ha
      simp [term, Good, ha]
    _ = _ := by
      unfold graphScore
      apply Finset.sum_congr rfl
      intro a ha
      simp only [term, Good, nb, ha, true_and, Finset.inter_univ]
      congr 4
      exact Subsingleton.elim _ _

end GraphProof

/-- The sharp hard graph estimate at density `3/4`. -/
theorem graph_bound [Fintype V] [DecidableEq V] (H : V → Finset V)
    (hsymm : ∀ a v, v ∈ H a ↔ a ∈ H v) (hirr : ∀ a, a ∉ H a) :
    (∑ X : Finset V, Cap.bias (3/4) X * graphScore H X) ≤ 2 * (3/4 : ℝ)^2 := by
  have h := GraphProof.bound_aux H hsymm hirr Finset.univ
  have he : GraphProof.avg Finset.univ (GraphProof.score H Finset.univ) =
      GraphProof.avg Finset.univ (graphScore H) :=
    GraphProof.avg_congr fun X _ => GraphProof.score_univ H X
  rw [he, GraphProof.avg_univ] at h
  norm_num at h ⊢
  exact h

/-- An isolated root contributes its independent `3/4` factor. -/
theorem rooted_graph_bound [Fintype V] [DecidableEq V] (H : V → Finset V)
    (hsymm : ∀ a v, v ∈ H a ↔ a ∈ H v) (hirr : ∀ a, a ∉ H a)
    (b : V) (hb : H b = ∅) :
    (∑ X : Finset V, Cap.bias (3/4) X *
      (if b ∈ X then graphScore H X else 0)) ≤ 2 * (3/4 : ℝ)^3 := by
  have h := GraphProof.rooted_bound_aux H hsymm hirr b hb (Finset.mem_univ b)
  simp_rw [GraphProof.score_univ] at h
  rw [GraphProof.avg_univ] at h
  convert h using 1
  norm_num

end
end Lemmata.SpanningTreeXcLowerBound.Sharp
