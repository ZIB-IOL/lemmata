module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Moment

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-! Conditional Fourier expansion and weighted costs of iterated lists. -/

namespace BranchingLists
open Finset BranchingSpread BranchingMoment
noncomputable section
variable {V : Type} [DecidableEq V] {G H D I Y Z : Finset V} {v : V}
variable {f : Finset V → ℝ} {q d : ℕ} {w u : ℝ}

def masked (D Y : Finset V) (f : Finset V → ℝ) (W : Finset V) :=
  if W ∩ D = Y ∩ D then f W else 0

def mean (G : Finset V) (f : Finset V → ℝ) := ber G (1/2) f

def cond (G I Y : Finset V) (f : Finset V → ℝ) :=
  (2:ℝ)^I.card * mean G (masked I Y f)

lemma chi_eq (J : Finset V) (h : ∀ i ∈ J, i ∈ Y ↔ i ∈ Z) :
    chi J Y = chi J Z := by
  apply prod_congr rfl
  intro i hi
  simp [sign, h i hi]

lemma chi_abs (J W : Finset V) : |chi J W| = 1 := by
  rw [chi, abs_prod]
  apply prod_eq_one
  intro i _
  unfold sign
  split <;> norm_num

lemma kernel (H W Y : Finset V) :
    ∑ J ∈ H.powerset, chi J W * chi J Y =
      if W ∩ H = Y ∩ H then (2:ℝ)^H.card else 0 := by
  trans ∏ i ∈ H, (1 + sign i W * sign i Y)
  · rw [prod_one_add]
    simp [prod_mul_distrib, chi]
  · split
    next he =>
      rw [← prod_const]
      apply prod_congr rfl
      intro i hi
      have h : i ∈ W ↔ i ∈ Y := by
        simpa [hi] using (show i ∈ W ∩ H ↔ i ∈ Y ∩ H by rw [he])
      by_cases hy : i ∈ Y <;> simp [sign,h,hy] <;> norm_num
    next hne =>
      have h : ∃ i ∈ H, ¬(i ∈ W ↔ i ∈ Y) := by
        by_contra! hbad
        apply hne
        ext i
        by_cases hi : i ∈ H
        · simp [hi,hbad i hi]
        · simp [hi]
      obtain ⟨i,hi,hdis⟩ := h
      apply prod_eq_zero hi
      by_cases hw : i ∈ W <;> by_cases hy : i ∈ Y <;> simp_all [sign]

lemma conditional_fourier (G H Y : Finset V) (f : Finset V → ℝ) :
    cond G H Y f = ∑ J ∈ H.powerset, fourier G f J * chi J Y := by
  trans ber G (1/2) (fun W => ∑ J ∈ H.powerset, chi J Y * (f W * chi J W))
  · rw [cond, mean, ← ber_scale]
    apply sum_congr rfl
    intro W _
    congr 1
    simp_rw [show ∀ J, chi J Y * (f W * chi J W) = f W * (chi J W * chi J Y) by intro; ring]
    rw [← mul_sum, kernel]
    unfold masked
    split <;> ring
  · rw [ber_sum (f := fun J W => chi J Y * (f W * chi J W))]
    apply sum_congr rfl
    intro J _
    rw [ber_scale, mul_comm, fourier]

lemma split_cond (hdi : D ⊆ I) (Y : Finset V) (G : Finset V) (f : Finset V → ℝ) :
    cond G I Y f = (2:ℝ)^D.card * cond G (I \ D) Y (masked D Y f) := by
  have hmask : masked (I \ D) Y (masked D Y f) = masked I Y f := by
    funext W
    have hEq : W ∩ I = Y ∩ I ↔
        W ∩ (I \ D) = Y ∩ (I \ D) ∧ W ∩ D = Y ∩ D := by
      constructor
      · intro he
        constructor
        · rw [← inter_sdiff_assoc, ← inter_sdiff_assoc, he]
        · calc
            W ∩ D = (W ∩ I) ∩ D := by rw [inter_assoc, inter_eq_right.mpr hdi]
            _ = (Y ∩ I) ∩ D := by rw [he]
            _ = Y ∩ D := by rw [inter_assoc, inter_eq_right.mpr hdi]
      · rintro ⟨h₁,h₂⟩
        ext i
        by_cases hid : i ∈ D
        · have hi := hdi hid
          simpa [hi,hid] using (show i ∈ W ∩ D ↔ i ∈ Y ∩ D by rw [h₂])
        · simpa [hid] using (show i ∈ W ∩ (I \ D) ↔ i ∈ Y ∩ (I \ D) by rw [h₁])
    simp only [masked, hEq, ite_and]
  rw [cond, cond, hmask, ← mul_assoc, ← pow_add, add_comm, card_sdiff_add_card,
    union_eq_left.mpr hdi]

end
end BranchingLists

namespace BranchingLists
open Finset BranchingSpread BranchingMoment
noncomputable section
variable {V : Type} [DecidableEq V] {G H D I Y Z : Finset V} {v : V}
variable {f : Finset V → ℝ} {q d : ℕ} {w u : ℝ}

def bill (F : Finset (Finset V)) (w : ℝ) : ℝ := ∑ J ∈ F, w^J.card

omit [DecidableEq V] in
lemma bill_mono {F F' : Finset (Finset V)} (hw : 0 ≤ w) (hs : F ⊆ F') :
    bill F w ≤ bill F' w := sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)

omit [DecidableEq V] in
lemma bill_all (hw : 0 ≤ w) (hw' : w ≤ 1)
    (hsmall : H.card*w ≤ 1/2) : bill H.powerset w ≤ 2 := by
  have heq : bill H.powerset w = (1+w)^H.card := by
    simpa [bill] using (prod_one_add (f := fun _ => w) H).symm
  rw [heq]
  have hneg : 1/2 ≤ (1-w)^H.card := by
    rw [sub_eq_add_neg]
    linarith [one_add_mul_le_pow (by linarith : -2 ≤ -w) H.card]
  have hp := pow_le_pow_left₀ (mul_nonneg (show 0 ≤ 1+w by linarith)
    (show 0 ≤ 1-w by linarith)) (show (1+w)*(1-w) ≤ 1 by nlinarith) H.card
  rw [mul_pow,one_pow] at hp
  linarith [mul_le_mul_of_nonneg_left hneg (show 0 ≤ (1+w)^H.card by positivity)]

lemma bill_nonempty (hw : 0 ≤ w) (hw' : w ≤ 1)
    (hsmall : H.card*w ≤ 1/2) : bill (H.powerset.erase ∅) w ≤ 1 := by
  have h := bill_all hw hw' hsmall
  unfold bill at *
  rw [← add_sum_erase _ _ (mem_powerset.mpr (empty_subset H)), card_empty, pow_zero] at h
  linarith

end
end BranchingLists

namespace BranchingLists
open Finset BranchingSpread BranchingMoment
noncomputable section
variable {V : Type} [DecidableEq V] {G H D I Y Z : Finset V} {v : V}
variable {f : Finset V → ℝ} {q d : ℕ} {w u m τ : ℝ}

omit [DecidableEq V] in
lemma bill_nonneg (F : Finset (Finset V)) (hw : 0 ≤ w) : 0 ≤ bill F w :=
  sum_nonneg (fun _ _ => by positivity)

lemma bill_union (F F' : Finset (Finset V)) (hw : 0 ≤ w) :
    bill (F ∪ F') w ≤ bill F w + bill F' w := by
  have h := bill_nonneg (F ∩ F') hw
  unfold bill at *
  linarith [sum_union_inter (s₁ := F) (s₂ := F') (f := fun J => w^J.card)]

lemma bill_bi {ι : Type} (F : Finset ι) (T : ι → Finset (Finset V)) (hw : 0 ≤ w) :
    bill (F.biUnion T) w ≤ ∑ i ∈ F, bill (T i) w := by
  classical
  induction F using Finset.induction_on with
  | empty => simp [bill]
  | @insert i F hi ih =>
    rw [biUnion_insert, sum_insert hi]
    exact (bill_union _ _ hw).trans (add_le_add le_rfl ih)

def addSets (D : Finset V) (F : Finset (Finset V)) :=
  F.biUnion (fun J => {D ∪ J})

lemma bill_add (F : Finset (Finset V)) (hw : 0 ≤ w)
    (hd : ∀ J ∈ F, Disjoint D J) : bill (addSets D F) w ≤ w^D.card * bill F w := by
  refine (bill_bi F (fun J => {D ∪ J}) hw).trans ?_
  unfold bill
  rw [mul_sum]
  apply sum_le_sum
  intro J hj
  simp [card_union_of_disjoint (hd J hj), pow_add]

def sig (G D : Finset V) (f : Finset V → ℝ) (w m : ℝ) :=
  (G \ D).powerset.filter (fun J =>
    J ≠ ∅ ∧ mean G f * w^J.card < (1000*m*w)*|fourier G f J|)

def theta (q : ℕ) (w : ℝ) : ℝ := rho q * w^2

lemma theta_pos (hq : 0 < q) (hw : 0 < w) : 0 < theta q w := by
  unfold theta rho
  positivity

lemma bill_sig (D : Finset V) (hq : 0 < q) (hw : 0 < w) (hf : ∀ W, 0 ≤ f W)
    (hf' : ∀ W, f W ≤ 1)
    (hlarge : (1/4:ℝ)^q ≤ mean G f) :
    bill (sig G D f w m) (theta q w) ≤ 16 * (1000*m*w)^2 := by
  have ht0 : 0 < rho q := by unfold rho; positivity
  have hμ : 0 < mean G f := lt_of_lt_of_le (by positivity) hlarge
  have hstep : ∀ J ∈ sig G D f w m,
      (mean G f)^2 * (theta q w)^J.card ≤
        (1000*m*w)^2 * ((rho q)^J.card * (fourier G f J)^2) := by
    intro J hj
    have h := (mem_filter.mp hj).2.2
    have hh := pow_le_pow_left₀ (show 0 ≤ mean G f * w^J.card by positivity) h.le 2
    rw [mul_pow, mul_pow (1000*m*w), sq_abs] at hh
    unfold theta
    rw [mul_pow, ← pow_mul, Nat.mul_comm 2, pow_mul]
    linarith [mul_le_mul_of_nonneg_left hh (pow_nonneg ht0.le J.card)]
  have hsubset : sig G D f w m ⊆ G.powerset :=
    (filter_subset _ _).trans (powerset_mono.mpr sdiff_subset)
  have hs : (∑ J ∈ sig G D f w m, (rho q)^J.card * (fourier G f J)^2) ≤
        16 * (mean G f)^2 :=
    (sum_le_sum_of_subset_of_nonneg hsubset (fun _ _ _ => by positivity)).trans
      (weighted_fourier G hq f hf hf' hlarge)
  apply le_of_mul_le_mul_left _ (pow_pos hμ 2)
  unfold bill
  rw [mul_sum]
  refine (sum_le_sum hstep).trans ?_
  rw [← mul_sum]
  linarith [mul_le_mul_of_nonneg_left hs (sq_nonneg (1000*m*w))]

def extend (G D : Finset V) (f : Finset V → ℝ) (d : ℕ) (τ w m : ℝ) :=
  if τ < (2:ℝ)^d * mean G f then addSets D (sig G D f w m) else ∅

lemma bill_extend (D : Finset V) (hq : 0 < q) (hw : 0 < w) (hf : ∀ W, 0 ≤ f W)
    (hf' : ∀ W, f W ≤ 1) (hτ : (2:ℝ)^d * (1/4)^q ≤ τ) :
    bill (extend G D f d τ w m) (theta q w) ≤
      (theta q w)^D.card * (16 * (1000*m*w)^2) := by
  have ht0 := (theta_pos hq hw).le
  unfold extend
  split
  next h =>
    have hd : ∀ J ∈ sig G D f w m, Disjoint D J :=
      fun _ hJ => (subset_sdiff.mp (mem_powerset.mp (mem_filter.mp hJ).1)).2.symm
    have hl := le_of_mul_le_mul_left (hτ.trans h.le) (by positivity)
    exact (bill_add _ ht0 hd).trans
      (mul_le_mul_of_nonneg_left (bill_sig D hq hw hf hf' hl) (pow_nonneg ht0 _))
  next => simp only [bill, sum_empty]; positivity

end
end BranchingLists

namespace BranchingLists
open Finset BranchingSpread BranchingMoment
noncomputable section
variable {V : Type} [DecidableEq V] {G H D I Y Z : Finset V}
variable {f : Finset V → ℝ} {q d b : ℕ} {w u m τ k : ℝ}
variable {F : Finset (Finset V)}

def kids (G : Finset V) (f : Finset V → ℝ) (d : ℕ) (τ w m : ℝ) (D : Finset V) :=
  D.powerset.biUnion (fun Y => extend G D (masked D Y f) d τ w m)

def grow (G : Finset V) (f : Finset V → ℝ) (d : ℕ) (τ w m : ℝ)
    (b : ℕ) (F : Finset (Finset V)) :=
  F ∪ (F.filter (fun D => D.card = b)).biUnion (kids G f d τ w m)

def rate (m w : ℝ) : ℝ := 1 + 4 * (16 * (1000*m*w)^2)

lemma masked_nn (D Y : Finset V) (hf : ∀ W, 0 ≤ f W) : ∀ W, 0 ≤ masked D Y f W := by
  intro W
  unfold masked
  split <;> first | exact hf W | exact le_rfl

lemma masked_le (D Y : Finset V) (hf : ∀ W, f W ≤ 1) : ∀ W, masked D Y f W ≤ 1 := by
  intro W
  unfold masked
  split <;> first | exact hf W | exact zero_le_one

lemma bill_grow (G : Finset V) (F : Finset (Finset V)) (m : ℝ)
    (hq : 0 < q) (hw : 0 < w) (hf : ∀ W, 0 ≤ f W) (hf' : ∀ W, f W ≤ 1)
    (hτ : (2:ℝ)^d * (1/4)^q ≤ τ) (hb : b ≤ 2) :
    bill (grow G f d τ w m b F) (theta q w) ≤ bill F (theta q w) * rate m w := by
  have ht := (theta_pos hq hw).le
  let G' := F.filter (fun D => D.card = b)
  have hsum : ∀ D ∈ G', bill (kids G f d τ w m D) (theta q w) ≤
      (theta q w)^D.card * (4 * (16*(1000*m*w)^2)) := by
    intro D hD
    refine (bill_bi _ _ ht).trans ?_
    have he := sum_le_sum (s := D.powerset) (fun Y _ =>
      bill_extend (G := G) (m := m) D hq hw (masked_nn D Y hf) (masked_le D Y hf') hτ)
    rw [sum_const, nsmul_eq_mul, card_powerset] at he
    refine he.trans ?_
    have hd := ((mem_filter.mp hD).2.le.trans hb)
    have h4 : ((2^D.card:ℕ):ℝ) ≤ 4 := by
      exact_mod_cast (show (2:ℕ)^D.card ≤ 2^2 from pow_le_pow_right₀ (by decide) hd)
    rw [mul_left_comm ((2^D.card:ℕ):ℝ)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4 (by positivity)) (by positivity)
  refine (bill_union _ _ ht).trans ?_
  have hcost := (bill_bi G' (kids G f d τ w m) ht).trans (sum_le_sum hsum)
  rw [← sum_mul] at hcost
  have hfinal := hcost.trans (mul_le_mul_of_nonneg_right
     (bill_mono (F := G') ht (filter_subset _ F)) (by positivity))
  unfold rate
  rw [mul_add, mul_one]
  exact add_le_add le_rfl hfinal

lemma old : F ⊆ grow G f d τ w m b F := subset_union_left

lemma child (hD : D ∈ F) (hDb : D.card = b) :
    kids G f d τ w m D ⊆ grow G f d τ w m b F :=
  fun _ h => mem_union_right _ (mem_biUnion.mpr ⟨D,mem_filter.mpr ⟨hD,hDb⟩,h⟩)

lemma older (h : D ∈ grow G f d τ w m b F) (hsmall : D.card ≤ b) : D ∈ F := by
  rcases mem_union.mp h with h | h
  · exact h
  obtain ⟨E,hE,hkid⟩ := mem_biUnion.mp h
  obtain ⟨Y,_,hext⟩ := mem_biUnion.mp hkid
  unfold extend at hext
  split at hext
  next =>
    obtain ⟨J,hJ,hD⟩ := mem_biUnion.mp hext
    obtain ⟨hs,hne,_⟩ := mem_filter.mp hJ
    have hdis := (subset_sdiff.mp (mem_powerset.mp hs)).2.symm
    have hj := card_pos.mpr (nonempty_iff_ne_empty.mpr hne)
    rw [mem_singleton.mp hD, card_union_of_disjoint hdis, (mem_filter.mp hE).2] at hsmall
    omega
  next => simp at hext

def early (G : Finset V) (f : Finset V → ℝ) (d : ℕ) (τ w k : ℝ) :=
  grow G f d τ w k 1 (grow G f d τ w k 0 {∅})

def listed (G : Finset V) (f : Finset V → ℝ) (d : ℕ) (τ w k : ℝ) :=
  grow G f d τ w (k^2) 2 (early G f d τ w k)

theorem bills (G : Finset V) (k : ℝ) (hq : 0 < q) (hw : 0 < w)
    (hf : ∀ W, 0 ≤ f W) (hf' : ∀ W, f W ≤ 1)
    (hτ : (2:ℝ)^d * (1/4)^q ≤ τ) :
    bill ((listed G f d τ w k).filter (fun D => D.card = 2)) (theta q w)
      ≤ (rate k w)^2 ∧
    bill (listed G f d τ w k) (theta q w) ≤ (rate k w)^2 * rate (k^2) w := by
  have hb : bill (early G f d τ w k) (theta q w) ≤ (rate k w)^2 := by
    refine (bill_grow G _ _ hq hw hf hf' hτ (by decide)).trans ?_
    have hzero := bill_grow G {∅} k hq hw hf hf' hτ (show 0 ≤ 2 by decide)
    rw [show bill ({∅} : Finset (Finset V)) (theta q w) = 1 by simp [bill], one_mul] at hzero
    rw [sq]
    exact mul_le_mul_of_nonneg_right hzero (by unfold rate; positivity)
  constructor
  · refine (bill_mono (theta_pos hq hw).le ?_).trans hb
    intro D hd
    obtain ⟨h,hc⟩ := mem_filter.mp hd
    exact older h hc.le
  · refine (bill_grow G _ _ hq hw hf hf' hτ le_rfl).trans ?_
    exact mul_le_mul_of_nonneg_right hb (by unfold rate; positivity)

end
end BranchingLists

namespace BranchingLists
open Finset BranchingSpread BranchingMoment
noncomputable section
variable {V : Type} [DecidableEq V] {G H D I Y Z : Finset V}
variable {f : Finset V → ℝ} {q d b : ℕ} {w u m τ k : ℝ}
variable {F : Finset (Finset V)} {v : V}

def precision (D : Finset V) (k : ℝ) : ℝ := if D.card ≤ 1 then k else k^2

lemma processed (hD : D ∈ listed G f d τ w k) (hs : D.card ≤ 2) :
    kids G f d τ w (precision D k) D ⊆ listed G f d τ w k := by
  have hlate : early G f d τ w k ⊆ listed G f d τ w k := old (m := k^2) (b := 2)
  have hmid : grow G f d τ w k 0 {∅} ⊆ early G f d τ w k := old (m := k) (b := 1)
  unfold precision
  split
  next h =>
    have he : D ∈ early G f d τ w k := older hD hs
    have h₁ : D ∈ grow G f d τ w k 0 {∅} := older he h
    by_cases hd : D.card = 0
    · have h₀ : D ∈ ({∅} : Finset (Finset V)) := older h₁ hd.le
      exact (child h₀ hd).trans (hmid.trans hlate)
    · exact (child h₁ (show D.card = 1 by omega)).trans hlate
  next h =>
    exact child (older hD hs) (by omega)

lemma mean_nn (G : Finset V) (hf : ∀ W, 0 ≤ f W) : 0 ≤ mean G f :=
  ber_nonneg (by norm_num) (by norm_num) (fun W _ => hf W)

end
end BranchingLists

end Lemmata.SpanningTreeXcLowerBound
