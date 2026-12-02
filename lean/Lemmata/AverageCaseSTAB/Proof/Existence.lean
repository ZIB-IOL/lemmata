module

public import Lemmata.AverageCaseSTAB.Proof.SecondMoment
public import Mathlib.Data.Nat.Choose.Cast

@[expose] public section

/-!
# Induced copies in the random graph

The second moment lemma: a graph `H` with `v` vertices, all of whose induced subgraphs have
average degree at most `d`, is an induced subgraph of the binomial random graph on `n` vertices
with probability at least `1 - g² e ^ g / 2`, where `g = v² p ^ (-d/2) (1 - p) ^ (-v/2) / n`.
-/

namespace Lemmata.AverageCaseSTAB

open Finset

variable {V W : Type*}

/-- A graph on a set of `k` vertices has at most `C(k, 2)` edges. -/
theorem ncard_edgeSet_induce_le (H' : SimpleGraph W) (S : Finset W) :
    (H'.induce (S : Set W)).edgeSet.ncard ≤ S.card.choose 2 := by
  classical
  have : Fintype ↥(S : Set W) := Fintype.ofFinite _
  have h := ncard_edgeSet_le (H'.induce (S : Set W))
  rwa [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_coe_finset] at h

variable [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- The vertices of `H` that `f'` sends into the image of `f`. -/
def overlap (f f' : W ↪ V) : Finset W :=
  univ.filter fun x => f' x ∈ (univ.map f : Finset V)

omit [Fintype V] [DecidableEq W] in
theorem mem_overlap {f f' : W ↪ V} {x : W} : x ∈ overlap f f' ↔ f' x ∈ Set.range f := by
  simp [overlap]

omit [DecidableEq W] in
open Classical in
/-- **The covariance of two copies.** For two injective maps whose images share `k` vertices,
the joint probability exceeds the product of the probabilities by at most `π² ρ ^ k` if
`k ≥ 2`, and not at all if `k ≤ 1`. -/
theorem cov_le {p d : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (H : SimpleGraph W)
    (hH : AvgDegreeLE H d) (f f' : W ↪ V) :
    (∑ G with IsInducedAt H G f ∧ IsInducedAt H G f', graphWeight p G) -
        (p ^ H.edgeSet.ncard * (1 - p) ^ Hᶜ.edgeSet.ncard) ^ 2 ≤
      (p ^ H.edgeSet.ncard * (1 - p) ^ Hᶜ.edgeSet.ncard) ^ 2 *
        (if 2 ≤ (overlap f f').card then
          (p ^ (-(d / 2)) * (1 - p) ^ (-((Fintype.card W : ℝ) / 2))) ^ (overlap f f').card
        else 0) := by
  have hq0 : 0 < 1 - p := sub_pos.mpr hp1
  have hJ0 : 0 ≤ ∑ G with IsInducedAt H G f ∧ IsInducedAt H G f', graphWeight p G :=
    Finset.sum_nonneg fun G _ => graphWeight_nonneg hp0.le hp1.le G
  have hmain := sum_isInducedAt_two_le hp0.le hp1.le H f f'
  have hA := adj_map_sup_compl H f
  have ha1 := ncard_inf_le_induce H f f' (↑(overlap f f')) _ hA fun x hx => mem_overlap.mpr hx
  have hb1 := ncard_inf_le_induce Hᶜ f f' (↑(overlap f f')) _ hA fun x hx => mem_overlap.mpr hx
  have ha2 := ncard_edgeSet_induce_le H (overlap f f')
  have hb2 := ncard_edgeSet_induce_le Hᶜ (overlap f f')
  by_cases h2 : 2 ≤ (overlap f f').card
  · simp only [h2, ↓reduceIte]
    have hak : (((H.map f' ⊓ (H.map f ⊔ Hᶜ.map f)).edgeSet.ncard : ℕ) : ℝ) ≤
        d * (overlap f f').card / 2 := by
      have h := hH (overlap f f')
      have h' : (((H.map f' ⊓ (H.map f ⊔ Hᶜ.map f)).edgeSet.ncard : ℕ) : ℝ) ≤
          ((H.induce (↑(overlap f f') : Set W)).edgeSet.ncard : ℝ) := by exact_mod_cast ha1
      linarith
    have hbk : (((Hᶜ.map f' ⊓ (H.map f ⊔ Hᶜ.map f)).edgeSet.ncard : ℕ) : ℝ) ≤
        ((overlap f f').card : ℝ) * (Fintype.card W : ℝ) / 2 := by
      have h1 : (((Hᶜ.map f' ⊓ (H.map f ⊔ Hᶜ.map f)).edgeSet.ncard : ℕ) : ℝ) ≤
          (((overlap f f').card.choose 2 : ℕ) : ℝ) := by exact_mod_cast hb1.trans hb2
      have h3 : ((overlap f f').card : ℝ) ≤ Fintype.card W := by
        exact_mod_cast Finset.card_le_univ _
      have h4 : (0 : ℝ) ≤ (overlap f f').card := Nat.cast_nonneg _
      rw [Nat.cast_choose_two] at h1
      nlinarith
    have hpa : p ^ (d * (overlap f f').card / 2) ≤
        p ^ (H.map f' ⊓ (H.map f ⊔ Hᶜ.map f)).edgeSet.ncard := by
      rw [← Real.rpow_natCast p]
      exact Real.rpow_le_rpow_of_exponent_ge hp0 hp1.le hak
    have hqb : (1 - p) ^ (((overlap f f').card : ℝ) * (Fintype.card W : ℝ) / 2) ≤
        (1 - p) ^ (Hᶜ.map f' ⊓ (H.map f ⊔ Hᶜ.map f)).edgeSet.ncard := by
      rw [← Real.rpow_natCast (1 - p)]
      exact Real.rpow_le_rpow_of_exponent_ge hq0 (by linarith) hbk
    have hρ : (p ^ (-(d / 2)) * (1 - p) ^ (-((Fintype.card W : ℝ) / 2))) ^ (overlap f f').card *
        (p ^ (d * (overlap f f').card / 2) *
          (1 - p) ^ (((overlap f f').card : ℝ) * (Fintype.card W : ℝ) / 2)) = 1 := by
      rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hp0.le,
        ← Real.rpow_mul hq0.le, mul_mul_mul_comm, ← Real.rpow_add hp0, ← Real.rpow_add hq0]
      have e1 : -(d / 2) * ((overlap f f').card : ℝ) + d * (overlap f f').card / 2 = 0 := by
        ring
      have e2 : -((Fintype.card W : ℝ) / 2) * ((overlap f f').card : ℝ) +
          ((overlap f f').card : ℝ) * (Fintype.card W : ℝ) / 2 = 0 := by ring
      rw [e1, e2, Real.rpow_zero, Real.rpow_zero, mul_one]
    have h3 : (∑ G with IsInducedAt H G f ∧ IsInducedAt H G f', graphWeight p G) *
        (p ^ (d * (overlap f f').card / 2) *
          (1 - p) ^ (((overlap f f').card : ℝ) * (Fintype.card W : ℝ) / 2)) ≤
        (p ^ H.edgeSet.ncard * (1 - p) ^ Hᶜ.edgeSet.ncard) ^ 2 :=
      (mul_le_mul_of_nonneg_left (mul_le_mul hpa hqb (Real.rpow_nonneg hq0.le _)
        (pow_nonneg hp0.le _)) hJ0).trans hmain
    have hρ0 : 0 ≤ (p ^ (-(d / 2)) * (1 - p) ^ (-((Fintype.card W : ℝ) / 2))) ^
        (overlap f f').card :=
      pow_nonneg (mul_nonneg (Real.rpow_nonneg hp0.le _) (Real.rpow_nonneg hq0.le _)) _
    calc (∑ G with IsInducedAt H G f ∧ IsInducedAt H G f', graphWeight p G) -
          (p ^ H.edgeSet.ncard * (1 - p) ^ Hᶜ.edgeSet.ncard) ^ 2
        ≤ ∑ G with IsInducedAt H G f ∧ IsInducedAt H G f', graphWeight p G := by
          linarith [sq_nonneg (p ^ H.edgeSet.ncard * (1 - p) ^ Hᶜ.edgeSet.ncard)]
      _ = (∑ G with IsInducedAt H G f ∧ IsInducedAt H G f', graphWeight p G) *
            (p ^ (d * (overlap f f').card / 2) *
              (1 - p) ^ (((overlap f f').card : ℝ) * (Fintype.card W : ℝ) / 2)) *
            (p ^ (-(d / 2)) * (1 - p) ^ (-((Fintype.card W : ℝ) / 2))) ^ (overlap f f').card := by
          rw [mul_assoc, mul_comm (p ^ (d * (overlap f f').card / 2) * _), hρ, mul_one]
      _ ≤ (p ^ H.edgeSet.ncard * (1 - p) ^ Hᶜ.edgeSet.ncard) ^ 2 *
            (p ^ (-(d / 2)) * (1 - p) ^ (-((Fintype.card W : ℝ) / 2))) ^ (overlap f f').card :=
          mul_le_mul_of_nonneg_right h3 hρ0
  · simp only [h2, ↓reduceIte, mul_zero, sub_nonpos]
    have hk0 : (overlap f f').card.choose 2 = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have ha0 : (H.map f' ⊓ (H.map f ⊔ Hᶜ.map f)).edgeSet.ncard = 0 := by omega
    have hb0 : (Hᶜ.map f' ⊓ (H.map f ⊔ Hᶜ.map f)).edgeSet.ncard = 0 := by omega
    rw [ha0, hb0, pow_zero, pow_zero, mul_one, mul_one] at hmain
    exact hmain

omit [Fintype V] [DecidableEq V] in
/-- A function of the size of a set is at most the sum over its subsets with at least two
elements. -/
theorem tau_le_sum {ρ : ℝ} (hρ : 0 ≤ ρ) (K : Finset W) :
    (if 2 ≤ K.card then ρ ^ K.card else 0) ≤
      ∑ T : Finset W with 2 ≤ T.card, if T ⊆ K then ρ ^ T.card else 0 := by
  have hnn : ∀ T ∈ (univ.filter fun T : Finset W => 2 ≤ T.card),
      (0 : ℝ) ≤ if T ⊆ K then ρ ^ T.card else 0 := fun T _ => by
    split_ifs
    · exact pow_nonneg hρ _
    · exact le_rfl
  by_cases h : 2 ≤ K.card
  · simp only [h, ↓reduceIte]
    have h1 := Finset.single_le_sum hnn (Finset.mem_filter.mpr ⟨Finset.mem_univ K, h⟩)
    simpa using h1
  · simp only [h, ↓reduceIte]
    exact Finset.sum_nonneg hnn

/-- The number of maps `f'` that send a set `T` into the image of `f`, as a sum. -/
theorem sum_subset_overlap (ρ : ℝ) (f : W ↪ V) (T : Finset W) :
    ∑ f' : W ↪ V, (if T ⊆ overlap f f' then ρ ^ T.card else 0) =
      ρ ^ T.card * (((Fintype.card W).descFactorial T.card *
        (Fintype.card V - T.card).descFactorial (Fintype.card W - T.card) : ℕ) : ℝ) := by
  have h := card_embedding_mapsTo T (univ.map f)
  rw [Finset.card_map, Finset.card_univ] at h
  have hfil : (univ.filter fun f' : W ↪ V => T ⊆ overlap f f') =
      univ.filter fun f' : W ↪ V => ∀ x ∈ T, f' x ∈ (univ.map f : Finset V) :=
    Finset.filter_congr fun f' _ => by simp [Finset.subset_iff, overlap]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm, hfil, h]

omit [Fintype V] [DecidableEq V] [DecidableEq W] in
/-- A sum over the sets with at least two elements of a function of the size. -/
theorem sum_card_ge_two (F : ℕ → ℝ) :
    ∑ T : Finset W with 2 ≤ T.card, F T.card =
      ∑ j ∈ range (Fintype.card W + 1),
        ((Fintype.card W).choose j : ℝ) * (if 2 ≤ j then F j else 0) := by
  have h := Finset.sum_powerset_apply_card (fun j => if 2 ≤ j then F j else 0)
    (x := (univ : Finset W))
  rw [Finset.powerset_univ, Finset.card_univ] at h
  rw [Finset.sum_filter, h]
  exact Finset.sum_congr rfl fun j _ => nsmul_eq_mul _ _

/-- The fraction of the injective maps that send a given set of `j` elements into a given set
of `v` elements is at most `(v / n) ^ j`. -/
theorem count_le {v n : ℕ} (h : v ≤ n) {j : ℕ} (hj : j ≤ v) :
    ((v.descFactorial j * (n - j).descFactorial (v - j) : ℕ) : ℝ) * (n : ℝ) ^ j ≤
      (n.descFactorial v : ℝ) * (v : ℝ) ^ j := by
  have h1 := descFactorial_mul_pow_le h j
  have h2 := Nat.descFactorial_mul_descFactorial (n := n) hj
  have h3 : v.descFactorial j * (n - j).descFactorial (v - j) * n ^ j ≤
      n.descFactorial v * v ^ j := by
    calc v.descFactorial j * (n - j).descFactorial (v - j) * n ^ j
        = (n - j).descFactorial (v - j) * (v.descFactorial j * n ^ j) := by ring
      _ ≤ (n - j).descFactorial (v - j) * (v ^ j * n.descFactorial j) :=
          Nat.mul_le_mul_left _ h1
      _ = (n - j).descFactorial (v - j) * n.descFactorial j * v ^ j := by ring
      _ = n.descFactorial v * v ^ j := by rw [h2]
  exact_mod_cast h3

open Classical in
/-- **The second moment bound**, as a finite sum: the total weight of the graphs without an
induced copy of `H` is at most the exponential series of `g` from the second term on. -/
theorem prob_no_copy_le {p d : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (H : SimpleGraph W)
    (hH : AvgDegreeLE H d) (hvn : Fintype.card W ≤ Fintype.card V)
    (hn : 0 < Fintype.card V) :
    ∑ G with ∀ f : W ↪ V, ¬IsInducedAt H G f, graphWeight p G ≤
      ∑ j ∈ range (Fintype.card W + 1),
        if 2 ≤ j then
          existenceRatio (Fintype.card V) (Fintype.card W) d p ^ j / j.factorial
        else 0 := by
  have hq0 : 0 < 1 - p := sub_pos.mpr hp1
  have hN : Fintype.card (W ↪ V) = (Fintype.card V).descFactorial (Fintype.card W) :=
    Fintype.card_embedding_eq
  have hN0 : (0 : ℝ) < ((Fintype.card V).descFactorial (Fintype.card W) : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (mt Nat.descFactorial_eq_zero_iff_lt.mp (not_lt.mpr hvn))
  have hn0 : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast hn
  have habs := second_moment_abstract (graphWeight p)
    (fun G => graphWeight_nonneg hp0.le hp1.le G) (sum_graphWeight p)
    (fun (f : W ↪ V) (G : SimpleGraph V) => IsInducedAt H G f) _ (fun f => sum_isInducedAt p H f)
  rw [hN] at habs
  generalize hπ : p ^ H.edgeSet.ncard * (1 - p) ^ Hᶜ.edgeSet.ncard = π at habs
  have hπ0 : 0 < π := by
    rw [← hπ]
    exact mul_pos (pow_pos hp0 _) (pow_pos hq0 _)
  generalize hρ : p ^ (-(d / 2)) * (1 - p) ^ (-((Fintype.card W : ℝ) / 2)) = ρ
  have hρ0 : 0 ≤ ρ := by
    rw [← hρ]
    exact mul_nonneg (Real.rpow_nonneg hp0.le _) (Real.rpow_nonneg hq0.le _)
  have hg : existenceRatio (Fintype.card V) (Fintype.card W) d p =
      (Fintype.card W : ℝ) ^ 2 * ρ / (Fintype.card V : ℝ) := by
    rw [existenceRatio, ← hρ, mul_assoc]
  -- the sum of the covariances
  have hdouble : ∑ f : W ↪ V, ∑ f' : W ↪ V,
      ((∑ G with IsInducedAt H G f ∧ IsInducedAt H G f', graphWeight p G) - π ^ 2) ≤
      π ^ 2 * (((Fintype.card V).descFactorial (Fintype.card W) : ℝ) *
        ∑ j ∈ range (Fintype.card W + 1), ((Fintype.card W).choose j : ℝ) *
          (if 2 ≤ j then ρ ^ j * (((Fintype.card W).descFactorial j *
            (Fintype.card V - j).descFactorial (Fintype.card W - j) : ℕ) : ℝ) else 0)) := by
    calc ∑ f : W ↪ V, ∑ f' : W ↪ V,
          ((∑ G with IsInducedAt H G f ∧ IsInducedAt H G f', graphWeight p G) - π ^ 2)
        ≤ ∑ f : W ↪ V, ∑ f' : W ↪ V, π ^ 2 *
            (if 2 ≤ (overlap f f').card then ρ ^ (overlap f f').card else 0) := by
          refine Finset.sum_le_sum fun f _ => Finset.sum_le_sum fun f' _ => ?_
          have h := cov_le hp0 hp1 H hH f f'
          rwa [hπ, hρ] at h
      _ ≤ ∑ f : W ↪ V, ∑ f' : W ↪ V, π ^ 2 *
            ∑ T : Finset W with 2 ≤ T.card, (if T ⊆ overlap f f' then ρ ^ T.card else 0) :=
          Finset.sum_le_sum fun f _ => Finset.sum_le_sum fun f' _ =>
            mul_le_mul_of_nonneg_left (tau_le_sum hρ0 _) (sq_nonneg π)
      _ = ∑ _f : W ↪ V, π ^ 2 * ∑ T : Finset W with 2 ≤ T.card,
            ρ ^ T.card * (((Fintype.card W).descFactorial T.card *
              (Fintype.card V - T.card).descFactorial (Fintype.card W - T.card) : ℕ) : ℝ) := by
          refine Finset.sum_congr rfl fun f _ => ?_
          rw [← Finset.mul_sum, Finset.sum_comm]
          congr 1
          exact Finset.sum_congr rfl fun T _ => sum_subset_overlap ρ f T
      _ = π ^ 2 * (((Fintype.card V).descFactorial (Fintype.card W) : ℝ) *
            ∑ j ∈ range (Fintype.card W + 1), ((Fintype.card W).choose j : ℝ) *
              (if 2 ≤ j then ρ ^ j * (((Fintype.card W).descFactorial j *
                (Fintype.card V - j).descFactorial (Fintype.card W - j) : ℕ) : ℝ) else 0)) := by
          rw [Finset.sum_const, Finset.card_univ, hN, nsmul_eq_mul,
            sum_card_ge_two (fun j => ρ ^ j * (((Fintype.card W).descFactorial j *
              (Fintype.card V - j).descFactorial (Fintype.card W - j) : ℕ) : ℝ))]
          ring
  -- the terms
  have hterm : ∀ j ∈ range (Fintype.card W + 1), ((Fintype.card W).choose j : ℝ) *
      (if 2 ≤ j then ρ ^ j * (((Fintype.card W).descFactorial j *
        (Fintype.card V - j).descFactorial (Fintype.card W - j) : ℕ) : ℝ) else 0) ≤
      ((Fintype.card V).descFactorial (Fintype.card W) : ℝ) *
        (if 2 ≤ j then
          existenceRatio (Fintype.card V) (Fintype.card W) d p ^ j / j.factorial else 0) := by
    intro j hj
    by_cases h2 : 2 ≤ j
    · simp only [h2, ↓reduceIte]
      have hjv : j ≤ Fintype.card W := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hc := count_le hvn hjv
      have hch := Nat.choose_le_pow_div (α := ℝ) j (Fintype.card W)
      have hfac : (0 : ℝ) < (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
      have hcnt : ((((Fintype.card W).descFactorial j *
          (Fintype.card V - j).descFactorial (Fintype.card W - j) : ℕ) : ℝ)) ≤
          ((Fintype.card V).descFactorial (Fintype.card W) : ℝ) * (Fintype.card W : ℝ) ^ j /
            (Fintype.card V : ℝ) ^ j := by
        rw [le_div_iff₀ (pow_pos hn0 j)]
        exact hc
      calc ((Fintype.card W).choose j : ℝ) * (ρ ^ j * (((Fintype.card W).descFactorial j *
            (Fintype.card V - j).descFactorial (Fintype.card W - j) : ℕ) : ℝ))
          ≤ ((Fintype.card W : ℝ) ^ j / j.factorial) *
              (ρ ^ j * (((Fintype.card V).descFactorial (Fintype.card W) : ℝ) *
                (Fintype.card W : ℝ) ^ j / (Fintype.card V : ℝ) ^ j)) :=
            mul_le_mul hch (mul_le_mul_of_nonneg_left hcnt (pow_nonneg hρ0 j))
              (mul_nonneg (pow_nonneg hρ0 j) (Nat.cast_nonneg _))
              (div_nonneg (pow_nonneg (Nat.cast_nonneg _) j) hfac.le)
        _ = ((Fintype.card V).descFactorial (Fintype.card W) : ℝ) *
              (existenceRatio (Fintype.card V) (Fintype.card W) d p ^ j / j.factorial) := by
            rw [hg, div_pow, mul_pow, ← pow_mul]
            field_simp
            ring
    · simp only [h2, ↓reduceIte, mul_zero, le_refl]
  have hS := (Finset.sum_le_sum hterm).trans_eq (Finset.mul_sum _ _ _).symm
  have hfin := habs.trans (hdouble.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hS hN0.le) (sq_nonneg π)))
  refine le_of_mul_le_mul_right (hfin.trans_eq ?_)
    (pow_pos (mul_pos hN0 hπ0) 2)
  ring

end Lemmata.AverageCaseSTAB
