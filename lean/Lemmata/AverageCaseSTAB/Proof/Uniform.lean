module

public import Lemmata.AverageCaseSTAB.Proof.Families
public import Lemmata.AverageCaseSTAB.Proof.GraphCount
public import Lemmata.AverageCaseSTAB.Proof.UniformRank
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-!
# The uniform model for a random family of graphs

Every graph with vertices in an `n`-element set is put into the family with probability `p`,
independently. For a set `a` of at least `k = ⌈n/4⌉` vertices at least nine tenths of the
`2 ^ C(|a|, 2)` graphs on `a` have stability number at most `s`, so the family contains none of
them with probability at most `exp (-(9/10) p 2 ^ C(k, 2)) ≤ exp (-(9/10) 2 ^ n)`. By the union
bound over the sets `a` that contain a fixed set `F` of `k` vertices, with probability at least
`1 - 2 ^ (-2 ^ n)` the family has a good graph on each of them, and then the bound for families
with good graphs on all sets containing `F` applies.
-/

namespace Lemmata.AverageCaseSTAB

open Finset Lemmata.ExtendedFormulations

variable {V : Type*} [Fintype V] [DecidableEq V]

open Classical in
/-- The good graphs on a set of vertices: those with stability number at most `s`. -/
noncomputable def goodGraphs (a : Finset V) (s : ℕ) : Finset (VertexGraph V) :=
  (univ.filter fun G : SimpleGraph a => G.indepNum ≤ s).map ⟨Sigma.mk a, sigma_mk_injective⟩

omit [Fintype V] in
open Classical in
theorem card_goodGraphs (a : Finset V) (s : ℕ) :
    (goodGraphs a s).card = (univ.filter fun G : SimpleGraph a => G.indepNum ≤ s).card :=
  Finset.card_map _

omit [Fintype V] in
theorem mem_goodGraphs {a : Finset V} {s : ℕ} {G : VertexGraph V} :
    G ∈ goodGraphs a s ↔ G.1 = a ∧ G.2.indepNum ≤ s := by
  classical
  constructor
  · intro h
    obtain ⟨H, hH, rfl⟩ := Finset.mem_map.mp h
    exact ⟨rfl, (Finset.mem_filter.mp hH).2⟩
  · rintro ⟨rfl, h⟩
    exact Finset.mem_map.mpr ⟨G.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩

omit [Fintype V] [DecidableEq V] in
/-- `(1 - p) ^ m ≤ exp (-p m)`. -/
theorem one_sub_pow_le_exp {p : ℝ} (hp1 : p ≤ 1) (m : ℕ) :
    (1 - p) ^ m ≤ Real.exp (-(p * m)) := by
  have h := Real.add_one_le_exp (-p)
  calc (1 - p) ^ m ≤ Real.exp (-p) ^ m := pow_le_pow_left₀ (by linarith) (by linarith) m
    _ = Real.exp (-(p * m)) := by
        rw [← Real.exp_nat_mul]
        congr 1
        ring

omit [Fintype V] [DecidableEq V] in
/-- `2 ^ n exp (-(9/10) 2 ^ n) ≤ 2 ^ (-2 ^ n)` for `n ≥ 6`. -/
theorem union_numeric {n : ℕ} (hn : 6 ≤ n) :
    (2 : ℝ) ^ n * Real.exp (-(9 / 10 * 2 ^ n)) ≤ 1 / 2 ^ 2 ^ n := by
  have hN : (64 : ℝ) ≤ 2 ^ n := by
    have h : (2 : ℝ) ^ 6 ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn
    norm_num at h
    exact h
  have h2 : (2 : ℝ) ^ 2 ^ n = Real.exp (Real.log 2 * 2 ^ n) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]
    push_cast
    rfl
  rw [h2, le_div_iff₀ (Real.exp_pos _), mul_assoc, ← Real.exp_add]
  have hlog := Real.log_two_lt_d9
  have h3 : -(9 / 10 * (2 : ℝ) ^ n) + Real.log 2 * 2 ^ n ≤ -((2 : ℝ) ^ n / 5) := by
    nlinarith
  have h4 := Real.exp_le_exp.mpr h3
  have h5 : (2 : ℝ) ^ n * Real.exp (-((2 : ℝ) ^ n / 5)) ≤ 1 := by
    have h6 := Real.quadratic_le_exp_of_nonneg (x := (2 : ℝ) ^ n / 5) (by positivity)
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    nlinarith
  calc (2 : ℝ) ^ n * Real.exp (-(9 / 10 * 2 ^ n) + Real.log 2 * 2 ^ n)
      ≤ (2 : ℝ) ^ n * Real.exp (-((2 : ℝ) ^ n / 5)) :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
    _ ≤ 1 := h5

namespace Proof

/-- **The uniform model for a random family.** Let `n ≥ 6`, `k = ⌈n/4⌉`, `4 n² ≤ 2 ^ s` and
`2 ^ n ≤ p 2 ^ C(k, 2)`. For the random family of graphs with vertices in an `n`-element set,
with probability at least `1 - 2 ^ (-2 ^ n)` every problem of the uniform model with relative
error `ρ` has formulation complexity at least `2 ^ ((n - k) / (8 (1 + ρ) s)) - 1`. -/
theorem uniform_model (p : unitInterval) (ρ : ℝ) (s : ℕ) (hρ : 0 ≤ ρ)
    (hn : 6 ≤ Fintype.card V) (hs : 4 * Fintype.card V ^ 2 ≤ 2 ^ s)
    (hp : (2 : ℝ) ^ Fintype.card V ≤ (p : ℝ) * 2 ^ ((Fintype.card V + 3) / 4).choose 2) :
    (ProbabilityTheory.setBernoulli (Set.univ : Set (VertexGraph V)) p).real
        {𝒢 | ∃ f, IsUniformObjective 𝒢 f ∧ fcUniform 𝒢 f ρ <
          (⌈(2 : ℝ) ^ (((Fintype.card V : ℝ) - ((Fintype.card V + 3) / 4 : ℕ)) /
            (8 * ((1 + ρ) * s))) - 1⌉₊ : ℕ∞)} ≤
      1 / 2 ^ 2 ^ Fintype.card V := by
  classical
  have hp0 : 0 ≤ (p : ℝ) := p.2.1
  have hp1 : (p : ℝ) ≤ 1 := p.2.2
  obtain ⟨F, -, hF⟩ := Finset.exists_subset_card_eq (s := (univ : Finset V))
    (n := (Fintype.card V + 3) / 4) (by
      rw [Finset.card_univ]
      omega)
  have hs1 : 1 ≤ s := by
    by_contra h0
    have hs0 : s = 0 := by omega
    rw [hs0] at hs
    nlinarith
  -- without a bad set the bound holds
  have hsub : {𝒢 : Set (VertexGraph V) | ∃ f, IsUniformObjective 𝒢 f ∧ fcUniform 𝒢 f ρ <
      (⌈(2 : ℝ) ^ (((Fintype.card V : ℝ) - ((Fintype.card V + 3) / 4 : ℕ)) /
        (8 * ((1 + ρ) * s))) - 1⌉₊ : ℕ∞)} ⊆
      ⋃ a ∈ (univ.filter fun a : Finset V => F ⊆ a),
        {𝒢 : Set (VertexGraph V) | Disjoint 𝒢 (↑(goodGraphs a s) : Set (VertexGraph V))} := by
    intro 𝒢 h𝒢
    by_contra hnot
    simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
      not_exists] at hnot
    obtain ⟨f, hf, hfc⟩ := h𝒢
    have hgood : ∀ a : Finset V, F ⊆ a → ∃ G ∈ 𝒢, G.1 = a ∧ G.2.indepNum ≤ s := by
      intro a ha
      obtain ⟨G, hG𝒢, hGgood⟩ := Set.not_disjoint_iff.mp (hnot a ha)
      exact ⟨G, hG𝒢, mem_goodGraphs.mp (Finset.mem_coe.mp hGgood)⟩
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_lt hfc)
    rw [← hm] at hfc
    have hmB := Nat.lt_ceil.mp (by exact_mod_cast hfc : m < ⌈(2 : ℝ) ^
      (((Fintype.card V : ℝ) - ((Fintype.card V + 3) / 4 : ℕ)) / (8 * ((1 + ρ) * s))) - 1⌉₊)
    have h := uniform_rank 𝒢 f hf ρ hρ F s hs1 hgood m hm.symm.le
    rw [hF] at h
    linarith
  refine (MeasureTheory.measureReal_mono hsub (MeasureTheory.measure_ne_top _ _)).trans
    ((MeasureTheory.measureReal_biUnion_finset_le _ _).trans ?_)
  -- a set that contains `F` is bad with small probability
  have hterm : ∀ a ∈ (univ.filter fun a : Finset V => F ⊆ a),
      (ProbabilityTheory.setBernoulli (Set.univ : Set (VertexGraph V)) p).real
        {𝒢 : Set (VertexGraph V) | Disjoint 𝒢 (↑(goodGraphs a s) : Set (VertexGraph V))} ≤
      Real.exp (-(9 / 10 * 2 ^ Fintype.card V)) := by
    intro a ha
    have hFa : F ⊆ a := (Finset.mem_filter.mp ha).2
    refine (setBernoulli_real_le p _).trans ?_
    have hsum := sum_familyWeight_disjoint (p : ℝ) (goodGraphs a s)
    refine le_of_eq_of_le (Eq.trans (Finset.sum_congr (Finset.ext fun T => ?_) fun _ _ => rfl)
      hsum) ((one_sub_pow_le_exp hp1 _).trans (Real.exp_le_exp.mpr ?_))
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
        Finset.disjoint_coe]
    have hcard := card_indepNum_le_ge (α := a) (n := Fintype.card V) (s := s) (by omega) hs (by
      rw [Fintype.card_coe]
      exact Finset.card_le_univ a)
    rw [Fintype.card_coe] at hcard
    have hj : (Fintype.card V + 3) / 4 ≤ a.card := hF ▸ Finset.card_le_card hFa
    have h2 : (2 : ℝ) ^ ((Fintype.card V + 3) / 4).choose 2 ≤ 2 ^ a.card.choose 2 :=
      pow_le_pow_right₀ (by norm_num) (Nat.choose_le_choose 2 hj)
    have hcard' : 9 * (2 : ℝ) ^ a.card.choose 2 ≤ 10 * ((goodGraphs a s).card : ℝ) := by
      rw [card_goodGraphs]
      exact_mod_cast hcard
    have h3 := mul_le_mul_of_nonneg_left hcard' hp0
    have h4 := mul_le_mul_of_nonneg_left h2 hp0
    linarith
  calc ∑ a ∈ (univ.filter fun a : Finset V => F ⊆ a),
        (ProbabilityTheory.setBernoulli (Set.univ : Set (VertexGraph V)) p).real
          {𝒢 : Set (VertexGraph V) | Disjoint 𝒢 (↑(goodGraphs a s) : Set (VertexGraph V))}
      ≤ ∑ _a ∈ (univ.filter fun a : Finset V => F ⊆ a),
          Real.exp (-(9 / 10 * 2 ^ Fintype.card V)) := Finset.sum_le_sum hterm
    _ = ((univ.filter fun a : Finset V => F ⊆ a).card : ℝ) *
          Real.exp (-(9 / 10 * 2 ^ Fintype.card V)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ Fintype.card V * Real.exp (-(9 / 10 * 2 ^ Fintype.card V)) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        have h := (Finset.card_filter_le (univ : Finset (Finset V)) fun a => F ⊆ a)
        rw [Finset.card_univ, Fintype.card_finset] at h
        exact_mod_cast h
    _ ≤ 1 / 2 ^ 2 ^ Fintype.card V := union_numeric hn

end Proof

end Lemmata.AverageCaseSTAB
