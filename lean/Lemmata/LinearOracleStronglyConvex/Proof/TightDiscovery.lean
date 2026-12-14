module

public import Lemmata.LinearOracleStronglyConvex.Proof.Simulation
public import Lemmata.LinearOracleStronglyConvex.Proof.Transfer
public import Lemmata.LinearOracleStronglyConvex.Proof.TightDefs
public import Mathlib.Tactic

/-! **Locating the smallest weight ranks, and methods with a scripted first phase.**

* `discovery_answer`: for the indicator of the positions whose rank exceeds `k`, the original
  answer has exactly one nonzero coordinate, the position of rank `k+1` (the water level is
  `k+2`).
* `foundMap`, `discQuery`, `discovery_spec`: asking these indicators one after the other finds the
  positions of the ranks `1, …, k` together with their ranks.
* `prefixStrategy`, `prefix_run`: a method that first asks scripted queries and then runs a method
  chosen from their answers; `transfer_run_at`: the transfer of `Transfer.lean` for one instance. -/

@[expose] public section
namespace Lemmata.LinearOracleStronglyConvex.Proof
open Lemmata.DistributionalLowerBounds.Proof

/-! ### One discovery query -/

/-- The original answer to the indicator of the positions of rank larger than `k` has exactly one
nonzero coordinate: the position of rank `k+1` (zero-based: `(π i).val = k`). -/
theorem discovery_answer {d : ℕ} (π : Equiv.Perm (Fin d)) {k : ℕ} (hk : k + 1 < d) (i : Fin d) :
    concreteLMO d π (fun i => if (π i).val < k then 0 else 1) i ≠ 0 ↔ (π i).val = k := by
  set p : Fin d → ℝ := fun i => if (π i).val < k then 0 else 1 with hp
  have hC := hardC_pos d
  have hrank : ∀ i, 0 ≤ permutedRank π i := fun i => by dsimp [permutedRank]; positivity
  let i₀ : Fin d := π.symm ⟨k, by omega⟩
  have hi₀ : (π i₀).val = k := by simp [i₀]
  have hpne : ∃ i, p i ≠ 0 := ⟨i₀, by simp [hp, hi₀]⟩
  have ht := waterInverse_inv_spec p (permutedRank π) hrank hpne
  -- the water level is `k+2`
  have hprof : waterProfile p (permutedRank π) ((k:ℝ) + 2) = 1 := by
    unfold waterProfile
    have hterm : ∀ i, max 0 (((k:ℝ) + 2) * p i ^ 2 - permutedRank π i)
        = if (π i).val = k then 1 else 0 := by
      intro i
      have hr : permutedRank π i = ((π i).val : ℝ) + 1 := by simp [permutedRank]
      rw [hr]
      by_cases h1 : (π i).val < k
      · have hpi : p i = 0 := by simp only [hp]; exact ite_eq_left h1
        have h2 : ¬ (π i).val = k := by omega
        rw [hpi, ite_eq_right h2]
        apply max_eq_left
        have : (0:ℝ) ≤ ((π i).val : ℝ) := by positivity
        nlinarith
      · have hpi : p i = 1 := by simp only [hp]; exact ite_eq_right h1
        rw [hpi]
        by_cases h2 : (π i).val = k
        · rw [ite_eq_left h2, h2]
          have e : ((k:ℝ) + 2) * (1:ℝ) ^ 2 - ((k:ℝ) + 1) = 1 := by ring
          rw [e]; norm_num
        · have h3 : k + 1 ≤ (π i).val := by omega
          rw [ite_eq_right h2]
          apply max_eq_left
          have : ((k:ℝ) + 1) ≤ ((π i).val : ℝ) := by exact_mod_cast h3
          nlinarith
    rw [Finset.sum_congr rfl fun i _ => hterm i]
    rw [show (∑ i, if (π i).val = k then (1:ℝ) else 0)
        = ∑ j : Fin d, if j.val = k then (1:ℝ) else 0 from
      Equiv.sum_comp π (fun j : Fin d => if j.val = k then (1:ℝ) else 0)]
    rw [Finset.sum_eq_single (⟨k, by omega⟩ : Fin d)]
    · simp
    · intro j _ hj
      have : ¬ j.val = k := fun h => hj (Fin.ext h)
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hτ : (waterInverse (permutedRank π) p)⁻¹ = (k:ℝ) + 2 :=
    (existsUnique_waterLevel p (permutedRank π) hrank hpne).unique ⟨ht.1, ht.2⟩
      ⟨by positivity, hprof⟩
  set lam := multiplierOfTau (hardC d) ((k:ℝ) + 2) with hlam
  have hl : 0 < lam := multiplierOfTau_pos hC (by positivity)
  have hwt : waterTau (hardC d) lam = (k:ℝ) + 2 := waterTau_multiplierOfTau hC (by positivity)
  have hu : concreteLMO d π p i = softCoordinate (p i) (permutedHardWeight d π i) lam := by
    change softCoordinate (p i) (permutedHardWeight d π i)
      (multiplierOfTau (hardC d) ((waterInverse (permutedRank π) p)⁻¹)) = _
    rw [hτ]
  rw [hu]
  have hw0 := hardWeight_nonneg d (π i)
  have hwsq := permutedHardWeight_sq_rank π i
  have hne : softCoordinate (p i) (permutedHardWeight d π i) lam ≠ 0 ↔
      permutedHardWeight d π i < |p i| / lam := by
    rw [← abs_pos, abs_softCoordinate]
    constructor
    · intro h
      by_contra hn
      rw [softAmount_eq_zero_of_inactive (le_of_not_gt hn)] at h
      exact lt_irrefl _ h
    · intro h; rw [softAmount_eq_of_active h]; linarith
  rw [hne]
  constructor
  · intro hact
    have h1 := active_contribution_eq_water_level (p := p i) hC.ne' hl.ne' hwsq
    have hpos : 0 < ((1/2:ℝ) * ((|p i| / lam) ^ 2 - permutedHardWeight d π i ^ 2)) / hardC d ^ 2 := by
      have hw0' : 0 ≤ permutedHardWeight d π i := hw0
      have : permutedHardWeight d π i ^ 2 < (|p i| / lam) ^ 2 :=
        pow_lt_pow_left₀ hact hw0' two_ne_zero
      have hC2 : 0 < hardC d ^ 2 := by positivity
      apply div_pos _ hC2
      linarith
    rw [h1, hwt] at hpos
    have hr : permutedRank π i = ((π i).val : ℝ) + 1 := by simp [permutedRank]
    rw [hr] at hpos
    by_cases h1 : (π i).val < k
    · have hpi : p i = 0 := by simp only [hp]; exact ite_eq_left h1
      rw [hpi] at hpos
      have : (0:ℝ) ≤ ((π i).val : ℝ) := by positivity
      nlinarith
    · have hpi : p i = 1 := by simp only [hp]; exact ite_eq_right h1
      rw [hpi] at hpos
      have h2 : ((π i).val : ℝ) + 1 < (k:ℝ) + 2 := by nlinarith
      have h3 : (π i).val + 1 < k + 2 := by exact_mod_cast h2
      omega
  · intro hik
    by_contra hn
    have h := inactive_water_level_le_rank hC hl hwsq (le_of_not_gt hn) hw0
    rw [hwt] at h
    have hr : permutedRank π i = ((π i).val : ℝ) + 1 := by simp [permutedRank]
    have h1 : ¬ (π i).val < k := by omega
    have hpi : p i = 1 := by simp only [hp]; exact ite_eq_right h1
    rw [hr, hpi, hik] at h
    nlinarith

/-! ### The positions found by a list of answers -/

lemma foundState_fst {d : ℕ} (l : List (PairedAnswer d)) :
    (l.foldl foundStep ((0, fun _ => none) : ℕ × (Fin d → Option ℕ))).1 = l.length := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l a ih => simp [List.foldl_append, foundStep, ih]

lemma foundMap_append_of_ne {d : ℕ} (l : List (PairedAnswer d)) (a : PairedAnswer d) {i : Fin d}
    (h : a.2.2 i ≠ 0) : foundMap (l ++ [a]) i = some l.length := by
  simp only [foundMap, List.foldl_append, List.foldl_cons, List.foldl_nil, foundStep, h, ite_false]
  rw [foundState_fst]

lemma foundMap_append_of_eq {d : ℕ} (l : List (PairedAnswer d)) (a : PairedAnswer d) {i : Fin d}
    (h : a.2.2 i = 0) : foundMap (l ++ [a]) i = foundMap l i := by
  simp only [foundMap, List.foldl_append, List.foldl_cons, List.foldl_nil, foundStep, h, ite_true]

@[simp] lemma scripted_length {Q A : Type} (pq : List A → Q) (O : Q → A) (k : ℕ) :
    (scripted pq O k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [scripted, ih]

/-- **Discovery.** After `k` indicator queries (`k + 1 < d`... at every step), the positions of
the ranks `1, …, k` are known together with their ranks. -/
theorem discovery_spec {d : ℕ} (rho : ℝ) (π : Equiv.Perm (Fin d)) (k : ℕ) (hk : k < d) (i : Fin d) :
    foundMap (scripted discQuery (concreteOracle d rho π) k) i
      = if (π i).val < k then some (π i).val else none := by
  induction k generalizing i with
  | zero => simp [scripted, foundMap]
  | succ k ih =>
    have ih' := fun j => ih (by omega) j
    set l := scripted discQuery (concreteOracle d rho π) k with hl
    have hq : (discQuery l).2 = fun i => if (π i).val < k then (0:ℝ) else 1 := by
      funext j
      simp only [discQuery]
      rw [ih' j]
      by_cases h : (π j).val < k <;> simp [h]
    have hans : ∀ j, (concreteOracle d rho π (discQuery l)).2.2 j ≠ 0 ↔ (π j).val = k := by
      intro j
      have : (concreteOracle d rho π (discQuery l)).2.2 = concreteLMO d π (discQuery l).2 := rfl
      rw [this, hq]
      exact discovery_answer π (by omega) j
    change foundMap (l ++ [concreteOracle d rho π (discQuery l)]) i = _
    by_cases hik : (π i).val = k
    · rw [foundMap_append_of_ne l _ ((hans i).2 hik), scripted_length]
      simp [hik]
    · have h0 : (concreteOracle d rho π (discQuery l)).2.2 i = 0 := by
        by_contra hne; exact hik ((hans i).1 hne)
      rw [foundMap_append_of_eq l _ h0, ih' i]
      by_cases h : (π i).val < k
      · simp [h, show (π i).val < k + 1 by omega]
      · simp [h, show ¬ (π i).val < k + 1 by omega]

/-! ### Methods with a scripted first phase -/

section Prefix
variable {Q A Out Ω : Type}

lemma prefix_transcript_le (pre : ℕ) (pq : List A → Q)
    (S₂ : List A → DeterministicAdaptiveStrategy Q A Out) (O : Ω → Q → A) (ω : Ω) (k : ℕ)
    (hk : k ≤ pre) :
    (prefixStrategy pre pq S₂).transcript O ω k = scripted pq (O ω) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [DeterministicAdaptiveStrategy.transcript_succ, ih (by omega)]
    simp only [prefixStrategy, show k < pre by omega, ite_true, scripted]

lemma prefix_transcript_add (pre : ℕ) (pq : List A → Q)
    (S₂ : List A → DeterministicAdaptiveStrategy Q A Out) (O : Ω → Q → A) (ω : Ω) (j : ℕ) :
    (prefixStrategy pre pq S₂).transcript O ω (pre + j) =
      scripted pq (O ω) pre ++ (S₂ (scripted pq (O ω) pre)).transcript O ω j := by
  induction j with
  | zero => simp [prefix_transcript_le pre pq S₂ O ω pre le_rfl]
  | succ j ih =>
    rw [← Nat.add_assoc, DeterministicAdaptiveStrategy.transcript_succ, ih,
      DeterministicAdaptiveStrategy.transcript_succ, ← List.append_assoc]
    congr 2
    have htake : (scripted pq (O ω) pre ++ (S₂ (scripted pq (O ω) pre)).transcript O ω j).take pre
        = scripted pq (O ω) pre := by
      rw [List.take_left' (scripted_length pq (O ω) pre)]
    have hdrop : (scripted pq (O ω) pre ++ (S₂ (scripted pq (O ω) pre)).transcript O ω j).drop pre
        = (S₂ (scripted pq (O ω) pre)).transcript O ω j := by
      rw [List.drop_left' (scripted_length pq (O ω) pre)]
    simp only [prefixStrategy, show ¬ (pre + j < pre) by omega, ite_false, htake, hdrop,
      Nat.add_sub_cancel_left]

/-- The run of a method with a scripted first phase. -/
theorem prefix_run (pre : ℕ) (pq : List A → Q)
    (S₂ : List A → DeterministicAdaptiveStrategy Q A Out) (O : Ω → Q → A) (ω : Ω) (T : ℕ) :
    (prefixStrategy pre pq S₂).run O ω (pre + T) = (S₂ (scripted pq (O ω) pre)).run O ω T := by
  simp only [DeterministicAdaptiveStrategy.run]
  rw [prefix_transcript_add]
  simp only [prefixStrategy]
  rw [List.take_left' (scripted_length pq (O ω) pre), List.drop_left' (scripted_length pq (O ω) pre)]

end Prefix

section TransferAt
variable {Q A Q' A' Out Out' Ω : Type}

/-- `transfer_run` for one instance: the factorization is only needed at that instance. -/
theorem transfer_run_at (S : DeterministicAdaptiveStrategy Q A Out) (qmap : Q → Q')
    (tr : Q → A' → A) (omap : Out → Out') (O : Ω → Q → A) (O' : Ω → Q' → A') (ω : Ω)
    (hO : ∀ q, O ω q = tr q (O' ω (qmap q))) (T : ℕ) :
    (transferStrategy S qmap tr omap).run O' ω T = omap (S.run O ω T) := by
  have key : ∀ t, rebuild S tr ((transferStrategy S qmap tr omap).transcript O' ω t)
      = S.transcript O ω t := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [DeterministicAdaptiveStrategy.transcript_succ, rebuild_append, ih,
        DeterministicAdaptiveStrategy.transcript_succ, DeterministicAdaptiveStrategy.transcript_length,
        transferStrategy_nextQuery, ih, hO]
  simp only [DeterministicAdaptiveStrategy.run]
  rw [transferStrategy_output, key T]

end TransferAt

end Lemmata.LinearOracleStronglyConvex.Proof
