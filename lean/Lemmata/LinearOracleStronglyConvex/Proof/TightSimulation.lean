module

public import Lemmata.LinearOracleStronglyConvex.Proof.TightGeometry
public import Lemmata.LinearOracleStronglyConvex.Proof.TightWeights
public import Lemmata.LinearOracleStronglyConvex.Proof.Simulation
public import Mathlib.Tactic

/-! **Simulation of the linear minimization over the lifted body with raised ranks and a weighted
`z`-coordinate.** Once the positions `F` of the raised ranks are known, the minimizer of a linear
function over the hidden summand is determined by one original answer, for the direction that is
set to zero on `F`: at every level that is at least `ν₀` times the original one, the soft-threshold
point with the proxy weights agrees with the one for the true weights (`proxy_agreeZ`), an
admissible level exists (`exists_goodLevelZ`), and uniqueness on the strongly convex body
identifies every exact selection (`liftedZ_lmo_eq`). -/

@[expose] public section
open scoped InnerProductSpace Pointwise
namespace Lemmata.LinearOracleStronglyConvex.Proof
open Lemmata.DistributionalLowerBounds.Proof

/-- Weights of the weighted hidden summand on `(x,t,z)`: `(a wᵢ ; b ; c)`. -/
noncomputable def hidWeightsZ {d : ℕ} (w : Fin d → ℝ) (a b c : ℝ) : Fin d ⊕ Fin 2 → ℝ :=
  Sum.elim (fun i => a * w i) ![b, c]

lemma mem_hiddenZ_iff_wEnergy {d : ℕ} {w : Fin d → ℝ} {a b c C : ℝ} (y : Lifted d) :
    y ∈ hiddenSummandZ w a b c C ↔
      wEnergy (hidWeightsZ w a b c) (fun j => y j) ≤ a ^ 2 * C ^ 2 := by
  rw [wEnergy_lifted]
  simp only [hiddenSummandZ, Set.mem_ofPred_eq, norm_sq_lifted, hidWeightsZ, Sum.elim_inl,
    Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one]
  have e1 : ∑ i, ((1/2:ℝ) * hor y i ^ 2 + a * w i * |hor y i|)
      = (1/2:ℝ) * ∑ i, hor y i ^ 2 + a * ∑ i, w i * |hor y i| := by
    rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun i _ => by ring
  rw [e1]; constructor <;> intro h <;> linarith

lemma hidWeightsZ_nonneg {d : ℕ} {w : Fin d → ℝ} {a b c : ℝ} (hw : ∀ i, 0 ≤ w i) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hc : 0 ≤ c) : ∀ j, 0 ≤ hidWeightsZ w a b c j := by
  intro j; rcases j with i | k
  · exact mul_nonneg ha (hw i)
  · fin_cases k <;> simp [hidWeightsZ, hb, hc]

lemma zeroOn_of_mem {d : ℕ} {F : List (Fin d)} {p : Fin d → ℝ} {i : Fin d} (h : i ∈ F) :
    zeroOn F p i = 0 := by simp [zeroOn, h]

lemma zeroOn_of_not_mem {d : ℕ} {F : List (Fin d)} {p : Fin d → ℝ} {i : Fin d} (h : i ∉ F) :
    zeroOn F p i = p i := by simp [zeroOn, h]

/-- Proxy and true weights give the same soft point at admissible levels. -/
theorem proxy_agreeZ {d m : ℕ} (π : Equiv.Perm (Fin d)) {a b c : ℝ} (ha : 0 < a)
    (F : List (Fin d)) (hF : ∀ i, i ∈ F ↔ (π i).val + 1 < m)
    (P : Lifted d) {ℓ : ℝ} (_hℓ : 0 < ℓ)
    (hlev : (∃ i, zeroOn F (fun i => hor P i) i ≠ 0) →
      truncNorm d m * recMult (hardC d) (zeroOn F fun i => hor P i)
        (concreteLMO d π (zeroOn F fun i => hor P i)) / a ≤ ℓ) :
    let u := concreteLMO d π (zeroOn F fun i => hor P i)
    let ĉ := proxyWeightsZ (hardC d) (truncNorm d m) (raisedWeight d m) a b c F P u
    let cπ := hidWeightsZ (truncWeight d m π) a b c
    (∀ j, softCoordinate (P j) (ĉ j) ℓ = softCoordinate (P j) (cπ j) ℓ) ∧
      (∀ j, ĉ j ≠ cπ j → softCoordinate (P j) (cπ j) ℓ = 0) ∧ (∀ j, 0 ≤ ĉ j ∨ ĉ j = cπ j) := by
  intro u ĉ cπ
  set p : Fin d → ℝ := zeroOn F fun i => hor P i with hpdef
  set ν := truncNorm d m with hνdef
  have hν : 0 < ν := truncNorm_pos d m
  have hw0 : ∀ i, 0 ≤ permutedHardWeight d π i := fun i => hardWeight_nonneg d (π i)
  have hinl : ∀ i, (ĉ (Sum.inl i) = cπ (Sum.inl i)) ∨
      (softCoordinate (P (Sum.inl i)) (ĉ (Sum.inl i)) ℓ = 0 ∧
        softCoordinate (P (Sum.inl i)) (cπ (Sum.inl i)) ℓ = 0 ∧ 0 ≤ ĉ (Sum.inl i)) := by
    intro i
    by_cases hiF : i ∈ F
    · left
      have hrk : (π i).val + 1 ≤ m := by have := (hF i).1 hiF; omega
      simp only [ĉ, cπ, proxyWeightsZ, hidWeightsZ, Sum.elim_inl, ite_eq_left hiF]
      rw [truncWeight_of_known hrk]
    · have hrk : m ≤ (π i).val + 1 := by
        have := (hF i).not.1 hiF; omega
      have hcπ : cπ (Sum.inl i) = a * (permutedHardWeight d π i / ν) := by
        simp only [cπ, hidWeightsZ, Sum.elim_inl]; rw [truncWeight_of_unknown hrk]
      have hĉ : ĉ (Sum.inl i) = a / ν * recWeight (hardC d) p u i := by
        simp only [ĉ, proxyWeightsZ, Sum.elim_inl, ite_eq_right hiF]
        rfl
      have hP : P (Sum.inl i) = p i := by
        simp only [hpdef]; rw [zeroOn_of_not_mem hiF]; rfl
      by_cases hp : ∃ i, p i ≠ 0
      · obtain ⟨lam, hl, -, -, hmult, hact, hinact⟩ := original_answer_facts π p hp
        by_cases hui : u i ≠ 0
        · left
          rw [hĉ, hcπ, ← hact i hui]; ring
        · right
          have hu0 : u i = 0 := not_not.1 hui
          obtain ⟨-, hle⟩ := hinact i hu0
          have hrw' : recWeight (hardC d) p u i = |p i| / lam := by
            have : recWeight (hardC d) p u i = |p i| / recMult (hardC d) p u := by
              simp [recWeight, hu0]
            rw [this, hmult]
          have hℓ' : ν * lam / a ≤ ℓ := by rw [← hmult]; exact hlev hp
          have hpl : |p i| / ℓ ≤ a / ν * (|p i| / lam) := by
            have h1 : |p i| / ℓ ≤ |p i| / (ν * lam / a) :=
              div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hℓ'
            have h2 : |p i| / (ν * lam / a) = a / ν * (|p i| / lam) := by field_simp
            linarith
          refine ⟨?_, ?_, ?_⟩
          · apply softCoordinate_eq_zero_of_le
            rw [hP, hĉ, hrw']; exact hpl
          · apply softCoordinate_eq_zero_of_le
            rw [hP, hcπ]
            calc |p i| / ℓ ≤ a / ν * (|p i| / lam) := hpl
              _ ≤ a / ν * permutedHardWeight d π i :=
                mul_le_mul_of_nonneg_left hle (by positivity)
              _ = a * (permutedHardWeight d π i / ν) := by ring
          · rw [hĉ, hrw']; positivity
      · right
        have hp0 : p = 0 := by push Not at hp; funext i; exact hp i
        have hu0 : u = 0 := by
          simp only [u]; rw [show (zeroOn F fun i => hor P i) = p from rfl, hp0]
          exact concreteLMO_zero d π
        have hPi : P (Sum.inl i) = 0 := by rw [hP, hp0]; rfl
        have hĉ0 : ĉ (Sum.inl i) = 0 := by
          rw [hĉ]
          have : recWeight (hardC d) p u i = 0 := by
            simp only [recWeight]; rw [hp0, hu0]; simp
          rw [this, mul_zero]
        refine ⟨?_, ?_, by rw [hĉ0]⟩
        · apply softCoordinate_eq_zero_of_le; rw [hPi, hĉ0]; simp
        · apply softCoordinate_eq_zero_of_le; rw [hPi, hcπ]
          simp only [abs_zero, zero_div]
          exact mul_nonneg ha.le (div_nonneg (hw0 i) hν.le)
  have hinr : ∀ k, ĉ (Sum.inr k) = cπ (Sum.inr k) := by
    intro k; simp [ĉ, cπ, proxyWeightsZ, hidWeightsZ]
  refine ⟨fun j => ?_, fun j hj => ?_, fun j => ?_⟩
  · rcases j with i | k
    · rcases hinl i with h | ⟨h1, h2, -⟩
      · rw [h]
      · rw [h1, h2]
    · rw [hinr k]
  · rcases j with i | k
    · rcases hinl i with h | ⟨-, h2, -⟩
      · exact absurd h hj
      · exact h2
    · exact absurd (hinr k) hj
  · rcases j with i | k
    · rcases hinl i with h | ⟨-, -, h3⟩
      · exact Or.inr h
      · exact Or.inl h3
    · exact Or.inr (hinr k)

/-- Some coordinate of a nonzero lifted vector is nonzero. -/
lemma exists_coord_ne_zero {d : ℕ} {P : Lifted d} (hP : P ≠ 0) : ∃ j, P j ≠ 0 := by
  by_contra h
  push Not at h
  exact hP (by ext j; exact h j)

set_option maxHeartbeats 1000000 in
/-- An admissible level exists (intermediate value theorem). -/
theorem exists_goodLevelZ {d m : ℕ} (π : Equiv.Perm (Fin d)) {a b c : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (F : List (Fin d)) (hF : ∀ i, i ∈ F ↔ (π i).val + 1 < m)
    (P : Lifted d) (hP : P ≠ 0) :
    ∃ ℓ, GoodLevelZ (hardC d) (truncNorm d m) (raisedWeight d m) a b c F P
      (concreteLMO d π (zeroOn F fun i => hor P i)) ℓ := by
  set C := hardC d with hCdef
  have hC : 0 < C := hardC_pos d
  set ν := truncNorm d m with hνdef
  have hν : 0 < ν := truncNorm_pos d m
  set p : Fin d → ℝ := zeroOn F fun i => hor P i with hpdef
  set u := concreteLMO d π p with hudef
  set ĉ := proxyWeightsZ C ν (raisedWeight d m) a b c F P u with hĉdef
  set cπ := hidWeightsZ (truncWeight d m π) a b c with hcπdef
  have hw0 : ∀ i, 0 ≤ permutedHardWeight d π i := fun i => hardWeight_nonneg d (π i)
  have hcπ0 : ∀ j, 0 ≤ cπ j := hidWeightsZ_nonneg (truncWeight_nonneg d m π) ha.le hb hc
  set β := a ^ 2 * (C / ν) ^ 2 with hβ
  have hβpos : 0 < β := by positivity
  set E : ℝ → ℝ := fun ℓ => wEnergy ĉ (fun j => softCoordinate (P j) (ĉ j) ℓ) with hEdef
  -- the lower end `ℓ₀`
  obtain ⟨ℓ₀, hℓ₀, hlev₀, hE₀⟩ : ∃ ℓ₀, 0 < ℓ₀ ∧ ((∃ i, p i ≠ 0) → ν * recMult C p u / a ≤ ℓ₀) ∧
      β ≤ E ℓ₀ := by
    by_cases hp : ∃ i, p i ≠ 0
    · obtain ⟨lam, hl, hu0, hbd0, hmult, -, -⟩ := original_answer_facts π p hp
      have hu : ∀ i, u i = softCoordinate (p i) (permutedHardWeight d π i) lam := hu0
      have hbd : coordinateEnergy (permutedHardWeight d π) u = C ^ 2 := hbd0
      have haν : 0 < a / ν := by positivity
      have hℓeq : ν * lam / a = lam / (a / ν) := by field_simp
      refine ⟨ν * lam / a, by positivity, fun _ => by rw [hmult], ?_⟩
      obtain ⟨hsame, hzero, -⟩ := proxy_agreeZ π ha F hF P (b := b) (c := c)
        (ℓ := ν * lam / a) (by positivity) (fun _ => by rw [hmult])
      have hE : E (ν * lam / a) = wEnergy cπ (fun j => softCoordinate (P j) (cπ j) (ν * lam / a)) := by
        simp only [hEdef]
        rw [show (fun j => softCoordinate (P j) (ĉ j) (ν * lam / a)) =
            (fun j => softCoordinate (P j) (cπ j) (ν * lam / a)) from funext hsame]
        exact wEnergy_congr_weights fun j hj => hzero j hj
      rw [hE]; unfold wEnergy; rw [Fintype.sum_sum_type, Fin.sum_univ_two]
      -- each horizontal term dominates the scaled original term
      have hterm : ∀ i, (a / ν) ^ 2 * ((1/2:ℝ) * u i ^ 2 + permutedHardWeight d π i * |u i|) ≤
          (1/2:ℝ) * softCoordinate (P (Sum.inl i)) (cπ (Sum.inl i)) (ν * lam / a) ^ 2
            + cπ (Sum.inl i) * |softCoordinate (P (Sum.inl i)) (cπ (Sum.inl i)) (ν * lam / a)| := by
        intro i
        by_cases hiF : i ∈ F
        · have hpi : p i = 0 := zeroOn_of_mem hiF
          have hui : u i = 0 := by
            rw [hu i, hpi]
            apply softCoordinate_eq_zero_of_le
            simp only [abs_zero, zero_div]; exact hw0 i
          rw [hui]
          simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, abs_zero,
            add_zero]
          exact soft_energy_nonneg (hcπ0 _)
        · have hrk : m ≤ (π i).val + 1 := by
            have := (hF i).not.1 hiF; omega
          have hcπi : cπ (Sum.inl i) = a / ν * permutedHardWeight d π i := by
            simp only [hcπdef, hidWeightsZ, Sum.elim_inl]; rw [truncWeight_of_unknown hrk]; ring
          have hPi : P (Sum.inl i) = p i := by
            simp only [hpdef]; rw [zeroOn_of_not_mem hiF]; rfl
          have hs : softCoordinate (P (Sum.inl i)) (cπ (Sum.inl i)) (ν * lam / a) = a / ν * u i := by
            rw [hcπi, hPi, hℓeq, softCoordinate_scale haν hl, hu i]
          rw [hs, hcπi, abs_mul, abs_of_pos haν]
          apply le_of_eq; ring
      have hhor : β ≤ ∑ i, ((1/2:ℝ) * softCoordinate (P (Sum.inl i)) (cπ (Sum.inl i)) (ν * lam / a) ^ 2
            + cπ (Sum.inl i) * |softCoordinate (P (Sum.inl i)) (cπ (Sum.inl i)) (ν * lam / a)|) := by
        have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hterm i
        rw [← Finset.mul_sum] at hsum
        have hE' : coordinateEnergy (permutedHardWeight d π) u
            = ∑ i, ((1 / 2 : ℝ) * u i ^ 2 + permutedHardWeight d π i * |u i|) := rfl
        rw [← hE', hbd] at hsum
        calc β = (a / ν) ^ 2 * C ^ 2 := by simp only [hβ]; rw [div_pow, div_pow]; ring
          _ ≤ _ := hsum
      have ht := soft_energy_nonneg (P := P (Sum.inr 0)) (ℓ := ν * lam / a) (hcπ0 (Sum.inr 0))
      have hz := soft_energy_nonneg (P := P (Sum.inr 1)) (ℓ := ν * lam / a) (hcπ0 (Sum.inr 1))
      linarith
    · -- no constraint on the level: use one nonzero coordinate
      obtain ⟨j₀, hj₀⟩ := exists_coord_ne_zero hP
      set K := 2 * β + ĉ j₀ ^ 2 + 1 with hK
      have hKpos : 0 < K := by positivity
      set ℓ₀ := |P j₀| / Real.sqrt K with hℓ₀def
      have hℓ₀ : 0 < ℓ₀ := div_pos (abs_pos.2 hj₀) (Real.sqrt_pos.2 hKpos)
      refine ⟨ℓ₀, hℓ₀, fun h => absurd h hp, ?_⟩
      obtain ⟨-, -, hnn⟩ := proxy_agreeZ π ha F hF P (b := b) (c := c) (ℓ := ℓ₀) hℓ₀
        (fun h => absurd h hp)
      have hĉ0 : ∀ j, 0 ≤ ĉ j := by
        intro j
        rcases hnn j with h | h
        · exact h
        · have h' : ĉ j = cπ j := h
          rw [h']; exact hcπ0 j
      have hratio : (|P j₀| / ℓ₀) ^ 2 = K := by
        have hsq : Real.sqrt K ^ 2 = K := Real.sq_sqrt hKpos.le
        have : |P j₀| / ℓ₀ = Real.sqrt K := by
          rw [hℓ₀def]; field_simp
        rw [this, hsq]
      have hj : β ≤ (1/2:ℝ) * softCoordinate (P j₀) (ĉ j₀) ℓ₀ ^ 2
          + ĉ j₀ * |softCoordinate (P j₀) (ĉ j₀) ℓ₀| := by
        rw [soft_energy (hĉ0 j₀) hℓ₀, hratio]
        have := le_max_right 0 (K - ĉ j₀ ^ 2)
        simp only [hK] at this ⊢
        linarith
      simp only [hEdef]; unfold wEnergy
      calc β ≤ (1/2:ℝ) * softCoordinate (P j₀) (ĉ j₀) ℓ₀ ^ 2
            + ĉ j₀ * |softCoordinate (P j₀) (ĉ j₀) ℓ₀| := hj
        _ ≤ ∑ j, ((1/2:ℝ) * softCoordinate (P j) (ĉ j) ℓ₀ ^ 2
            + ĉ j * |softCoordinate (P j) (ĉ j) ℓ₀|) :=
          Finset.single_le_sum (f := fun j => (1/2:ℝ) * softCoordinate (P j) (ĉ j) ℓ₀ ^ 2
            + ĉ j * |softCoordinate (P j) (ĉ j) ℓ₀|)
            (fun j _ => soft_energy_nonneg (hĉ0 j)) (Finset.mem_univ j₀)
  -- nonnegativity of the proxy weights (for the upper bound)
  obtain ⟨-, -, hnn⟩ := proxy_agreeZ π ha F hF P (b := b) (c := c) (ℓ := ℓ₀) hℓ₀ hlev₀
  have hĉ0 : ∀ j, 0 ≤ ĉ j := by
    intro j
    rcases hnn j with h | h
    · exact h
    · have h' : ĉ j = cπ j := h
      rw [h']; exact hcπ0 j
  -- the upper end `ℓ₁`
  have haC : 0 < a * (C / ν) := by positivity
  set ℓ₁ := ℓ₀ + ‖P‖ / (a * (C / ν)) + 1 with hℓ₁def
  have hℓ₁ : ℓ₀ ≤ ℓ₁ := by
    have : 0 ≤ ‖P‖ / (a * (C / ν)) := by positivity
    linarith
  have hℓ₁pos : 0 < ℓ₁ := lt_of_lt_of_le hℓ₀ hℓ₁
  have hE₁ : E ℓ₁ ≤ β := by
    refine (wEnergy_soft_le P ĉ hĉ0 hℓ₁pos).trans ?_
    have hPl : ‖P‖ ≤ a * (C / ν) * ℓ₁ := by
      have h1 : ‖P‖ / (a * (C / ν)) ≤ ℓ₁ := by
        have : 0 ≤ ℓ₀ := hℓ₀.le
        linarith
      have := (div_le_iff₀ haC).1 h1
      linarith
    rw [div_le_iff₀ (by positivity)]
    have h2 : ‖P‖ ^ 2 ≤ (a * (C / ν) * ℓ₁) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hPl 2
    have e : β * (2 * ℓ₁ ^ 2) = 2 * (a * (C / ν) * ℓ₁) ^ 2 := by simp only [hβ]; ring
    rw [e]
    nlinarith [sq_nonneg (a * (C / ν) * ℓ₁)]
  have hcont : ContinuousOn E (Set.Icc ℓ₀ ℓ₁) :=
    (continuousOn_wEnergy_soft P ĉ).mono fun x hx => lt_of_lt_of_le hℓ₀ hx.1
  obtain ⟨ℓ, hℓ, hEℓ⟩ := intermediate_value_Icc' hℓ₁ hcont ⟨hE₁, hE₀⟩
  exact ⟨ℓ, lt_of_lt_of_le hℓ₀ hℓ.1, fun h => (hlev₀ h).trans hℓ.1, hEℓ⟩

/-- **Hidden part of the simulation.** For every instance, the candidate built from the positions
of the raised ranks and one original answer is feasible for the weighted hidden summand and
minimizes `⟪P,·⟫` over it. -/
theorem hidCandZ_min {d m : ℕ} (π : Equiv.Perm (Fin d)) {a b c : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (F : List (Fin d)) (hF : ∀ i, i ∈ F ↔ (π i).val + 1 < m)
    (P : Lifted d) (hP : P ≠ 0) :
    let cand := hidCandZ (hardC d) (truncNorm d m) (raisedWeight d m) a b c F P
      (concreteLMO d π (zeroOn F fun i => hor P i))
    cand ∈ hiddenSummandZ (truncWeight d m π) a b c (truncC d m) ∧
      ∀ y ∈ hiddenSummandZ (truncWeight d m π) a b c (truncC d m), ⟪P, cand⟫_ℝ ≤ ⟪P, y⟫_ℝ := by
  intro cand
  set u := concreteLMO d π (zeroOn F fun i => hor P i) with hudef
  have hex : ∃ ℓ, GoodLevelZ (hardC d) (truncNorm d m) (raisedWeight d m) a b c F P u ℓ :=
    exists_goodLevelZ π ha hb hc F hF P hP
  set ℓ := hidLevelZ (hardC d) (truncNorm d m) (raisedWeight d m) a b c F P u with hℓdef
  have hgood : GoodLevelZ (hardC d) (truncNorm d m) (raisedWeight d m) a b c F P u ℓ := by
    have : ℓ = hex.choose := by simp only [hℓdef, hidLevelZ]; exact dite_eq_left hex
    rw [this]; exact hex.choose_spec
  obtain ⟨hℓ, hlev, hE⟩ := hgood
  obtain ⟨hsame, hzero, -⟩ := proxy_agreeZ π ha F hF P (b := b) (c := c) hℓ hlev
  set cπ := hidWeightsZ (truncWeight d m π) a b c with hcπdef
  have hcπ0 : ∀ j, 0 ≤ cπ j := hidWeightsZ_nonneg (truncWeight_nonneg d m π) ha.le hb hc
  have hcoord : (fun j => cand j) = fun j => softCoordinate (P j) (cπ j) ℓ :=
    funext fun j => hsame j
  have hEπ : wEnergy cπ (fun j => softCoordinate (P j) (cπ j) ℓ) = a ^ 2 * truncC d m ^ 2 := by
    have hE' : wEnergy (proxyWeightsZ (hardC d) (truncNorm d m) (raisedWeight d m) a b c F P u)
        (fun j => softCoordinate (P j)
          (proxyWeightsZ (hardC d) (truncNorm d m) (raisedWeight d m) a b c F P u j) ℓ)
        = a ^ 2 * truncC d m ^ 2 := hE
    rw [← hE']
    rw [show (fun j => softCoordinate (P j)
        (proxyWeightsZ (hardC d) (truncNorm d m) (raisedWeight d m) a b c F P u j) ℓ) =
        (fun j => softCoordinate (P j) (cπ j) ℓ) from funext hsame]
    exact (wEnergy_congr_weights fun j hj => hzero j hj).symm
  refine ⟨?_, fun y hy => ?_⟩
  · rw [mem_hiddenZ_iff_wEnergy, hcoord, hEπ]
  · rw [mem_hiddenZ_iff_wEnergy] at hy
    rw [inner_lifted_sum, inner_lifted_sum]
    have := soft_isMin (fun j => P j) cπ hcπ0 hℓ hEπ (fun j => y j) hy
    have e : ∑ j, P j * cand j = ∑ j, P j * softCoordinate (P j) (cπ j) ℓ :=
      Finset.sum_congr rfl fun j _ => by rw [show cand j = _ from congrFun hcoord j]
    rw [e]; exact this

theorem liftAnswerZ_min {d m : ℕ} (π : Equiv.Perm (Fin d)) {a b c η R : ℝ} (ha : 0 < a)
    (hb : 0 < b) (hc : 0 ≤ c) (hab : a ^ 2 + b ^ 2 = 1) (hη : η ∈ Set.Icc (0:ℝ) 1) (hR : 0 ≤ R)
    (F : List (Fin d)) (hF : ∀ i, i ∈ F ↔ (π i).val + 1 < m) (P : Lifted d) (hP : P ≠ 0) :
    let ans := liftAnswerZ (hardC d) (truncNorm d m) (raisedWeight d m) a b c η R F P
      (concreteLMO d π (zeroOn F fun i => hor P i))
    ans ∈ liftedBodyZ (truncWeight d m π) a b c (truncC d m) η R ∧
      ∀ y ∈ liftedBodyZ (truncWeight d m π) a b c (truncC d m) η R, ⟪P, ans⟫_ℝ ≤ ⟪P, y⟫_ℝ := by
  intro ans
  obtain ⟨hHm, hHmin⟩ := hidCandZ_min π ha hb.le hc F hF P hP
  obtain ⟨hPm, hPmin⟩ := pubCand_min ha.le hb hab P hP
  have e : ans = R • (η • hidCandZ (hardC d) (truncNorm d m) (raisedWeight d m) a b c F P
      (concreteLMO d π (zeroOn F fun i => hor P i)) + (1 - η) • pubCand a b P) := by
    simp [ans, liftAnswerZ, hP]
  rw [e]
  refine ⟨Set.smul_mem_smul_set ⟨_, hHm, _, hPm, rfl⟩, ?_⟩
  rintro _ ⟨_, ⟨h, hh, q, hq, rfl⟩, rfl⟩
  simp only [inner_smul_right, inner_add_right]
  apply mul_le_mul_of_nonneg_left _ hR
  exact add_le_add (mul_le_mul_of_nonneg_left (hHmin h hh) hη.1)
    (mul_le_mul_of_nonneg_left (hPmin q hq) (sub_nonneg.2 hη.2))

/-- **Simulation for the raised family.** Every exact linear minimization oracle of the lifted body
that answers the zero direction by `0` is a public function of the direction, of the positions `F`
of the raised ranks, and of the single original answer for the horizontal part of the direction
set to zero on `F`. -/
theorem liftedZ_lmo_eq {d m : ℕ} (hd : 0 < d) (π : Equiv.Perm (Fin d)) {a b c η R : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) (hc1 : c ≤ 1) (hab : a ^ 2 + b ^ 2 = 1)
    (hη : η ∈ Set.Icc (0:ℝ) 1) (hR : 0 < R)
    (F : List (Fin d)) (hF : ∀ i, i ∈ F ↔ (π i).val + 1 < m)
    (O : Lifted d → Lifted d)
    (hO : ∀ P, O P ∈ liftedBodyZ (truncWeight d m π) a b c (truncC d m) η R ∧
      ∀ y ∈ liftedBodyZ (truncWeight d m π) a b c (truncC d m) η R, ⟪P, O P⟫_ℝ ≤ ⟪P, y⟫_ℝ)
    (hO0 : O 0 = 0) (P : Lifted d) :
    O P = liftAnswerZ (hardC d) (truncNorm d m) (raisedWeight d m) a b c η R F P
      (concreteLMO d π (zeroOn F fun i => hor P i)) := by
  by_cases hP : P = 0
  · subst hP; rw [hO0]; simp [liftAnswerZ]
  · have hK := liftedZ_curved hd (truncWeight_nonneg d m π) ha.le hb.le hc hc1 hab
      (trunc_normalization π) hη hR (C := truncC d m)
    obtain ⟨hm, hmin⟩ := liftAnswerZ_min π ha hb hc hab hη hR.le F hF P hP
    exact curved_min_unique (by positivity) hK hP (hO P).1 hm (hO P).2 hmin

end Lemmata.LinearOracleStronglyConvex.Proof
