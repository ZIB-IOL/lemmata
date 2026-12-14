module

public import Lemmata.LinearOracleStronglyConvex.Proof.SimulationDefs
public import Lemmata.LinearOracleStronglyConvex.Proof.HardGeometry
public import Mathlib.Tactic

/-! **`lem:simulate`.** The minimizer of a linear function over the hidden summand `H_π` is a
soft-threshold point whose multiplier is chosen by the intermediate value theorem from data that
depend only on the direction and on **one** original answer `u = LMO_{S_π}(p)` (the original
multiplier and the active weights are recovered from `u`); the public summand has an explicit
minimizer; uniqueness on the strongly convex `K_π` identifies every exact LMO selection with
`liftAnswer`. The proof replaces the paper's limit argument by subgradient (KKT) inequalities. -/

@[expose] public section
open scoped InnerProductSpace Pointwise
namespace Lemmata.LinearOracleStronglyConvex.Proof
open Lemmata.DistributionalLowerBounds.Proof



/-! ### Soft thresholding over a finite index set (minimization form) -/

/-- The soft-threshold point `softCoordinate (Pⱼ) (cⱼ) ℓ` minimizes `⟪P, ·⟫` over the energy
sublevel set `{wEnergy c ≤ β}` as soon as it lies on its boundary. -/
theorem soft_isMin {ι : Type*} [Fintype ι] (P c : ι → ℝ) {ℓ β : ℝ} (hc : ∀ j, 0 ≤ c j)
    (hℓ : 0 < ℓ) (hb : wEnergy c (fun j => softCoordinate (P j) (c j) ℓ) = β)
    (y : ι → ℝ) (hy : wEnergy c y ≤ β) :
    ∑ j, P j * softCoordinate (P j) (c j) ℓ ≤ ∑ j, P j * y j := by
  set z : ι → ℝ := fun j => softCoordinate (P j) (c j) ℓ
  have hsub : wEnergy c z + ∑ j, (-P j / ℓ) * (y j - z j) ≤ wEnergy c y := by
    unfold wEnergy
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => softCoordinate_subgradient (hc j) hℓ (y j)
  have hnormal : ∑ j, (-P j / ℓ) * (y j - z j) ≤ 0 := by
    have : wEnergy c z = β := hb
    linarith
  have hscale : ∑ j, P j * (y j - z j) = -ℓ * ∑ j, (-P j / ℓ) * (y j - z j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by field_simp
  have hgap : 0 ≤ ∑ j, P j * (y j - z j) := by
    rw [hscale]; exact mul_nonneg_of_nonpos_of_nonpos (by linarith) hnormal
  have hsplit : ∑ j, P j * (y j - z j) = ∑ j, P j * y j - ∑ j, P j * z j := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
  linarith

/-- An inactive coordinate is `0`. -/
lemma softCoordinate_eq_zero_of_le {P c ℓ : ℝ} (h : |P| / ℓ ≤ c) : softCoordinate P c ℓ = 0 := by
  unfold softCoordinate
  rw [softAmount_eq_zero_of_inactive h]; simp

/-- Scaling the weight and the multiplier together scales the answer. -/
lemma softCoordinate_scale {P c ℓ a : ℝ} (ha : 0 < a) (hℓ : 0 < ℓ) :
    softCoordinate P (a * c) (ℓ / a) = a * softCoordinate P c ℓ := by
  have h : softAmount P (a * c) (ℓ / a) = a * softAmount P c ℓ := by
    unfold softAmount
    have e : |P| / (ℓ / a) - a * c = a * (|P| / ℓ - c) := by field_simp
    rw [e, mul_max_of_nonneg 0 _ ha.le, mul_zero]
  unfold softCoordinate
  split_ifs
  · rw [h]; ring
  · rw [h]

/-! ### What the original answer reveals -/

/-- Facts about the original LMO answer for a nonzero direction. -/
theorem original_answer_facts {d : ℕ} (π : Equiv.Perm (Fin d)) (p : Fin d → ℝ) (hp : ∃ i, p i ≠ 0) :
    let w := permutedHardWeight d π
    let u := concreteLMO d π p
    ∃ lam : ℝ, 0 < lam ∧ (∀ i, u i = softCoordinate (p i) (w i) lam) ∧
      coordinateEnergy w u = hardC d ^ 2 ∧ recMult (hardC d) p u = lam ∧
      (∀ i, u i ≠ 0 → w i = recWeight (hardC d) p u i) ∧
      (∀ i, u i = 0 → recWeight (hardC d) p u i ≤ w i ∧ |p i| / lam ≤ w i) := by
  intro w u
  have hrank : ∀ i, 0 ≤ permutedRank π i := fun i => by dsimp [permutedRank]; positivity
  have ht := waterInverse_inv_spec p (permutedRank π) hrank hp
  have hC := hardC_pos d
  set lam := multiplierOfTau (hardC d) ((waterInverse (permutedRank π) p)⁻¹) with hlamdef
  have hl : 0 < lam := multiplierOfTau_pos hC ht.1
  have hprof : waterProfile p (permutedRank π) (waterTau (hardC d) lam) = 1 := by
    rw [hlamdef, waterTau_multiplierOfTau hC ht.1]; exact ht.2
  have hw0 : ∀ i, 0 ≤ w i := fun i => hardWeight_nonneg d (π i)
  have hu : ∀ i, u i = softCoordinate (p i) (w i) lam := fun i => rfl
  have hbd : coordinateEnergy w u = hardC d ^ 2 :=
    softCoordinate_boundary_of_waterProfile p w (permutedRank π) hC hl hw0
      (permutedHardWeight_sq_rank π) hprof
  have habsu : ∀ i, |u i| = softAmount (p i) (w i) lam := fun i => by rw [hu i, abs_softCoordinate]
  -- recover the multiplier
  have hmult : recMult (hardC d) p u = lam := by
    unfold recMult
    have hnum : ∑ i, |p i| * |u i| = lam * (hardC d ^ 2 + (1 / 2 : ℝ) * ∑ i, u i ^ 2) := by
      have h1 : ∀ i, |p i| * |u i| = lam * (|u i| ^ 2 + w i * |u i|) := fun i => by
        rw [habsu i]; exact abs_mul_softAmount hl
      rw [Finset.sum_congr rfl fun i _ => h1 i, ← Finset.mul_sum]
      congr 1
      have hE : coordinateEnergy w u = ∑ i, ((1 / 2 : ℝ) * u i ^ 2 + w i * |u i|) := rfl
      rw [hbd] at hE
      have hsq : ∀ i, |u i| ^ 2 = u i ^ 2 := fun i => sq_abs _
      simp only [hsq, Finset.sum_add_distrib, ← Finset.mul_sum] at hE ⊢
      linarith
    rw [hnum]; field_simp
  refine ⟨lam, hl, hu, hbd, hmult, fun i hi => ?_, fun i hi => ?_⟩
  · have hpos : 0 < softAmount (p i) (w i) lam := by rw [← habsu i]; exact abs_pos.2 hi
    have e : recWeight (hardC d) p u i = |p i| / recMult (hardC d) p u - |u i| := by
      simp [recWeight, hi]
    rw [e, hmult, habsu i]
    exact recover_active_weight hpos
  · have h0 : softAmount (p i) (w i) lam = 0 := by rw [← habsu i, hi, abs_zero]
    have hle : |p i| / lam ≤ w i := by
      unfold softAmount at h0
      have := le_max_right 0 (|p i| / lam - w i); rw [h0] at this; linarith
    have e : recWeight (hardC d) p u i = |p i| / recMult (hardC d) p u := by
      simp [recWeight, hi]
    rw [e, hmult]
    exact ⟨hle, hle⟩



/-! ### Lifted coordinates as a function on `Fin d ⊕ Fin 2` -/

lemma inner_lifted_sum {d : ℕ} (P y : Lifted d) : ⟪P, y⟫_ℝ = ∑ j, P j * y j := by
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun j _ => by simp [mul_comm]

/-- Weights of the hidden summand on `(x,t,z)`: `(a wᵢ ; b ; 0)`. -/
noncomputable def hidWeights {d : ℕ} (w : Fin d → ℝ) (a b : ℝ) : Fin d ⊕ Fin 2 → ℝ :=
  Sum.elim (fun i => a * w i) ![b, 0]

lemma wEnergy_lifted {d : ℕ} (c : Fin d ⊕ Fin 2 → ℝ) (y : Lifted d) :
    wEnergy c (fun j => y j) = ∑ i, ((1/2:ℝ) * hor y i ^ 2 + c (Sum.inl i) * |hor y i|)
      + ((1/2:ℝ) * tco y ^ 2 + c (Sum.inr 0) * |tco y|)
      + ((1/2:ℝ) * zco y ^ 2 + c (Sum.inr 1) * |zco y|) := by
  unfold wEnergy; rw [Fintype.sum_sum_type, Fin.sum_univ_two]; simp only [hor, tco, zco]; ring

lemma mem_hidden_iff_wEnergy {d : ℕ} {w : Fin d → ℝ} {a b C : ℝ} (y : Lifted d) :
    y ∈ hiddenSummand w a b C ↔ wEnergy (hidWeights w a b) (fun j => y j) ≤ a ^ 2 * C ^ 2 := by
  rw [wEnergy_lifted]
  simp only [hiddenSummand, Set.mem_ofPred_eq, norm_sq_lifted, hidWeights, Sum.elim_inl,
    Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, add_zero]
  have e1 : ∑ i, ((1/2:ℝ) * hor y i ^ 2 + a * w i * |hor y i|)
      = (1/2:ℝ) * ∑ i, hor y i ^ 2 + a * ∑ i, w i * |hor y i| := by
    rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun i _ => by ring
  rw [e1]; constructor <;> intro h <;> linarith

lemma softPt_apply {d : ℕ} (P : Lifted d) (c : Fin d ⊕ Fin 2 → ℝ) (ℓ : ℝ) (j : Fin d ⊕ Fin 2) :
    softPt P c ℓ j = softCoordinate (P j) (c j) ℓ := rfl

/-- One coordinate's energy at the soft point. -/
lemma soft_energy {P c ℓ : ℝ} (hc : 0 ≤ c) (hℓ : 0 < ℓ) :
    (1/2:ℝ) * softCoordinate P c ℓ ^ 2 + c * |softCoordinate P c ℓ|
      = (1/2:ℝ) * max 0 ((|P| / ℓ) ^ 2 - c ^ 2) := by
  have hsq : softCoordinate P c ℓ ^ 2 = softAmount P c ℓ ^ 2 := by
    rw [← sq_abs, abs_softCoordinate]
  rw [hsq, abs_softCoordinate]
  have hP : 0 ≤ |P| / ℓ := by positivity
  by_cases hact : c < |P| / ℓ
  · rw [softAmount_eq_of_active hact, max_eq_right (by nlinarith)]; ring
  · have hin : |P| / ℓ ≤ c := le_of_not_gt hact
    rw [softAmount_eq_zero_of_inactive hin, max_eq_left (by nlinarith)]; ring

lemma softCoordinate_eq_sign_mul (P c ℓ : ℝ) :
    softCoordinate P c ℓ = (if 0 ≤ P then -1 else 1) * softAmount P c ℓ := by
  unfold softCoordinate; split_ifs <;> ring

lemma continuousOn_softCoordinate (P c : ℝ) :
    ContinuousOn (fun ℓ => softCoordinate P c ℓ) (Set.Ioi 0) := by
  simp only [softCoordinate_eq_sign_mul, softAmount]
  apply ContinuousOn.mul continuousOn_const
  have hg : ContinuousOn (fun ℓ : ℝ => |P| / ℓ - c) (Set.Ioi 0) :=
    (continuousOn_const.div continuousOn_id fun x hx => (ne_of_gt hx)).sub continuousOn_const
  exact (continuous_const.max continuous_id).comp_continuousOn hg

lemma continuousOn_wEnergy_soft {d : ℕ} (P : Lifted d) (c : Fin d ⊕ Fin 2 → ℝ) :
    ContinuousOn (fun ℓ => wEnergy c (fun j => softCoordinate (P j) (c j) ℓ)) (Set.Ioi 0) := by
  unfold wEnergy
  apply continuousOn_finsetSum
  intro j _
  have h := continuousOn_softCoordinate (P j) (c j)
  exact (continuousOn_const.mul (h.pow 2)).add (continuousOn_const.mul h.abs)

/-! ### The hidden-summand candidate, built from the direction and the original answer -/



lemma hidWeights_nonneg {d : ℕ} {w : Fin d → ℝ} {a b : ℝ} (hw : ∀ i, 0 ≤ w i) (ha : 0 ≤ a)
    (hb : 0 ≤ b) : ∀ j, 0 ≤ hidWeights w a b j := by
  intro j; rcases j with i | k
  · exact mul_nonneg ha (hw i)
  · fin_cases k <;> simp [hidWeights, hb]

lemma soft_energy_nonneg {P c ℓ : ℝ} (hc : 0 ≤ c) :
    0 ≤ (1/2:ℝ) * softCoordinate P c ℓ ^ 2 + c * |softCoordinate P c ℓ| := by positivity

/-- Proxy and true weights give the same soft point and energy at admissible levels. -/
theorem proxy_agree {d : ℕ} (π : Equiv.Perm (Fin d)) {a b : ℝ} (ha : 0 < a)
    (P : Lifted d) {ℓ : ℝ} (_hℓ : 0 < ℓ)
    (hlev : (∃ i, hor P i ≠ 0) →
      recMult (hardC d) (fun i => hor P i) (concreteLMO d π (fun i => hor P i)) / a ≤ ℓ) :
    let u := concreteLMO d π (fun i => hor P i)
    let ĉ := proxyWeights (hardC d) a b P u
    let cπ := hidWeights (permutedHardWeight d π) a b
    (∀ j, softCoordinate (P j) (ĉ j) ℓ = softCoordinate (P j) (cπ j) ℓ) ∧
      (∀ j, ĉ j ≠ cπ j → softCoordinate (P j) (cπ j) ℓ = 0) ∧ (∀ j, 0 ≤ ĉ j ∨ ĉ j = cπ j) := by
  intro u ĉ cπ
  set p : Fin d → ℝ := fun i => hor P i
  have hw0 : ∀ i, 0 ≤ permutedHardWeight d π i := fun i => hardWeight_nonneg d (π i)
  -- coordinatewise analysis on the horizontal block
  have hinl : ∀ i, (ĉ (Sum.inl i) = cπ (Sum.inl i)) ∨
      (softCoordinate (P (Sum.inl i)) (ĉ (Sum.inl i)) ℓ = 0 ∧
        softCoordinate (P (Sum.inl i)) (cπ (Sum.inl i)) ℓ = 0 ∧ 0 ≤ ĉ (Sum.inl i)) := by
    intro i
    by_cases hp : ∃ i, p i ≠ 0
    · obtain ⟨lam, hl, -, -, hmult, hact, hinact⟩ := original_answer_facts π p hp
      by_cases hui : u i ≠ 0
      · left
        simp only [ĉ, cπ, proxyWeights, hidWeights, Sum.elim_inl]
        rw [hact i hui]
      · right
        have hu0 : u i = 0 := not_not.1 hui
        obtain ⟨hrw, hle⟩ := hinact i hu0
        have hrw' : recWeight (hardC d) p u i = |p i| / lam := by
          have : recWeight (hardC d) p u i = |p i| / recMult (hardC d) p u := by
            simp [recWeight, hu0]
          rw [this, hmult]
        have hℓ' : lam / a ≤ ℓ := by rw [← hmult]; exact hlev hp
        have hpl : |p i| / ℓ ≤ a * (|p i| / lam) := by
          have h1 : |p i| / ℓ ≤ |p i| / (lam / a) :=
            div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hℓ'
          have h2 : |p i| / (lam / a) = a * (|p i| / lam) := by field_simp
          linarith
        have hP : P (Sum.inl i) = p i := rfl
        refine ⟨?_, ?_, ?_⟩
        · apply softCoordinate_eq_zero_of_le
          simp only [ĉ, proxyWeights, Sum.elim_inl]; rw [hP, hrw']; exact hpl
        · apply softCoordinate_eq_zero_of_le
          simp only [cπ, hidWeights, Sum.elim_inl]; rw [hP]
          exact hpl.trans (mul_le_mul_of_nonneg_left hle ha.le)
        · simp only [ĉ, proxyWeights, Sum.elim_inl]; rw [hrw']; positivity
    · right
      have hp0 : p = 0 := by push Not at hp; funext i; exact hp i
      have hu0 : u = 0 := by
        simp only [u]; rw [show (fun i => hor P i) = p from rfl, hp0]; exact concreteLMO_zero d π
      have hPi : P (Sum.inl i) = 0 := by
        have : p i = 0 := by rw [hp0]; rfl
        exact this
      have hĉ : ĉ (Sum.inl i) = 0 := by
        simp only [ĉ, proxyWeights, Sum.elim_inl, recWeight]
        rw [show (fun i => hor P i) = p from rfl, hp0, hu0]; simp
        exact Or.inr (Or.inl hPi)
      refine ⟨?_, ?_, by rw [hĉ]⟩
      · apply softCoordinate_eq_zero_of_le; rw [hPi, hĉ]; simp
      · apply softCoordinate_eq_zero_of_le; rw [hPi]
        simp only [cπ, hidWeights, Sum.elim_inl, abs_zero, zero_div]
        exact mul_nonneg ha.le (hw0 i)
  have hinr : ∀ k, ĉ (Sum.inr k) = cπ (Sum.inr k) := by
    intro k; simp [ĉ, cπ, proxyWeights, hidWeights]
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



lemma wEnergy_congr_weights {ι : Type*} [Fintype ι] {c c' z : ι → ℝ}
    (h : ∀ j, c j ≠ c' j → z j = 0) : wEnergy c z = wEnergy c' z := by
  unfold wEnergy
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : c j = c' j
  · rw [hj]
  · rw [h j hj]; simp

lemma norm_sq_lifted_sum {d : ℕ} (P : Lifted d) : ‖P‖ ^ 2 = ∑ j, P j ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  simp [Real.norm_eq_abs, sq_abs]

/-- The energy of the soft point is at most `‖P‖²/(2ℓ²)`. -/
lemma wEnergy_soft_le {d : ℕ} (P : Lifted d) (c : Fin d ⊕ Fin 2 → ℝ) (hc : ∀ j, 0 ≤ c j)
    {ℓ : ℝ} (hℓ : 0 < ℓ) :
    wEnergy c (fun j => softCoordinate (P j) (c j) ℓ) ≤ ‖P‖ ^ 2 / (2 * ℓ ^ 2) := by
  unfold wEnergy
  rw [norm_sq_lifted_sum, Finset.sum_div]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [soft_energy (hc j) hℓ]
  have h2 : (|P j| / ℓ) ^ 2 = P j ^ 2 / ℓ ^ 2 := by rw [div_pow, sq_abs]
  rw [h2]
  have h1 : max 0 (P j ^ 2 / ℓ ^ 2 - c j ^ 2) ≤ P j ^ 2 / ℓ ^ 2 :=
    max_le (by positivity) (by nlinarith [sq_nonneg (c j)])
  have h3 : P j ^ 2 / (2 * ℓ ^ 2) = (1/2:ℝ) * (P j ^ 2 / ℓ ^ 2) := by field_simp
  rw [h3]; linarith

set_option maxHeartbeats 1000000 in
/-- An admissible level exists for the answer of every instance (intermediate value theorem). -/
theorem exists_goodLevel {d : ℕ} (π : Equiv.Perm (Fin d)) {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (P : Lifted d) (hP : P ≠ 0) :
    ∃ ℓ, GoodLevel (hardC d) a b P (concreteLMO d π (fun i => hor P i)) ℓ := by
  set C := hardC d with hCdef
  have hC : 0 < C := hardC_pos d
  set p : Fin d → ℝ := fun i => hor P i with hpdef
  set u := concreteLMO d π p with hudef
  set ĉ := proxyWeights C a b P u with hĉdef
  set cπ := hidWeights (permutedHardWeight d π) a b with hcπdef
  have hw0 : ∀ i, 0 ≤ permutedHardWeight d π i := fun i => hardWeight_nonneg d (π i)
  have hcπ0 : ∀ j, 0 ≤ cπ j := hidWeights_nonneg hw0 ha.le hb
  set E : ℝ → ℝ := fun ℓ => wEnergy ĉ (fun j => softCoordinate (P j) (ĉ j) ℓ) with hEdef
  -- the lower end `ℓ₀`
  obtain ⟨ℓ₀, hℓ₀, hlev₀, hE₀⟩ : ∃ ℓ₀, 0 < ℓ₀ ∧ ((∃ i, p i ≠ 0) → recMult C p u / a ≤ ℓ₀) ∧
      a ^ 2 * C ^ 2 ≤ E ℓ₀ := by
    by_cases hp : ∃ i, p i ≠ 0
    · obtain ⟨lam, hl, hu, hbd, hmult, -, -⟩ := original_answer_facts π p hp
      refine ⟨lam / a, by positivity, fun _ => by rw [hmult], ?_⟩
      have hagree := proxy_agree π ha P (b := b) (ℓ := lam / a) (by positivity) (fun _ => by rw [hmult])
      obtain ⟨hsame, hzero, -⟩ := hagree
      have hE : E (lam / a) = wEnergy cπ (fun j => softCoordinate (P j) (cπ j) (lam / a)) := by
        simp only [hEdef]
        rw [show (fun j => softCoordinate (P j) (ĉ j) (lam / a)) =
            (fun j => softCoordinate (P j) (cπ j) (lam / a)) from funext hsame]
        exact wEnergy_congr_weights fun j hj => hzero j hj
      have hs : ∀ i, softCoordinate (P (Sum.inl i)) (cπ (Sum.inl i)) (lam / a) = a * u i := by
        intro i
        simp only [hcπdef, hidWeights, Sum.elim_inl]
        rw [softCoordinate_scale ha hl]
        exact congrArg (fun x => a * x) (hu i).symm
      rw [hE]; unfold wEnergy; rw [Fintype.sum_sum_type, Fin.sum_univ_two]
      have hhor : ∑ i, ((1/2:ℝ) * softCoordinate (P (Sum.inl i)) (cπ (Sum.inl i)) (lam / a) ^ 2
            + cπ (Sum.inl i) * |softCoordinate (P (Sum.inl i)) (cπ (Sum.inl i)) (lam / a)|)
          = a ^ 2 * C ^ 2 := by
        rw [hCdef, ← hbd]
        unfold coordinateEnergy
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hs i]
        simp only [hcπdef, hidWeights, Sum.elim_inl, abs_mul, abs_of_pos ha]
        ring
      have ht := soft_energy_nonneg (P := P (Sum.inr 0)) (ℓ := lam / a) (hcπ0 (Sum.inr 0))
      have hz := soft_energy_nonneg (P := P (Sum.inr 1)) (ℓ := lam / a) (hcπ0 (Sum.inr 1))
      linarith
    · have hp0 : ∀ i, P (Sum.inl i) = 0 := by
        push Not at hp; exact fun i => hp i
      have hPv : P (Sum.inr 0) ≠ 0 ∨ P (Sum.inr 1) ≠ 0 := by
        by_contra! h
        apply hP
        ext j; rcases j with i | k
        · exact hp0 i
        · fin_cases k
          · exact h.1
          · exact h.2
      set m := |P (Sum.inr 0)| + |P (Sum.inr 1)| with hm
      have hmpos : 0 < m := by
        rcases hPv with h | h
        · have := abs_pos.2 h; positivity
        · have := abs_pos.2 h; positivity
      set K := 2 * a ^ 2 * C ^ 2 + b ^ 2 + 1 with hK
      have hKpos : 0 < K := by positivity
      set ℓ₀ := m / (2 * Real.sqrt K) with hℓ₀def
      have hℓ₀ : 0 < ℓ₀ := by positivity
      refine ⟨ℓ₀, hℓ₀, fun h => absurd h hp, ?_⟩
      -- nonnegativity of the proxy weights
      obtain ⟨-, -, hnn⟩ := proxy_agree π ha P (b := b) (ℓ := ℓ₀) hℓ₀ (fun h => absurd h hp)
      have hĉ0 : ∀ j, 0 ≤ ĉ j := by
        intro j
        rcases hnn j with h | h
        · exact h
        · have h' : ĉ j = cπ j := h
          rw [h']; exact hcπ0 j
      have hĉt : ĉ (Sum.inr 0) = b := by simp [hĉdef, proxyWeights]
      have hĉz : ĉ (Sum.inr 1) = 0 := by simp [hĉdef, proxyWeights]
      simp only [hEdef]; unfold wEnergy; rw [Fintype.sum_sum_type, Fin.sum_univ_two]
      have hh : 0 ≤ ∑ i, ((1/2:ℝ) * softCoordinate (P (Sum.inl i)) (ĉ (Sum.inl i)) ℓ₀ ^ 2
          + ĉ (Sum.inl i) * |softCoordinate (P (Sum.inl i)) (ĉ (Sum.inl i)) ℓ₀|) :=
        Finset.sum_nonneg fun i _ => soft_energy_nonneg (hĉ0 _)
      have hsq : Real.sqrt K ^ 2 = K := Real.sq_sqrt hKpos.le
      have hkey : ∀ x : ℝ, m ≤ 2 * x → K ≤ (|x| / ℓ₀) ^ 2 := by
        intro x hx
        have hx0 : 0 ≤ x := by linarith
        have : |x| / ℓ₀ ≥ Real.sqrt K := by
          rw [abs_of_nonneg hx0, ge_iff_le, le_div_iff₀ hℓ₀, hℓ₀def]
          have : Real.sqrt K * (m / (2 * Real.sqrt K)) = m / 2 := by
            have : 0 < Real.sqrt K := Real.sqrt_pos.2 hKpos
            field_simp
          rw [this]; linarith
        nlinarith [Real.sqrt_nonneg K]
      have htz : a ^ 2 * C ^ 2 ≤
          ((1/2:ℝ) * softCoordinate (P (Sum.inr 0)) (ĉ (Sum.inr 0)) ℓ₀ ^ 2
            + ĉ (Sum.inr 0) * |softCoordinate (P (Sum.inr 0)) (ĉ (Sum.inr 0)) ℓ₀|)
          + ((1/2:ℝ) * softCoordinate (P (Sum.inr 1)) (ĉ (Sum.inr 1)) ℓ₀ ^ 2
            + ĉ (Sum.inr 1) * |softCoordinate (P (Sum.inr 1)) (ĉ (Sum.inr 1)) ℓ₀|) := by
        rw [soft_energy (hĉ0 _) hℓ₀, soft_energy (hĉ0 _) hℓ₀, hĉt, hĉz]
        have hmax1 := le_max_right 0 ((|P (Sum.inr 0)| / ℓ₀) ^ 2 - b ^ 2)
        have hmax2 := le_max_right 0 ((|P (Sum.inr 1)| / ℓ₀) ^ 2 - (0:ℝ) ^ 2)
        have hmax1' := le_max_left 0 ((|P (Sum.inr 0)| / ℓ₀) ^ 2 - b ^ 2)
        have hmax2' := le_max_left 0 ((|P (Sum.inr 1)| / ℓ₀) ^ 2 - (0:ℝ) ^ 2)
        rcases le_total (|P (Sum.inr 1)|) (|P (Sum.inr 0)|) with h | h
        · have := hkey (|P (Sum.inr 0)|) (by rw [hm]; linarith)
          rw [abs_abs] at this
          nlinarith
        · have := hkey (|P (Sum.inr 1)|) (by rw [hm]; linarith)
          rw [abs_abs] at this
          nlinarith
      linarith
  -- nonnegativity of the proxy weights (for the upper bound)
  obtain ⟨-, -, hnn⟩ := proxy_agree π ha P (b := b) (ℓ := ℓ₀) hℓ₀ hlev₀
  have hĉ0 : ∀ j, 0 ≤ ĉ j := by
    intro j
    rcases hnn j with h | h
    · exact h
    · have h' : ĉ j = cπ j := h
      rw [h']; exact hcπ0 j
  -- the upper end `ℓ₁`
  set ℓ₁ := ℓ₀ + ‖P‖ / (a * C) + 1 with hℓ₁def
  have hℓ₁ : ℓ₀ ≤ ℓ₁ := by
    have : 0 ≤ ‖P‖ / (a * C) := by positivity
    linarith
  have hℓ₁pos : 0 < ℓ₁ := lt_of_lt_of_le hℓ₀ hℓ₁
  have hE₁ : E ℓ₁ ≤ a ^ 2 * C ^ 2 := by
    refine (wEnergy_soft_le P ĉ hĉ0 hℓ₁pos).trans ?_
    have hPl : ‖P‖ ≤ a * C * ℓ₁ := by
      have h1 : ‖P‖ / (a * C) ≤ ℓ₁ := by
        have : 0 ≤ ℓ₀ := hℓ₀.le
        linarith
      have := (div_le_iff₀ (by positivity : 0 < a * C)).1 h1
      linarith
    rw [div_le_iff₀ (by positivity)]
    have h2 : ‖P‖ ^ 2 ≤ (a * C * ℓ₁) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hPl 2
    nlinarith [sq_nonneg (a * C * ℓ₁)]
  have hcont : ContinuousOn E (Set.Icc ℓ₀ ℓ₁) :=
    (continuousOn_wEnergy_soft P ĉ).mono fun x hx => lt_of_lt_of_le hℓ₀ hx.1
  obtain ⟨ℓ, hℓ, hEℓ⟩ := intermediate_value_Icc' hℓ₁ hcont ⟨hE₁, hE₀⟩
  refine ⟨ℓ, lt_of_lt_of_le hℓ₀ hℓ.1, fun h => (hlev₀ h).trans hℓ.1, hEℓ⟩



/-- **Hidden part of `lem:simulate`.** For every instance, the candidate built from the original
answer `u = LMO_{S_π}(p)` (and public constants) is feasible for `H_π` and minimizes `⟪P,·⟫`. -/
theorem hidCand_min {d : ℕ} (π : Equiv.Perm (Fin d)) {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (P : Lifted d) (hP : P ≠ 0) :
    hidCand (hardC d) a b P (concreteLMO d π (fun i => hor P i)) ∈
        hiddenSummand (permutedHardWeight d π) a b (hardC d) ∧
      ∀ y ∈ hiddenSummand (permutedHardWeight d π) a b (hardC d),
        ⟪P, hidCand (hardC d) a b P (concreteLMO d π (fun i => hor P i))⟫_ℝ ≤ ⟪P, y⟫_ℝ := by
  set u := concreteLMO d π (fun i => hor P i) with hudef
  have hex := exists_goodLevel π ha hb P hP
  set ℓ := hidLevel (hardC d) a b P u with hℓdef
  have hex' : ∃ ℓ, GoodLevel (hardC d) a b P u ℓ := hex
  have hgood : GoodLevel (hardC d) a b P u ℓ := by
    have : ℓ = hex'.choose := by simp only [hℓdef, hidLevel]; exact dite_eq_left hex'
    rw [this]; exact hex'.choose_spec
  obtain ⟨hℓ, hlev, hE⟩ := hgood
  obtain ⟨hsame, hzero, -⟩ := proxy_agree π ha P (b := b) hℓ hlev
  set cπ := hidWeights (permutedHardWeight d π) a b with hcπdef
  have hcπ0 : ∀ j, 0 ≤ cπ j := hidWeights_nonneg (fun i => hardWeight_nonneg d (π i)) ha.le hb
  have hcoord : (fun j => hidCand (hardC d) a b P u j) = fun j => softCoordinate (P j) (cπ j) ℓ :=
    funext fun j => hsame j
  have hEπ : wEnergy cπ (fun j => softCoordinate (P j) (cπ j) ℓ) = a ^ 2 * hardC d ^ 2 := by
    rw [← hE]
    rw [show (fun j => softCoordinate (P j) (proxyWeights (hardC d) a b P u j) ℓ) =
        (fun j => softCoordinate (P j) (cπ j) ℓ) from funext hsame]
    exact (wEnergy_congr_weights fun j hj => hzero j hj).symm
  refine ⟨?_, fun y hy => ?_⟩
  · rw [mem_hidden_iff_wEnergy, hcoord, hEπ]
  · rw [mem_hidden_iff_wEnergy] at hy
    rw [inner_lifted_sum, inner_lifted_sum]
    have := soft_isMin (fun j => P j) cπ hcπ0 hℓ hEπ (fun j => y j) hy
    have e : ∑ j, P j * hidCand (hardC d) a b P u j = ∑ j, P j * softCoordinate (P j) (cπ j) ℓ :=
      Finset.sum_congr rfl fun j _ => by rw [show hidCand (hardC d) a b P u j = _ from congrFun hcoord j]
    rw [e]; exact this

/-! ### The public summand -/

lemma norm_sq_split {d : ℕ} (y : Lifted d) :
    ‖y‖ ^ 2 = ‖horV y‖ ^ 2 + (tco y ^ 2 + zco y ^ 2) := by
  rw [norm_sq_lifted, norm_horV, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]; ring

lemma inner_split {d : ℕ} (P y : Lifted d) :
    ⟪P, y⟫_ℝ = ⟪horV P, horV y⟫_ℝ + (tco P * tco y + zco P * zco y) := by
  rw [inner_lifted, eucl_inner]; simp only [horV_apply]; ring

/-- 2D Cauchy–Schwarz. -/
lemma cs2 (p q s w : ℝ) : p * s + q * w ≤ Real.sqrt (p ^ 2 + q ^ 2) * Real.sqrt (s ^ 2 + w ^ 2) := by
  rw [← Real.sqrt_mul (by positivity)]
  apply Real.le_sqrt_of_sq_le
  nlinarith [sq_nonneg (p * w - q * s)]

theorem pubCand_min {d : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hab : a ^ 2 + b ^ 2 = 1)
    (P : Lifted d) (hP : P ≠ 0) :
    pubCand a b P ∈ publicSummand d a ∧ ∀ y ∈ publicSummand d a, ⟪P, pubCand a b P⟫_ℝ ≤ ⟪P, y⟫_ℝ := by
  set r := ‖horV P‖ with hr
  set ζ := Real.sqrt (tco P ^ 2 + zco P ^ 2) with hζ
  set ν := ‖P‖ with hν
  have hνpos : 0 < ν := norm_pos_iff.2 hP
  have hr0 : 0 ≤ r := norm_nonneg _
  have hζ0 : 0 ≤ ζ := Real.sqrt_nonneg _
  have hζsq : ζ ^ 2 = tco P ^ 2 + zco P ^ 2 := Real.sq_sqrt (by positivity)
  have hνsq : ν ^ 2 = r ^ 2 + ζ ^ 2 := by rw [hν, norm_sq_split, hζsq]
  have ha1 : a < 1 := by nlinarith [sq_pos_of_pos hb]
  -- a lower bound for `⟪P, y⟫` on `P_a`, with `s = ‖x‖ + a`, `w = ‖(t,z)‖`
  have hlow : ∀ y ∈ publicSummand d a, ∃ s w : ℝ, a ≤ s ∧ 0 ≤ w ∧ s ^ 2 + w ^ 2 ≤ 1 ∧
      -(r * (s - a) + ζ * w) ≤ ⟪P, y⟫_ℝ := by
    intro y hy
    simp only [publicSummand, Set.mem_ofPred_eq] at hy
    refine ⟨‖horV y‖ + a, Real.sqrt (tco y ^ 2 + zco y ^ 2), by linarith [norm_nonneg (horV y)],
      Real.sqrt_nonneg _, ?_, ?_⟩
    · rw [norm_horV, Real.sq_sqrt (by positivity)]; linarith [hy]
    · rw [inner_split]
      have h1 : -(r * ‖horV y‖) ≤ ⟪horV P, horV y⟫_ℝ := by
        have := abs_real_inner_le_norm (horV P) (horV y); rw [hr]
        linarith [neg_abs_le ⟪horV P, horV y⟫_ℝ]
      have h2 : -(ζ * Real.sqrt (tco y ^ 2 + zco y ^ 2)) ≤ tco P * tco y + zco P * zco y := by
        have := cs2 (-tco P) (-zco P) (tco y) (zco y)
        rw [show (-tco P) ^ 2 + (-zco P) ^ 2 = tco P ^ 2 + zco P ^ 2 by ring] at this
        linarith
      have e : ‖horV y‖ + a - a = ‖horV y‖ := by ring
      rw [e]; linarith
  by_cases hcase : a * ν < r
  · have hpc : pubCand a b P =
        mkL (fun i => -((1 / ν - a / r) * hor P i)) (-(tco P / ν)) (-(zco P / ν)) := by
      unfold pubCand; split_ifs with h
      · rfl
      · exact absurd hcase h
    have hrpos : 0 < r := lt_of_le_of_lt (by positivity) hcase
    have hcoef : 0 ≤ 1 / ν - a / r := by
      rw [sub_nonneg, div_le_div_iff₀ hrpos hνpos]; linarith
    have hnx : ‖horV (pubCand a b P)‖ = (1 / ν - a / r) * r := by
      rw [hpc]
      have : horV (mkL (fun i => -((1 / ν - a / r) * hor P i)) (-(tco P / ν)) (-(zco P / ν)) : Lifted d)
          = -((1 / ν - a / r) • horV P) := by ext i; simp [horV]
      rw [this, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg hcoef]
    have hval : ⟪P, pubCand a b P⟫_ℝ = -(ν - a * r) := by
      rw [hpc, inner_split]
      have : horV (mkL (fun i => -((1 / ν - a / r) * hor P i)) (-(tco P / ν)) (-(zco P / ν)) : Lifted d)
          = -((1 / ν - a / r) • horV P) := by ext i; simp [horV]
      rw [this, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
      simp only [tco_mkL, zco_mkL]
      rw [← hr]
      field_simp
      nlinarith [hνsq, hζsq]
    refine ⟨?_, fun y hy => ?_⟩
    · simp only [publicSummand, Set.mem_ofPred_eq]
      rw [← norm_horV, hnx, hpc]; simp only [tco_mkL, zco_mkL]
      have e1 : (1 / ν - a / r) * r + a = r / ν := by field_simp; ring
      rw [e1]
      have : (r / ν) ^ 2 + (-(tco P / ν)) ^ 2 + (-(zco P / ν)) ^ 2 = (r ^ 2 + ζ ^ 2) / ν ^ 2 := by
        rw [hζsq]; field_simp; ring
      rw [this, ← hνsq, div_self (by positivity)]
    · obtain ⟨s, w, hs, hw, hsw, hle⟩ := hlow y hy
      have hcs := cs2 r ζ s w
      have hrζ : Real.sqrt (r ^ 2 + ζ ^ 2) = ν := by rw [← hνsq, Real.sqrt_sq hνpos.le]
      have hsw' : Real.sqrt (s ^ 2 + w ^ 2) ≤ 1 := by
        rw [Real.sqrt_le_one]; exact hsw
      rw [hrζ] at hcs
      have : r * s + ζ * w ≤ ν := hcs.trans (by nlinarith [Real.sqrt_nonneg (s ^ 2 + w ^ 2)])
      rw [hval]; linarith
  · have hpc : pubCand a b P = mkL (fun _ => 0) (-(b * tco P / ζ)) (-(b * zco P / ζ)) := by
      unfold pubCand; split_ifs with h
      · exact absurd h hcase
      · rfl
    have hrle : r ≤ a * ν := le_of_not_gt hcase
    have hζpos : 0 < ζ := by
      by_contra h
      have hζ0' : ζ = 0 := le_antisymm (le_of_not_gt h) hζ0
      have : ν ^ 2 = r ^ 2 := by rw [hνsq, hζ0']; ring
      have hνr : ν = r := by nlinarith
      nlinarith
    refine ⟨?_, fun y hy => ?_⟩
    · simp only [publicSummand, Set.mem_ofPred_eq, hpc, hor_mkL, tco_mkL, zco_mkL]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero,
        Real.sqrt_zero, zero_add]
      have : (-(b * tco P / ζ)) ^ 2 + (-(b * zco P / ζ)) ^ 2 = b ^ 2 := by
        field_simp; nlinarith [hζsq]
      nlinarith
    · obtain ⟨s, w, hs, hw, hsw, hle⟩ := hlow y hy
      have hval : ⟪P, pubCand a b P⟫_ℝ = -(b * ζ) := by
        rw [hpc, inner_split]
        have : horV (mkL (fun _ => (0:ℝ)) (-(b * tco P / ζ)) (-(b * zco P / ζ)) : Lifted d) = 0 := by
          ext i; simp [horV]
        rw [this, inner_zero_right]; simp only [tco_mkL, zco_mkL]
        field_simp; nlinarith [hζsq]
      -- tangent line at `(a,b)`
      have htan : a * s + b * w ≤ 1 := by
        have := cs2 a b s w
        rw [hab, Real.sqrt_one, one_mul] at this
        exact this.trans (Real.sqrt_le_one.2 hsw)
      have hrb : r * b ≤ a * ζ := by
        have h1 : (r * b) ^ 2 ≤ (a * ζ) ^ 2 := by nlinarith [hνsq, hab]
        exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 h1
      have key : r * (s - a) + ζ * w ≤ b * ζ := by
        have h1 : b * (r * (s - a) + ζ * w) ≤ b * (b * ζ) := by nlinarith
        exact le_of_mul_le_mul_left h1 hb
      rw [hval]; linarith



section Unique
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- On a strongly convex set, a nonzero linear function has at most one minimizer. -/
theorem curved_min_unique {S : Set E} {β : ℝ} (hβ : 0 < β) (hS : Curved S β) {P x z : E}
    (hP : P ≠ 0) (hx : x ∈ S) (hz : z ∈ S) (hxm : ∀ y ∈ S, ⟪P, x⟫_ℝ ≤ ⟪P, y⟫_ℝ)
    (hzm : ∀ y ∈ S, ⟪P, z⟫_ℝ ≤ ⟪P, y⟫_ℝ) : x = z := by
  by_contra hne
  have hxz : 0 < ‖x - z‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  set r := β / 2 * (1/2) * (1 - 1/2) * ‖x - z‖ ^ 2 with hr
  have hrpos : 0 < r := by positivity
  have hPn : 0 < ‖P‖ := norm_pos_iff.2 hP
  set m := (1 - (1/2:ℝ)) • x + (1/2:ℝ) • z with hm
  set y := m - (r / ‖P‖) • P with hy
  have hball : y ∈ Metric.closedBall m r := by
    rw [Metric.mem_closedBall, dist_eq_norm, hy, sub_sub_cancel_left, norm_neg, norm_smul,
      Real.norm_eq_abs, abs_of_pos (by positivity)]
    field_simp; rfl
  have hyS : y ∈ S := hS x hx z hz (1/2) ⟨by norm_num, by norm_num⟩ hball
  have heq : ⟪P, x⟫_ℝ = ⟪P, z⟫_ℝ := le_antisymm (hxm z hz) (hzm x hx)
  have hval : ⟪P, y⟫_ℝ = ⟪P, x⟫_ℝ - r * ‖P‖ := by
    rw [hy, hm, inner_sub_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq, ← heq]
    field_simp; ring
  have := hxm y hyS
  rw [hval] at this
  nlinarith
end Unique

theorem liftAnswer_min {d : ℕ} (π : Equiv.Perm (Fin d)) {a b η R : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a ^ 2 + b ^ 2 = 1) (hη : η ∈ Set.Icc (0:ℝ) 1) (hR : 0 ≤ R) (P : Lifted d) (hP : P ≠ 0) :
    liftAnswer (hardC d) a b η R P (concreteLMO d π (fun i => hor P i)) ∈
        liftedBody (permutedHardWeight d π) a b (hardC d) η R ∧
      ∀ y ∈ liftedBody (permutedHardWeight d π) a b (hardC d) η R,
        ⟪P, liftAnswer (hardC d) a b η R P (concreteLMO d π (fun i => hor P i))⟫_ℝ ≤ ⟪P, y⟫_ℝ := by
  obtain ⟨hHm, hHmin⟩ := hidCand_min π ha hb.le P hP
  obtain ⟨hPm, hPmin⟩ := pubCand_min ha.le hb hab P hP
  have e : liftAnswer (hardC d) a b η R P (concreteLMO d π (fun i => hor P i)) =
      R • (η • hidCand (hardC d) a b P (concreteLMO d π (fun i => hor P i)) + (1 - η) • pubCand a b P) := by
    simp [liftAnswer, hP]
  rw [e]
  refine ⟨Set.smul_mem_smul_set ⟨_, hHm, _, hPm, rfl⟩, ?_⟩
  rintro _ ⟨_, ⟨h, hh, q, hq, rfl⟩, rfl⟩
  simp only [inner_smul_right, inner_add_right]
  apply mul_le_mul_of_nonneg_left _ hR
  exact add_le_add (mul_le_mul_of_nonneg_left (hHmin h hh) hη.1)
    (mul_le_mul_of_nonneg_left (hPmin q hq) (sub_nonneg.2 hη.2))

/-- **`lem:simulate`.** For the lifted family, every exact linear minimization oracle of `K_π`
that answers the zero direction by `0` is a fixed public function of the direction and of the
single original answer `LMO_{S_π}(p)` at its horizontal part `p`. -/
theorem lifted_lmo_eq {d : ℕ} (hd : 0 < d) (π : Equiv.Perm (Fin d)) {a b η R : ℝ} (ha : 0 < a)
    (hb : 0 < b) (hab : a ^ 2 + b ^ 2 = 1) (hη : η ∈ Set.Icc (0:ℝ) 1) (hR : 0 < R)
    (O : Lifted d → Lifted d)
    (hO : ∀ P, O P ∈ liftedBody (permutedHardWeight d π) a b (hardC d) η R ∧
      ∀ y ∈ liftedBody (permutedHardWeight d π) a b (hardC d) η R, ⟪P, O P⟫_ℝ ≤ ⟪P, y⟫_ℝ)
    (hO0 : O 0 = 0) (P : Lifted d) :
    O P = liftAnswer (hardC d) a b η R P (concreteLMO d π (fun i => hor P i)) := by
  by_cases hP : P = 0
  · subst hP; rw [hO0]; simp [liftAnswer]
  · have hK := lifted_curved hd (fun i => hardWeight_nonneg d (π i)) ha.le hb.le hab
      (permutedHardWeight_normalization d π) hη hR (w := permutedHardWeight d π) (C := hardC d)
    obtain ⟨hm, hmin⟩ := liftAnswer_min π ha hb hab hη hR.le P hP
    exact curved_min_unique (by positivity) hK hP (hO P).1 hm (hO P).2 hmin


end Lemmata.LinearOracleStronglyConvex.Proof
