module

public import Lemmata.SparseEquilibria.LiftedSound

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The strict point of the lifted polytope (`app:score`, linear implementation)

"A strict point of the lifted polytope is obtained from the strict law, uniform `d_w`, loose
scores, `t_v = 0` and `h_v = 1`; to make the multipliers strict, subtract an inverse-polynomial
multiple of `1 + Σ_j g_j` from `a_v h_v − ⟨w, a_v t_v⟩_n`, dualize, and add the multiple back."

* `strict_mult`: for `P ⊆ [0,1]^n` nonempty there are multipliers `μ_j ≥ ε` with
  `Σ_j μ_j α_j = 0` and `Σ_j μ_j β_j ≤ 1/2`, where `ε = 1/(2(Σ_{j,i}|α_{ji}| + Σ_j|β_j| + 1))`
  (LP duality applied to `−ε Σ_j α_j`, then `ε` added back);
* `StrictLift R A L δ p`: `p` satisfies every constraint of `InLift`, and every inequality with
  slack at least `δ`;
* **`strict_point`**: if `w⁰` has slack `ζ > 0` in every row of `P ⊆ [0,1]^n` and `A w⁰ ∈ [0,2]^n`,
  the lifted polytope has a strict point with slack `δ = 4^{-H} · min(ζ, ε, 2^{-2k_H-2})`: the law
  realizing the constant field `A w⁰`, `x_v = w⁰`, `t_v = 0`, `h_v = 1`, `d_w` uniform on `F_w`,
  every scaled score `a_v (m_𝒜 + 1/2)`, multipliers `a_v μ_j` and `a_v (1 − Σ_j μ_j β_j)`.
-/

open Real Finset
open scoped Classical
noncomputable section
open Lemmata.PolyhedralPPAD
namespace Lemmata.SparseEquilibria.Exchange
open Lemmata.SparseEquilibria.Info Lemmata.SparseEquilibria.Sparse

variable {n H m : ℕ}

/-! ### Strict multipliers -/

/-- `Σ_{j,i} |α_{ji}| + Σ_j |β_j|`. -/
def Rows.mass (R : Rows n m) : ℝ := (∑ j, ∑ i, |R.α j i|) + ∑ j, |R.β j|

lemma Rows.mass_nonneg (R : Rows n m) : 0 ≤ R.mass := by
  unfold Rows.mass; positivity

/-- The margin `ε = 1/(2(mass + 1))` of the strict multipliers. -/
def Rows.eps (R : Rows n m) : ℝ := 1 / (2 * (R.mass + 1))

lemma Rows.eps_pos (R : Rows n m) : 0 < R.eps := by
  unfold Rows.eps; have := R.mass_nonneg; positivity

/-- **Strict multipliers of `h = 1`, `t = 0`.** -/
theorem strict_mult (R : Rows n m) (hP : ∀ x ∈ R.poly, ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (hne : R.poly.Nonempty) :
    ∃ μ : Fin m → ℝ, (∀ j, R.eps ≤ μ j) ∧ (∀ i, ∑ j, μ j * R.α j i = 0) ∧
      ∑ j, μ j * R.β j ≤ 1 / 2 := by
  set ε := R.eps
  have hε := R.eps_pos
  set S := ∑ j, ∑ i, |R.α j i|
  obtain ⟨μ', hμ', ht, hh⟩ := Farkas.lp_dual R.α R.β (fun i => -(ε * ∑ j, R.α j i)) (ε * S)
    hne (fun w hw => by
      have e1 : ∀ i, -(ε * ∑ j, R.α j i) * w i = ∑ j, ε * -(R.α j i * w i) := fun i => by
        rw [neg_mul, mul_assoc, Finset.sum_mul, mul_sum, ← sum_neg_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      have e : ∑ i, -(ε * ∑ j, R.α j i) * w i = ε * ∑ j, ∑ i, -(R.α j i * w i) := by
        simp_rw [e1]
        rw [Finset.sum_comm, mul_sum]
        exact Finset.sum_congr rfl fun j _ => (mul_sum _ _ _).symm
      rw [e]
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => sum_le_sum fun i _ => ?_) hε.le
      have hw1 := hP w hw i
      calc -(R.α j i * w i) ≤ |R.α j i * w i| := neg_le_abs _
        _ = |R.α j i| * w i := by rw [abs_mul, abs_of_nonneg hw1.1]
        _ ≤ |R.α j i| * 1 := mul_le_mul_of_nonneg_left hw1.2 (abs_nonneg _)
        _ = |R.α j i| := mul_one _)
  refine ⟨fun j => μ' j + ε, fun j => by linarith [hμ' j], fun i => ?_, ?_⟩
  · simp only [add_mul, sum_add_distrib]
    rw [← ht i, ← mul_sum]; ring
  · simp only [add_mul, sum_add_distrib]
    have hB : ∑ j, ε * R.β j ≤ ε * ∑ j, |R.β j| := by
      rw [mul_sum]
      exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (le_abs_self _) hε.le
    have hm : ε * (S + ∑ j, |R.β j|) ≤ 1 / 2 := by
      have hpos : 0 < R.mass + 1 := by linarith [R.mass_nonneg]
      change 1 / (2 * (R.mass + 1)) * (S + ∑ j, |R.β j|) ≤ 1 / 2
      rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
      unfold Rows.mass
      linarith
    have : ∑ j, μ' j * R.β j + ∑ j, ε * R.β j ≤ ε * S + ε * ∑ j, |R.β j| := by linarith
    linarith [mul_add ε S (∑ j, |R.β j|)]

/-! ### Strictness -/

/-- The strict sign-piece bounds. -/
def signLinesS {ε m₀ M₀ : ℝ} (L : ScoreLines ε m₀ M₀) (σ : Bool) (δ g au a : ℝ) : Prop :=
  if σ then (∀ j, g + δ ≤ lineScaled (L.plus.A j) au a) ∧ a * L.plus.lo + δ ≤ g
  else (∀ j, g + δ ≤ lineScaled (L.minus.A j) au a) ∧ a * L.minus.lo + δ ≤ g

/-- A point of the lifted polytope at which every inequality has slack at least `δ`. -/
structure StrictLift (R : Rows n m) (A : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) {ε : ℝ}
    (L : ScoreLines ε (dLow H) (Fintype.card (Table H) + 1)) (δ : ℝ) (p : Lift n H m) : Prop where
  inLift : InLift R A L p
  law_low : ∀ ι θ, lawLow H + δ ≤ p.law ι θ
  mem : ∀ k ιp sp op j, ∑ i, R.α j i * p.X k ιp sp op i + δ ≤ R.β j * p.av k ιp sp op
  tlo : ∀ k ιp sp op i, -(3 * p.av k ιp sp op) + δ ≤ p.T k ιp sp op i
  thi : ∀ k ιp sp op i, p.T k ιp sp op i + δ ≤ 3 * p.av k ιp sp op
  hbox : ∀ k ιp sp op, p.hh k ιp sp op + δ ≤ 4 * p.av k ιp sp op
  mu0_pos : ∀ k ιp sp op, δ ≤ p.mu0 k ιp sp op
  mu_pos : ∀ k ιp sp op j, δ ≤ p.mu k ιp sp op j
  d_low : ∀ ι w φ, chi w φ = 1 → dLow H * reach (p.law ι) w.1 w.2 H + δ ≤ p.dd ι w φ
  gp_lines : ∀ k ιp sp op i σ, signLinesS L σ δ (p.gp k ιp sp op i σ)
    (p.X k ιp sp op i + p.T k ιp sp op i) (p.av k ιp sp op)
  gq_le : ∀ k ιp sp op i j, p.gq k ιp sp op i + δ ≤
    lineScaled (L.quad.A j) (p.X k ιp sp op i - p.T k ιp sp op i) (p.av k ιp sp op)
  gq_ge : ∀ k ιp sp op i, p.av k ιp sp op * L.quad.lo + δ ≤ p.gq k ιp sp op i
  rr_le : ∀ ι w φ, chi w φ = 1 → ∀ j, p.rr ι w φ + δ ≤
    lineScaled (L.rest.A j) (cardF w * p.dd ι w φ) (reach (p.law ι) w.1 w.2 H)
  rr_ge : ∀ ι w φ, chi w φ = 1 → reach (p.law ι) w.1 w.2 H * L.rest.lo + δ ≤ p.rr ι w φ

/-! ### The strict point -/

lemma one_le_cardF (w : Signs H × Signs H) : 1 ≤ cardF w := by
  obtain ⟨φ, hφ⟩ : ∃ φ : Table H, chi w φ = 1 :=
    ⟨fun j _ => w.2 j, by
      unfold chi; rw [if_pos (show Agrees (fun j _ => w.2 j) w.2 w.1 H from fun _ _ => rfl)]⟩
  exact cardF_ge_one hφ

/-- Every line of a family is at least `m_𝒜 + 1` on its interval. -/
lemma Lines.lo_add_one_le {f : ℝ → ℝ} {l r ε : ℝ} (F : Lines f l r ε) {u : ℝ}
    (hu : u ∈ Set.Icc l r) (j : Fin F.N) : F.lo + 1 ≤ lineEval (F.A j) u := by
  unfold Lines.lo
  have h1 : (univ.inf' ⟨⟨0, F.pos⟩, mem_univ _⟩ fun j =>
      Min.min (lineEval (F.A j) l) (lineEval (F.A j) r)) ≤
      Min.min (lineEval (F.A j) l) (lineEval (F.A j) r) := inf'_le _ (mem_univ j)
  linarith [line_ge_min (F.A j) hu]

/-- The slack of the strict point. -/
def strictSlack (H : ℕ) (ζ ε : ℝ) : ℝ := (1 / 4 : ℝ) ^ H * Min.min (Min.min ζ ε) (dLow H)

section Strict
variable {R : Rows n m} {A : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)} {εL : ℝ}
  (L : ScoreLines εL (dLow H) (Fintype.card (Table H) + 1)) (hn : 0 < n)
  {w₀ : Fin n → ℝ} {ζ : ℝ} (hw₀ : ∀ j, ∑ i, R.α j i * w₀ i + ζ ≤ R.β j) (hζ : 0 < ζ)
  (hA0 : ∀ i, 0 ≤ A w₀ i ∧ A w₀ i ≤ 2)

include hw₀ hζ in
lemma w0_mem : w₀ ∈ R.poly := fun j => by linarith [hw₀ j]

include hA0 in
lemma A0_abs (i : Fin n) : |A w₀ i| ≤ 4 := abs_le.mpr ⟨by linarith [(hA0 i).1], by linarith [(hA0 i).2]⟩

include hA0 in
/-- The strict law: the constant field `A w⁰` realized. -/
def strictLaw : ActionLaw n H := realize (fun _ _ _ _ i => A w₀ i) (fun _ _ _ _ i => A0_abs hA0 i)

/-- The strict scorer: `x = w⁰`, `t = 0`, `h = 1`, `d_w` uniform on the cell. -/
def strictScorer (a : ActionLaw n H) (hw : ∀ i, 0 ≤ w₀ i ∧ w₀ i ≤ 1) : Scorer a where
  x _ _ _ _ := w₀
  t _ _ _ _ _ := 0
  h _ _ _ _ := 1
  d _ w _ := 1 / cardF w
  d_pos _ w _ := by have := one_le_cardF w; positivity
  d_sum _ w := by
    rw [← sum_mul, mul_one_div]
    exact div_self (by have := one_le_cardF w; unfold cardF at this; linarith)
  bound _ _ _ _ i := by rw [add_zero]; exact abs_le.mpr ⟨by linarith [(hw i).1], by linarith [(hw i).2]⟩

/-- The strict strategy (exact scores; only its law and scorer are used). -/
def strictStrat (hw : ∀ i, 0 ≤ w₀ i ∧ w₀ i ≤ 1) : Strat n H :=
  let a := strictLaw hA0
  let S := strictScorer (w₀ := w₀) a hw
  ⟨a, S, ⟨exactSign S, fun ι w φ => log (cardF w * S.d ι w φ), fun _ _ _ _ _ _ => le_rfl,
    fun _ _ _ => le_rfl⟩⟩

lemma lawLow_two_le : 2 * lawLow H ≤ (3 / 8 : ℝ) ^ (2 ^ H - 1) := by
  unfold lawLow
  calc 2 * (2 : ℝ)⁻¹ ^ (2 * (2 ^ H - 1) + 1) = (1 / 4 : ℝ) ^ (2 ^ H - 1) := by
        rw [pow_succ, pow_mul]; norm_num; ring
    _ ≤ (3 / 8 : ℝ) ^ (2 ^ H - 1) := pow_le_pow_left₀ (by norm_num) (by norm_num) _

lemma uniform_ge (w : Signs H × Signs H) : 2 * dLow H ≤ 1 / cardF w := by
  have h1 := cardF_le w
  have h2 := one_le_cardF w
  rw [card_table] at h1
  push_cast at h1
  set k := 2 ^ H - 1
  have e : 2 * dLow H = (2 : ℝ)⁻¹ ^ (2 * k + 1) := by unfold dLow; rw [pow_succ]; ring
  rw [e]
  calc (2 : ℝ)⁻¹ ^ (2 * k + 1) ≤ (2 : ℝ)⁻¹ ^ k :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    _ = 1 / 2 ^ k := by rw [inv_pow, one_div]
    _ ≤ 1 / cardF w := one_div_le_one_div_of_le (by linarith) h1

include hw₀ hζ hA0 in
lemma strict_legal (hP : ∀ x ∈ R.poly, ∀ i, 0 ≤ x i ∧ x i ≤ 1) :
    Legal R.poly A (strictStrat (H := H) hA0 (fun i => hP _ (w0_mem hw₀ hζ) i)) where
  density ι θ := by
    have h := (realize_bounds (fun _ _ _ _ i => A w₀ i) (fun _ _ _ _ i => A0_abs hA0 i)
      (fun _ _ _ _ i => hA0 i) ι θ).1
    have := lawLow_two_le (H := H)
    have := lawLow_pos (H := H)
    change lawLow H ≤ (strictLaw hA0).law ι θ
    unfold strictLaw; linarith
  field _ _ _ _ := rfl
  mem _ _ _ _ := w0_mem hw₀ hζ
  tbox _ _ _ _ _ := by simp [strictStrat, strictScorer]
  hbox _ _ _ _ := by simp [strictStrat, strictScorer]
  support _ _ _ _ w _ := by simp [strictStrat, strictScorer, ipn]
  dlow _ w _ _ := by
    have := uniform_ge (H := H) w
    have := dLow_pos (H := H)
    change dLow H ≤ 1 / cardF w
    linarith

variable (hP : ∀ x ∈ R.poly, ∀ i, 0 ≤ x i ∧ x i ≤ 1)

/-- The strict multipliers (chosen). -/
def strictMu (hP : ∀ x ∈ R.poly, ∀ i, 0 ≤ x i ∧ x i ≤ 1) (hne : R.poly.Nonempty) : Fin m → ℝ :=
  (strict_mult R hP hne).choose

include hw₀ hζ hA0 hP in
/-- **The strict point.** -/
def strictPt : Lift n H m :=
  let σ := strictStrat hA0 (fun i => hP _ (w0_mem hw₀ hζ) i)
  let p := encode (R := R) L hn σ
  let μ := strictMu hP ⟨w₀, w0_mem hw₀ hζ⟩
  { p with
    mu0 := fun k ιp sp op => p.av k ιp sp op * (1 - ∑ j, μ j * R.β j)
    mu := fun k ιp sp op j => p.av k ιp sp op * μ j
    gp := fun k ιp sp op _ χ => p.av k ιp sp op * ((if χ then L.plus.lo else L.minus.lo) + 1 / 2)
    gq := fun k ιp sp op _ => p.av k ιp sp op * (L.quad.lo + 1 / 2)
    rr := fun ι w φ => if chi w φ = 1 then
      reach (σ.a.law ι) w.1 w.2 H * (L.rest.lo + 1 / 2) else 0 }

lemma strictSlack_le {ζ ε : ℝ} : strictSlack H ζ ε ≤ (1 / 4 : ℝ) ^ H * ζ ∧
    strictSlack H ζ ε ≤ (1 / 4 : ℝ) ^ H * ε ∧ strictSlack H ζ ε ≤ (1 / 4 : ℝ) ^ H * dLow H := by
  unfold strictSlack
  have hc : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ H := by positivity
  refine ⟨mul_le_mul_of_nonneg_left ?_ hc, mul_le_mul_of_nonneg_left ?_ hc,
    mul_le_mul_of_nonneg_left (min_le_right _ _) hc⟩
  · exact (min_le_left _ _).trans (min_le_left _ _)
  · exact (min_le_left _ _).trans (min_le_right _ _)

lemma dLow_le_half : dLow H ≤ 1 / 2 := by
  unfold dLow
  calc (2 : ℝ)⁻¹ ^ (2 * (2 ^ H - 1) + 2) ≤ (2 : ℝ)⁻¹ ^ 1 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    _ = 1 / 2 := by norm_num

include hw₀ hζ hA0 hP in
/-- **The strict point of the lifted polytope**, with slack `4^{-H} min(ζ, ε, 2^{-2k_H-2})`. -/
theorem strict_point :
    StrictLift R A L (strictSlack H ζ R.eps) (strictPt L hn hw₀ hζ hA0 hP) := by
  set σ := strictStrat (H := H) hA0 (fun i => hP _ (w0_mem hw₀ hζ) i) with hσ
  have hne : R.poly.Nonempty := ⟨w₀, w0_mem hw₀ hζ⟩
  have hin : InLift R A L (encode (R := R) L hn σ) := encode_in hP hne (strict_legal hw₀ hζ hA0 hP)
  set μ := strictMu hP hne with hμdef
  have hμ : (∀ j, R.eps ≤ μ j) ∧ (∀ i, ∑ j, μ j * R.α j i = 0) ∧ ∑ j, μ j * R.β j ≤ 1 / 2 :=
    (strict_mult R hP hne).choose_spec
  set p := strictPt L hn hw₀ hζ hA0 hP with hp
  set δ := strictSlack H ζ R.eps
  set c : ℝ := (1 / 4 : ℝ) ^ H
  obtain ⟨hδζ, hδε, hδd⟩ := strictSlack_le (H := H) (ζ := ζ) (ε := R.eps)
  have hc : c ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hcp : 0 < c := by positivity
  have hdl := dLow_le_half (H := H)
  have hdp := dLow_pos (H := H)
  have hδc : δ ≤ c / 2 := by nlinarith
  have hδ0 : 0 ≤ δ := mul_nonneg hcp.le
    (le_min (le_min hζ.le R.eps_pos.le) hdp.le)
  have hav : ∀ k ιp sp op, c ≤ p.av k ιp sp op := by
    intro k ιp sp op
    change c ≤ reach (σ.a.law (extend ιp ⟨0, hn⟩)) (extend sp false) (extend op false) k.val
    calc c ≤ (1 / 4 : ℝ) ^ k.val := pow_le_pow_of_le_one (by norm_num) (by norm_num) k.isLt.le
      _ ≤ _ := σ.a.reach_lower _ _ _ _ k.isLt.le
  have hrw : ∀ ι (w : Signs H × Signs H), c ≤ reach (p.law ι) w.1 w.2 H :=
    fun ι w => σ.a.reach_lower ι w.1 w.2 H le_rfl
  have hX : ∀ k ιp sp op i, p.X k ιp sp op i = p.av k ιp sp op * w₀ i := fun _ _ _ _ _ => rfl
  have hT : ∀ k ιp sp op i, p.T k ιp sp op i = 0 := fun _ _ _ _ _ => mul_zero _
  have hh : ∀ k ιp sp op, p.hh k ιp sp op = p.av k ιp sp op := fun _ _ _ _ => mul_one _
  have hdd : ∀ ι w φ, chi w φ = 1 → p.dd ι w φ = reach (p.law ι) w.1 w.2 H * (1 / cardF w) :=
    fun ι w φ h => by change (if chi w φ = 1 then _ else _) = _; rw [if_pos h]; rfl
  have hw01 : ∀ i, 0 ≤ w₀ i ∧ w₀ i ≤ 1 := fun i => hP _ (w0_mem hw₀ hζ) i
  have hu4 : ∀ i, w₀ i ∈ Set.Icc (-4 : ℝ) 4 := fun i =>
    ⟨by linarith [(hw01 i).1], by linarith [(hw01 i).2]⟩
  have hu12 : ∀ i, w₀ i ∈ Set.Icc (-12 : ℝ) 12 := fun i =>
    ⟨by linarith [(hw01 i).1], by linarith [(hw01 i).2]⟩
  have hone : (1 : ℝ) ∈ Set.Icc (dLow H) (Fintype.card (Table H) + 1) :=
    ⟨by linarith, by have := (Nat.cast_nonneg (Fintype.card (Table H)) : (0 : ℝ) ≤ _); linarith⟩
  have hcard : ∀ w : Signs H × Signs H, cardF w * (1 / cardF w) = 1 := fun w => by
    have := one_le_cardF w; field_simp
  -- the strict sign/quad/rest bounds
  have hsign : ∀ k ιp sp op i χ, signLinesS L χ δ (p.gp k ιp sp op i χ)
      (p.X k ιp sp op i + p.T k ιp sp op i) (p.av k ιp sp op) := by
    intro k ιp sp op i χ
    have ha := hav k ιp sp op
    rw [hX, hT, add_zero]
    change signLinesS L χ δ (p.av k ιp sp op * ((if χ then L.plus.lo else L.minus.lo) + 1 / 2)) _ _
    cases χ
    · simp only [signLinesS, Bool.false_eq_true, ↓reduceIte]
      refine ⟨fun j => ?_, by nlinarith⟩
      rw [← scaled_line]
      have := L.minus.lo_add_one_le (hu4 i) j
      nlinarith
    · simp only [signLinesS, ↓reduceIte]
      refine ⟨fun j => ?_, by nlinarith⟩
      rw [← scaled_line]
      have := L.plus.lo_add_one_le (hu4 i) j
      nlinarith
  have hgq : ∀ k ιp sp op i j, p.gq k ιp sp op i + δ ≤
      lineScaled (L.quad.A j) (p.X k ιp sp op i - p.T k ιp sp op i) (p.av k ιp sp op) := by
    intro k ιp sp op i j
    have ha := hav k ιp sp op
    rw [hX, hT, sub_zero, ← scaled_line]
    change p.av k ιp sp op * (L.quad.lo + 1 / 2) + δ ≤ _
    have := L.quad.lo_add_one_le (hu12 i) j
    nlinarith
  have hgq' : ∀ k ιp sp op i, p.av k ιp sp op * L.quad.lo + δ ≤ p.gq k ιp sp op i := by
    intro k ιp sp op i
    have ha := hav k ιp sp op
    change _ ≤ p.av k ιp sp op * (L.quad.lo + 1 / 2)
    nlinarith
  have hrr : ∀ ι w φ, chi w φ = 1 → ∀ j, p.rr ι w φ + δ ≤
      lineScaled (L.rest.A j) (cardF w * p.dd ι w φ) (reach (p.law ι) w.1 w.2 H) := by
    intro ι w φ h j
    have hr := hrw ι w
    rw [hdd ι w φ h, show cardF w * (reach (p.law ι) w.1 w.2 H * (1 / cardF w)) =
      reach (p.law ι) w.1 w.2 H * (cardF w * (1 / cardF w)) by ring, hcard, ← scaled_line]
    change (if chi w φ = 1 then reach (p.law ι) w.1 w.2 H * (L.rest.lo + 1 / 2) else 0) + δ ≤ _
    rw [if_pos h]
    have := L.rest.lo_add_one_le hone j
    nlinarith
  have hrr' : ∀ ι w φ, chi w φ = 1 → reach (p.law ι) w.1 w.2 H * L.rest.lo + δ ≤ p.rr ι w φ := by
    intro ι w φ h
    have hr := hrw ι w
    change _ ≤ (if chi w φ = 1 then reach (p.law ι) w.1 w.2 H * (L.rest.lo + 1 / 2) else 0)
    rw [if_pos h]
    nlinarith
  have hmu0 : ∀ k ιp sp op, δ ≤ p.mu0 k ιp sp op := by
    intro k ιp sp op
    have ha := hav k ιp sp op
    change δ ≤ p.av k ιp sp op * (1 - ∑ j, μ j * R.β j)
    nlinarith [hμ.2.2]
  have hmu : ∀ k ιp sp op j, δ ≤ p.mu k ιp sp op j := by
    intro k ιp sp op j
    have ha := hav k ιp sp op
    change δ ≤ p.av k ιp sp op * μ j
    have := hμ.1 j
    have hε := R.eps_pos
    nlinarith
  refine
  { inLift :=
    { law_low := hin.law_low
      law_sum := hin.law_sum
      reach_eq := hin.reach_eq
      plus := hin.plus
      mem := hin.mem
      tlo := hin.tlo
      thi := hin.thi
      hbox := hin.hbox
      mu0_nonneg := fun k ιp sp op => le_trans (by nlinarith) (hmu0 k ιp sp op)
      mu_nonneg := fun k ιp sp op j => le_trans (by nlinarith) (hmu k ιp sp op j)
      dual_t := fun k ιp sp op i => by
        rw [hT, zero_div]
        change (0 : ℝ) = ∑ j, p.av k ιp sp op * μ j * R.α j i
        simp_rw [mul_assoc]; rw [← mul_sum, hμ.2.1 i, mul_zero]
      dual_h := fun k ιp sp op => by
        rw [hh]
        change p.av k ιp sp op = p.av k ιp sp op * (1 - ∑ j, μ j * R.β j) +
          ∑ j, p.av k ιp sp op * μ j * R.β j
        simp_rw [mul_assoc]; rw [← mul_sum]; ring
      d_low := hin.d_low
      d_off := hin.d_off
      d_sum := hin.d_sum
      gp_lines := fun k ιp sp op i χ => by
        have := hsign k ιp sp op i χ
        cases χ
        · simp only [signLinesS, signLines, Bool.false_eq_true, ↓reduceIte] at this ⊢
          exact ⟨fun j => by linarith [this.1 j], by linarith [this.2]⟩
        · simp only [signLinesS, signLines, ↓reduceIte] at this ⊢
          exact ⟨fun j => by linarith [this.1 j], by linarith [this.2]⟩
      gq_le := fun k ιp sp op i j => by linarith [hgq k ιp sp op i j]
      gq_ge := fun k ιp sp op i => by linarith [hgq' k ιp sp op i]
      rr_le := fun ι w φ h j => by linarith [hrr ι w φ h j]
      rr_ge := fun ι w φ h => by linarith [hrr' ι w φ h]
      rr_off := fun ι w φ h => by
        change (if chi w φ = 1 then _ else _) = _
        rw [if_neg (by rw [h]; norm_num)] }
    law_low := fun ι θ => by
      change lawLow H + δ ≤ (strictLaw (H := H) hA0).law ι θ
      have h := (realize_bounds (fun _ _ _ _ i => A w₀ i) (fun _ _ _ _ i => A0_abs hA0 i)
        (fun _ _ _ _ i => hA0 i) ι θ).1
      have := lawLow_two_le (H := H)
      have := dLow_le_lawLow (H := H)
      unfold strictLaw
      nlinarith
    mem := fun k ιp sp op j => by
      have ha := hav k ιp sp op
      simp_rw [hX, mul_left_comm (R.α j _), ← mul_sum]
      have := hw₀ j
      nlinarith
    tlo := fun k ιp sp op i => by rw [hT]; nlinarith [hav k ιp sp op]
    thi := fun k ιp sp op i => by rw [hT]; nlinarith [hav k ιp sp op]
    hbox := fun k ιp sp op => by rw [hh]; nlinarith [hav k ιp sp op]
    mu0_pos := hmu0
    mu_pos := hmu
    d_low := fun ι w φ h => by
      rw [hdd ι w φ h]
      have := uniform_ge (H := H) w
      have hr := hrw ι w
      nlinarith
    gp_lines := hsign
    gq_le := hgq
    gq_ge := hgq'
    rr_le := hrr
    rr_ge := hrr' }

end Strict

end Lemmata.SparseEquilibria.Exchange
