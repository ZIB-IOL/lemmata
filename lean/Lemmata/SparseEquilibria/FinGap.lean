module

public import Lemmata.SparseEquilibria.FinDecode

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Decoding `thm:finite`: the gap of the decoded points

"Compare in the game `eq:game` with arbitrary powers `p(z₁)^{⊗λ}` for the row and `p(z₂)^{⊗λ}`
for the column player. The two actual `Ψ` terms cancel in the summed gap and both deviating `Ψ`
terms vanish. Divide by `ε`. Moving the two actual losses and the two deviation losses to `π̃`
costs at most `6D̄ν` in total. Now use the replacements and `eq:letter`; the constant shifts `B`
cancel. … `gap(X,Y) ≤ 2e₀ + 6D̄ν + C²T/(2√λ) < 1` once `λ ≥ 4C⁴T²`."

Generic (a finite `ι`):

* `gap_avg`: a summed-gap bound averaged over laws `a` (rows) and `b` (columns);
* **`gap_cancel`**: for `A = Ψ − εG₁`, `B = −Ψ − εG₂`, `Ψ` symmetric, `Ψa = Ψb = 0`, `ε > 0`:
  `E_μ(G₁+G₂) − E_{a⊗q} G₁ − E_{p⊗b} G₂ ≤ 2e₀`;
* `move_bound`: `|E_μ G − E_ν G| ≤ D Σ|μ − ν|` for `0 ≤ G ≤ D`; `prod_l1`.

For `thm:finite`:

* **`fin_gap`**: for a joint law of strings of summed gap at most `2εe₀` and rank at most `T`, the
  decoded points `X s = finX p̃ s`, `Y t = finX q̃ t` of the repaired marginals satisfy, for every
  `z₁, z₂ ∈ S`, the gap bound of `thm:tables` for the repaired table `μ̃` with right side
  `2e₀ + 6D̄ν + 2D̄·2T/(8m̄√λ)`.
-/

open Real Finset
open scoped Classical
noncomputable section
open Lemmata.PolyhedralPPAD
namespace Lemmata.SparseEquilibria.Exchange
open Lemmata.SparseEquilibria.Info Lemmata.SparseEquilibria.Sparse Lemmata.PolyhedralPPAD.MinMax

section Generic
variable {ι : Type*} [Fintype ι]

/-- A summed-gap bound averaged over laws `a` of row and `b` of column deviations. -/
lemma gap_avg {A B μ : ι → ι → ℝ} {δ : ℝ} (h : SumGapLE A B μ δ) {a b : ι → ℝ} (ha : IsLaw a)
    (hb : IsLaw b) :
    (∑ i, a i * ∑ j', A i j' * colM μ j') + (∑ j, b j * ∑ i', rowM μ i' * B i' j) -
      pay A μ - pay B μ ≤ δ := by
  have h1 : ∀ i, (∑ j', A i j' * colM μ j' - pay A μ) +
      ∑ j, b j * (∑ i', rowM μ i' * B i' j - pay B μ) ≤ δ :=
    fun i => avg_bound hb (h i)
  have h2 := avg_bound ha (c := ∑ j, b j * (∑ i', rowM μ i' * B i' j - pay B μ)) (δ := δ)
    (f := fun i => ∑ j', A i j' * colM μ j' - pay A μ) (fun i => by linarith [h1 i])
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, ha.2, hb.2, one_mul] at h2
  linarith

/-- **The `Ψ` terms cancel.** -/
theorem gap_cancel {Ψ G₁ G₂ μ : ι → ι → ℝ} {ε e₀ : ℝ} (hε : 0 < ε) (hΨ : ∀ i j, Ψ i j = Ψ j i)
    {a b : ι → ℝ} (ha : IsLaw a) (hb : IsLaw b) (hΨa : ∀ i, mv Ψ a i = 0)
    (hΨb : ∀ i, mv Ψ b i = 0)
    (h : SumGapLE (fun i j => Ψ i j - ε * G₁ i j) (fun i j => -Ψ i j - ε * G₂ i j) μ
      (2 * ε * e₀)) :
    (∑ i, ∑ j, μ i j * (G₁ i j + G₂ i j)) - (∑ i, ∑ j, a i * colM μ j * G₁ i j) -
      (∑ i, ∑ j, rowM μ i * b j * G₂ i j) ≤ 2 * e₀ := by
  have h0 := gap_avg h ha hb
  have hA : ∑ i, a i * ∑ j', (Ψ i j' - ε * G₁ i j') * colM μ j' =
      -(ε * ∑ i, ∑ j, a i * colM μ j * G₁ i j) := by
    have hm := mean_zero hΨ hΨa (colM μ)
    unfold mv at hm
    have : ∀ i, a i * ∑ j', (Ψ i j' - ε * G₁ i j') * colM μ j' =
        a i * ∑ j, Ψ i j * colM μ j - ε * ∑ j, a i * colM μ j * G₁ i j := fun i => by
      rw [mul_sum, mul_sum, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun j _ => by ring
    rw [sum_congr rfl fun i _ => this i, sum_sub_distrib, hm, ← mul_sum]
    ring
  have hB : ∑ j, b j * ∑ i', rowM μ i' * (-Ψ i' j - ε * G₂ i' j) =
      -(ε * ∑ i, ∑ j, rowM μ i * b j * G₂ i j) := by
    have hm := mean_zero hΨ hΨb (rowM μ)
    unfold mv at hm
    have e : ∑ j, b j * ∑ i', rowM μ i' * (-Ψ i' j - ε * G₂ i' j) =
        ∑ i', ∑ j, (-(b j * (Ψ j i' * rowM μ i')) - ε * (rowM μ i' * b j * G₂ i' j)) := by
      simp_rw [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hΨ i j]; ring
    rw [e]
    simp_rw [sum_sub_distrib, sum_neg_distrib, ← mul_sum]
    rw [sum_comm (f := fun i j => b j * (Ψ j i * rowM μ i))]
    simp_rw [← mul_sum]
    rw [hm]; ring
  have hP : pay (fun i j => Ψ i j - ε * G₁ i j) μ + pay (fun i j => -Ψ i j - ε * G₂ i j) μ =
      -(ε * ∑ i, ∑ j, μ i j * (G₁ i j + G₂ i j)) := by
    unfold pay
    rw [← sum_add_distrib, mul_sum, ← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_add_distrib, mul_sum, ← sum_neg_distrib]
    exact sum_congr rfl fun j _ => by ring
  rw [hA, hB] at h0
  have : ε * ((∑ i, ∑ j, μ i j * (G₁ i j + G₂ i j)) - (∑ i, ∑ j, a i * colM μ j * G₁ i j) -
      (∑ i, ∑ j, rowM μ i * b j * G₂ i j)) ≤ ε * (2 * e₀) := by linarith
  exact le_of_mul_le_mul_left this hε

/-- `|E_μ G − E_ν G| ≤ D Σ|μ − ν|` for `0 ≤ G ≤ D`. -/
lemma move_bound {G : ι → ι → ℝ} {D : ℝ} (hG : ∀ i j, 0 ≤ G i j ∧ G i j ≤ D)
    (μ ν : ι → ι → ℝ) :
    |(∑ i, ∑ j, μ i j * G i j) - ∑ i, ∑ j, ν i j * G i j| ≤
      D * ∑ i, ∑ j, |μ i j - ν i j| := by
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [← sub_mul, abs_mul, abs_of_nonneg (hG i j).1, mul_comm]
  exact mul_le_mul_of_nonneg_right (hG i j).2 (abs_nonneg _)

/-- `Σ|a ⊗ q − a ⊗ q'| = Σ|q − q'|` for a law `a`. -/
lemma prod_l1_right {a : ι → ℝ} (ha : IsLaw a) (q q' : ι → ℝ) :
    ∑ i, ∑ j, |a i * q j - a i * q' j| = ∑ j, |q j - q' j| := by
  simp_rw [← mul_sub, abs_mul, abs_of_nonneg (ha.1 _), ← mul_sum, ← sum_mul, ha.2, one_mul]

/-- `Σ|p ⊗ b − p' ⊗ b| = Σ|p − p'|` for a law `b`. -/
lemma prod_l1_left {b : ι → ℝ} (hb : IsLaw b) (p p' : ι → ℝ) :
    ∑ i, ∑ j, |p i * b j - p' i * b j| = ∑ i, |p i - p' i| := by
  simp_rw [← sub_mul, abs_mul, abs_of_nonneg (hb.1 _), ← mul_sum, hb.2, mul_one]

/-- `Σ Σ μ (f − c g) = Σ Σ μ f − c Σ Σ μ g`. -/
lemma sum2_sub_mul (μ f g : ι → ι → ℝ) (c : ℝ) :
    ∑ i, ∑ j, μ i j * (f i j - c * g i j) =
      (∑ i, ∑ j, μ i j * f i j) - c * ∑ i, ∑ j, μ i j * g i j := by
  rw [mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun j _ => by ring

/-- `Σ Σ μ (c − f) = c − Σ Σ μ f` for a joint law. -/
lemma sum2_const_sub {μ : ι → ι → ℝ} (hμ : IsJoint μ) (c : ℝ) (f : ι → ι → ℝ) :
    ∑ i, ∑ j, μ i j * (c - f i j) = c - ∑ i, ∑ j, μ i j * f i j := by
  have := sum2_sub_mul μ (fun _ _ => c) f 1
  simp only [one_mul] at this
  rw [this]
  simp_rw [← sum_mul]
  rw [hμ.2, one_mul]

/-- `Σ q (c − f) = c − Σ q f` for a law. -/
lemma sum_const_sub {q : ι → ℝ} (hq : IsLaw q) (c : ℝ) (f : ι → ℝ) :
    ∑ i, q i * (c - f i) = c - ∑ i, q i * f i := by
  simp_rw [mul_sub]
  rw [sum_sub_distrib, ← sum_mul, hq.2, one_mul]

/-- A positive entry of a table has positive marginals. -/
lemma marg_pos {μ : ι → ι → ℝ} (hμ : IsJoint μ) {i j : ι} (h : μ i j ≠ 0) :
    0 < rowM μ i ∧ 0 < colM μ j := by
  have hp : 0 < μ i j := lt_of_le_of_ne (hμ.1 i j) (Ne.symm h)
  refine ⟨hp.trans_le ?_, hp.trans_le ?_⟩
  · exact single_le_sum (f := fun j => μ i j) (fun j _ => hμ.1 i j) (mem_univ j)
  · exact single_le_sum (f := fun i => μ i j) (fun i _ => hμ.1 i j) (mem_univ i)

end Generic

/-! ### The gap for `thm:finite` -/

variable {A : FullInstance} {H lam : ℕ}

/-- The row lift `X s` of a row string. -/
def finRowL (hn : 0 < A.n) (r : FStr A H lam → ℝ) (s : FStr A H lam) :
    Lift A.n H (fullRows A).length :=
  ofVec (finX hn r s ∘ finSide false)

/-- The column lift `Y t` of a column string. -/
def finColL (hn : 0 < A.n) (r : FStr A H lam → ℝ) (t : FStr A H lam) :
    Lift A.n H (fullRows A).length :=
  ofVec (finX hn r t ∘ finSide true)

lemma finRowL_mem (hn : 0 < A.n) (r : FStr A H lam → ℝ) (s : FStr A H lam) :
    InLift (fullR A) LinearMap.id (devLines H) (finRowL hn r s) :=
  ((satAll_finRows _).mp (finX_mem hn r s)).1

lemma finColL_mem (hn : 0 < A.n) (r : FStr A H lam → ℝ) (t : FStr A H lam) :
    InLift (fullR A) (jmap A.M) (devLines H) (finColL hn r t) :=
  ((satAll_finRows _).mp (finX_mem hn r t)).2

lemma finEps_pos (hn : 0 < A.n) : 0 < finEps A H lam := by
  have := finNu_pos (H := H) hn
  have := βStar_pos (H := H) hn
  have := finDbar_pos (H := H) hn
  unfold finEps forceε finE0
  positivity

/-- `E_μ (D̄ D₁(Z₀, Z₀)) = B − E_μ ⟨U^X, b^Y⟩` on a table with legal marginals. -/
lemma fin_eq_D1 (hn : 0 < A.n) (hl : 0 < lam) {μ : FStr A H lam → FStr A H lam → ℝ}
    (hμ : IsJoint μ) {p q : FStr A H lam → ℝ} (hpμ : rowM μ = p) (hqμ : colM μ = q)
    (hp : p ∈ finLegal A H lam ∧ IsLaw p) (hq : q ∈ finLegal A H lam ∧ IsLaw q) :
    finDbar A H * (∑ s, ∑ t, μ s t * pairD1 (Z0 p s) (Z0 q t)) =
      capB H - ∑ s, ∑ t, μ s t * pairL (finRowL hn p s).U (finColL hn q t).law := by
  have e : ∀ s t, μ s t * (finDbar A H * pairD1 (Z0 p s) (Z0 q t)) =
      μ s t * (capB H - pairL (finRowL hn p s).U (finColL hn q t).law) := fun s t => by
    by_cases h : μ s t = 0
    · simp [h]
    obtain ⟨h1, h2⟩ := marg_pos hμ h
    rw [hpμ] at h1; rw [hqμ] at h2
    rw [Z0_finX hn hl hp.2 hp.1 h1, Z0_finX hn hl hq.2 hq.1 h2]
    have := finLetter_D1 hn (finX hn p s) (finX_mem hn q t)
    unfold finRowL finColL
    congr 1; linarith
  rw [mul_sum]
  simp_rw [mul_sum]
  rw [← sum2_const_sub hμ]
  refine sum_congr rfl fun s _ => sum_congr rfl fun t _ => ?_
  rw [← e s t]; ring

/-- `E_μ (D̄ D₂(Z₀, Z₀)) = B − E_μ ⟨V^Y, a^X⟩` on a table with legal marginals. -/
lemma fin_eq_D2 (hn : 0 < A.n) (hl : 0 < lam) {μ : FStr A H lam → FStr A H lam → ℝ}
    (hμ : IsJoint μ) {p q : FStr A H lam → ℝ} (hpμ : rowM μ = p) (hqμ : colM μ = q)
    (hp : p ∈ finLegal A H lam ∧ IsLaw p) (hq : q ∈ finLegal A H lam ∧ IsLaw q) :
    finDbar A H * (∑ s, ∑ t, μ s t * pairD2 (Z0 p s) (Z0 q t)) =
      capB H - ∑ s, ∑ t, μ s t * pairL (finColL hn q t).U (finRowL hn p s).law := by
  have e : ∀ s t, μ s t * (finDbar A H * pairD2 (Z0 p s) (Z0 q t)) =
      μ s t * (capB H - pairL (finColL hn q t).U (finRowL hn p s).law) := fun s t => by
    by_cases h : μ s t = 0
    · simp [h]
    obtain ⟨h1, h2⟩ := marg_pos hμ h
    rw [hpμ] at h1; rw [hqμ] at h2
    rw [Z0_finX hn hl hp.2 hp.1 h1, Z0_finX hn hl hq.2 hq.1 h2]
    have := finLetter_D2 hn (finX hn q t) (finX_mem hn p s)
    unfold finRowL finColL
    congr 1; linarith
  rw [mul_sum]
  simp_rw [mul_sum]
  rw [← sum2_const_sub hμ]
  refine sum_congr rfl fun s _ => sum_congr rfl fun t _ => ?_
  rw [← e s t]; ring

/-- The row deviation: `D̄ E_q D₁(p(z), Z₀) = B − E_q ⟨U^z, b^Y⟩`. -/
lemma fin_eq_dev1 (hn : 0 < A.n) (hl : 0 < lam) {q : FStr A H lam → ℝ}
    (hq : q ∈ finLegal A H lam ∧ IsLaw q) (z : FVar A H ⊕ FVar A H → ℝ) :
    finDbar A H * ∑ t, q t * pairD1 ((finLetter A H).p z) (Z0 q t) =
      capB H - ∑ t, q t * pairL (ofVec (z ∘ finSide false)).U (finColL hn q t).law := by
  rw [← sum_const_sub hq.2, mul_sum]
  refine sum_congr rfl fun t _ => ?_
  by_cases h : q t = 0
  · simp [h]
  rw [Z0_finX hn hl hq.2 hq.1 (lt_of_le_of_ne (hq.2.1 t) (Ne.symm h))]
  have := finLetter_D1 hn z (finX_mem hn q t)
  unfold finColL
  linear_combination (-q t) * this

/-- The column deviation: `D̄ E_p D₂(Z₀, p(z)) = B − E_p ⟨V^z, a^X⟩`. -/
lemma fin_eq_dev2 (hn : 0 < A.n) (hl : 0 < lam) {p : FStr A H lam → ℝ}
    (hp : p ∈ finLegal A H lam ∧ IsLaw p) (z : FVar A H ⊕ FVar A H → ℝ) :
    finDbar A H * ∑ s, p s * pairD2 (Z0 p s) ((finLetter A H).p z) =
      capB H - ∑ s, p s * pairL (ofVec (z ∘ finSide true)).U (finRowL hn p s).law := by
  rw [← sum_const_sub hp.2, mul_sum]
  refine sum_congr rfl fun s _ => ?_
  by_cases h : p s = 0
  · simp [h]
  rw [Z0_finX hn hl hp.2 hp.1 (lt_of_le_of_ne (hp.2.1 s) (Ne.symm h))]
  have := finLetter_D2 hn z (finX_mem hn p s)
  unfold finRowL
  linear_combination (-p s) * this

/-- **The gap of the decoded points.** Let `μ` be a joint law of strings whose summed gap in
`eq:game` is at most `2εe₀`, and `p̃, q̃, μ̃` legal laws within `ν, ν, 2ν` of its marginals and of
`μ`, `μ̃` of marginals `p̃, q̃` and rank at most `T`. With `X s = finRowL p̃ s` and
`Y t = finColL q̃ t`, for all `z₁, z₂ ∈ S` the gap of `thm:tables` (row role of `z₁`, column role
of `z₂`) under `μ̃` is at most `2e₀ + 6D̄ν + 2D̄·2T/(8m̄√λ)`. -/
theorem fin_gap (hn : 0 < A.n) (hl : 0 < lam) {μ μ' : FStr A H lam → FStr A H lam → ℝ}
    (hgap : SumGapLE (finGA A H lam) (finGB A H lam) μ (2 * finEps A H lam * finE0))
    {p q : FStr A H lam → ℝ}
    (hp : p ∈ finLegal A H lam ∧ IsLaw p ∧ ∑ i, |p i - rowM μ i| ≤ finNu A H)
    (hq : q ∈ finLegal A H lam ∧ IsLaw q ∧ ∑ i, |q i - colM μ i| ≤ finNu A H)
    (hμ' : IsJoint μ') (hpμ : rowM μ' = p) (hqμ : colM μ' = q)
    (hl1 : ∑ i, ∑ j, |μ' i j - μ i j| ≤ 2 * finNu A H) {T : ℕ} (hT : Matrix.rank (tab μ') ≤ T)
    {z₁ z₂ : FVar A H ⊕ FVar A H → ℝ} (hz₁ : SatAll (finRows A H) z₁)
    (hz₂ : SatAll (finRows A H) z₂) :
    (∑ t, q t * pairL (ofVec (z₁ ∘ finSide false)).U (finColL hn q t).law) +
      (∑ s, p s * pairL (ofVec (z₂ ∘ finSide true)).U (finRowL hn p s).law) -
      ∑ s, ∑ t, μ' s t * (pairL (finRowL hn p s).U (finColL hn q t).law +
        pairL (finColL hn q t).U (finRowL hn p s).law) ≤
      2 * finE0 + 6 * finDbar A H * finNu A H +
        2 * (finDbar A H * (2 * T * (1 / (8 * mBar A H)) / √lam)) := by
  have hD := finDbar_pos (H := H) hn
  set a := powLaw (lam := lam) ((finLetter A H).p z₁)
  set b := powLaw (lam := lam) ((finLetter A H).p z₂)
  have ha := finPow_legal lam hn hz₁
  have hb := finPow_legal lam hn hz₂
  have haL : IsLaw a := ⟨ha.2.1, ha.2.2⟩
  have hbL : IsLaw b := ⟨hb.2.1, hb.2.2⟩
  -- the `Ψ` terms cancel
  have h1 := gap_cancel (Ψ := finΨ A H lam) (G₁ := finG1) (G₂ := finG2) (finEps_pos hn)
    (projΨ_symm _) haL hbL ((mv_projΨ_eq_zero _ _).mpr ha.1)
    ((mv_projΨ_eq_zero _ _).mpr hb.1) hgap
  have hsplit : ∑ i, ∑ j, μ i j * (finG1 i j + finG2 i j) =
      (∑ i, ∑ j, μ i j * finG1 i j) + ∑ i, ∑ j, μ i j * finG2 i j := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => by rw [← sum_add_distrib]; simp_rw [mul_add]
  rw [hsplit] at h1
  -- moving to `μ̃`, `p̃`, `q̃`
  have hG1 := fun i j => finG1_bounds (A := A) (H := H) hn hl i j
  have hG2 := fun i j => finG2_bounds (A := A) (H := H) hn hl i j
  have m1 := move_bound hG1 μ' μ
  have m2 := move_bound hG2 μ' μ
  have m3 := move_bound hG1 (fun i j => a i * q j) (fun i j => a i * colM μ j)
  have m4 := move_bound hG2 (fun i j => p i * b j) (fun i j => rowM μ i * b j)
  beta_reduce at m3 m4
  rw [prod_l1_right haL] at m3
  rw [prod_l1_left hbL] at m4
  have k1 : finDbar A H * ∑ i, ∑ j, |μ' i j - μ i j| ≤ finDbar A H * (2 * finNu A H) :=
    mul_le_mul_of_nonneg_left hl1 hD.le
  have k3 : finDbar A H * ∑ j, |q j - colM μ j| ≤ finDbar A H * finNu A H :=
    mul_le_mul_of_nonneg_left hq.2.2 hD.le
  have k4 : finDbar A H * ∑ i, |p i - rowM μ i| ≤ finDbar A H * finNu A H :=
    mul_le_mul_of_nonneg_left hp.2.2 hD.le
  -- the replacements
  have hpL : rowM μ' ∈ finLegal A H lam := hpμ ▸ hp.1
  have hqL : colM μ' ∈ finLegal A H lam := hqμ ▸ hq.1
  have hr := fin_replace hn hl hμ' hpL hqL hT
  rw [hpμ, hqμ, sum2_sub_mul, sum2_sub_mul] at hr
  have r1 := (abs_le.mp hr.1).1
  have r2 := (abs_le.mp hr.2).1
  -- the deviations
  have d1 := fin_dev_row hl ((finLetter A H).mass z₁) hq.2.1.1
  have d2 := fin_dev_col hl ((finLetter A H).mass z₂) hp.2.1.1
  rw [fin_eq_dev1 hn hl ⟨hq.1, hq.2.1⟩] at d1
  rw [fin_eq_dev2 hn hl ⟨hp.1, hp.2.1⟩] at d2
  rw [fin_eq_D1 hn hl hμ' hpμ hqμ ⟨hp.1, hp.2.1⟩ ⟨hq.1, hq.2.1⟩] at r1
  rw [fin_eq_D2 hn hl hμ' hpμ hqμ ⟨hp.1, hp.2.1⟩ ⟨hq.1, hq.2.1⟩] at r2
  change ∑ s, ∑ t, a s * q t * finG1 s t = _ at d1
  change ∑ s, ∑ t, p s * b t * finG2 s t = _ at d2
  have hsplit' : ∑ s, ∑ t, μ' s t * (pairL (finRowL hn p s).U (finColL hn q t).law +
        pairL (finColL hn q t).U (finRowL hn p s).law) =
      (∑ s, ∑ t, μ' s t * pairL (finRowL hn p s).U (finColL hn q t).law) +
        ∑ s, ∑ t, μ' s t * pairL (finColL hn q t).U (finRowL hn p s).law := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => by rw [← sum_add_distrib]; simp_rw [mul_add]
  rw [hsplit']
  have m1' := (abs_le.mp m1).2
  have m2' := (abs_le.mp m2).2
  have m3' := (abs_le.mp m3).1
  have m4' := (abs_le.mp m4).1
  linarith

end Lemmata.SparseEquilibria.Exchange
