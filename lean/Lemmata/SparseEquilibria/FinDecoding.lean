module

public import Lemmata.SparseEquilibria.FinGap
public import Lemmata.SparseEquilibria.FullTables

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Decoding `thm:finite`

"`gap(X,Y) ≤ 2e₀ + 6D̄ν + C²T/(2√λ) < 1` once `λ ≥ 4C⁴T²`. By `eq:rank` and data processing,
`I(X;Y) ≤ log T ≤ L`. The column mean `E b^Y` is read off the third block of `E W = E W₀`,
computed from the repaired column marginal. No decomposition of the joint table is used."

* **`fin_err_le`**: `2e₀ + 6D̄ν + 2D̄·2T/(8m̄√λ) ≤ 1` for `T > 0` and `λ ≥ 4C⁴T²`, `C = 16B`;
* `suppJ μ`: a joint law of strings as a `Joint` on the supports of its marginals (`suppJ_pX`,
  `suppJ_pY`, `suppJ_sumX`, `suppJ_sumY`, `suppJ_sum2`), **`suppJ_info`**: `I ≤ log T` for rank
  at most `T` (`eq:rank`; the joint law of strings is used directly, so no data processing is
  needed: `thm:tables` accepts arbitrary maps from strategies to lifted points);
* `finColMean q`: the column mean read off the density block of `E_q W`, a function of the
  repaired column marginal alone; **`finColMean_eq`**: it is `Σ_t q t · law(Y t)`;
* **`fin_decode`**: for a joint law of strings of rank at most `T` whose summed gap in `eq:game` is
  at most `2εe₀`, some history's candidate `y = (I − M) readField(b̄)`, with `b̄` the column mean
  of the repaired column marginal `q̃ = finRep (colM μ)`, lies in `P` and has `gap_P(y) ≤ 2ρ/3`.
-/

open Real Finset
open scoped Classical
noncomputable section
open Lemmata.PolyhedralPPAD
namespace Lemmata.SparseEquilibria.Exchange
open Lemmata.SparseEquilibria.Info Lemmata.SparseEquilibria.Sparse Lemmata.PolyhedralPPAD.MinMax

variable {A : FullInstance} {H lam : ℕ}

/-- **The total error is at most one** once `λ ≥ 4C⁴T²`. -/
theorem fin_err_le (hn : 0 < A.n) {T : ℕ} (hT : 0 < T)
    (hlam : 4 * (16 * capB H) ^ 4 * (T : ℝ) ^ 2 ≤ lam) :
    2 * finE0 + 6 * finDbar A H * finNu A H +
      2 * (finDbar A H * (2 * T * (1 / (8 * mBar A H)) / √lam)) ≤ 1 := by
  have hm := mBar_pos (H := H) hn
  have hB := capB_ge_two (H := H)
  have hD := finDbar_pos (H := H) hn
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  set c := (16 * capB H) ^ 2 with hc
  have hc0 : 0 < c := by positivity
  have hsq : 2 * c * T ≤ √lam := by
    have e : (2 * c * T) ^ 2 = 4 * (16 * capB H) ^ 4 * (T : ℝ) ^ 2 := by rw [hc]; ring
    have := Real.sqrt_le_sqrt (e ▸ hlam)
    rwa [Real.sqrt_sq (by positivity)] at this
  have hs0 : 0 < √lam := lt_of_lt_of_le (by positivity) hsq
  have e1 : 6 * finDbar A H * finNu A H = 6 / 100 := by
    unfold finNu; field_simp
  have e2 : 2 * (finDbar A H * (2 * T * (1 / (8 * mBar A H)) / √lam)) = c * T / (2 * √lam) := by
    unfold finDbar; rw [hc]; field_simp; ring
  have h3 : c * T / (2 * √lam) ≤ 1 / 4 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  rw [e1, e2]
  unfold finE0
  linarith

/-! ### The joint law on the supports -/

section Supp
variable {ι : Type*} [Fintype ι]

lemma zero_of_rowM {μ : ι → ι → ℝ} (hμ : IsJoint μ) {s : ι} (h : ¬0 < rowM μ s) (t : ι) :
    μ s t = 0 := by
  have : rowM μ s = 0 := le_antisymm (not_lt.mp h) (sum_nonneg fun t _ => hμ.1 s t)
  exact (sum_eq_zero_iff_of_nonneg fun t _ => hμ.1 s t).mp this t (mem_univ t)

lemma zero_of_colM {μ : ι → ι → ℝ} (hμ : IsJoint μ) {t : ι} (h : ¬0 < colM μ t) (s : ι) :
    μ s t = 0 := by
  have : colM μ t = 0 := le_antisymm (not_lt.mp h) (sum_nonneg fun s _ => hμ.1 s t)
  exact (sum_eq_zero_iff_of_nonneg fun s _ => hμ.1 s t).mp this s (mem_univ s)

lemma supp_rowS {μ : ι → ι → ℝ} (hμ : IsJoint μ) (s : ι) :
    ∑ t : {t // 0 < colM μ t}, μ s t.1 = rowM μ s :=
  sum_subtype_of_zero fun _ ht => zero_of_colM hμ ht s

lemma supp_colS {μ : ι → ι → ℝ} (hμ : IsJoint μ) (t : ι) :
    ∑ s : {s // 0 < rowM μ s}, μ s.1 t = colM μ t :=
  sum_subtype_of_zero fun _ hs => zero_of_rowM hμ hs t

/-- A joint law as a `Joint` on the supports of its marginals. -/
def suppJ (μ : ι → ι → ℝ) (hμ : IsJoint μ) : Joint {s // 0 < rowM μ s} {t // 0 < colM μ t} where
  μ x y := μ x y
  nonneg x y := hμ.1 x y
  total := by
    simp_rw [supp_rowS hμ]
    rw [sum_subtype_of_zero (g := rowM μ) fun s hs => le_antisymm (not_lt.mp hs)
      (sum_nonneg fun t _ => hμ.1 s t)]
    exact hμ.2
  posX x := by rw [supp_rowS hμ]; exact x.2
  posY y := by rw [supp_colS hμ]; exact y.2

lemma suppJ_pX {μ : ι → ι → ℝ} (hμ : IsJoint μ) (x : {s // 0 < rowM μ s}) :
    (suppJ μ hμ).pX x = rowM μ x := supp_rowS hμ x

lemma suppJ_pY {μ : ι → ι → ℝ} (hμ : IsJoint μ) (y : {t // 0 < colM μ t}) :
    (suppJ μ hμ).pY y = colM μ y := supp_colS hμ y

lemma suppJ_sumX {μ : ι → ι → ℝ} (hμ : IsJoint μ) (f : ι → ℝ) :
    ∑ x, (suppJ μ hμ).pX x * f x = ∑ s, rowM μ s * f s := by
  simp_rw [suppJ_pX]
  exact sum_subtype_of_zero (g := fun s => rowM μ s * f s) fun s hs => by
    rw [le_antisymm (not_lt.mp hs) (sum_nonneg fun t _ => hμ.1 s t), zero_mul]

lemma suppJ_sumY {μ : ι → ι → ℝ} (hμ : IsJoint μ) (f : ι → ℝ) :
    ∑ y, (suppJ μ hμ).pY y * f y = ∑ t, colM μ t * f t := by
  simp_rw [suppJ_pY]
  exact sum_subtype_of_zero (g := fun t => colM μ t * f t) fun t ht => by
    rw [le_antisymm (not_lt.mp ht) (sum_nonneg fun s _ => hμ.1 s t), zero_mul]

lemma suppJ_sum2 {μ : ι → ι → ℝ} (hμ : IsJoint μ) (g : ι → ι → ℝ) :
    ∑ x, ∑ y, (suppJ μ hμ).μ x y * g x y = ∑ s, ∑ t, μ s t * g s t := by
  have h1 : ∀ s, ∑ y : {t // 0 < colM μ t}, μ s y * g s y = ∑ t, μ s t * g s t := fun s =>
    sum_subtype_of_zero (g := fun t => μ s t * g s t) fun t ht => by
      rw [zero_of_colM hμ ht s, zero_mul]
  change ∑ x : {s // 0 < rowM μ s}, ∑ y : {t // 0 < colM μ t}, μ x y * g x y = _
  simp_rw [h1]
  exact sum_subtype_of_zero (g := fun s => ∑ t, μ s t * g s t) fun s hs =>
    sum_eq_zero fun t _ => by rw [zero_of_rowM hμ hs t, zero_mul]

/-- **`eq:rank` on the supports**: `I ≤ log T` for a table of rank at most `T`. -/
theorem suppJ_info {μ : ι → ι → ℝ} (hμ : IsJoint μ) {T : ℕ} (hT0 : 0 < T)
    (hT : Matrix.rank (tab μ) ≤ T) : (suppJ μ hμ).mutualInfo ≤ log T := by
  refine (suppJ μ hμ).mutualInfo_le_log_rank hT0 ?_
  have : (suppJ μ hμ).mat = (tab μ).submatrix Subtype.val Subtype.val := rfl
  rw [this]; exact (Matrix.rank_submatrix_le _ _ _).trans hT

end Supp

/-! ### The column mean read off the repaired column marginal -/

/-- **The column mean `b̄`**, read off the density block of `E_q W`:
`b̄_{ιφ} = E_q W(.inl (true, false, ι, φ)) / (|Table|/(C m̄))`. -/
def finColMean (q : FStr A H lam → ℝ) (ι : Addr A.n H) (φ : Table H) : ℝ :=
  (∑ t, q t * emp t (.inl (true, false, ι, φ))) / (finScale A H * Fintype.card (Table H))

/-- **`b̄ = Σ_t q t · law(Y t)`** for a legal law `q`. -/
theorem finColMean_eq (hn : 0 < A.n) (hl : 0 < lam) {q : FStr A H lam → ℝ} (hq : IsLaw q)
    (hL : q ∈ finLegal A H lam) (ι : Addr A.n H) (φ : Table H) :
    finColMean q ι φ = ∑ t, q t * (finColL hn q t).law ι φ := by
  have hs := finScale_pos (H := H) hn
  have hT : (0 : ℝ) < Fintype.card (Table H) := by exact_mod_cast Fintype.card_pos
  unfold finColMean
  rw [emp_mean hq.1, div_eq_iff (by positivity), sum_mul]
  refine sum_congr rfl fun t _ => ?_
  by_cases h : q t = 0
  · simp [h]
  rw [Z0_finX hn hl hq hL (lt_of_le_of_ne (hq.1 t) (Ne.symm h)), finLetter_vis, finVis_law]
  unfold finColL
  ring

/-! ### Decoding -/

/-- **Decoding `thm:finite`.** Let `μ` be a joint law of strings of rank at most `T > 0` whose
summed gap in `eq:game` is at most `2εe₀`, with `λ ≥ 4C⁴T²`, `log T ≤ L` and the condition on
`H` of `thm:tables`. Then some history's candidate `y = (I − M) readField(b̄)`, with `b̄` the column
mean of the repaired column marginal `q̃ = finRep (colM μ)`, lies in the class (2) polytope `P` and
has `gap_P(y; M) ≤ 2ρ/3`. -/
theorem fin_decode (hn : 0 < A.n) (hl : 0 < lam) {μ : FStr A H lam → FStr A H lam → ℝ}
    (hμ : IsJoint μ)
    (hgap : SumGapLE (finGA A H lam) (finGB A H lam) μ (2 * finEps A H lam * finE0))
    {T : ℕ} (hT0 : 0 < T) (hT : Matrix.rank (tab μ) ≤ T)
    (hlam : 4 * (16 * capB H) ^ 4 * (T : ℝ) ^ 2 ≤ lam) {L ρ : ℝ} (hρ : 0 < ρ) (hL : log T ≤ L)
    (hH : 9 * (6 * ((2 * L + 1 + 2 * eta0) / cS) + 18 * 128 * L) < H * ρ ^ 2) :
    ∃ ι k s o, jinv A.M (readField (finColMean (finRep hn (colM μ))) ι k o s) ∈ A.polytope ∧
      GapLE A.polytope A.M (jinv A.M (readField (finColMean (finRep hn (colM μ))) ι k o s))
        (2 * ρ / 3) := by
  obtain ⟨hp, hq, hμ', hpμ, hqμ, hl1, hrk⟩ := fin_force hn hl hμ hgap
  set p := finRep hn (rowM μ)
  set q := finRep hn (colM μ)
  set μ' := couple μ p q
  have hT' : Matrix.rank (tab μ') ≤ T := hrk.trans hT
  have hmean : meanLaw (suppJ μ' hμ') (fun y => (finColL hn q y.1).law) = finColMean q := by
    funext ι φ
    unfold meanLaw
    rw [finColMean_eq hn hl hq.2.1 hq.1, suppJ_sumY hμ' (fun t => (finColL hn q t).law ι φ), hqμ]
  rw [← hmean]
  refine tables_full A hn (suppJ μ' hμ') (fun x => finRowL hn p x.1) (fun y => finColL hn q y.1)
    (fun x => finRowL_mem hn p x.1) (fun y => finColL_mem hn q y.1) hρ
    ((suppJ_info hμ' hT0 hT').trans hL) ?_ hH
  intro P Q hP hQ
  set z : FVar A H ⊕ FVar A H → ℝ := Sum.elim (vec P) (vec Q)
  have hz : SatAll (finRows A H) z := (satAll_finRows z).mpr ⟨hP, hQ⟩
  have hg := fin_gap hn hl hgap hp hq hμ' hpμ hqμ hl1 hT' hz hz
  have h1 := suppJ_sumY hμ' (fun t => pairL P.U (finColL hn q t).law)
  have h2 := suppJ_sumX hμ' (fun s => pairL Q.U (finRowL hn p s).law)
  have h3 := suppJ_sum2 hμ' (fun s t => pairL (finRowL hn p s).U (finColL hn q t).law +
    pairL (finColL hn q t).U (finRowL hn p s).law)
  rw [h1, h2, h3, hqμ, hpμ]
  exact hg.trans (fin_err_le hn hT0 hlam)

end Lemmata.SparseEquilibria.Exchange
