module

public import Lemmata.SparseEquilibria.Forcing
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Maximal coupling channels (`thm:finite`, end of "Forcing the marginals")

"These repairs are computed separately on the two marginals. For the analysis apply the
corresponding maximal coupling channels to the rows and the columns of `π`, which changes `π` by
at most `2ν` in `ℓ₁` and does not increase its rank, since left and right multiplication by
stochastic matrices do not."

Generic in a finite set `ι`:

* `mcM r s`: the maximal coupling channel from a law `r` to a law `s`
  (`M_{ik} = (min(r_i,s_i)/r_i) δ_{ik} + ((r_i − min)/r_i)((s_k − min)/τ)`, `τ = Σ (r − min)`,
  and `M_{ik} = s_k` on `r_i = 0`): `mcM_nonneg`, `mcM_row` (rows are laws), `mcM_push`
  (`Σ_i r_i M_{ik} = s_k`), `mcM_move` (`Σ_i r_i Σ_k |M_{ik} − δ_{ik}| ≤ Σ |r − s|`);
* `rowChan μ M k j = Σ_i μ_{ij} M_{ik}` (`Mᵀμ`), `colChan μ N i l = Σ_j μ_{ij} N_{jl}` (`μN`);
* **`rowChan_spec`**: applying `mcM (rowM μ) s` to the rows of a joint law gives a joint law with
  row marginal `s`, the same column marginal, `ℓ₁` change at most `Σ |rowM μ − s|`, and rank at
  most that of `μ`; **`colChan_spec`**: the same for columns;
* **`coupling_repair`**: both at once: a joint law with marginals exactly `s, t`, `ℓ₁` change at
  most `Σ|rowM μ − s| + Σ|colM μ − t|`, and rank at most that of `μ`.
-/

open Real Finset
open scoped Classical Matrix
noncomputable section
open Lemmata.PolyhedralPPAD
namespace Lemmata.SparseEquilibria.Exchange

variable {ι : Type*} [Fintype ι]

/-! ### The channel -/

section Chan
variable (r s : ι → ℝ)

/-- The common part `min(r_i, s_i)`. -/
def mcMin (i : ι) : ℝ := min (r i) (s i)

/-- The excess mass `τ = Σ_i (r_i − min(r_i, s_i))`. -/
def mcTau : ℝ := ∑ i, (r i - mcMin r s i)

/-- **The maximal coupling channel** from `r` to `s`. -/
def mcM (i k : ι) : ℝ :=
  if r i = 0 then s k else
    (if i = k then mcMin r s i / r i else 0) +
      (r i - mcMin r s i) / r i * ((s k - mcMin r s k) / mcTau r s)

variable {r s}

omit [Fintype ι] in
lemma mcMin_le_r (r s : ι → ℝ) (i : ι) : mcMin r s i ≤ r i := min_le_left _ _
omit [Fintype ι] in
lemma mcMin_le_s (r s : ι → ℝ) (i : ι) : mcMin r s i ≤ s i := min_le_right _ _

lemma mcMin_nonneg (hr : IsLaw r) (hs : IsLaw s) (i : ι) : 0 ≤ mcMin r s i :=
  le_min (hr.1 i) (hs.1 i)

/-- The excess of `s` has the same total `τ`. -/
lemma mcTau_eq (hr : IsLaw r) (hs : IsLaw s) : ∑ k, (s k - mcMin r s k) = mcTau r s := by
  unfold mcTau; rw [sum_sub_distrib, sum_sub_distrib, hr.2, hs.2]

lemma mcTau_nonneg : 0 ≤ mcTau r s := sum_nonneg fun i _ => sub_nonneg.mpr (mcMin_le_r r s i)

/-- `Σ_i |r_i − s_i| = 2τ`. -/
lemma l1_eq_two_tau (hr : IsLaw r) (hs : IsLaw s) : ∑ i, |r i - s i| = 2 * mcTau r s := by
  have : ∀ i, |r i - s i| = (r i - mcMin r s i) + (s i - mcMin r s i) := by
    intro i; unfold mcMin
    rcases le_total (r i) (s i) with h | h
    · rw [min_eq_left h, abs_of_nonpos (by linarith)]; ring
    · rw [min_eq_right h, abs_of_nonneg (by linarith)]; ring
  rw [sum_congr rfl fun i _ => this i, sum_add_distrib, mcTau_eq hr hs]
  unfold mcTau; ring

/-- If `τ = 0` every excess vanishes. -/
lemma excess_zero_of_tau (hr : IsLaw r) (hs : IsLaw s) (h : mcTau r s = 0) (k : ι) :
    r k - mcMin r s k = 0 ∧ s k - mcMin r s k = 0 := by
  constructor
  · exact (sum_eq_zero_iff_of_nonneg fun i _ => sub_nonneg.mpr (mcMin_le_r r s i)).mp h k (mem_univ k)
  · rw [← mcTau_eq hr hs] at h
    exact (sum_eq_zero_iff_of_nonneg fun i _ => sub_nonneg.mpr (mcMin_le_s r s i)).mp h k (mem_univ k)

lemma mcM_nonneg (hr : IsLaw r) (hs : IsLaw s) (i k : ι) : 0 ≤ mcM r s i k := by
  unfold mcM
  split_ifs with h0 hik
  · exact hs.1 k
  · have := mcMin_nonneg hr hs i
    have := sub_nonneg.mpr (mcMin_le_r r s i)
    have := sub_nonneg.mpr (mcMin_le_s r s k)
    have := hr.1 i
    have := mcTau_nonneg (r := r) (s := s)
    positivity
  · have := sub_nonneg.mpr (mcMin_le_r r s i)
    have := sub_nonneg.mpr (mcMin_le_s r s k)
    have := hr.1 i
    have := mcTau_nonneg (r := r) (s := s)
    simp only [zero_add]
    positivity

/-- `Σ_k (s_k − min_k)/τ ≤ 1`, with equality unless `τ = 0`. -/
lemma excess_div_sum (hr : IsLaw r) (hs : IsLaw s) :
    ∑ k, (s k - mcMin r s k) / mcTau r s = if mcTau r s = 0 then 0 else 1 := by
  rw [← sum_div, mcTau_eq hr hs]
  split_ifs with h
  · rw [h, div_zero]
  · exact div_self h

/-- **The rows of the channel are laws.** -/
lemma mcM_row (hr : IsLaw r) (hs : IsLaw s) (i : ι) : IsLaw (mcM r s i) := by
  refine ⟨mcM_nonneg hr hs i, ?_⟩
  unfold mcM
  by_cases h0 : r i = 0
  · simp only [h0, ite_true]; exact hs.2
  · simp only [h0, ite_false, sum_add_distrib, sum_ite_eq, mem_univ, ite_true, ← mul_sum,
      excess_div_sum hr hs]
    split_ifs with ht
    · rw [(excess_zero_of_tau hr hs ht i).1, zero_div, zero_mul, add_zero, mcMin, ← mcMin]
      have : mcMin r s i = r i := by linarith [(excess_zero_of_tau hr hs ht i).1]
      rw [this, div_self h0]
    · rw [mul_one, ← add_div]; simp only [add_sub_cancel, div_self h0]

/-- On `r_i = 0` the common part vanishes. -/
lemma mcMin_eq_zero (hr : IsLaw r) (hs : IsLaw s) {i : ι} (h : r i = 0) : mcMin r s i = 0 :=
  le_antisymm (h ▸ mcMin_le_r r s i) (mcMin_nonneg hr hs i)

/-- **The channel pushes `r` to `s`**: `Σ_i r_i M_{ik} = s_k`. -/
lemma mcM_push (hr : IsLaw r) (hs : IsLaw s) (k : ι) : ∑ i, r i * mcM r s i k = s k := by
  have e : ∀ i, r i * mcM r s i k = (if i = k then mcMin r s i else 0) +
      (r i - mcMin r s i) * ((s k - mcMin r s k) / mcTau r s) := by
    intro i
    unfold mcM
    by_cases h0 : r i = 0
    · simp only [h0, ite_true, zero_mul, mcMin_eq_zero hr hs h0, sub_zero, zero_mul, add_zero]
      split_ifs <;> rfl
    · simp only [h0, ite_false, mul_add, mul_ite, mul_zero]
      congr 1
      · split_ifs; · field_simp
        · rfl
      · field_simp
  rw [sum_congr rfl fun i _ => e i, sum_add_distrib, sum_ite_eq']; simp only [mem_univ, ite_true]; rw [← sum_mul]
  change mcMin r s k + mcTau r s * _ = s k
  by_cases ht : mcTau r s = 0
  · rw [ht, zero_mul, add_zero]; linarith [(excess_zero_of_tau hr hs ht k).2]
  · rw [mul_div_cancel₀ _ ht]; ring

/-- **The channel moves little mass**: `Σ_i r_i Σ_k |M_{ik} − δ_{ik}| ≤ Σ_i |r_i − s_i|`. -/
lemma mcM_move (hr : IsLaw r) (hs : IsLaw s) :
    ∑ i, r i * ∑ k, |mcM r s i k - (if i = k then 1 else 0)| ≤ ∑ i, |r i - s i| := by
  rw [l1_eq_two_tau hr hs]
  have hb : ∀ i, r i * ∑ k, |mcM r s i k - (if i = k then 1 else 0)| ≤
      2 * (r i - mcMin r s i) := by
    intro i
    by_cases h0 : r i = 0
    · rw [h0, zero_mul, mcMin_eq_zero hr hs h0]; norm_num
    have hri : 0 < r i := lt_of_le_of_ne (hr.1 i) (Ne.symm h0)
    have hex := sub_nonneg.mpr (mcMin_le_r r s i)
    have ht := mcTau_nonneg (r := r) (s := s)
    have hk : ∀ k, |mcM r s i k - (if i = k then 1 else 0)| ≤
        (if i = k then (r i - mcMin r s i) / r i else 0) +
          (r i - mcMin r s i) / r i * ((s k - mcMin r s k) / mcTau r s) := by
      intro k
      have hc := sub_nonneg.mpr (mcMin_le_s r s k)
      have hq : 0 ≤ (r i - mcMin r s i) / r i * ((s k - mcMin r s k) / mcTau r s) := by
        positivity
      unfold mcM
      simp only [h0, ite_false]
      split_ifs with hik
      · have : mcMin r s i / r i - 1 = -((r i - mcMin r s i) / r i) := by field_simp; ring
        calc |mcMin r s i / r i + (r i - mcMin r s i) / r i *
              ((s k - mcMin r s k) / mcTau r s) - 1|
            = |-((r i - mcMin r s i) / r i) + (r i - mcMin r s i) / r i *
              ((s k - mcMin r s k) / mcTau r s)| := by rw [← this]; ring_nf
          _ ≤ |-((r i - mcMin r s i) / r i)| + |(r i - mcMin r s i) / r i *
              ((s k - mcMin r s k) / mcTau r s)| := abs_add_le _ _
          _ = _ := by rw [abs_neg, abs_of_nonneg (by positivity), abs_of_nonneg hq]
      · rw [zero_add, sub_zero, abs_of_nonneg hq]
    calc r i * ∑ k, |mcM r s i k - (if i = k then 1 else 0)|
        ≤ r i * ∑ k, ((if i = k then (r i - mcMin r s i) / r i else 0) +
          (r i - mcMin r s i) / r i * ((s k - mcMin r s k) / mcTau r s)) :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun k _ => hk k) hri.le
      _ = (r i - mcMin r s i) * (1 + if mcTau r s = 0 then 0 else 1) := by
          rw [sum_add_distrib, sum_ite_eq]; simp only [mem_univ, ite_true]
          rw [← mul_sum, excess_div_sum hr hs]
          field_simp
      _ ≤ 2 * (r i - mcMin r s i) := by split_ifs <;> nlinarith
  calc _ ≤ ∑ i, 2 * (r i - mcMin r s i) := sum_le_sum fun i _ => hb i
    _ = 2 * mcTau r s := by rw [← mul_sum]; rfl

end Chan

/-! ### Channels on a joint table -/

/-- Apply a channel to the rows: `(Mᵀμ)_{kj} = Σ_i μ_{ij} M_{ik}`. -/
def rowChan (μ M : ι → ι → ℝ) (k j : ι) : ℝ := ∑ i, μ i j * M i k

/-- Transposition of tables. -/
def tr (μ : ι → ι → ℝ) (i j : ι) : ℝ := μ j i

/-- Apply a channel to the columns: `(μN)_{il} = Σ_j μ_{ij} N_{jl}`. -/
def colChan (μ N : ι → ι → ℝ) : ι → ι → ℝ := tr (rowChan (tr μ) N)

/-- A table as a matrix. -/
def tab (μ : ι → ι → ℝ) : Matrix ι ι ℝ := Matrix.of μ

lemma rowChan_mat (μ M : ι → ι → ℝ) :
    tab (rowChan μ M) = (tab M)ᵀ * tab μ := by
  ext k j; simp [tab, rowChan, Matrix.mul_apply, mul_comm]

lemma l1_tr (μ ν : ι → ι → ℝ) : ∑ i, ∑ j, |tr μ i j - tr ν i j| = ∑ i, ∑ j, |μ i j - ν i j| := by
  unfold tr; rw [sum_comm]

lemma IsJoint.tr {μ : ι → ι → ℝ} (h : IsJoint μ) : IsJoint (tr μ) :=
  ⟨fun i j => h.1 j i, by unfold Lemmata.SparseEquilibria.Exchange.tr; rw [sum_comm]; exact h.2⟩

lemma rowM_tr (μ : ι → ι → ℝ) : rowM (tr μ) = colM μ := rfl
lemma colM_tr (μ : ι → ι → ℝ) : colM (tr μ) = rowM μ := rfl

lemma rank_tr (μ : ι → ι → ℝ) : Matrix.rank (tab (tr μ)) = Matrix.rank (tab μ) := by
  have : tab (tr μ) = (tab μ)ᵀ := rfl
  rw [this, Matrix.rank_transpose]

/-- **The row channel.** Applying `mcM (rowM μ) s` to the rows of a joint law gives a joint law
with row marginal `s` and the same column marginal, changes it by at most `Σ|rowM μ − s|` in
`ℓ₁`, and does not increase its rank. -/
theorem rowChan_spec {μ : ι → ι → ℝ} (hμ : IsJoint μ) {s : ι → ℝ} (hs : IsLaw s) :
    let μ' := rowChan μ (mcM (rowM μ) s)
    IsJoint μ' ∧ rowM μ' = s ∧ colM μ' = colM μ ∧
      ∑ k, ∑ j, |μ' k j - μ k j| ≤ ∑ i, |rowM μ i - s i| ∧
      Matrix.rank (tab μ') ≤ Matrix.rank (tab μ) := by
  intro μ'
  have hr := hμ.rowM
  have hrow : rowM μ' = s := by
    funext k
    unfold μ' rowChan Lemmata.SparseEquilibria.Exchange.rowM
    rw [sum_comm]
    simp_rw [← sum_mul]
    exact mcM_push hr hs k
  have hcol : colM μ' = colM μ := by
    funext j
    unfold μ' rowChan Lemmata.SparseEquilibria.Exchange.colM
    rw [sum_comm]
    simp_rw [← mul_sum, (mcM_row hr hs _).2, mul_one]
  refine ⟨⟨fun k j => sum_nonneg fun i _ => mul_nonneg (hμ.1 i j) (mcM_nonneg hr hs i k), ?_⟩,
    hrow, hcol, ?_, ?_⟩
  · have := hr.2; rw [← hrow] at hs; exact hs.2
  · calc ∑ k, ∑ j, |μ' k j - μ k j|
        = ∑ k, ∑ j, |∑ i, μ i j * (mcM (rowM μ) s i k - if i = k then 1 else 0)| := by
          refine sum_congr rfl fun k _ => sum_congr rfl fun j _ => ?_
          unfold μ' rowChan
          simp only [mul_sub, sum_sub_distrib, mul_ite, mul_one, mul_zero, sum_ite_eq',
            mem_univ, ite_true]
      _ ≤ ∑ k, ∑ j, ∑ i, μ i j * |mcM (rowM μ) s i k - if i = k then 1 else 0| :=
          sum_le_sum fun k _ => sum_le_sum fun j _ => (abs_sum_le_sum_abs _ _).trans
            (le_of_eq (sum_congr rfl fun i _ => by rw [abs_mul, abs_of_nonneg (hμ.1 i j)]))
      _ = ∑ i, rowM μ i * ∑ k, |mcM (rowM μ) s i k - if i = k then 1 else 0| := by
          set f := fun i k => |mcM (rowM μ) s i k - if i = k then 1 else 0|
          calc ∑ k, ∑ j, ∑ i, μ i j * f i k = ∑ j, ∑ k, ∑ i, μ i j * f i k := sum_comm
            _ = ∑ j, ∑ i, ∑ k, μ i j * f i k := sum_congr rfl fun j _ => sum_comm
            _ = ∑ i, ∑ j, ∑ k, μ i j * f i k := sum_comm
            _ = _ := by
              unfold Lemmata.SparseEquilibria.Exchange.rowM; simp_rw [sum_mul, mul_sum]; rfl
      _ ≤ _ := mcM_move hr hs
  · rw [rowChan_mat]; exact Matrix.rank_mul_le_right _ _

/-- **The column channel**: the same for the columns. -/
theorem colChan_spec {μ : ι → ι → ℝ} (hμ : IsJoint μ) {t : ι → ℝ} (ht : IsLaw t) :
    let μ' := colChan μ (mcM (colM μ) t)
    IsJoint μ' ∧ rowM μ' = rowM μ ∧ colM μ' = t ∧
      ∑ i, ∑ j, |μ' i j - μ i j| ≤ ∑ j, |colM μ j - t j| ∧
      Matrix.rank (tab μ') ≤ Matrix.rank (tab μ) := by
  intro μ'
  obtain ⟨h1, h2, h3, h4, h5⟩ := rowChan_spec hμ.tr ht
  refine ⟨h1.tr, h3, h2, ?_, ?_⟩
  · exact (l1_tr (rowChan (tr μ) (mcM (rowM (tr μ)) t)) (tr μ)).le.trans h4
  · unfold μ' colChan; rw [rank_tr]; exact h5.trans (rank_tr μ).le

/-- The repaired table: the row channel to `s`, then the column channel to `t`. -/
def couple (μ : ι → ι → ℝ) (s t : ι → ℝ) : ι → ι → ℝ :=
  let μ₁ := rowChan μ (mcM (rowM μ) s)
  colChan μ₁ (mcM (colM μ₁) t)

/-- **The two maximal coupling channels together**: the repaired table is a joint law with
marginals exactly `s` and `t`, it differs from `μ` in `ℓ₁` by at most
`Σ|rowM μ − s| + Σ|colM μ − t|`, and its rank is at most that of `μ`. -/
theorem coupling_repair {μ : ι → ι → ℝ} (hμ : IsJoint μ) {s t : ι → ℝ} (hs : IsLaw s)
    (ht : IsLaw t) :
    IsJoint (couple μ s t) ∧ rowM (couple μ s t) = s ∧ colM (couple μ s t) = t ∧
      ∑ i, ∑ j, |couple μ s t i j - μ i j| ≤
        ∑ i, |rowM μ i - s i| + ∑ j, |colM μ j - t j| ∧
      Matrix.rank (tab (couple μ s t)) ≤ Matrix.rank (tab μ) := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := rowChan_spec hμ hs
  obtain ⟨b1, b2, b3, b4, b5⟩ := colChan_spec a1 ht
  refine ⟨b1, b2.trans a2, b3, ?_, b5.trans a5⟩
  have b4' := b4.trans (le_of_eq (by rw [a3]) : ∑ j, |colM (rowChan μ (mcM (rowM μ) s)) j - t j| ≤
    ∑ j, |colM μ j - t j|)
  calc ∑ i, ∑ j, |couple μ s t i j - μ i j|
      ≤ ∑ i, ∑ j, (|couple μ s t i j - rowChan μ (mcM (rowM μ) s) i j| +
          |rowChan μ (mcM (rowM μ) s) i j - μ i j|) :=
        sum_le_sum fun i _ => sum_le_sum fun j _ => abs_sub_le _ _ _
    _ ≤ _ := by
        simp only [sum_add_distrib]
        unfold couple
        linarith

end Lemmata.SparseEquilibria.Exchange
