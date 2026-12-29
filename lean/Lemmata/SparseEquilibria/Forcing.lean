module

public import Lemmata.SparseEquilibria.Strings
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Lemmata.PolyhedralPPAD.Complexity.Exact.Projection

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Forcing the marginals (`thm:finite`, "Forcing the marginals")

"Put `e₀ = 1/16`, `ν = 1/(100 D̄)` and `ε = ν β_*^{2λ}/(8(D̄+e₀))`. Let `μ` be a joint law of
strings with marginals `p` and `q` whose summed gap in `eq:game` is at most `2εe₀`. The actual
welfare `⟨A + B_g, μ⟩` is nonpositive. Comparing with a pure row string and the legal column law
`u = p_*^{⊗λ}` in the two deviation terms gives `(Ψq)_j ≤ 2ε(D̄+e₀)` for every string `j`, and
the same bound holds for `−Ψp`. Both vectors have mean zero under `u`, since `Ψ` is symmetric and
`Ψu = 0`, and every entry of `u` is at least `β_*^λ`. Hence their maximum norms are at most
`h = 2ε(D̄+e₀)/β_*^λ`. For either marginal `r` the vector `r − Ψr + (h/β_*^λ)u` is nonnegative
and legal and differs from `r` in `ℓ₁` by at most `N_*h + h/β_*^λ ≤ ν/2`, using `β_* ≤ 1/d`.
Normalizing it gives a legal law at `ℓ₁` distance at most `ν` from `r`."

Generic in a finite set `ι` of pure actions (the strings), a subspace `K ≤ ℝ^ι` (the legal
vectors) and a lower bound `b > 0` on the entries of a legal law `u` (`b = β_*^λ`):

* **The projector.** `projΨ K = I − P_K` (`P_K` the orthogonal projection for the standard dot
  product) as a matrix: `projΨ_symm` (`Ψ` is symmetric), `mv_projΨ_eq_zero` (`Ψx = 0 ↔ x ∈ K`),
  `sub_mv_projΨ_mem` (`x − Ψx ∈ K`). For `K = tensPow E λ` this is `I − P_E^{⊗λ}`; only these
  three properties are used.
* **The game.** `mv M x` (`Mx`), `rowM`, `colM`, `pay M μ = ⟨M, μ⟩`; `SumGapLE A B μ δ`: every
  pair of pure deviations has summed gain at most `δ` (the summed CCE gap is at most `δ`).
* **`force_bound`**: for `A = Ψ − εG₁`, `B_g = −Ψ − εG₂` with `0 ≤ G_k ≤ D̄`, `Ψ` symmetric,
  `Ψu = 0` for a law `u`, and summed gap at most `2εe₀`: `(Ψq)_j ≤ 2ε(D̄+e₀)` and
  `(−Ψp)_j ≤ 2ε(D̄+e₀)`.
* `mean_zero` (`uᵀΨr = 0`), **`abs_le_of_mean_zero`** (an upper bound `c` and mean zero under
  `u ≥ b` give `|v_j| ≤ c/b`), **`force_sup`**: `|(Ψq)_j|, |(Ψp)_j| ≤ h = 2ε(D̄+e₀)/b`.
* **The repair.** `repair Ψ u h b r = r − Ψr + (h/b)u`: `repair_mem` (legal), `repair_nonneg`,
  `repair_l1` (`ℓ₁` distance `≤ |ι| h + h/b`); `repairN` (normalized): **`repairN_spec`**: a legal
  law at `ℓ₁` distance at most `ν` when `|ι| h + h/b ≤ ν/2 ≤ 1/2`.
* **The constants.** `forceε ν b D̄ e₀ = ν b²/(8(D̄+e₀))`; `force_arith`: with
  `h = 2ε(D̄+e₀)/b`, `|ι| h + h/b ≤ ν/2` as soon as `|ι| b ≤ 1` (`card_mul_le_one`: true for any
  law `u ≥ b`; this is `β_* ≤ 1/d`).
* **`force_marginals`**: everything together.
-/

open Real Finset
open scoped Classical
noncomputable section
open Lemmata.PolyhedralPPAD Lemmata.PolyhedralPPAD.Exact
namespace Lemmata.SparseEquilibria.Exchange

variable {ι : Type*} [Fintype ι]

/-! ### The game on pure actions -/

/-- `(Mx)_i = Σ_j M_{ij} x_j`. -/
def mv (M : ι → ι → ℝ) (x : ι → ℝ) (i : ι) : ℝ := ∑ j, M i j * x j

/-- The row marginal. -/
def rowM (μ : ι → ι → ℝ) (i : ι) : ℝ := ∑ j, μ i j

/-- The column marginal. -/
def colM (μ : ι → ι → ℝ) (j : ι) : ℝ := ∑ i, μ i j

/-- The expected payoff `⟨M, μ⟩`. -/
def pay (M μ : ι → ι → ℝ) : ℝ := ∑ i, ∑ j, μ i j * M i j

/-- **The summed gap is at most `δ`**: for every pure row deviation `i` and pure column deviation
`j`, the two gains sum to at most `δ`. -/
def SumGapLE (A B μ : ι → ι → ℝ) (δ : ℝ) : Prop :=
  ∀ i j, (∑ j', A i j' * colM μ j' - pay A μ) + (∑ i', rowM μ i' * B i' j - pay B μ) ≤ δ

/-- A law on `ι`. -/
def IsLaw (r : ι → ℝ) : Prop := (∀ i, 0 ≤ r i) ∧ ∑ i, r i = 1

/-- A joint law on `ι × ι`. -/
def IsJoint (μ : ι → ι → ℝ) : Prop := (∀ i j, 0 ≤ μ i j) ∧ ∑ i, ∑ j, μ i j = 1

lemma IsJoint.rowM {μ : ι → ι → ℝ} (h : IsJoint μ) : IsLaw (rowM μ) :=
  ⟨fun i => sum_nonneg fun j _ => h.1 i j, h.2⟩

lemma IsJoint.colM {μ : ι → ι → ℝ} (h : IsJoint μ) : IsLaw (colM μ) :=
  ⟨fun j => sum_nonneg fun i _ => h.1 i j, by unfold Lemmata.SparseEquilibria.Exchange.colM; rw [sum_comm]; exact h.2⟩

/-- A `u`-average of a family of bounds. -/
lemma avg_bound {u : ι → ℝ} (hu : IsLaw u) {c δ : ℝ} {f : ι → ℝ} (h : ∀ j, c + f j ≤ δ) :
    c + ∑ j, u j * f j ≤ δ := by
  have : ∑ j, u j * (c + f j) ≤ ∑ j, u j * δ :=
    sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j) (hu.1 j)
  simp only [mul_add, sum_add_distrib, ← sum_mul, hu.2, one_mul] at this
  linarith

/-- `Σ_j G_j r_j ≤ D̄` for a law `r` and `G ≤ D̄`. -/
lemma sum_le_of_law {r : ι → ℝ} (hr : IsLaw r) {G : ι → ℝ} {D : ℝ} (hG : ∀ j, G j ≤ D) :
    ∑ j, G j * r j ≤ D := by
  calc ∑ j, G j * r j ≤ ∑ j, D * r j :=
        sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hG j) (hr.1 j)
    _ = D := by rw [← mul_sum, hr.2, mul_one]

lemma sum_nonneg_of_law {r : ι → ℝ} (hr : IsLaw r) {G : ι → ℝ} (hG : ∀ j, 0 ≤ G j) :
    0 ≤ ∑ j, G j * r j := sum_nonneg fun j _ => mul_nonneg (hG j) (hr.1 j)

/-- `uᵀ Ψ r = 0` when `Ψ` is symmetric and `Ψ u = 0`. -/
lemma mean_zero {Ψ : ι → ι → ℝ} (hΨ : ∀ i j, Ψ i j = Ψ j i) {u : ι → ℝ}
    (hu : ∀ i, mv Ψ u i = 0) (r : ι → ℝ) : ∑ j, u j * mv Ψ r j = 0 := by
  unfold mv
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun k _ => ?_
  have := hu k
  unfold mv at this
  calc ∑ j, u j * (Ψ j k * r k) = r k * ∑ j, Ψ k j * u j :=
        by rw [mul_sum]; exact sum_congr rfl fun j _ => by rw [hΨ j k]; ring
    _ = 0 := by rw [this, mul_zero]

/-- **Forcing the marginals, the one-sided bounds.** For `A = Ψ − εG₁`, `B_g = −Ψ − εG₂`, a
symmetric `Ψ` with `Ψu = 0` for a law `u`, `0 ≤ G_k ≤ D̄` and summed gap at most `2εe₀`:
`(Ψq)_j ≤ 2ε(D̄+e₀)` and `(−Ψp)_j ≤ 2ε(D̄+e₀)`. -/
theorem force_bound {Ψ G₁ G₂ μ : ι → ι → ℝ} {u : ι → ℝ} {ε D e₀ : ℝ}
    (hΨ : ∀ i j, Ψ i j = Ψ j i) (hu : IsLaw u) (hΨu : ∀ i, mv Ψ u i = 0) (hμ : IsJoint μ)
    (hG₁ : ∀ i j, 0 ≤ G₁ i j ∧ G₁ i j ≤ D) (hG₂ : ∀ i j, 0 ≤ G₂ i j ∧ G₂ i j ≤ D) (hε : 0 ≤ ε)
    (hgap : SumGapLE (fun i j => Ψ i j - ε * G₁ i j) (fun i j => -Ψ i j - ε * G₂ i j) μ
      (2 * ε * e₀)) (j : ι) :
    mv Ψ (colM μ) j ≤ 2 * ε * (D + e₀) ∧ -mv Ψ (rowM μ) j ≤ 2 * ε * (D + e₀) := by
  have hp := hμ.rowM
  have hq := hμ.colM
  -- the welfare is nonpositive
  have hW : pay (fun i j => Ψ i j - ε * G₁ i j) μ + pay (fun i j => -Ψ i j - ε * G₂ i j) μ ≤ 0 := by
    unfold pay
    rw [← sum_add_distrib]
    refine sum_nonpos fun i _ => ?_
    rw [← sum_add_distrib]
    refine sum_nonpos fun j _ => ?_
    dsimp only
    nlinarith [mul_nonneg hε (mul_nonneg (hμ.1 i j) (hG₁ i j).1),
      mul_nonneg hε (mul_nonneg (hμ.1 i j) (hG₂ i j).1)]
  -- the row deviation term against a law of columns
  have hrow : ∀ i, mv Ψ (colM μ) i - ε * D ≤ ∑ j', (Ψ i j' - ε * G₁ i j') * colM μ j' := by
    intro i
    have h1 := sum_le_of_law hq (G := fun j' => G₁ i j') fun j' => (hG₁ i j').2
    have : ∑ j', (Ψ i j' - ε * G₁ i j') * colM μ j' =
        mv Ψ (colM μ) i - ε * ∑ j', G₁ i j' * colM μ j' := by
      unfold mv; rw [mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun _ _ => by ring
    rw [this]; nlinarith
  have hcol : ∀ j, -mv Ψ (rowM μ) j - ε * D ≤ ∑ i', rowM μ i' * (-Ψ i' j - ε * G₂ i' j) := by
    intro j
    have h1 := sum_le_of_law hp (G := fun i' => G₂ i' j) fun i' => (hG₂ i' j).2
    have : ∑ i', rowM μ i' * (-Ψ i' j - ε * G₂ i' j) =
        -mv Ψ (rowM μ) j - ε * ∑ i', G₂ i' j * rowM μ i' := by
      unfold mv
      rw [mul_sum, ← sum_neg_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun i' _ => by rw [hΨ i' j]; ring
    rw [this]; nlinarith
  constructor
  · -- average the column deviations over `u`
    have key := avg_bound hu (c := ∑ j', (Ψ j j' - ε * G₁ j j') * colM μ j' -
      pay (fun i j => Ψ i j - ε * G₁ i j) μ) fun k => hgap j k
    have hmz := mean_zero hΨ hΨu (rowM μ)
    have hc : ∀ k, -mv Ψ (rowM μ) k - ε * D - pay (fun i j => -Ψ i j - ε * G₂ i j) μ ≤
        ∑ i', rowM μ i' * (-Ψ i' k - ε * G₂ i' k) - pay (fun i j => -Ψ i j - ε * G₂ i j) μ :=
      fun k => by linarith [hcol k]
    have hsum : ∑ k, u k * (-mv Ψ (rowM μ) k - ε * D -
        pay (fun i j => -Ψ i j - ε * G₂ i j) μ) ≤
        ∑ k, u k * (∑ i', rowM μ i' * (-Ψ i' k - ε * G₂ i' k) -
          pay (fun i j => -Ψ i j - ε * G₂ i j) μ) :=
      sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hc k) (hu.1 k)
    have e : ∑ k, u k * (-mv Ψ (rowM μ) k - ε * D - pay (fun i j => -Ψ i j - ε * G₂ i j) μ) =
        -(∑ k, u k * mv Ψ (rowM μ) k) - (ε * D + pay (fun i j => -Ψ i j - ε * G₂ i j) μ) := by
      have : ∀ k, u k * (-mv Ψ (rowM μ) k - ε * D - pay (fun i j => -Ψ i j - ε * G₂ i j) μ) =
          -(u k * mv Ψ (rowM μ) k) - u k * (ε * D + pay (fun i j => -Ψ i j - ε * G₂ i j) μ) :=
        fun k => by ring
      rw [sum_congr rfl fun k _ => this k, sum_sub_distrib, sum_neg_distrib, ← sum_mul, hu.2,
        one_mul]
    rw [e, hmz] at hsum
    have := hrow j
    linarith
  · have key : ∀ k, (∑ i', rowM μ i' * (-Ψ i' j - ε * G₂ i' j) -
        pay (fun i j => -Ψ i j - ε * G₂ i j) μ) +
        (∑ j', (Ψ k j' - ε * G₁ k j') * colM μ j' - pay (fun i j => Ψ i j - ε * G₁ i j) μ) ≤
          2 * ε * e₀ := fun k => by linarith [hgap k j]
    have key := avg_bound hu key
    have hmz := mean_zero hΨ hΨu (colM μ)
    have hsum : ∑ k, u k * (mv Ψ (colM μ) k - ε * D -
        pay (fun i j => Ψ i j - ε * G₁ i j) μ) ≤
        ∑ k, u k * (∑ j', (Ψ k j' - ε * G₁ k j') * colM μ j' -
          pay (fun i j => Ψ i j - ε * G₁ i j) μ) :=
      sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (by linarith [hrow k]) (hu.1 k)
    have e : ∑ k, u k * (mv Ψ (colM μ) k - ε * D - pay (fun i j => Ψ i j - ε * G₁ i j) μ) =
        (∑ k, u k * mv Ψ (colM μ) k) - (ε * D + pay (fun i j => Ψ i j - ε * G₁ i j) μ) := by
      have : ∀ k, u k * (mv Ψ (colM μ) k - ε * D - pay (fun i j => Ψ i j - ε * G₁ i j) μ) =
          u k * mv Ψ (colM μ) k - u k * (ε * D + pay (fun i j => Ψ i j - ε * G₁ i j) μ) :=
        fun k => by ring
      rw [sum_congr rfl fun k _ => this k, sum_sub_distrib, ← sum_mul, hu.2, one_mul]
    rw [e, hmz] at hsum
    have := hcol j
    linarith

/-! ### The sup bound -/

/-- **Mean zero and a one-sided bound give a two-sided bound**: if `v ≤ c` (`c ≥ 0`) and
`Σ_j u_j v_j = 0` for a law `u ≥ b > 0`, then `|v_j| ≤ c/b`. -/
theorem abs_le_of_mean_zero {u v : ι → ℝ} (hu : IsLaw u) {b c : ℝ} (hb : 0 < b)
    (hub : ∀ j, b ≤ u j) (hc : 0 ≤ c) (hv : ∀ j, v j ≤ c) (h0 : ∑ j, u j * v j = 0) (j : ι) :
    |v j| ≤ c / b := by
  have hu1 : u j ≤ 1 := by rw [← hu.2]; exact single_le_sum (fun k _ => hu.1 k) (mem_univ j)
  have hrest : ∑ k ∈ univ.erase j, u k * v k ≤ c := by
    calc ∑ k ∈ univ.erase j, u k * v k ≤ ∑ k ∈ univ.erase j, u k * c :=
          sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hv k) (hu.1 k)
      _ ≤ ∑ k, u k * c :=
          sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun k _ _ => mul_nonneg (hu.1 k) hc
      _ = c := by rw [← sum_mul, hu.2, one_mul]
  have hsplit := add_sum_erase univ (fun k => u k * v k) (mem_univ j)
  rw [h0] at hsplit
  have hlow : -c ≤ u j * v j := by linarith
  have hb1 : b ≤ 1 := (hub j).trans hu1
  have hlo : -c ≤ v j * b := by
    by_cases hvj : 0 ≤ v j
    · nlinarith
    · nlinarith [hub j]
  rw [abs_le, ← neg_div]
  exact ⟨(div_le_iff₀ hb).mpr hlo, (hv j).trans ((le_div_iff₀ hb).mpr (by nlinarith))⟩

/-- A law with all entries at least `b` has `|ι| b ≤ 1`. -/
lemma card_mul_le_one {u : ι → ℝ} (hu : IsLaw u) {b : ℝ} (hub : ∀ j, b ≤ u j) :
    (Fintype.card ι : ℝ) * b ≤ 1 := by
  calc (Fintype.card ι : ℝ) * b = ∑ _j : ι, b := by rw [sum_const, card_univ, nsmul_eq_mul]
    _ ≤ ∑ j, u j := sum_le_sum fun j _ => hub j
    _ = 1 := hu.2

/-- **The sup bound**: both marginals satisfy `|(Ψr)_j| ≤ h = 2ε(D̄+e₀)/b`. -/
theorem force_sup {Ψ G₁ G₂ μ : ι → ι → ℝ} {u : ι → ℝ} {ε D e₀ b : ℝ}
    (hΨ : ∀ i j, Ψ i j = Ψ j i) (hu : IsLaw u) (hΨu : ∀ i, mv Ψ u i = 0) (hb : 0 < b)
    (hub : ∀ j, b ≤ u j) (hμ : IsJoint μ) (hG₁ : ∀ i j, 0 ≤ G₁ i j ∧ G₁ i j ≤ D)
    (hG₂ : ∀ i j, 0 ≤ G₂ i j ∧ G₂ i j ≤ D) (hε : 0 ≤ ε) (he₀ : 0 ≤ e₀)
    (hgap : SumGapLE (fun i j => Ψ i j - ε * G₁ i j) (fun i j => -Ψ i j - ε * G₂ i j) μ
      (2 * ε * e₀)) (j : ι) :
    |mv Ψ (colM μ) j| ≤ 2 * ε * (D + e₀) / b ∧ |mv Ψ (rowM μ) j| ≤ 2 * ε * (D + e₀) / b := by
  have hD : 0 ≤ D := by
    obtain ⟨k⟩ : Nonempty ι := ⟨j⟩
    exact (hG₁ k k).1.trans (hG₁ k k).2
  have hc : 0 ≤ 2 * ε * (D + e₀) := by positivity
  have hB := force_bound hΨ hu hΨu hμ hG₁ hG₂ hε hgap
  refine ⟨abs_le_of_mean_zero hu hb hub hc (fun k => (hB k).1) (mean_zero hΨ hΨu _) j, ?_⟩
  have := abs_le_of_mean_zero (v := fun k => -mv Ψ (rowM μ) k) hu hb hub hc (fun k => (hB k).2)
    (by simp only [mul_neg, sum_neg_distrib, mean_zero hΨ hΨu, neg_zero]) j
  rwa [abs_neg] at this

/-! ### The repair -/

/-- The repaired vector `r − Ψr + (h/b)u`. -/
def repair (Ψ : ι → ι → ℝ) (u : ι → ℝ) (h b : ℝ) (r : ι → ℝ) (i : ι) : ℝ :=
  r i - mv Ψ r i + h / b * u i

/-- **The repair is legal** when `x − Ψx ∈ K` for all `x` and `u ∈ K`. -/
lemma repair_mem {K : Submodule ℝ (ι → ℝ)} {Ψ : ι → ι → ℝ} (hK : ∀ x, (fun i => x i - mv Ψ x i) ∈ K)
    {u : ι → ℝ} (hu : u ∈ K) (h b : ℝ) (r : ι → ℝ) : repair Ψ u h b r ∈ K := by
  have : repair Ψ u h b r = (fun i => r i - mv Ψ r i) + (h / b) • u := by
    funext i; simp [repair]
  rw [this]
  exact K.add_mem (hK r) (K.smul_mem _ hu)

/-- **The repair is nonnegative** when `r ≥ 0`, `|Ψr| ≤ h` and `u ≥ b > 0`. -/
lemma repair_nonneg {Ψ : ι → ι → ℝ} {u r : ι → ℝ} {h b : ℝ} (hb : 0 < b) (hub : ∀ j, b ≤ u j)
    (hr : ∀ j, 0 ≤ r j) (hΨr : ∀ j, |mv Ψ r j| ≤ h) (i : ι) : 0 ≤ repair Ψ u h b r i := by
  unfold repair
  have h0 : 0 ≤ h := (abs_nonneg _).trans (hΨr i)
  have : h ≤ h / b * u i := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hb]; exact mul_le_mul_of_nonneg_left (hub i) h0
  have := (abs_le.mp (hΨr i)).2
  linarith [hr i]

/-- **The repair is `ℓ₁`-close**: `Σ_i |repair_i − r_i| ≤ |ι| h + h/b`. -/
lemma repair_l1 {Ψ : ι → ι → ℝ} {u r : ι → ℝ} {h b : ℝ} (hb : 0 < b) (hu : IsLaw u)
    (hΨr : ∀ j, |mv Ψ r j| ≤ h) :
    ∑ i, |repair Ψ u h b r i - r i| ≤ Fintype.card ι * h + h / b := by
  have h0 : ∀ j, 0 ≤ h := fun j => (abs_nonneg _).trans (hΨr j)
  calc ∑ i, |repair Ψ u h b r i - r i| ≤ ∑ i, (h + h / b * u i) := by
        refine sum_le_sum fun i _ => ?_
        unfold repair
        calc |r i - mv Ψ r i + h / b * u i - r i| = |-mv Ψ r i + h / b * u i| := by ring_nf
          _ ≤ |-mv Ψ r i| + |h / b * u i| := abs_add_le _ _
          _ = |mv Ψ r i| + h / b * u i := by
              rw [abs_neg, abs_of_nonneg (mul_nonneg (div_nonneg (h0 i) hb.le) (hu.1 i))]
          _ ≤ _ := by linarith [hΨr i]
    _ = Fintype.card ι * h + h / b := by
        rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum, hu.2, mul_one]

/-- The normalized repair. -/
def repairN (Ψ : ι → ι → ℝ) (u : ι → ℝ) (h b : ℝ) (r : ι → ℝ) : ι → ℝ :=
  (∑ i, repair Ψ u h b r i)⁻¹ • repair Ψ u h b r

/-- **Normalizing a nonnegative vector close to a law**: if `x ≥ 0` and `Σ|x − r| ≤ ν/2 ≤ 1/2`
for a law `r`, then `x / Σx` is a law at `ℓ₁` distance at most `ν` from `r`. -/
lemma normalize_close {x r : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (hr : IsLaw r) {ν : ℝ} (hν : ν ≤ 1)
    (hxr : ∑ i, |x i - r i| ≤ ν / 2) :
    IsLaw ((∑ i, x i)⁻¹ • x) ∧ ∑ i, |((∑ i, x i)⁻¹ • x) i - r i| ≤ ν := by
  set S := ∑ i, x i
  have hd : |S - 1| ≤ ν / 2 := by
    rw [← hr.2, ← sum_sub_distrib]; exact (abs_sum_le_sum_abs _ _).trans hxr
  have hS : 0 < S := by have := (abs_le.mp hd).1; linarith
  have hn : ∀ i, 0 ≤ (S⁻¹ • x) i := fun i => by
    simp only [Pi.smul_apply, smul_eq_mul]; exact mul_nonneg (inv_nonneg.mpr hS.le) (hx i)
  have hm : ∑ i, (S⁻¹ • x) i = 1 := by
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum]; exact inv_mul_cancel₀ hS.ne'
  refine ⟨⟨hn, hm⟩, ?_⟩
  calc ∑ i, |((S)⁻¹ • x) i - r i| ≤ ∑ i, (|S⁻¹ * x i - x i| + |x i - r i|) :=
        sum_le_sum fun i _ => by
          simp only [Pi.smul_apply, smul_eq_mul]
          exact abs_sub_le _ _ _
    _ = |S⁻¹ - 1| * S + ∑ i, |x i - r i| := by
        rw [sum_add_distrib, mul_sum]
        congr 1
        refine sum_congr rfl fun i _ => ?_
        rw [← sub_one_mul, abs_mul, abs_of_nonneg (hx i)]
    _ = |S - 1| + ∑ i, |x i - r i| := by
        congr 1
        rw [← abs_of_pos hS, ← abs_mul, abs_of_pos hS, sub_mul, inv_mul_cancel₀ hS.ne', one_mul,
          abs_sub_comm]
    _ ≤ ν := by linarith

/-- **The repaired marginal is a legal law at `ℓ₁` distance at most `ν`.** -/
theorem repairN_spec {K : Submodule ℝ (ι → ℝ)} {Ψ : ι → ι → ℝ}
    (hK : ∀ x, (fun i => x i - mv Ψ x i) ∈ K) {u : ι → ℝ} (huK : u ∈ K) (hu : IsLaw u) {b : ℝ}
    (hb : 0 < b) (hub : ∀ j, b ≤ u j) {r : ι → ℝ} (hr : IsLaw r) {h ν : ℝ}
    (hΨr : ∀ j, |mv Ψ r j| ≤ h) (hν : ν ≤ 1) (hh : Fintype.card ι * h + h / b ≤ ν / 2) :
    repairN Ψ u h b r ∈ K ∧ IsLaw (repairN Ψ u h b r) ∧
      ∑ i, |repairN Ψ u h b r i - r i| ≤ ν := by
  have hc := normalize_close (repair_nonneg hb hub hr.1 hΨr) hr hν
    ((repair_l1 hb hu hΨr).trans hh)
  exact ⟨K.smul_mem _ (repair_mem hK huK h b r), hc.1, hc.2⟩

/-! ### The constants -/

/-- `ε = ν b² / (8(D̄+e₀))` (`b = β_*^λ`). -/
def forceε (ν b D e₀ : ℝ) : ℝ := ν * b ^ 2 / (8 * (D + e₀))

/-- **The arithmetic of the repair**: with `ε = forceε` and `h = 2ε(D̄+e₀)/b`,
`|ι| h + h/b ≤ ν/2` as soon as `|ι| b ≤ 1`. -/
lemma force_arith {ν b D e₀ : ℝ} (hν : 0 ≤ ν) (hb : 0 < b) (hDe : 0 < D + e₀)
    (hcard : (Fintype.card ι : ℝ) * b ≤ 1) :
    (Fintype.card ι : ℝ) * (2 * forceε ν b D e₀ * (D + e₀) / b) +
      2 * forceε ν b D e₀ * (D + e₀) / b / b ≤ ν / 2 := by
  have e1 : 2 * forceε ν b D e₀ * (D + e₀) / b = ν * b / 4 := by
    unfold forceε; field_simp; ring
  rw [e1]
  have e2 : ν * b / 4 / b = ν / 4 := by field_simp
  rw [e2]
  nlinarith

/-! ### Everything together -/

/-- **Forcing the marginals.** Let `Ψ` be symmetric with `x − Ψx ∈ K` for every `x`, `u ∈ K` a
law with `Ψu = 0` and entries at least `b > 0`, `0 ≤ G_k ≤ D̄`, `0 ≤ e₀`, `D̄ + e₀ > 0`,
`0 ≤ ν ≤ 1` and `ε = forceε ν b D̄ e₀`. If the summed gap of a joint law `μ` in the game
`A = Ψ − εG₁`, `B_g = −Ψ − εG₂` is at most `2εe₀`, then both marginals are within `ℓ₁` distance
`ν` of legal laws (`repairN`, computed from the marginal alone). -/
theorem force_marginals {K : Submodule ℝ (ι → ℝ)} {Ψ G₁ G₂ μ : ι → ι → ℝ} {u : ι → ℝ}
    {D e₀ b ν : ℝ} (hΨ : ∀ i j, Ψ i j = Ψ j i) (hK : ∀ x, (fun i => x i - mv Ψ x i) ∈ K)
    (huK : u ∈ K) (hu : IsLaw u) (hΨu : ∀ i, mv Ψ u i = 0) (hb : 0 < b) (hub : ∀ j, b ≤ u j)
    (hμ : IsJoint μ) (hG₁ : ∀ i j, 0 ≤ G₁ i j ∧ G₁ i j ≤ D)
    (hG₂ : ∀ i j, 0 ≤ G₂ i j ∧ G₂ i j ≤ D) (he₀ : 0 ≤ e₀) (hDe : 0 < D + e₀) (hν0 : 0 ≤ ν)
    (hν : ν ≤ 1)
    (hgap : SumGapLE (fun i j => Ψ i j - forceε ν b D e₀ * G₁ i j)
      (fun i j => -Ψ i j - forceε ν b D e₀ * G₂ i j) μ (2 * forceε ν b D e₀ * e₀)) :
    let h := 2 * forceε ν b D e₀ * (D + e₀) / b
    (repairN Ψ u h b (rowM μ) ∈ K ∧ IsLaw (repairN Ψ u h b (rowM μ)) ∧
      ∑ i, |repairN Ψ u h b (rowM μ) i - rowM μ i| ≤ ν) ∧
    (repairN Ψ u h b (colM μ) ∈ K ∧ IsLaw (repairN Ψ u h b (colM μ)) ∧
      ∑ i, |repairN Ψ u h b (colM μ) i - colM μ i| ≤ ν) := by
  intro h
  have hε : 0 ≤ forceε ν b D e₀ := by unfold forceε; positivity
  have hs := force_sup hΨ hu hΨu hb hub hμ hG₁ hG₂ hε he₀ hgap
  have ha := force_arith (ι := ι) hν0 hb hDe (card_mul_le_one hu hub)
  exact ⟨repairN_spec hK huK hu hb hub hμ.rowM (fun j => (hs j).2) hν ha,
    repairN_spec hK huK hu hb hub hμ.colM (fun j => (hs j).1) hν ha⟩

/-! ### The projector `Ψ = I − P_K` -/

section Proj
variable (K : Submodule ℝ (ι → ℝ))

lemma mv_projΨ (x : ι → ℝ) (i : ι) : mv (projΨ K) x i = x i - projP K x i := by
  unfold mv projΨ
  have : projP K x = ∑ j, x j • projP K (Pi.single j 1) := by
    rw [LinearMap.pi_apply_eq_sum_univ (projP K) x]
    simp only [single_eq_ite]
  rw [this]
  simp only [sub_mul, ite_mul, one_mul, zero_mul, sum_sub_distrib, sum_ite_eq, mem_univ,
    ite_true, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  congr 1
  exact sum_congr rfl fun j _ => mul_comm _ _

/-- **`x − Ψx ∈ K`.** -/
theorem sub_mv_projΨ_mem (x : ι → ℝ) : (fun i => x i - mv (projΨ K) x i) ∈ K := by
  have : (fun i => x i - mv (projΨ K) x i) = projP K x := by
    funext i; rw [mv_projΨ]; ring
  rw [this]; exact projP_mem K x

/-- **`Ψx = 0 ↔ x ∈ K`.** -/
theorem mv_projΨ_eq_zero (x : ι → ℝ) : (∀ i, mv (projΨ K) x i = 0) ↔ x ∈ K := by
  rw [← projP_eq_self_iff]
  simp only [mv_projΨ, sub_eq_zero, funext_iff]
  exact ⟨fun h i => (h i).symm, fun h i => (h i).symm⟩

/-- **`Ψ` is symmetric.** -/
theorem projΨ_symm (i j : ι) : projΨ K i j = projΨ K j i := by
  unfold projΨ
  have h := (eucK K).inner_starProjection_left_eq_right (WithLp.toLp 2 (Pi.single i (1 : ℝ)))
    (WithLp.toLp 2 (Pi.single j (1 : ℝ)))
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h
  rw [single_one_dotProduct, dotProduct_single_one] at h
  change projP K (Pi.single i 1) j = projP K (Pi.single j 1) i at h
  rw [h]
  congr 1
  simp only [eq_comm]

end Proj

end Lemmata.SparseEquilibria.Exchange
