module

public import Lemmata.SparseEquilibria.FinGame
public import Lemmata.SparseEquilibria.Coupling

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Forcing the marginals for the game of `thm:finite`

"Put `e₀ = 1/16`, `ν = 1/(100 D̄)` and `ε = ν β_*^{2λ}/(8(D̄+e₀))`. Let `π` be a joint law of
strings with marginals `p` and `q` whose summed gap in `eq:game` is at most `2εe₀`. … Normalizing
it gives a legal law at `ℓ₁` distance at most `ν` from `r`. These repairs are computed separately
on the two marginals. For the analysis apply the corresponding maximal coupling channels to the
rows and the columns of `π`, which changes `π` by at most `2ν` in `ℓ₁` and does not increase its
rank."

For a class (2) instance `A` (`0 < A.n`) and a string length `λ > 0`, with strings
`FStr A H λ = Str (FinAlph A H) λ`:

* `finLegal = E^{⊗λ}` (`E = (finLetter A H).sliceE`), `finΨ = projΨ finLegal = I − P_{E^{⊗λ}}`,
  `finU = p_*^{⊗λ}`, `finE0 = 1/16`, `finNu = 1/(100 D̄)`,
  `finEps = forceε ν β_*^λ D̄ e₀ = ν β_*^{2λ}/(8(D̄+e₀))`, `finH = 2ε(D̄+e₀)/β_*^λ`;
* the game `eq:game`: `finGA = Ψ − εG₁`, `finGB = −Ψ − εG₂`;
* `finRep hn r = repairN Ψ u h β_*^λ r`, the repair of a marginal (a function of `r` alone);
* **`fin_force`**: if the summed gap of a joint law `μ` of strings is at most `2εe₀`, the repaired
  marginals `p̃ = finRep (rowM μ)`, `q̃ = finRep (colM μ)` are legal laws at `ℓ₁` distance at most
  `ν` from `p, q`, and the repaired table `μ̃ = couple μ p̃ q̃` is a joint law with marginals
  `p̃, q̃`, at `ℓ₁` distance at most `2ν` from `μ`, of rank at most that of `μ`.
-/

open Real Finset
open scoped Classical
noncomputable section
open Lemmata.PolyhedralPPAD Lemmata.PolyhedralPPAD.Exact
namespace Lemmata.SparseEquilibria.Exchange
open Lemmata.SparseEquilibria.Info Lemmata.SparseEquilibria.Sparse Lemmata.PolyhedralPPAD.MinMax

variable (A : FullInstance) (H lam : ℕ)

/-- Strings of length `λ` over the alphabet of `thm:finite`. -/
abbrev FStr := Str (FinAlph A H) lam

/-- The legal vectors `E^{⊗λ}`. -/
def finLegal : Submodule ℝ (FStr A H lam → ℝ) := tensPow (finLetter A H).sliceE lam

/-- `Ψ = I − P_{E^{⊗λ}}`. -/
def finΨ : FStr A H lam → FStr A H lam → ℝ := projΨ (finLegal A H lam)

/-- `e₀ = 1/16`. -/
def finE0 : ℝ := 1 / 16

/-- `ν = 1/(100 D̄)`. -/
def finNu : ℝ := 1 / (100 * finDbar A H)

/-- `ε = ν β_*^{2λ}/(8(D̄+e₀))`. -/
def finEps : ℝ := forceε (finNu A H) (βStar A H ^ lam) (finDbar A H) finE0

/-- `h = 2ε(D̄+e₀)/β_*^λ`. -/
def finH : ℝ := 2 * finEps A H lam * (finDbar A H + finE0) / βStar A H ^ lam

/-- The row payoff `A = Ψ − εG₁` of `eq:game`. -/
def finGA (i j : FStr A H lam) : ℝ := finΨ A H lam i j - finEps A H lam * finG1 i j

/-- The column payoff `B_g = −Ψ − εG₂` of `eq:game`. -/
def finGB (i j : FStr A H lam) : ℝ := -finΨ A H lam i j - finEps A H lam * finG2 i j

variable {A H lam}

/-- The strict legal law `u = p_*^{⊗λ}`. -/
def finU (hn : 0 < A.n) : FStr A H lam → ℝ := powLaw ((finLetter A H).p (finStrict hn))

/-- The repair of a marginal. -/
def finRep (hn : 0 < A.n) (r : FStr A H lam → ℝ) : FStr A H lam → ℝ :=
  repairN (finΨ A H lam) (finU hn) (finH A H lam) (βStar A H ^ lam) r

lemma finU_law (hn : 0 < A.n) : IsLaw (finU (H := H) (lam := lam) hn) :=
  ⟨(finPow_legal lam hn (finStrict_mem hn)).2.1, (finPow_legal lam hn (finStrict_mem hn)).2.2⟩

lemma finU_mem (hn : 0 < A.n) : finU (H := H) (lam := lam) hn ∈ finLegal A H lam := finU_legal lam hn

lemma finΨ_u (hn : 0 < A.n) (i : FStr A H lam) : mv (finΨ A H lam) (finU hn) i = 0 :=
  (mv_projΨ_eq_zero (finLegal A H lam) _).mpr (finU_mem hn) i

lemma mBar_ge_one (hn : 0 < A.n) : 1 ≤ mBar A H := by
  have : Nonempty (Fin A.n) := ⟨⟨0, hn⟩⟩
  have h1 : (1 : ℝ) ≤ Fintype.card (Addr A.n H) := by exact_mod_cast Fintype.card_pos
  have h2 : (1 : ℝ) ≤ Fintype.card (Table H) := by exact_mod_cast Fintype.card_pos
  unfold mBar; nlinarith

lemma finDbar_ge_one (hn : 0 < A.n) : 1 ≤ finDbar A H := by
  have hm := mBar_ge_one (H := H) hn
  have hB := capB_ge_two (H := H)
  unfold finDbar; nlinarith

lemma finNu_pos (hn : 0 < A.n) : 0 < finNu A H := by
  unfold finNu; have := finDbar_pos (H := H) hn; positivity

lemma finNu_le_one (hn : 0 < A.n) : finNu A H ≤ 1 := by
  unfold finNu; have := finDbar_ge_one (H := H) hn
  rw [div_le_one (by positivity)]; linarith

/-- **Forcing the marginals for the game of `thm:finite`.** If the summed gap of a joint law `μ`
of strings in `eq:game` is at most `2εe₀`, the repaired marginals are legal laws at `ℓ₁` distance
at most `ν`, and the repaired table `couple μ p̃ q̃` is a joint law with marginals `p̃, q̃`, at `ℓ₁`
distance at most `2ν` from `μ`, of rank at most that of `μ`. -/
theorem fin_force (hn : 0 < A.n) (hl : 0 < lam) {μ : FStr A H lam → FStr A H lam → ℝ}
    (hμ : IsJoint μ)
    (hgap : SumGapLE (finGA A H lam) (finGB A H lam) μ (2 * finEps A H lam * finE0)) :
    let p := finRep hn (rowM μ)
    let q := finRep hn (colM μ)
    (p ∈ finLegal A H lam ∧ IsLaw p ∧ ∑ i, |p i - rowM μ i| ≤ finNu A H) ∧
    (q ∈ finLegal A H lam ∧ IsLaw q ∧ ∑ i, |q i - colM μ i| ≤ finNu A H) ∧
    (IsJoint (couple μ p q) ∧ rowM (couple μ p q) = p ∧ colM (couple μ p q) = q ∧
      ∑ i, ∑ j, |couple μ p q i j - μ i j| ≤ 2 * finNu A H ∧
      Matrix.rank (tab (couple μ p q)) ≤ Matrix.rank (tab μ)) := by
  intro p q
  have hD := finDbar_pos (H := H) hn
  have hF := force_marginals (K := finLegal A H lam) (u := finU hn) (projΨ_symm _)
    (sub_mv_projΨ_mem _) (finU_mem hn) (finU_law hn) (finΨ_u (H := H) hn)
    (pow_pos (βStar_pos (H := H) hn) lam) (finU_ge lam hn) hμ
    (fun i j => finG1_bounds hn hl i j) (fun i j => finG2_bounds hn hl i j)
    (by norm_num [finE0]) (by unfold finE0; positivity) (finNu_pos hn).le (finNu_le_one hn) hgap
  obtain ⟨hp, hq⟩ := hF
  have hc := coupling_repair hμ hp.2.1 hq.2.1
  refine ⟨hp, hq, hc.1, hc.2.1, hc.2.2.1, ?_, hc.2.2.2.2⟩
  have : ∑ i, |rowM μ i - p i| + ∑ j, |colM μ j - q j| ≤ 2 * finNu A H := by
    have e1 : ∑ i, |rowM μ i - p i| = ∑ i, |p i - rowM μ i| :=
      sum_congr rfl fun i _ => abs_sub_comm _ _
    have e2 : ∑ j, |colM μ j - q j| = ∑ j, |q j - colM μ j| :=
      sum_congr rfl fun j _ => abs_sub_comm _ _
    have hp' : ∑ i, |p i - rowM μ i| ≤ finNu A H := hp.2.2
    have hq' : ∑ i, |q i - colM μ i| ≤ finNu A H := hq.2.2
    rw [e1, e2]; linarith
  exact hc.2.2.2.1.trans this

end Lemmata.SparseEquilibria.Exchange
