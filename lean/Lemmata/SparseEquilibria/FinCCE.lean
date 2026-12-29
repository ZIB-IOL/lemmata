module

public import Lemmata.SparseEquilibria.FinDecoding
public import Lemmata.SparseEquilibria.Membership

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# `thm:finite`: payoffs in `[0,1]` and ε-CCEs

"Every entry of `Ψ` has absolute value at most one and `εD̄ ≤ 1`, so `u ↦ (u+2)/4` maps both payoff
matrices into `[0,1]` and divides regrets by four; an individual error `εe₀/4` in these units
therefore suffices."

Generic (a finite `ι`, a subspace `K`):

* `projP_entry`, **`projΨ_abs_le`**: `|Ψ_ij| ≤ 1` for `Ψ = I − P_K` (`P_ij = ⟨e_i, P e_j⟩`,
  Cauchy–Schwarz and `‖P‖ ≤ 1`);
* `RegLE A B μ δ`: an ε-CCE for real payoffs on `ι` (each pure deviation of each player gains at
  most `δ`); `RegLE.sumGap` (`⇒ SumGapLE … 2δ`); `resc u = (u+2)/4`, **`regLE_resc`** (regrets of the
  rescaled game are those of the original divided by four);
* **`cce_iff_regLE`**: `Membership.CCE` of rational payoffs on `Fin n` is `RegLE` of their casts.

For `thm:finite`:

* `finβ_le_one` (`β_*^λ ≤ 1`), `finEpsD_le_one` (`εD̄ ≤ 1`);
* `finA01 = (A+2)/4`, `finB01 = (B_g+2)/4`; **`finA01_mem`**, **`finB01_mem`**: entries in `[0,1]`;
* **`fin_cce`**: from an `εe₀/4`-CCE of rank at most `T` of `(finA01, finB01)`, some history's
  candidate `(I−M) readField(b̄)`, `b̄` read off the repaired column marginal `finRep (colM μ)`,
  lies in `P` and has `gap_P ≤ 2ρ/3` (for `λ ≥ 4C⁴T²`, `log T ≤ L`, `H` as in `thm:tables`).
-/

open Real Finset
open scoped Classical
noncomputable section
open Lemmata.PolyhedralPPAD Lemmata.PolyhedralPPAD.Exact
namespace Lemmata.SparseEquilibria.Exchange
open Lemmata.SparseEquilibria.Info Lemmata.SparseEquilibria.Sparse Lemmata.PolyhedralPPAD.MinMax

section Generic
variable {ι : Type*} [Fintype ι]

section Proj
variable (K : Submodule ℝ (ι → ℝ))

lemma projP_entry (i j : ι) :
    projP K (Pi.single j 1) i = inner ℝ (WithLp.toLp 2 (Pi.single (M := fun _ : ι => ℝ) i 1))
      ((eucK K).starProjection (WithLp.toLp 2 (Pi.single (M := fun _ : ι => ℝ) j 1))) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial]
  rw [dotProduct_single_one]
  rfl

lemma norm_toLp_single (i : ι) : ‖WithLp.toLp 2 (Pi.single (M := fun _ : ι => ℝ) i 1)‖ = 1 := by
  rw [PiLp.toLp_single, PiLp.norm_single, norm_one]

/-- **`|Ψ_ij| ≤ 1`** for the orthogonal projector `Ψ = I − P_K`. -/
theorem projΨ_abs_le (i j : ι) : |projΨ K i j| ≤ 1 := by
  set S := (eucK K).starProjection
  let v : ι → EuclideanSpace ℝ ι := fun a => WithLp.toLp 2 (Pi.single (M := fun _ : ι => ℝ) a 1)
  have hS : ∀ x, ‖S x‖ ≤ ‖x‖ := fun x =>
    (S.le_opNorm x).trans (by
      have := Submodule.starProjection_norm_le (eucK K)
      nlinarith [norm_nonneg x])
  have hcs : ∀ a b, |inner ℝ (v a) (S (v b))| ≤ 1 := fun a b => by
    refine (abs_real_inner_le_norm _ _).trans ?_
    have h1 : ‖v a‖ = 1 := norm_toLp_single a
    have h2 : ‖S (v b)‖ ≤ 1 := (hS (v b)).trans (norm_toLp_single b).le
    rw [h1, one_mul]; exact h2
  unfold projΨ
  rw [projP_entry]
  change |(if i = j then 1 else 0) - inner ℝ (v i) (S (v j))| ≤ 1
  by_cases h : i = j
  · subst h
    have h0 : 0 ≤ inner ℝ (v i) (S (v i)) := by
      have e := Submodule.starProjection_inner_eq_zero (K := eucK K) (v i) (S (v i))
        (Submodule.starProjection_apply_mem _ _)
      rw [inner_sub_left] at e
      have : inner ℝ (v i) (S (v i)) = inner ℝ (S (v i)) (S (v i)) := by linarith
      rw [this]; exact real_inner_self_nonneg
    have := (abs_le.mp (hcs i i)).2
    simp only [ite_true]
    rw [abs_le]; constructor <;> linarith
  · simp only [h, ite_false, zero_sub, abs_neg]
    exact hcs i j

end Proj

/-- **An ε-CCE for real payoffs on `ι`**: a joint law under which every pure deviation of either
player gains at most `δ`. -/
def RegLE (A B μ : ι → ι → ℝ) (δ : ℝ) : Prop :=
  IsJoint μ ∧ (∀ i, ∑ j', A i j' * colM μ j' - pay A μ ≤ δ) ∧
    (∀ j, ∑ i', rowM μ i' * B i' j - pay B μ ≤ δ)

lemma RegLE.sumGap {A B μ : ι → ι → ℝ} {δ : ℝ} (h : RegLE A B μ δ) : SumGapLE A B μ (2 * δ) :=
  fun i j => by linarith [h.2.1 i, h.2.2 j]

/-- The affine rescaling `u ↦ (u+2)/4`. -/
def resc (A : ι → ι → ℝ) (i j : ι) : ℝ := (A i j + 2) / 4

lemma pay_resc {μ : ι → ι → ℝ} (hμ : IsJoint μ) (A : ι → ι → ℝ) :
    pay (resc A) μ = (pay A μ + 2) / 4 := by
  unfold pay resc
  have : ∀ i, ∑ j, μ i j * ((A i j + 2) / 4) = (∑ j, μ i j * A i j) / 4 + (∑ j, μ i j) / 2 :=
    fun i => by rw [sum_div, sum_div, ← sum_add_distrib]; exact sum_congr rfl fun j _ => by ring
  rw [sum_congr rfl fun i _ => this i, sum_add_distrib, ← sum_div, ← sum_div, hμ.2]
  ring

/-- **Rescaling divides regrets by four.** -/
theorem regLE_resc {A B μ : ι → ι → ℝ} {δ : ℝ} (h : RegLE (resc A) (resc B) μ δ) :
    RegLE A B μ (4 * δ) := by
  obtain ⟨hμ, hA, hB⟩ := h
  have hq := hμ.colM
  have hp := hμ.rowM
  refine ⟨hμ, fun i => ?_, fun j => ?_⟩
  · have := hA i
    rw [pay_resc hμ] at this
    unfold resc at this
    have e : ∑ j', (A i j' + 2) / 4 * colM μ j' = (∑ j', A i j' * colM μ j') / 4 + 1 / 2 := by
      have : ∑ j', (A i j' + 2) / 4 * colM μ j' =
          ∑ j', (A i j' * colM μ j' / 4 + colM μ j' / 2) := sum_congr rfl fun j _ => by ring
      rw [this, sum_add_distrib, ← sum_div, ← sum_div, hq.2]
    rw [e] at this
    linarith
  · have := hB j
    rw [pay_resc hμ] at this
    unfold resc at this
    have e : ∑ i', rowM μ i' * ((B i' j + 2) / 4) = (∑ i', rowM μ i' * B i' j) / 4 + 1 / 2 := by
      have : ∑ i', rowM μ i' * ((B i' j + 2) / 4) =
          ∑ i', (rowM μ i' * B i' j / 4 + rowM μ i' / 2) := sum_congr rfl fun i _ => by ring
      rw [this, sum_add_distrib, ← sum_div, ← sum_div, hp.2]
    rw [e] at this
    linarith

end Generic

/-- **`Membership.CCE` is `RegLE`** for the casts of rational payoffs on `Fin n`. -/
theorem cce_iff_regLE {n : ℕ} (A B : SparseVI.Pay n) (w : SparseVI.Law n) (ε : ℝ) :
    SparseVI.CCE A B w ε ↔
      RegLE (fun i j => (A i j : ℝ)) (fun i j => (B i j : ℝ)) (fun i j => w i j) ε := by
  have hu : ∀ (M : SparseVI.Pay n), SparseVI.utility M w = pay (fun i j => (M i j : ℝ)) w :=
    fun M => rfl
  have hr : ∀ (M : SparseVI.Pay n) i, SparseVI.utility M
      (SparseVI.product (SparseVI.pureAct i) (SparseVI.colMarg w)) =
      ∑ j', (M i j' : ℝ) * colM (fun i j => w i j) j' := fun M i => by
    simp [SparseVI.utility, SparseVI.product, SparseVI.pureAct, SparseVI.colMarg, colM,
      Matrix.vecMulVec_apply, mul_comm]
  have hc : ∀ (M : SparseVI.Pay n) j, SparseVI.utility M
      (SparseVI.product (SparseVI.rowMarg w) (SparseVI.pureAct j)) =
      ∑ i', rowM (fun i j => w i j) i' * (M i' j : ℝ) := fun M j => by
    simp [SparseVI.utility, SparseVI.product, SparseVI.pureAct, SparseVI.rowMarg, rowM,
      Matrix.vecMulVec_apply]
  unfold SparseVI.CCE RegLE
  simp only [hu, hr, hc]
  rfl

/-! ### The game of `thm:finite` with entries in `[0,1]` -/

variable {A : FullInstance} {H lam : ℕ}

lemma finβ_le_one (hn : 0 < A.n) : βStar A H ^ lam ≤ 1 := by
  have h := card_mul_le_one (finU_law (H := H) (lam := lam) hn) (finU_ge lam hn)
  have : (1 : ℝ) ≤ Fintype.card (FStr A H lam) := by
    have : Nonempty (FStr A H lam) := ⟨fun _ => .inr (.inr ())⟩
    exact_mod_cast Fintype.card_pos
  have := pow_pos (βStar_pos (H := H) hn) lam
  nlinarith

lemma finEpsD_le_one (hn : 0 < A.n) : finEps A H lam * finDbar A H ≤ 1 := by
  have hD := finDbar_pos (H := H) hn
  have hb := finβ_le_one (H := H) (lam := lam) hn
  have hb0 := pow_pos (βStar_pos (H := H) hn) lam
  have hb2 : (βStar A H ^ lam) ^ 2 ≤ 1 := by nlinarith
  unfold finEps forceε finNu finE0
  rw [div_mul_eq_mul_div, div_le_one (by positivity)]
  have : 1 / (100 * finDbar A H) * (βStar A H ^ lam) ^ 2 * finDbar A H =
      (βStar A H ^ lam) ^ 2 / 100 := by field_simp
  rw [this]; nlinarith

variable (A H lam) in
/-- The row payoff `(A + 2)/4` of the game of `thm:finite`. -/
def finA01 : FStr A H lam → FStr A H lam → ℝ := resc (finGA A H lam)

variable (A H lam) in
/-- The column payoff `(B_g + 2)/4` of the game of `thm:finite`. -/
def finB01 : FStr A H lam → FStr A H lam → ℝ := resc (finGB A H lam)

lemma finEpsG_mem (hn : 0 < A.n) (hl : 0 < lam) {G : FStr A H lam → FStr A H lam → ℝ}
    (hG : ∀ i j, 0 ≤ G i j ∧ G i j ≤ finDbar A H) (i j : FStr A H lam) :
    0 ≤ finEps A H lam * G i j ∧ finEps A H lam * G i j ≤ 1 := by
  have he := (finEps_pos (H := H) (lam := lam) hn).le
  have := finEpsD_le_one (H := H) (lam := lam) hn
  have _ := hl
  exact ⟨mul_nonneg he (hG i j).1, (mul_le_mul_of_nonneg_left (hG i j).2 he).trans this⟩

/-- **The row payoffs lie in `[0,1]`.** -/
theorem finA01_mem (hn : 0 < A.n) (hl : 0 < lam) (i j : FStr A H lam) :
    0 ≤ finA01 A H lam i j ∧ finA01 A H lam i j ≤ 1 := by
  have hΨ := abs_le.mp (projΨ_abs_le (finLegal A H lam) i j)
  have hG := finEpsG_mem hn hl (fun i j => finG1_bounds hn hl i j) i j
  unfold finA01 resc finGA finΨ
  constructor <;> linarith [hΨ.1, hΨ.2, hG.1, hG.2]

/-- **The column payoffs lie in `[0,1]`.** -/
theorem finB01_mem (hn : 0 < A.n) (hl : 0 < lam) (i j : FStr A H lam) :
    0 ≤ finB01 A H lam i j ∧ finB01 A H lam i j ≤ 1 := by
  have hΨ := abs_le.mp (projΨ_abs_le (finLegal A H lam) i j)
  have hG := finEpsG_mem hn hl (fun i j => finG2_bounds hn hl i j) i j
  unfold finB01 resc finGB finΨ
  constructor <;> linarith [hΨ.1, hΨ.2, hG.1, hG.2]

/-- **`thm:finite` from an ε-CCE.** For the game `(finA01, finB01)` with entries in `[0,1]`, an
`εe₀/4`-CCE `μ` of rank at most `T > 0`, `λ ≥ 4C⁴T²`, `log T ≤ L` and the condition on `H` of
`thm:tables`: some history's candidate `y = (I − M) readField(b̄)`, with `b̄` read off the repaired
column marginal `finRep (colM μ)` alone, lies in the class (2) polytope `P` and has
`gap_P(y; M) ≤ 2ρ/3`. -/
theorem fin_cce (hn : 0 < A.n) (hl : 0 < lam) {μ : FStr A H lam → FStr A H lam → ℝ}
    (hμ : RegLE (finA01 A H lam) (finB01 A H lam) μ (finEps A H lam * finE0 / 4))
    {T : ℕ} (hT0 : 0 < T) (hT : Matrix.rank (tab μ) ≤ T)
    (hlam : 4 * (16 * capB H) ^ 4 * (T : ℝ) ^ 2 ≤ lam) {L ρ : ℝ} (hρ : 0 < ρ) (hL : log T ≤ L)
    (hH : 9 * (6 * ((2 * L + 1 + 2 * eta0) / cS) + 18 * 128 * L) < H * ρ ^ 2) :
    ∃ ι k s o, jinv A.M (readField (finColMean (finRep hn (colM μ))) ι k o s) ∈ A.polytope ∧
      GapLE A.polytope A.M (jinv A.M (readField (finColMean (finRep hn (colM μ))) ι k o s))
        (2 * ρ / 3) := by
  have h4 := regLE_resc hμ
  have hg := h4.sumGap
  rw [show 2 * (4 * (finEps A H lam * finE0 / 4)) = 2 * finEps A H lam * finE0 by ring] at hg
  exact fin_decode hn hl h4.1 hg hT0 hT hlam hρ hL hH

end Lemmata.SparseEquilibria.Exchange
