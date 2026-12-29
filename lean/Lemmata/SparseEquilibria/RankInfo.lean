module

public import Lemmata.SparseEquilibria.Mixture
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Information from rank (`eq:rank`, `eq:pairing`)

"Let `μ` be a probability table of rank at most `T` with marginals `p', q'`, omit zero marginals,
and put `K = diag(p')^{-1/2} μ diag(q')^{-1/2}`. Its operator norm is at most one by
Cauchy–Schwarz under `μ`."

Rank is the ordinary rank of the table `Matrix.of J.μ` over `ℝ`.

Generic part, for a real matrix `K : Matrix X Y ℝ` that is a contraction from the left
(`Contr K`: `‖Kᵀv‖² ≤ ‖v‖²`):

* `M = K Kᵀ` is Hermitian; its eigenvalues `λ_i` satisfy `λ_i = ‖Kᵀe_i‖²` (`w_sq`), so
  `0 ≤ λ_i ≤ 1` (`eig_nonneg`, `eig_le_one`), and `K = Σ_i e_i (Kᵀe_i)ᵀ` (`K_expand`);
* **`frob_le_rank`**: `‖K‖_F² = Σ λ_i ≤ #{λ_i ≠ 0} = rank K`;
* **`pairing_le_rank`**: `|Σ_{xy} K_{xy} F(x)ᵀ D G(y)| ≤ rank K · √σ_F √σ_G` when
  `Σ_x (F(x)·u)² ≤ σ_F ‖u‖²`, `Σ_y (G(y)·u)² ≤ σ_G ‖u‖²` and `D` is a contraction
  ("expand `K` into at most `T` singular pairs with singular values at most one").

For a joint law `J : Joint X Y` (`Joint.Kmat J`, `Joint.contr_K`):

* **`Joint.collision_le_rank`**, **`Joint.mutualInfo_le_log_rank`** (`eq:rank`):
  `Σ μ²/(p'q') = ‖K‖_F² ≤ T` and `I(μ) ≤ log T`;
* **`Joint.pairing`** (`eq:pairing`): `|E_μ f(x)ᵀ D g(y)| ≤ T ‖E_{p'} ffᵀ‖^{1/2} ‖E_{q'} ggᵀ‖^{1/2}`,
  the operator norms of the second-moment matrices written as quadratic-form bounds
  `E_{p'} (f·u)² ≤ σ_f ‖u‖²`.
-/

open Real Finset Matrix
open scoped Classical
noncomputable section

namespace Lemmata.SparseEquilibria.Exchange

/-! ## A left contraction and its spectral expansion -/

section Generic

variable {X Y ι κ : Type*} [Fintype X] [Fintype Y] [Fintype ι] [Fintype κ]

/-- `‖Kᵀ v‖² ≤ ‖v‖²` for every `v`. -/
def Contr (K : Matrix X Y ℝ) : Prop :=
  ∀ v : X → ℝ, ∑ y, (∑ x, K x y * v x) ^ 2 ≤ ∑ x, v x ^ 2

/-- `D` maps `‖·‖₂` into itself: `‖D v‖² ≤ ‖v‖²`. -/
def VecContr (D : Matrix ι κ ℝ) : Prop :=
  ∀ v : κ → ℝ, ∑ j, (D *ᵥ v) j ^ 2 ≤ ∑ k, v k ^ 2

variable (K : Matrix X Y ℝ)

omit [Fintype X] in
lemma herm : (K * Kᴴ).IsHermitian := isHermitian_mul_conjTranspose_self K

/-- The eigenvectors of `K Kᵀ`. -/
def ev (i : X) : X → ℝ := ⇑((herm K).eigenvectorBasis i)
/-- The eigenvalues of `K Kᵀ`. -/
def eig (i : X) : ℝ := (herm K).eigenvalues i
/-- `w_i = Kᵀ e_i`. -/
def wv (i : X) (y : Y) : ℝ := ∑ x, K x y * ev K i x

lemma unit_apply (x i : X) : ((herm K).eigenvectorUnitary : Matrix X X ℝ) x i = ev K i x := rfl

lemma ev_orth (i j : X) : ∑ x, ev K i x * ev K j x = if i = j then 1 else 0 := by
  have h := congrFun (congrFun
    (mem_unitaryGroup_iff'.mp ((herm K).eigenvectorUnitary).2) i) j
  simp only [mul_apply, star_apply, unit_apply, one_apply, star_trivial] at h
  rw [← h]

lemma ev_sq (i : X) : ∑ x, ev K i x ^ 2 = 1 := by
  simpa [sq] using ev_orth K i i

lemma ev_complete (x x' : X) : ∑ i, ev K i x * ev K i x' = if x = x' then 1 else 0 := by
  have h := congrFun (congrFun
    (mem_unitaryGroup_iff.mp ((herm K).eigenvectorUnitary).2) x) x'
  simp only [mul_apply, star_apply, unit_apply, one_apply, star_trivial] at h
  rw [← h]

lemma ev_eig (i x : X) : ∑ x', (∑ y, K x y * K x' y) * ev K i x' = eig K i * ev K i x := by
  have h := congrFun ((herm K).mulVec_eigenvectorBasis i) x
  simp only [mulVec, dotProduct, mul_apply, conjTranspose_apply, star_trivial,
    Pi.smul_apply, smul_eq_mul] at h
  exact h

lemma w_sq (i : X) : ∑ y, wv K i y ^ 2 = eig K i := by
  have h : ∑ x, ev K i x * ∑ x', (∑ y, K x y * K x' y) * ev K i x' = eig K i := by
    simp_rw [ev_eig, ← mul_assoc, mul_comm (ev K i _) (eig K i), mul_assoc, ← mul_sum,
      ← sq, ev_sq, mul_one]
  rw [← h]
  simp only [wv, sq, mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun x' _ => ?_
  refine sum_congr rfl fun y _ => ?_
  ring

lemma eig_nonneg (i : X) : 0 ≤ eig K i := by
  rw [← w_sq]; positivity

lemma eig_le_one (hK : Contr K) (i : X) : eig K i ≤ 1 := by
  rw [← w_sq, ← ev_sq K i]; exact hK _

lemma K_expand (x : X) (y : Y) : K x y = ∑ i, ev K i x * wv K i y := by
  simp only [wv, mul_sum]
  rw [sum_comm]
  have : ∀ x', ∑ i, ev K i x * (K x' y * ev K i x') = K x' y * (if x = x' then 1 else 0) := by
    intro x'
    rw [← ev_complete K x x', mul_sum]
    exact sum_congr rfl fun i _ => by ring
  simp_rw [this, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, ite_true]

lemma frob_eq_sum_eig : ∑ x, ∑ y, K x y ^ 2 = ∑ i, eig K i := by
  have h := (herm K).trace_eq_sum_eigenvalues
  simp only [trace, diag_apply, mul_apply, conjTranspose_apply, star_trivial] at h
  simp only [sq, h, eig]
  rfl

lemma card_eig_ne : Fintype.card {i // eig K i ≠ 0} = K.rank := by
  rw [← rank_self_mul_conjTranspose, (herm K).rank_eq_card_non_zero_eigs]
  rfl

/-- `Σ_i f(λ_i) ≤ rank K` for `f(0) = 0`, `f ≤ 1` on `[0,1]`. -/
lemma sum_le_rank (hK : Contr K) (f : ℝ → ℝ) (h0 : f 0 = 0)
    (h1 : ∀ t, 0 ≤ t → t ≤ 1 → f t ≤ 1) : ∑ i, f (eig K i) ≤ K.rank := by
  rw [← card_eig_ne, Fintype.card_subtype, ← sum_boole]
  refine sum_le_sum fun i _ => ?_
  by_cases h : eig K i = 0
  · simp [h, h0]
  · simp only [ne_eq, h, not_false_eq_true, ite_true]
    exact h1 _ (eig_nonneg K i) (eig_le_one K hK i)

/-- `‖K‖_F² ≤ rank K` for a left contraction `K`. -/
theorem frob_le_rank (hK : Contr K) : ∑ x, ∑ y, K x y ^ 2 ≤ K.rank := by
  rw [frob_eq_sum_eig]
  exact sum_le_rank K hK id rfl fun t _ ht => ht

/-- The block bound: `‖Σ_x a_x F(x)‖² ≤ σ ‖a‖²` when `Σ_x (F(x)·u)² ≤ σ ‖u‖²`. -/
lemma block_sq {F : X → ι → ℝ} {σ : ℝ} (hσ : 0 ≤ σ)
    (hF : ∀ u : ι → ℝ, ∑ x, (F x ⬝ᵥ u) ^ 2 ≤ σ * ∑ j, u j ^ 2) (a : X → ℝ) :
    ∑ j, (∑ x, a x • F x) j ^ 2 ≤ σ * ∑ x, a x ^ 2 := by
  set φ := ∑ x, a x • F x
  have hS : ∑ j, φ j ^ 2 = ∑ x, a x * (F x ⬝ᵥ φ) := by
    have : ∑ j, φ j ^ 2 = φ ⬝ᵥ φ := by simp [dotProduct, sq]
    rw [this]
    conv_lhs => enter [1]; rw [show φ = ∑ x, a x • F x from rfl]
    rw [sum_dotProduct]
    simp [smul_dotProduct]
  have hcs := sum_mul_sq_le_sq_mul_sq univ a (fun x => F x ⬝ᵥ φ)
  rw [← hS] at hcs
  have h2 : (∑ j, φ j ^ 2) ^ 2 ≤ (∑ x, a x ^ 2) * (σ * ∑ j, φ j ^ 2) :=
    hcs.trans (mul_le_mul_of_nonneg_left (hF φ) (by positivity))
  have hS0 : 0 ≤ ∑ j, φ j ^ 2 := by positivity
  rcases hS0.eq_or_lt with h | h
  · rw [← h]; positivity
  · nlinarith

/-- `|φᵀ D ψ| ≤ ‖φ‖ ‖ψ‖` for a contraction `D`. -/
lemma bil_le {D : Matrix ι κ ℝ} (hD : VecContr D) (φ : ι → ℝ) (ψ : κ → ℝ) :
    |φ ⬝ᵥ D *ᵥ ψ| ≤ √(∑ j, φ j ^ 2) * √(∑ k, ψ k ^ 2) := by
  rw [← sqrt_mul (by positivity)]
  apply abs_le_sqrt
  have hcs := sum_mul_sq_le_sq_mul_sq univ φ (D *ᵥ ψ)
  exact hcs.trans (mul_le_mul_of_nonneg_left (hD ψ) (by positivity))

/-- **The pairing estimate** for a left contraction: at most `rank K` singular pairs, each of
singular value at most one. -/
theorem pairing_le_rank (hK : Contr K) {D : Matrix ι κ ℝ} (hD : VecContr D)
    {F : X → ι → ℝ} {G : Y → κ → ℝ} {σF σG : ℝ} (hσF : 0 ≤ σF) (hσG : 0 ≤ σG)
    (hF : ∀ u : ι → ℝ, ∑ x, (F x ⬝ᵥ u) ^ 2 ≤ σF * ∑ j, u j ^ 2)
    (hG : ∀ u : κ → ℝ, ∑ y, (G y ⬝ᵥ u) ^ 2 ≤ σG * ∑ k, u k ^ 2) :
    |∑ x, ∑ y, K x y * (F x ⬝ᵥ D *ᵥ G y)| ≤ K.rank * (√σF * √σG) := by
  have hexp : ∑ x, ∑ y, K x y * (F x ⬝ᵥ D *ᵥ G y) =
      ∑ i, (∑ x, ev K i x • F x) ⬝ᵥ D *ᵥ (∑ y, wv K i y • G y) := by
    simp_rw [K_expand K, sum_mul]
    simp only [sum_dotProduct, mulVec_sum, dotProduct_sum, mulVec_smul, smul_dotProduct,
      dotProduct_smul, smul_eq_mul]
    conv_lhs => enter [2, x]; rw [sum_comm]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun x _ => ?_
    ring
  rw [hexp]
  have hterm : ∀ i, |(∑ x, ev K i x • F x) ⬝ᵥ D *ᵥ (∑ y, wv K i y • G y)| ≤
      √σF * √σG * √(eig K i) := by
    intro i
    refine (bil_le hD _ _).trans ?_
    have h1 := block_sq hσF hF (ev K i)
    have h2 := block_sq hσG hG (wv K i)
    rw [ev_sq, mul_one] at h1
    rw [w_sq] at h2
    rw [mul_assoc, ← sqrt_mul hσG]
    exact mul_le_mul (sqrt_le_sqrt h1) (sqrt_le_sqrt h2) (sqrt_nonneg _) (sqrt_nonneg _)
  refine (abs_sum_le_sum_abs (fun i => (∑ x, ev K i x • F x) ⬝ᵥ D *ᵥ (∑ y, wv K i y • G y))
    univ).trans ((sum_le_sum fun i _ => hterm i).trans ?_)
  rw [← mul_sum, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact sum_le_rank K hK sqrt sqrt_zero fun t _ ht => sqrt_le_one.mpr ht

end Generic

/-! ## Joint laws: `eq:rank` and `eq:pairing` -/

namespace Joint

variable {X Y ι κ : Type*} [Fintype X] [Fintype Y] [Fintype ι] [Fintype κ] (J : Joint X Y)

/-- The table `μ` as a real matrix; its `Matrix.rank` is the ordinary rank. -/
def mat : Matrix X Y ℝ := Matrix.of J.μ

/-- `K = diag(p')^{-1/2} μ diag(q')^{-1/2}`. -/
def Kmat : Matrix X Y ℝ := fun x y => J.μ x y / (√(J.pX x) * √(J.pY y))

lemma pX_pos (x : X) : 0 < J.pX x := J.posX x
lemma pY_pos (y : Y) : 0 < J.pY y := J.posY y

lemma Kmat_eq : J.Kmat = diagonal (fun x => (√(J.pX x))⁻¹) * J.mat *
    diagonal (fun y => (√(J.pY y))⁻¹) := by
  ext x y
  simp [Kmat, mat, mul_diagonal, diagonal_mul, div_eq_mul_inv]
  ring

lemma rank_Kmat_le : J.Kmat.rank ≤ J.mat.rank := by
  rw [Kmat_eq]
  exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

/-- "Its operator norm is at most one by Cauchy–Schwarz under `μ`." -/
lemma contr_K : Contr J.Kmat := by
  intro v
  have hy : ∀ y, (∑ x, J.Kmat x y * v x) ^ 2 ≤ ∑ x, J.μ x y * v x ^ 2 / J.pX x := by
    intro y
    have hq := J.pY_pos y
    have hcs := sum_mul_sq_le_sq_mul_sq univ (fun x => √(J.μ x y))
      (fun x => √(J.μ x y) * v x / (√(J.pX x) * √(J.pY y)))
    have e1 : ∀ x, √(J.μ x y) * (√(J.μ x y) * v x / (√(J.pX x) * √(J.pY y))) =
        J.Kmat x y * v x := by
      intro x
      rw [← mul_div_assoc, ← mul_assoc, mul_self_sqrt (J.nonneg x y), Kmat]; ring
    have e2 : ∑ x, √(J.μ x y) ^ 2 = J.pY y := by
      simp [sq_sqrt (J.nonneg _ y), pY]
    have e3 : ∀ x, (√(J.μ x y) * v x / (√(J.pX x) * √(J.pY y))) ^ 2 =
        J.μ x y * v x ^ 2 / J.pX x / J.pY y := by
      intro x
      rw [div_pow, mul_pow, mul_pow, sq_sqrt (J.nonneg x y), sq_sqrt (J.pX_pos x).le,
        sq_sqrt hq.le, div_div]
    simp_rw [e1, e2, e3] at hcs
    rw [← sum_div, mul_div_cancel₀ _ hq.ne'] at hcs
    exact hcs
  refine (sum_le_sum fun y _ => hy y).trans (le_of_eq ?_)
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  simp_rw [div_eq_mul_inv, mul_assoc, ← sum_mul]
  rw [show ∑ y, J.μ x y = J.pX x from rfl, ← mul_assoc, mul_comm (J.pX x), mul_assoc,
    mul_inv_cancel₀ (J.pX_pos x).ne', mul_one]

lemma Kmat_sq (x : X) (y : Y) : J.Kmat x y ^ 2 = J.μ x y ^ 2 / (J.pX x * J.pY y) := by
  rw [Kmat, div_pow, mul_pow, sq_sqrt (J.pX_pos x).le, sq_sqrt (J.pY_pos y).le]

/-- `Σ μ²/(p'q') = ‖K‖_F² ≤ rank μ`. -/
theorem collision_le_rank : ∑ x, ∑ y, J.μ x y ^ 2 / (J.pX x * J.pY y) ≤ J.mat.rank := by
  simp_rw [← Kmat_sq]
  exact (frob_le_rank _ J.contr_K).trans (by exact_mod_cast J.rank_Kmat_le)

/-- **`eq:rank`**: a table of rank at most `T` has mutual information at most `log T`. -/
theorem mutualInfo_le_log_rank {T : ℕ} (hT : 0 < T) (hr : J.mat.rank ≤ T) :
    J.mutualInfo ≤ log T := by
  have h := Info.kl_le_log (A := X × Y) (p := fun z => J.μ z.1 z.2)
    (q := fun z => J.pX z.1 * J.pY z.2) (T := T) (fun z => J.nonneg _ _)
    (fun z => mul_pos (J.pX_pos _) (J.pY_pos _)) (by rw [Fintype.sum_prod_type]; exact J.total)
    (by exact_mod_cast hT) (by
      rw [Fintype.sum_prod_type]
      exact J.collision_le_rank.trans (by exact_mod_cast hr))
  simpa [Info.kl, mutualInfo, Fintype.sum_prod_type] using h

/-- **`eq:pairing`**: for vector functions `f, g` with `E_{p'} (f·u)² ≤ σ_f ‖u‖²`,
`E_{q'} (g·u)² ≤ σ_g ‖u‖²` (the operator norms of `E ffᵀ`, `E ggᵀ`) and a contraction `D`,
`|E_μ fᵀ D g| ≤ T √σ_f √σ_g`. -/
theorem pairing {T : ℕ} (hr : J.mat.rank ≤ T) {D : Matrix ι κ ℝ} (hD : VecContr D)
    {f : X → ι → ℝ} {g : Y → κ → ℝ} {σf σg : ℝ} (hσf : 0 ≤ σf) (hσg : 0 ≤ σg)
    (hf : ∀ u : ι → ℝ, ∑ x, J.pX x * (f x ⬝ᵥ u) ^ 2 ≤ σf * ∑ j, u j ^ 2)
    (hg : ∀ u : κ → ℝ, ∑ y, J.pY y * (g y ⬝ᵥ u) ^ 2 ≤ σg * ∑ k, u k ^ 2) :
    |∑ x, ∑ y, J.μ x y * (f x ⬝ᵥ D *ᵥ g y)| ≤ T * (√σf * √σg) := by
  have h := pairing_le_rank J.Kmat J.contr_K hD (F := fun x => √(J.pX x) • f x)
    (G := fun y => √(J.pY y) • g y) hσf hσg
    (fun u => by simpa [smul_dotProduct, mul_pow, sq_sqrt (J.pX_pos _).le] using hf u)
    (fun u => by simpa [smul_dotProduct, mul_pow, sq_sqrt (J.pY_pos _).le] using hg u)
  have e : ∀ x y, J.Kmat x y * ((√(J.pX x) • f x) ⬝ᵥ D *ᵥ (√(J.pY y) • g y)) =
      J.μ x y * (f x ⬝ᵥ D *ᵥ g y) := by
    intro x y
    have h1 := (sqrt_pos.mpr (J.pX_pos x)).ne'
    have h2 := (sqrt_pos.mpr (J.pY_pos y)).ne'
    rw [mulVec_smul, smul_dotProduct, dotProduct_smul, Kmat, smul_eq_mul, smul_eq_mul]
    field_simp
  simp_rw [e] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  exact_mod_cast J.rank_Kmat_le.trans hr

end Joint

end Lemmata.SparseEquilibria.Exchange
