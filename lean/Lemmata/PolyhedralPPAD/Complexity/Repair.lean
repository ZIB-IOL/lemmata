module

public import Lemmata.PolyhedralPPAD.Complexity.Recurrence
public import Lemmata.PolyhedralPPAD.Complexity.PDColour

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Exact repair of an approximately feasible grid point

Exact feasibility repair. The system is `Aᵢ x ≤ bᵢ` with integer
rows `Ai j`, right sides `bi j` and entries at most `H`. Given a grid point `x = qx/N` in
`[-1,1]^n` and a set `S` of rows with residual `|r_j| ≤ t` while every other row has
`r_j ≤ −K t`, the integer recurrence on the active rows (`actL`) at its last nonzero coefficient
(`lastIdx`) yields the integer vector `num = P_s (qx, N)` with
`num_n > 0`, the point `x' = num_{<n} / num_n` satisfying every row of `S` with equality and every
other row, and `‖x' − x‖_∞ ≤ 4e` (`repair`).

`window_exists`: among the `m + 1` windows `(τ K^k, τ K^{k+1}]`, `k ≤ m`, some contains no
`|r_j|`; with all `r_j ≤ τ` and `K ≥ 1` this gives the dichotomy for `t = τ K^k` (`dichotomy`).
`Gain_lip`: the gain moves by at most `2n δ` under a move of size `δ` in the cube.
-/

open Finset Matrix

namespace Lemmata.PolyhedralPPAD
namespace Repair

open Recurrence

variable {n m : ℕ}

/-- The residual `A_j x − b_j` of an integer row at a real point. -/
noncomputable def resid (Ai : Fin m → Fin n → ℤ) (bi : Fin m → ℤ) (x : Fin n → ℝ) (j : Fin m) :
    ℝ := ∑ i, (Ai j i : ℝ) * x i - bi j

/-- The homogeneous active-row matrix: row `j` is `(A_j, −b_j)` for `j ∈ S`, zero otherwise. -/
def actL (Ai : Fin m → Fin n → ℤ) (bi : Fin m → ℤ) (S : Fin m → Prop) [DecidablePred S] :
    Matrix (Fin m) (Fin (n + 1)) ℤ :=
  fun j => if S j then Fin.snoc (α := fun _ => ℤ) (Ai j) (-bi j) else 0

/-- The last index `s ≤ n + 1` with `a_s ≠ 0` (`a₀ = 1`). -/
def lastIdx (G : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) : ℕ :=
  Nat.findGreatest (fun k => aZ G k ≠ 0) (n + 1)

lemma lastIdx_le (G : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) : lastIdx G ≤ n + 1 :=
  Nat.findGreatest_le _

lemma lastIdx_ne (G : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) : aZ G (lastIdx G) ≠ 0 := by
  have h0 : aZ G 0 ≠ 0 := by simp [aZ]
  exact Nat.findGreatest_spec (P := fun k => aZ G k ≠ 0) (Nat.zero_le _) h0

lemma lastIdx_max (G : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) :
    ∀ k, lastIdx G < k → k ≤ n + 1 → aZ G k = 0 := fun _ h1 h2 => by
  by_contra h
  exact Nat.findGreatest_is_greatest (P := fun k => aZ G k ≠ 0) h1 h2 h

/-- The homogeneous point `(x, 1)`. -/
def hom (x : Fin n → ℝ) : Fin (n + 1) → ℝ := Fin.snoc (α := fun _ => ℝ) x 1

lemma actL_mulVec (Ai : Fin m → Fin n → ℤ) (bi : Fin m → ℤ) (S : Fin m → Prop) [DecidablePred S]
    (y : Fin n → ℝ) (c : ℝ) (j : Fin m) :
    ((actL Ai bi S).map (Int.castRingHom ℝ) *ᵥ Fin.snoc (α := fun _ => ℝ) y c) j =
      if S j then ∑ i, (Ai j i : ℝ) * y i - bi j * c else 0 := by
  simp only [mulVec, dotProduct, Matrix.map_apply, actL]
  split_ifs with h
  · rw [Fin.sum_univ_castSucc]; simp [sub_eq_add_neg]
  · simp

/-- **Exact repair.** -/
theorem repair (Ai : Fin m → Fin n → ℤ) (bi : Fin m → ℤ) (S : Fin m → Prop) [DecidablePred S]
    {N : ℕ} (hN : 0 < N) (qx : Fin n → ℤ) {H W t e K : ℝ}
    (hx : ∀ i, |(qx i : ℝ) / N| ≤ 1)
    (hH : 0 ≤ H) (hW : 0 ≤ W) (ht : 0 ≤ t)
    (hA : ∀ j i, |(Ai j i : ℝ)| ≤ H) (hb : ∀ j, |(bi j : ℝ)| ≤ H)
    (hnear : ∀ j, S j → |resid Ai bi (fun i => (qx i : ℝ) / N) j| ≤ t)
    (hfar : ∀ j, ¬ S j → resid Ai bi (fun i => (qx i : ℝ) / N) j + K * t ≤ 0)
    (hpow : ∀ k, k < n + 1 → (2 * ((n + 1 : ℕ) : ℝ) ^ 2 * m * H ^ 2) ^ k ≤ W)
    (hd : ((n + 1 : ℕ) : ℝ) ^ 2 * m * H * W * t ≤ e) (he : e ≤ 1 / 2)
    (hK : n * (H * (4 * e)) ≤ K * t) :
    let G := (actL Ai bi S)ᵀ * actL Ai bi S
    let num := PZ G (lastIdx G) *ᵥ Fin.snoc (α := fun _ => ℤ) qx (N : ℤ)
    0 < num (Fin.last n) ∧
      (∀ j, S j → resid Ai bi (fun i => (num (Fin.castSucc i) : ℝ) / num (Fin.last n)) j = 0) ∧
      (∀ j, resid Ai bi (fun i => (num (Fin.castSucc i) : ℝ) / num (Fin.last n)) j ≤ 0) ∧
      ∀ i, |(num (Fin.castSucc i) : ℝ) / num (Fin.last n) - (qx i : ℝ) / N| ≤ 4 * e := by
  intro G num
  set L := actL Ai bi S
  set x : Fin n → ℝ := fun i => (qx i : ℝ) / N
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hw : ∀ c, |hom x c| ≤ 1 := fun c => by
    refine Fin.lastCases ?_ (fun i => ?_) c
    · simp [hom]
    · simpa [hom] using hx i
  have hL : ∀ j c, |(L j c : ℝ)| ≤ H := fun j c => by
    simp only [L, actL]
    split_ifs
    · refine Fin.lastCases ?_ (fun i => ?_) c
      · simpa using hb j
      · simpa using hA j i
    · simpa using hH
  have hr : ∀ j, |(L.map (Int.castRingHom ℝ) *ᵥ hom x) j| ≤ t := fun j => by
    rw [hom, actL_mulVec]
    split_ifs with h
    · have := hnear j h; simpa [resid] using this
    · simpa using ht
  have hcard : Fintype.card (Fin (n + 1)) = n + 1 := Fintype.card_fin _
  have hcardm : Fintype.card (Fin m) = m := Fintype.card_fin _
  obtain ⟨hp, hker, hq⟩ := recover L (hom x) (Fin.last n) (s := lastIdx G)
    (by rw [hcard]; exact lastIdx_le G) (lastIdx_ne G)
    (fun k h1 h2 => lastIdx_max G k h1 (by rwa [hcard] at h2)) hw (by simp [hom])
    hH hW ht hL hr
    (fun k hk => by
      rw [hcard, hcardm]
      exact hpow k (lt_of_lt_of_le hk (lastIdx_le G)))
    (by rw [hcard, hcardm]; exact hd) he
  -- the real vector of `recover` is `num / N`
  set v := (PZ (Lᵀ * L) (lastIdx G)).map (Int.castRingHom ℝ) *ᵥ hom x with hv
  have hvn : ∀ c, v c = (num c : ℝ) / N := fun c => by
    have hh : hom x = (1 / (N : ℝ)) • (fun c => ((Fin.snoc (α := fun _ => ℤ) qx (N : ℤ) c : ℤ) : ℝ)) := by
      funext c
      refine Fin.lastCases ?_ (fun i => ?_) c
      · simp [hom, hN'.ne']
      · simp [hom, x, div_eq_inv_mul]
    rw [hv, hh, mulVec_smul]
    simp only [num, G, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, Matrix.map_apply]
    push_cast
    rw [Finset.mul_sum, Finset.sum_div]
    refine sum_congr rfl fun c _ => ?_
    simp only [L, eq_intCast]
    ring
  have hvl : 0 < (num (Fin.last n) : ℝ) := by
    have := hp; rw [hvn] at this; exact (div_pos_iff_of_pos_right hN').mp this
  have hrat : ∀ i, v (Fin.castSucc i) / v (Fin.last n) =
      (num (Fin.castSucc i) : ℝ) / num (Fin.last n) := fun i => by
    rw [hvn, hvn, div_div_div_cancel_right₀ hN'.ne']
  set x' : Fin n → ℝ := fun i => (num (Fin.castSucc i) : ℝ) / num (Fin.last n) with hx'
  have hvp : 0 < v (Fin.last n) := hp
  -- the active rows hold exactly
  have hexact : ∀ j, S j → resid Ai bi x' j = 0 := fun j hj => by
    have h0 := congrFun hker j
    rw [← Fin.snoc_init_self v, actL_mulVec, if_pos hj] at h0
    have : x' = fun i => Fin.init v i / v (Fin.last n) := by
      funext i; rw [hx']; exact (hrat i).symm
    rw [this, resid]
    have e2 : ∑ i, (Ai j i : ℝ) * (Fin.init v i / v (Fin.last n)) =
        (∑ i, (Ai j i : ℝ) * Fin.init v i) / v (Fin.last n) := by
      rw [Finset.sum_div]; exact sum_congr rfl fun i _ => by ring
    rw [e2, div_sub' hvp.ne', div_eq_zero_iff]
    left; simpa [mul_comm] using h0
  have hdist : ∀ i, |x' i - x i| ≤ 4 * e := fun i => by
    have := hq (Fin.castSucc i)
    rw [hrat] at this; simpa [hom] using this
  refine ⟨by exact_mod_cast hvl, hexact, fun j => ?_, hdist⟩
  by_cases hj : S j
  · exact (hexact j hj).le
  · have hdiff : resid Ai bi x' j = resid Ai bi x j + ∑ i, (Ai j i : ℝ) * (x' i - x i) := by
      simp only [resid, mul_sub, sum_sub_distrib]; ring
    have hbd : |∑ i, (Ai j i : ℝ) * (x' i - x i)| ≤ n * (H * (4 * e)) := by
      have := PDColour.abs_sum_le_card (fun i => (Ai j i : ℝ) * (x' i - x i)) (c := H * (4 * e))
        fun i => by
          rw [abs_mul]
          exact mul_le_mul (hA j i) (hdist i) (abs_nonneg _) hH
      simpa using this
    have := hfar j hj
    rw [hdiff]
    linarith [(abs_le.mp hbd).2]

/-- **Threshold windows.** For `0 ≤ τ`, `1 ≤ K` and `m` values, one of the `m + 1` windows
`(τ K^k, τ K^{k+1}]`, `k ≤ m`, contains none of them. -/
theorem window_exists (r : Fin m → ℝ) {τ K : ℝ} (hτ : 0 ≤ τ) (hK : 1 ≤ K) :
    ∃ k ≤ m, ∀ j, ¬ (τ * K ^ k < |r j| ∧ |r j| ≤ τ * K ^ (k + 1)) := by
  by_contra hne
  push_neg at hne
  choose f hf using fun k : Fin (m + 1) => hne k.val (Nat.lt_succ_iff.mp k.isLt)
  obtain ⟨k1, k2, hk, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have key : ∀ a b : Fin (m + 1), a < b → f a = f b → False := fun a b hab hfe => by
    have h1 := (hf a).2
    have h2 := (hf b).1
    rw [hfe] at h1
    have : τ * K ^ (a.val + 1) ≤ τ * K ^ b.val :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hK (Fin.lt_def.mp hab)) hτ
    linarith
  rcases lt_or_gt_of_ne hk with h | h
  · exact key _ _ h heq
  · exact key _ _ h heq.symm

/-- **The dichotomy at an empty window.** If every `r_j ≤ τ` and the window `k` is empty, then
with `t = τ K^k` each row is near (`|r_j| ≤ t`) or far (`r_j + K t ≤ 0`). -/
theorem dichotomy (r : Fin m → ℝ) {τ K : ℝ} (hτ : 0 ≤ τ) (hK : 1 ≤ K) (hr : ∀ j, r j ≤ τ)
    {k : ℕ} (hk : ∀ j, ¬ (τ * K ^ k < |r j| ∧ |r j| ≤ τ * K ^ (k + 1))) (j : Fin m) :
    |r j| ≤ τ * K ^ k ∨ r j + K * (τ * K ^ k) ≤ 0 := by
  by_cases h : |r j| ≤ τ * K ^ k
  · exact Or.inl h
  · right
    have h1 : τ * K ^ (k + 1) < |r j| := by
      by_contra h'; exact hk j ⟨not_le.mp h, not_lt.mp h'⟩
    have h2 : τ ≤ τ * K ^ k := le_mul_of_one_le_right hτ (one_le_pow₀ hK)
    have h3 : r j < 0 := by
      by_contra h'
      rw [abs_of_nonneg (not_lt.mp h')] at h
      linarith [hr j]
    rw [abs_of_neg h3, pow_succ] at h1
    linarith

/-- **Gain under a small move.** In the cube, moving `x` to `x'` with `|x'_i − x_i| ≤ δ` changes
every gain by at most `2nδ`. -/
theorem Gain_lip (M : Matching (Fin n)) {x x' u : Fin n → ℝ} (hx : x ∈ cube (Fin n))
    (hx' : x' ∈ cube (Fin n)) (hu : u ∈ cube (Fin n)) {δ : ℝ} (hd : ∀ i, |x' i - x i| ≤ δ) :
    Gain M x' u ≤ Gain M x u + 2 * n * δ := by
  have hsplit : Gain M x' u - Gain M x u = ∑ i, ((u i - x' i) * (M.apply x' i - M.apply x i) +
      (x i - x' i) * M.apply x i) := by
    simp only [Gain, dot, Pi.sub_apply, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  have hb : |Gain M x' u - Gain M x u| ≤ n * (2 * δ) := by
    rw [hsplit]
    have := PDColour.abs_sum_le_card (fun i => (u i - x' i) * (M.apply x' i - M.apply x i) +
      (x i - x' i) * M.apply x i) (c := 2 * δ) fun i => by
        have h1 : |u i - x' i| ≤ 1 := abs_le.mpr ⟨by linarith [(hu i).1, (hx' i).2],
          by linarith [(hu i).2, (hx' i).1]⟩
        have h2 := PDColour.matching_lip M x' x δ (fun k => hd k) i
        have h3 := PDColour.matching_bound (M := M) x hx i
        have h4 : |x i - x' i| ≤ δ := by rw [abs_sub_comm]; exact hd i
        have hδ : 0 ≤ δ := (abs_nonneg _).trans (hd i)
        calc _ ≤ |(u i - x' i) * (M.apply x' i - M.apply x i)| + |(x i - x' i) * M.apply x i| :=
              abs_add_le _ _
          _ ≤ 1 * δ + δ * 1 := by
              rw [abs_mul, abs_mul]
              exact add_le_add (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one)
                (mul_le_mul h4 h3 (abs_nonneg _) hδ)
          _ = 2 * δ := by ring
    simpa using this
  linarith [(abs_le.mp hb).2]

end Repair
end Lemmata.PolyhedralPPAD
