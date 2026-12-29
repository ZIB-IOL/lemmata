module

public import Lemmata.PolyhedralPPAD.Complexity.Repair

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# From a fully coloured top simplex to an exact rational solution

Combines colouring and repair for an integer system
`Ai x ≤ bi` (entries at most `H`, rows already scaled to integers) that contains the box rows
(`hbox`: every solution lies in `[0,1]^n`) and has a feasible point `u₀`.

The colouring is `sCol (pdF M.apply A b B) N` with `A = Ai`, `b = bi` over `ℝ`. From a valid fully
coloured top node, with `x̄ = q_{<n}/N`, residuals `r_j` and an empty threshold window `k ≤ m`
(`Repair.window_exists`), the rows with `|r_j| ≤ τ K^k` are repaired by the integer
recurrence: `num = P_s (q_{<n}, N)` has `num_n > 0`, and `x' = num_{<n}/num_n` lies in the
polytope with every gain at most `(n+m)C/N + 8n p²mHW τ K^m` (`pd_repair`).

The constants enter only through the inequalities `h1`–`h4`; their polynomial-size choice is
separate.
-/

open Finset Matrix

namespace Lemmata.PolyhedralPPAD
namespace PDRepair

open WeakEOL PDColour Repair Recurrence

variable {n m : ℕ}

/-- The real form of an integer system. -/
def rA (Ai : Fin m → Fin n → ℤ) : Fin m → Fin n → ℝ := fun j i => Ai j i
def rb (bi : Fin m → ℤ) : Fin m → ℝ := fun j => bi j

lemma rows_resid (Ai : Fin m → Fin n → ℤ) (bi : Fin m → ℤ) (u : Fin n → ℝ) (j : Fin m) :
    rows (rA Ai) u j - rb bi j = resid Ai bi u j := by
  simp [rows, dot, resid, rA, rb]

/-- The primal grid coordinates of a node, as integers. -/
def qx (x : Node (n + m)) : Fin n → ℤ := fun i => (x.q (Fin.castAdd m i) : ℤ)

lemma xP_sc (N : ℕ) (x : Node (n + m)) : xP (sc N x.q) = fun i => ((qx x i : ℤ) : ℝ) / N := by
  funext i; simp [xP, sc, qx]

/-- The near rows at threshold `t`. -/
def Near (Ai : Fin m → Fin n → ℤ) (bi : Fin m → ℤ) (N : ℕ) (x : Node (n + m)) (t : ℝ)
    (j : Fin m) : Prop :=
  |resid Ai bi (fun i => ((qx x i : ℤ) : ℝ) / N) j| ≤ t

open Classical in
/-- The repaired integer homogeneous vector `P_s (q_{<n}, N)` at threshold `t`. -/
noncomputable def repNum (Ai : Fin m → Fin n → ℤ) (bi : Fin m → ℤ) (N : ℕ) (x : Node (n + m))
    (t : ℝ) : Fin (n + 1) → ℤ :=
  let L := actL Ai bi (Near Ai bi N x t)
  PZ (Lᵀ * L) (lastIdx (Lᵀ * L)) *ᵥ Fin.snoc (α := fun _ => ℤ) (qx x) (N : ℤ)

/-- The repaired point `num_{<n} / num_n`. -/
noncomputable def repPt (num : Fin (n + 1) → ℤ) : Fin n → ℝ :=
  fun i => (num (Fin.castSucc i) : ℝ) / num (Fin.last n)

/-- **Exact rational solution from every fully coloured top simplex.** -/
theorem pd_repair (M : Matching (Fin n)) (Ai : Fin m → Fin n → ℤ) (bi : Fin m → ℤ)
    {B H C W τ K : ℝ} {N : ℕ} (hN : 0 < N)
    (hB : 0 < B) (hH : 0 ≤ H) (hW : 0 ≤ W) (hτ : 0 ≤ τ) (hK : 1 ≤ K)
    (hA : ∀ j i, |(Ai j i : ℝ)| ≤ H) (hbH : ∀ j, |(bi j : ℝ)| ≤ H)
    (hbox : ∀ y : Fin n → ℝ, (∀ j, resid Ai bi y j ≤ 0) → y ∈ cube (Fin n))
    {u₀ : Fin n → ℝ} (hu₀ : ∀ j, resid Ai bi u₀ j ≤ 0)
    (hC : 1 + B * ((n + m + 1 : ℕ) * H) ≤ C)
    (hpow : ∀ k, k < n + 1 → (2 * ((n + 1 : ℕ) : ℝ) ^ 2 * m * H ^ 2) ^ k ≤ W)
    (h1 : (n + m : ℕ) * (C * (1 / N)) + n ≤ B * τ)
    (h2 : ((n + 1 : ℕ) : ℝ) ^ 2 * m * H * W * (τ * K ^ m) ≤ 1 / 2)
    (h3 : n * (H * (4 * (((n + 1 : ℕ) : ℝ) ^ 2 * m * H * W))) ≤ K)
    {x : Node (n + m)} (hx : Valid N x) (he : x.e = n + m)
    (hfc : FC (sCol (pdF M.apply (rA Ai) (rb bi) B) N) x)
    {k : ℕ} (hkm : k ≤ m)
    (hk : ∀ j, ¬ (τ * K ^ k < |resid Ai bi (xP (sc N x.q)) j| ∧
      |resid Ai bi (xP (sc N x.q)) j| ≤ τ * K ^ (k + 1))) :
    0 < repNum Ai bi N x (τ * K ^ k) (Fin.last n) ∧
      (∀ j, resid Ai bi (repPt (repNum Ai bi N x (τ * K ^ k))) j ≤ 0) ∧
      repPt (repNum Ai bi N x (τ * K ^ k)) ∈ cube (Fin n) ∧
      ∀ u ∈ cube (Fin n), (∀ j, resid Ai bi u j ≤ 0) →
        Gain M (repPt (repNum Ai bi N x (τ * K ^ k))) u ≤
          (n + m : ℕ) * (C * (1 / N)) + 8 * n * (((n + 1 : ℕ) : ℝ) ^ 2 * m * H * W * (τ * K ^ m)) := by
  classical
  have hrw : ∀ u, (∀ j, resid Ai bi u j ≤ 0) → ∀ j, rows (rA Ai) u j ≤ rb bi j := fun u h j => by
    have := h j; rw [← rows_resid] at this; linarith
  have hu₀c := hbox u₀ hu₀
  obtain ⟨hxc, hgain, hrow⟩ := matching_endpoint M hB.le hH hA hbH hC hN hx he hfc
  -- every residual is at most `τ`
  have hrτ : ∀ j, resid Ai bi (xP (sc N x.q)) j ≤ τ := fun j => by
    have := hrow u₀ hu₀c (hrw u₀ hu₀) j
    have e := rows_resid Ai bi (xP (sc N x.q)) j
    unfold rA rb at e
    rw [e] at this
    by_contra hc
    have : B * τ < B * resid Ai bi (xP (sc N x.q)) j := mul_lt_mul_of_pos_left (not_le.mp hc) hB
    linarith
  set t := τ * K ^ k
  set D : ℝ := ((n + 1 : ℕ) : ℝ) ^ 2 * m * H * W
  have hD : 0 ≤ D := by positivity
  have ht : 0 ≤ t := mul_nonneg hτ (pow_nonneg (by linarith) _)
  have htm : t ≤ τ * K ^ m := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hK hkm) hτ
  have hdich := dichotomy _ hτ hK hrτ hk
  rw [xP_sc] at hdich hxc hgain
  obtain ⟨hpos, -, hfeas, hdist⟩ := repair Ai bi (Near Ai bi N x t) hN (qx x)
    (H := H) (W := W) (t := t) (e := D * t) (K := K)
    (fun i => cube_abs hxc i) hH hW ht hA hbH (fun j h => h)
    (fun j h => (hdich j).resolve_left h) hpow le_rfl
    ((mul_le_mul_of_nonneg_left htm hD).trans h2)
    (by
      have := mul_le_mul_of_nonneg_right h3 ht
      calc (n : ℝ) * (H * (4 * (D * t))) = n * (H * (4 * D)) * t := by ring
        _ ≤ K * t := this)
  have hnum : repNum Ai bi N x t = PZ ((actL Ai bi (Near Ai bi N x t))ᵀ *
      actL Ai bi (Near Ai bi N x t)) (lastIdx ((actL Ai bi (Near Ai bi N x t))ᵀ *
      actL Ai bi (Near Ai bi N x t))) *ᵥ Fin.snoc (α := fun _ => ℤ) (qx x) (N : ℤ) := by
    simp only [repNum]
  rw [hnum]
  have hcube := hbox _ hfeas
  refine ⟨hpos, hfeas, hcube, fun u hu hAu => ?_⟩
  have hg := Gain_lip M hxc hcube hu hdist
  have hg0 := hgain u hu (hrw u hAu)
  have : 2 * n * (4 * (D * t)) ≤ 8 * n * (D * (τ * K ^ m)) := by
    have := mul_le_mul_of_nonneg_left htm hD
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    nlinarith
  unfold repPt
  linarith

/-- **Existence form**: some window `k ≤ m` is empty, so every fully coloured top simplex yields an
integer homogeneous vector `num` (`num_n > 0`) whose point `num_{<n}/num_n` is feasible, in the
cube, and has every gain at most `(n+m)C/N + 8n p²mHW τ K^m`. -/
theorem pd_repair_exists (M : Matching (Fin n)) (Ai : Fin m → Fin n → ℤ) (bi : Fin m → ℤ)
    {B H C W τ K : ℝ} {N : ℕ} (hN : 0 < N)
    (hB : 0 < B) (hH : 0 ≤ H) (hW : 0 ≤ W) (hτ : 0 ≤ τ) (hK : 1 ≤ K)
    (hA : ∀ j i, |(Ai j i : ℝ)| ≤ H) (hbH : ∀ j, |(bi j : ℝ)| ≤ H)
    (hbox : ∀ y : Fin n → ℝ, (∀ j, resid Ai bi y j ≤ 0) → y ∈ cube (Fin n))
    {u₀ : Fin n → ℝ} (hu₀ : ∀ j, resid Ai bi u₀ j ≤ 0)
    (hC : 1 + B * ((n + m + 1 : ℕ) * H) ≤ C)
    (hpow : ∀ k, k < n + 1 → (2 * ((n + 1 : ℕ) : ℝ) ^ 2 * m * H ^ 2) ^ k ≤ W)
    (h1 : (n + m : ℕ) * (C * (1 / N)) + n ≤ B * τ)
    (h2 : ((n + 1 : ℕ) : ℝ) ^ 2 * m * H * W * (τ * K ^ m) ≤ 1 / 2)
    (h3 : n * (H * (4 * (((n + 1 : ℕ) : ℝ) ^ 2 * m * H * W))) ≤ K)
    {x : Node (n + m)} (hx : Valid N x) (he : x.e = n + m)
    (hfc : FC (sCol (pdF M.apply (rA Ai) (rb bi) B) N) x) :
    ∃ num : Fin (n + 1) → ℤ, 0 < num (Fin.last n) ∧
      (∀ j, resid Ai bi (repPt num) j ≤ 0) ∧ repPt num ∈ cube (Fin n) ∧
      ∀ u ∈ cube (Fin n), (∀ j, resid Ai bi u j ≤ 0) →
        Gain M (repPt num) u ≤
          (n + m : ℕ) * (C * (1 / N)) + 8 * n * (((n + 1 : ℕ) : ℝ) ^ 2 * m * H * W * (τ * K ^ m)) := by
  obtain ⟨k, hkm, hk⟩ := window_exists (fun j => resid Ai bi (xP (sc N x.q)) j) hτ hK
  exact ⟨_, pd_repair M Ai bi hN hB hH hW hτ hK hA hbH hbox hu₀ hC hpow h1 h2 h3 hx he hfc hkm hk⟩

end PDRepair
end Lemmata.PolyhedralPPAD
