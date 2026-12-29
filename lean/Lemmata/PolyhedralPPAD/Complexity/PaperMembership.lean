module

public import Lemmata.PolyhedralPPAD.Complexity.PDBinCore

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Membership for normalized linear variational inequalities (prop:membership)

For a nonempty rational polytope contained in the cube, a rational matrix M and a
positive binary rational tolerance, the two explicit polynomial-time maps viBuild and
viRead give a search reduction to End-of-Line. The polytope input comprises arbitrary
rational affine inequalities and equations on the original coordinates.

We clear denominators by products in binary. Write Z = Δ M, with Δ ≥ 1 integral.
The rescaled field Zx / 2^a has sup norm and sup Lipschitz constant at most one on the
cube when a = n + bitSize(fieldMat). Run the signed primal-dual reduction at precision
r+a, with r the supplied tolerance denominator's bit length. Undoing this scaling only
costs a factor 2^a in unnormalized gain. Every endpoint yields exactly feasible binary
rationals and the desired normalized gain. This also covers arbitrary matrix norms.

Input validity, nonemptiness and inclusion in the cube are promises. A signed binary
fraction has a positive denominator. Row-major tables give all entries explicitly,
without auxiliary variables. The dimension and row counts are unary. Equality of
coefficients is semantic, so unreduced encodings are covered. The auxiliary functions
on real or rational matrices appear only in the statements and correctness proofs.

The proof route differs from the manuscript's (Euclidean projection by quadratic programming
and `lem:weakfp`): it reuses the signed primal-dual colouring, door End-of-Line circuit and
exact integer repair of `PDBin`. Only the direction "the problem reduces to End-of-Line" is
proved here; checking an arbitrary candidate answer (the gap by linear programming) and the
reverse (hardness) direction, `PDBin.core_binary_complete`, are separate statements.
-/

namespace Lemmata.PolyhedralPPAD.PaperMembership

open Superstring.BitCode Superstring.BitCode.Poly PDDec WeakEOL WeakCirc Circ
open Complexity (bv QEnt qval mulB bv_mulB length_mulB)
open PDColour PDRepair Repair PDScales PDBin Recurrence
open Finset Matrix

variable {α : Type} [Coded α] {d n m a : ℕ}
  {D J : Mat} {Ai : Fin m → Fin n → ℤ} {bi : Fin m → ℤ}
  {Z : Matrix (Fin n) (Fin n) ℤ} {A : Fin m → Fin n → ℝ} {b : Fin m → ℝ}
  {B H : ℝ} {x : Node (n + m)} {xs : Grid}


/-! Clear denominators in the field and rescale it by an explicit power of two. -/

def mass (Z : Matrix (Fin n) (Fin n) ℤ) (a : ℕ) : Prop :=
  ∀ i, ∑ j, |(Z i j : ℝ)| ≤ 2 ^ a

noncomputable def lin (Z : Matrix (Fin n) (Fin n) ℤ) (a : ℕ) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  (∑ j, (Z i j : ℝ) * x j) / 2 ^ a

noncomputable def obj (Z : Matrix (Fin n) (Fin n) ℤ) (a : ℕ) (x u : Fin n → ℝ) : ℝ :=
  dot (u - x) (lin Z a x)

theorem mass_ok (hJ : PDDec.Rep J Z) : mass Z (n + bitSize J) := by
  intro i
  have hh (j : Fin n) : |(Z i j : ℝ)| ≤ 2 ^ bitSize J := by
    rw [← hJ i j]
    exact word_abs (fits_size J _ _)
  have hn : (n : ℝ) ≤ 2^n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  calc
    _ ≤ ∑ _j : Fin n, (2:ℝ) ^ bitSize J := sum_le_sum (fun j _ => hh j)
    _ = n * (2:ℝ) ^ bitSize J := by simp
    _ ≤ 2 ^ (n + bitSize J) := by rw [pow_add]; exact mul_le_mul_of_nonneg_right hn (by positivity)

lemma lin_bound' (hz : mass Z a) (x : Fin n → ℝ) {δ : ℝ}
    (hx : SupLE x δ) (i : Fin n) : |lin Z a x i| ≤ δ := by
  have hδ : 0 ≤ δ := (abs_nonneg _).trans (hx i)
  rw [lin, abs_div, abs_of_pos (show (0 : ℝ) < 2 ^ a by positivity), div_le_iff₀ (by positivity)]
  calc
    _ ≤ ∑ j, |(Z i j : ℝ) * x j| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |(Z i j : ℝ)| * δ := sum_le_sum (fun j _ => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hx j) (abs_nonneg _))
    _ ≤ δ * 2^a := by rw [← sum_mul, mul_comm δ]; exact mul_le_mul_of_nonneg_right (hz i) hδ

lemma lin_bound (hz : mass Z a) (x : Fin n → ℝ) (hx : x ∈ cube (Fin n)) (i : Fin n) :
    |lin Z a x i| ≤ 1 := lin_bound' hz x (cube_abs hx) i

lemma lin_lip (hz : mass Z a) (v w : Fin n → ℝ) (δ : ℝ) (h : SupLE (v-w) δ) (i : Fin n) :
    |lin Z a v i - lin Z a w i| ≤ δ := by
  have he : lin Z a v i - lin Z a w i = lin Z a (v-w) i := by
    simp only [lin, Pi.sub_apply, mul_sub, sum_sub_distrib, sub_div]
  rw [he]; exact lin_bound' hz _ h i

lemma obj_ge_neg (hz : mass Z a) {x u : Fin n → ℝ} (hx : x ∈ cube (Fin n))
    (hu : u ∈ cube (Fin n)) : -(n : ℝ) ≤ obj Z a x u := by
  have h : |obj Z a x u| ≤ n * 1 := by
    have := abs_sum_le_card (fun i => (u - x) i * (lin Z a) x i) (c := 1) fun i => by
      rw [abs_mul]
      have h1 : |(u - x) i| ≤ 1 := by
        simp only [Pi.sub_apply]; rw [abs_le]
        constructor <;> linarith [(hx i).1, (hx i).2, (hu i).1, (hu i).2]
      exact (mul_le_mul h1 (lin_bound hz x hx i) (abs_nonneg _) zero_le_one).trans (by norm_num)
    simpa [obj, dot] using this
  linarith [(abs_le.mp h).1]

theorem lin_endpoint (hz : mass Z a) (hB : 0 ≤ B) (hH : 0 ≤ H)
    (hA : ∀ j i, |A j i| ≤ H) (hbH : ∀ j, |b j| ≤ H) {C : ℝ}
    (hC : 1 + B * ((n + m + 1 : ℕ) * H) ≤ C) {N : ℕ} (hN : 0 < N) {x : Node (n + m)}
    (hx : Valid N x) (he : x.e = n + m) (hfc : FC (sCol (pdF (lin Z a) A b B) N) x) :
    xP (sc N x.q) ∈ cube (Fin n) ∧
    (∀ u ∈ cube (Fin n), (∀ j, rows A u j ≤ b j) →
      obj Z a (xP (sc N x.q)) u ≤ (n + m : ℕ) * (C * (1 / N))) ∧
    (∀ u ∈ cube (Fin n), (∀ j, rows A u j ≤ b j) → ∀ j,
      B * (rows A (xP (sc N x.q)) j - b j) ≤ (n + m : ℕ) * (C * (1 / N)) + n) := by
  have hb := pdF_bound (g := (lin Z a)) (fun x hx i => lin_bound hz x hx i) hB hH hA hbH hC
  have hl := pdF_lip (g := (lin Z a)) (b := b) (fun a _ c _ δ h i => lin_lip hz a c δ h i)
    hB hH hA hC
  have hxc := xP_cube (base_cube hx he)
  refine ⟨hxc, fun u hu hAu => pd_gain hB hN hb hl hx he hfc hu hAu, fun u hu hAu j => ?_⟩
  have h1 := pd_row hB hN hb hl hx he hfc hu hAu j
  have h2 := obj_ge_neg hz hxc hu
  unfold obj at h2
  linarith

theorem obj_lip (hz : mass Z a) {x x' u : Fin n → ℝ} (hx : x ∈ cube (Fin n))
    (hx' : x' ∈ cube (Fin n)) (hu : u ∈ cube (Fin n)) {δ : ℝ} (hd : ∀ i, |x' i - x i| ≤ δ) :
    obj Z a x' u ≤ obj Z a x u + 2 * n * δ := by
  have hsplit : obj Z a x' u - obj Z a x u = ∑ i, ((u i - x' i) * ((lin Z a) x' i - (lin Z a) x i) +
      (x i - x' i) * (lin Z a) x i) := by
    simp only [obj, dot, Pi.sub_apply, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  have hb : |obj Z a x' u - obj Z a x u| ≤ n * (2 * δ) := by
    rw [hsplit]
    have := PDColour.abs_sum_le_card (fun i => (u i - x' i) * ((lin Z a) x' i - (lin Z a) x i) +
      (x i - x' i) * (lin Z a) x i) (c := 2 * δ) fun i => by
        have h1 : |u i - x' i| ≤ 1 := abs_le.mpr ⟨by linarith [(hu i).1, (hx' i).2],
          by linarith [(hu i).2, (hx' i).1]⟩
        have h2 := lin_lip hz x' x δ (fun k => hd k) i
        have h3 := lin_bound hz x hx i
        have h4 : |x i - x' i| ≤ δ := by rw [abs_sub_comm]; exact hd i
        have hδ : 0 ≤ δ := (abs_nonneg _).trans (hd i)
        calc _ ≤ |(u i - x' i) * ((lin Z a) x' i - (lin Z a) x i)| + |(x i - x' i) * (lin Z a) x i| :=
              abs_add_le _ _
          _ ≤ 1 * δ + δ * 1 := by
              rw [abs_mul, abs_mul]
              exact add_le_add (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one)
                (mul_le_mul h4 h3 (abs_nonneg _) hδ)
          _ = 2 * δ := by ring
    simpa using this
  linarith [(abs_le.mp hb).2]

theorem lin_repair (hz : mass Z a) (Ai : Fin m → Fin n → ℤ) (bi : Fin m → ℤ)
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
    (hfc : FC (sCol (pdF (lin Z a) (rA Ai) (rb bi) B) N) x)
    {k : ℕ} (hkm : k ≤ m)
    (hk : ∀ j, ¬ (τ * K ^ k < |resid Ai bi (xP (sc N x.q)) j| ∧
      |resid Ai bi (xP (sc N x.q)) j| ≤ τ * K ^ (k + 1))) :
    0 < repNum Ai bi N x (τ * K ^ k) (Fin.last n) ∧
      (∀ j, resid Ai bi (repPt (repNum Ai bi N x (τ * K ^ k))) j ≤ 0) ∧
      repPt (repNum Ai bi N x (τ * K ^ k)) ∈ cube (Fin n) ∧
      ∀ u ∈ cube (Fin n), (∀ j, resid Ai bi u j ≤ 0) →
        obj Z a (repPt (repNum Ai bi N x (τ * K ^ k))) u ≤
          (n + m : ℕ) * (C * (1 / N)) + 8 * n * (((n + 1 : ℕ) : ℝ) ^ 2 * m * H * W * (τ * K ^ m)) := by
  classical
  have hrw : ∀ u, (∀ j, resid Ai bi u j ≤ 0) → ∀ j, rows (rA Ai) u j ≤ rb bi j := fun u h j => by
    have := h j; rw [← rows_resid] at this; linarith
  have hu₀c := hbox u₀ hu₀
  obtain ⟨hxc, hgain, hrow⟩ := lin_endpoint hz hB.le hH hA hbH hC hN hx he hfc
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
  have hg := obj_lip hz hxc hcube hu hdist
  have hg0 := hgain u hu (hrw u hAu)
  have : 2 * n * (4 * (D * t)) ≤ 8 * n * (D * (τ * K ^ m)) := by
    have := mul_le_mul_of_nonneg_left htm hD
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    nlinarith
  unfold repPt
  linarith

theorem lin_solve_ok (hz : mass Z a)
    (hD : Rep D (aug Ai bi)) (hxs : GridRep xs x)
    {l r : ℕ} {H : ℝ} (hl : 1 ≤ l) (hn : n+1 ≤ 2^l) (hm : m ≤ 2^l)
    (hH0 : 0 ≤ H) (hH : H ≤ 2^l)
    (hA : ∀ j i, |(Ai j i : ℝ)| ≤ H) (hbH : ∀ j, |(bi j : ℝ)| ≤ H)
    (hbox : ∀ y : Fin n → ℝ, (∀ j, resid Ai bi y j ≤ 0) → y ∈ cube (Fin n))
    {u₀ : Fin n → ℝ} (hu₀ : ∀ j, resid Ai bi u₀ j ≤ 0)
    (hx : Valid (2 ^ nE n m l r) x) (he : x.e = n+m)
    (hfc : FC (sCol (pdF (lin Z a) (rA Ai) (rb bi) (2 ^ bE n m l r)) (2 ^ nE n m l r)) x) :
    let ys := solve n m (nE n m l r) (tE n m l r) (kE n l) xs D
    ys.length = n ∧ (∀ q ∈ ys, 0 < bv q.2) ∧
    (∀ j, resid Ai bi (Asm.ptOf ys n) j ≤ 0) ∧
    ∀ u : Fin n → ℝ, (∀ j, resid Ai bi u j ≤ 0) → obj Z a (Asm.ptOf ys n) u ≤ 1 / 2^r := by
  have ht : tE n m l r ≤ nE n m l r := by unfold nE cE bE; omega
  obtain ⟨hpow, hC, h1, h2, h3, hfin⟩ := scales_ok (r := r) hl hn hm hH0 hH
  obtain ⟨hkm, hk⟩ := window_ok hD hxs ht (kE n l)
  obtain ⟨hpos, hfeas, hcube, hgain⟩ := lin_repair hz Ai bi
    (Nat.pos_of_ne_zero (by positivity)) (by positivity) hH0 (by positivity) (by positivity)
    (one_le_pow₀ (by norm_num)) hA hbH hbox hu₀ hC hpow h1 h2 h3 hx he hfc hkm hk
  obtain ⟨hp, hd⟩ := points_ok (repairP_ok hD hxs ht (kE n l)) hpos hcube
  dsimp only [solve]
  rw [hp]
  exact ⟨points_length .., hd, hfeas, fun u hu => (hgain u (hbox u hu) hu).trans hfin⟩


/-! Each primal or dual sign is the sign of the corresponding binary affine test. -/

theorem lin_signs (hD : PDDec.Rep D (aug Ai bi)) (hJ : PDDec.Rep J Z) (a b e : ℕ) :
    Signs (tests n m a b e D J) e (pdF (lin Z a) (rA Ai) (rb bi) (2^b)) := by
  intro v c
  have hn : (0 : ℝ) < 2 ^ e := by positivity
  have ha : (0 : ℝ) < 2 ^ a := by positivity
  have hb : (0 : ℝ) < 2 ^ b := by positivity
  rw [← Int.cast_pos (R := ℝ)]
  refine Fin.addCases (fun i => ?_) (fun k => ?_) c
  · rw [form_left hD hJ, pdF_castAdd]
    suffices he :
        ((∑ j : Fin n, (v (Fin.castAdd m j) : ℤ) * Z i j) -
          2 ^ (a+b) * ∑ k : Fin m, (v (Fin.natAdd n k) : ℤ) * Ai k i : ℤ) =
        (2:ℝ)^e * 2^a * (lin Z a (xP (sc (2^e) v)) i -
          2^b * transRows (rA Ai) (yD (sc (2^e) v)) i) by
      rw [he, mul_pos_iff_of_pos_left (mul_pos hn ha)]
    simp only [lin, xP, sc, transRows, rA, yD]
    push_cast
    rw [mul_sub]
    congr 1
    · rw [← mul_div_assoc, Finset.mul_sum, Finset.sum_div]
      exact sum_congr rfl fun j _ => by field_simp
    · simp only [pow_add, Finset.mul_sum]
      exact sum_congr rfl fun k _ => by field_simp
  · rw [form_right hD, pdF_natAdd, mul_pos_iff_of_pos_left hb]
    have he : (2:ℝ)^e * (rows (rA Ai) (xP (sc (2^e) v)) k - rb bi k) =
        ((∑ j : Fin n, (v (Fin.castAdd m j) : ℤ) * Ai k j) - 2 ^ e * bi k : ℤ) := by
      simp only [rows, dot, xP, sc, rA, rb]
      push_cast
      rw [mul_sub, Finset.mul_sum]
      congr 1
      exact sum_congr rfl fun j _ => by field_simp
    rw [← he, mul_pos_iff_of_pos_left hn]


/-! The paper's normalized gain, with its sign and full ambient dimension. -/

noncomputable def raw (M : Matrix (Fin n) (Fin n) ℚ) (x u : Fin n → ℝ) : ℝ :=
  dot (u - x) (rows (fun i j => (M i j : ℝ)) x)

def VI (F : Set (Fin n → ℝ)) (M : Matrix (Fin n) (Fin n) ℚ) (ρ : ℝ) (x : Fin n → ℝ) : Prop :=
  x ∈ F ∧ ∀ u ∈ F, raw M x u / n ≤ ρ

theorem unscale {M : Matrix (Fin n) (Fin n) ℚ} {Δ : ℝ} (hd : 1 ≤ Δ)
    (hz : ∀ i j, (Z i j : ℝ) = Δ * (M i j : ℝ)) {r : ℕ} {ρ : ℝ}
    (hρ : 0 < ρ) (hr : 1 / 2^r ≤ ρ) {x u : Fin n → ℝ}
    (h : obj Z a x u ≤ 1 / 2^(r+a)) : raw M x u / n ≤ ρ := by
  have he : obj Z a x u = Δ * raw M x u / 2^a := by
    simp only [obj, raw, dot, rows, lin, hz, mul_assoc]
    simp only [← mul_sum, ← mul_div_assoc]
    simp only [Pi.sub_apply, mul_left_comm (_ - _) Δ, mul_sum, Finset.sum_div]
  rw [he, pow_add, div_mul_eq_div_div] at h
  have h0 := (div_le_div_iff_of_pos_right (show (0:ℝ) < 2 ^ a by positivity)).mp h
  have hle : raw M x u ≤ ρ := by
    have := mul_le_mul_of_nonneg_right hd hρ.le
    exact le_of_mul_le_mul_left ((h0.trans hr).trans (by simpa using this)) (by linarith : 0 < Δ)
  rcases Nat.eq_zero_or_pos n with hn|hn
  · subst n; simpa using hρ.le
  · have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    rw [div_le_iff₀ (by linarith : 0 < (n : ℝ))]
    exact hle.trans (by simpa using mul_le_mul_of_nonneg_left hn' hρ.le)

/-- Every returned endpoint is decoded to a rational vector with positive denominators.
The success property concerns every actual coordinate, including dimensions zero and one. -/
def Solved (bytes : BitString) (out : BitString → List QEnt)
    (F : Set (Fin n → ℝ)) (M : Matrix (Fin n) (Fin n) ℚ) (ρ : ℝ) : Prop :=
  ∃ E : EndOfLine, E.encode = bytes ∧ ∀ w, E.IsSolution w →
    let ys := out (List.ofFn w)
    ys.length = n ∧ (∀ q ∈ ys, 0 < bv q.2) ∧ VI F M ρ (Asm.ptOf ys n)

theorem integer_reduction {M : Matrix (Fin n) (Fin n) ℚ}
    (hD : PDDec.Rep D (aug Ai bi)) (hJ : PDDec.Rep J Z)
    {Δ : ℝ} (hΔ : 1 ≤ Δ) (hz : ∀ i j, (Z i j : ℝ) = Δ * (M i j : ℝ))
    {F : Set (Fin n → ℝ)} (hF : ∀ y, (∀ j, resid Ai bi y j ≤ 0) ↔ y ∈ F)
    (hbox : F ⊆ cube (Fin n)) (hne : F.Nonempty)
    {r : ℕ} {ρ : ℝ} (hρ : 0 < ρ) (hr : 1 / 2^r ≤ ρ) :
    let a := n + bitSize J
    Solved (emit n m a (r+a) D J) (PDBin.recover n m (r+a) D) F M ρ := by
  obtain ⟨u₀,hu₀⟩ := hne
  let a := n + bitSize J
  let l := bLen n m D
  let e := nE n m l (r+a)
  let b := bE n m l (r+a)
  dsimp only [emit]
  by_cases hh : n + m = 0
  · simp only [hh, decide_true, ↓reduceIte]
    refine ⟨dummyE, rfl, fun w _ => ?_⟩
    have hn : n = 0 := by omega
    have hy : (PDBin.recover n m (r+a) D (List.ofFn w)).length = n := by
      simp only [PDBin.recover, solve, points_length]
    have hnil := List.eq_nil_of_length_eq_zero (hy.trans hn)
    have hp : ∀ q ∈ PDBin.recover n m (r+a) D (List.ofFn w), 0 < bv q.2 := by rw [hnil]; simp
    refine ⟨hy, hp, ?_, fun _ _ => ?_⟩
    · have heq : Asm.ptOf (PDBin.recover n m (r+a) D (List.ofFn w)) n = u₀ :=
        funext fun i => False.elim (by have := i.isLt; omega)
      exact heq.symm ▸ hu₀
    · simp [hn, hρ.le]
  · simp only [hh, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hd := Nat.pos_of_ne_zero hh
    have hN : 0 < (2 : ℕ) ^ e := by positivity
    have hs := lin_signs hD hJ a b e
    let C := affCirc hs
    refine ⟨doorEOL (sCol_colouring hN) hN hd C,
      doorEOL_encode _ _ _ _ (rep_aff hs) (bv_powBits _), fun w hw => ?_⟩
    obtain ⟨x, -, hv, -, he, hf, -, hg⟩ := doorEOL_qDec _ _ hd C (bv_powBits e) w hw
    obtain ⟨hl, hn, hm⟩ := len_ok n m D
    obtain ⟨hA,hb⟩ := data_bound hD
    have hq := gridOfMap (n := n) (m := m) hg
    obtain ⟨hy,hp,hfeas,hgain⟩ := lin_solve_ok (mass_ok hJ) hD hq (l := l) (r := r+a)
      hl hn hm (by positivity) le_rfl hA hb (fun _ hy => hbox ((hF _).mp hy))
      ((hF _).mpr hu₀) hv he hf
    exact ⟨hy, hp, (hF _).mp hfeas, fun u hu =>
      unscale hΔ hz hρ hr (hgain u ((hF _).mpr hu))⟩


/-! Each input coefficient has its own binary numerator and positive binary denominator. -/

def denomProd (qs : List QEnt) : List Bool :=
  qs.foldl (fun w q => mulB q.2 w) [true]

def den (qs : List QEnt) : ℕ := (qs.map (fun q => bv q.2)).prod

theorem denomProd_ok (qs : List QEnt) : bv (denomProd qs) = den qs := by
  have hh (qs : List QEnt) (w : List Bool) :
      bv (qs.foldl (fun w q => mulB q.2 w) w) = den qs * bv w := by
    induction qs generalizing w with
    | nil => simp [den]
    | cons q qs ih =>
      rw [List.foldl_cons, ih, bv_mulB]
      simp only [den, List.map_cons, List.prod_cons]; ring
  rw [denomProd, hh]; simp

theorem den_pos {qs : List QEnt} (hq : ∀ q ∈ qs, 0 < bv q.2) : 0 < den qs := by
  apply List.prod_pos
  intro v hv
  obtain ⟨q,hq',rfl⟩ := List.mem_map.mp hv
  exact hq q hq'

theorem poly_denomProd : Poly denomProd := by
  have hf := foldl_additive (f := fun (w : List Bool) (q : QEnt) => mulB q.2 w)
    (by fun_prop) (Polynomial.X + Polynomial.X) (by
      rintro w ⟨p,d⟩
      have hh := length_mulB d w
      simp only [bitSize_prod, Complexity.bitSize_bools, Polynomial.eval_add, Polynomial.eval_X]
      omega)
  exact hf.comp (Poly.id.pair (const [true]))

def defaultEntry : QEnt := ((false,[]),[true])

def clearW (qs : List QEnt) (k : ℕ) : PDDec.Word :=
  let q := qs[k]?.getD defaultEntry
  let scale := denomProd (qs.take k ++ qs.drop (k+1))
  let p := mulB q.1.2 scale
  if q.1.1 then ([],p) else (p,[])

theorem den_eq {qs : List QEnt} {k : ℕ} (hk : k < qs.length) :
    den qs = bv qs[k].2 * den (qs.take k ++ qs.drop (k+1)) := by
  have he : qs.take k ++ [qs[k]] ++ qs.drop (k+1) = qs := by
    rw [← List.take_succ_eq_append_getElem hk, List.take_append_drop]
  have h := congrArg den he
  simp only [den, List.map_append, List.prod_append, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one] at h
  simp only [den, List.map_append, List.prod_append]
  rw [← h]
  ring

theorem clearW_ok {qs : List QEnt} {k : ℕ} (hk : k < qs.length) (hq : 0 < bv qs[k].2) :
    (PDDec.val (clearW qs k) : ℝ) = (den qs : ℝ) * (qval qs[k] : ℝ) := by
  have hp : (bv qs[k].2 : ℝ) ≠ 0 := by positivity
  rw [den_eq hk]
  simp only [clearW, List.getElem?_eq_getElem hk, Option.getD_some, qval]
  split <;> simp only [PDDec.val, bv_mulB, denomProd_ok, Complexity.bv_nil] <;>
    push_cast <;> field_simp <;> ring

@[fun_prop] theorem poly_clearW {qs : α → List QEnt} {k : α → ℕ} (hq : Poly qs) (hk : Poly k) :
    Poly (fun q => clearW (qs q) (k q)) := by
  have ht := Poly.take.comp (hk.pair hq)
  have hd := Poly.drop.comp ((Poly.succ.comp hk).pair hq)
  have hs := poly_denomProd.comp (Poly.append.comp (ht.pair hd))
  have hi := getDFn defaultEntry hq hk
  simp only [Function.comp_def] at hs
  have hp := mulBFn (snd.comp (fst.comp hi)) hs
  exact Poly.ite (fst.comp (fst.comp hi)) ((const []).pair hp) (hp.pair (const []))


/-! Dense row-major binary rational data. The last column of a constraint
table is the additive constant in a row of the form r·x + c ≤ 0 or r·x + c = 0. -/

variable {k : ℕ}

def QTable (qs : List QEnt) (M : Matrix (Fin m) (Fin n) ℚ) : Prop :=
  qs.length = m*n ∧ (∀ q ∈ qs, 0 < bv q.2) ∧
  ∀ (i : Fin m) (j : Fin n), qval (qs[i.val*n+j.val]?.getD defaultEntry) = M i j

def liftZ (m n : ℕ) (qs : List QEnt) : Matrix (Fin m) (Fin n) ℤ :=
  Matrix.of fun i j => PDDec.val (clearW qs (i.val*n+j.val))

theorem liftZ_scale {qs : List QEnt} {M : Matrix (Fin m) (Fin n) ℚ} (hq : QTable qs M)
    (i : Fin m) (j : Fin n) : (liftZ m n qs i j : ℝ) = (den qs : ℝ) * (M i j : ℝ) := by
  have hi : i.val*n + j.val < qs.length := by
    rw [hq.1]
    have hmul := Nat.mul_le_mul_right n (show i.val+1 ≤ m from i.isLt)
    rw [Nat.add_mul, one_mul] at hmul
    omega
  have he := hq.2.2 i j
  rw [List.getElem?_eq_getElem hi, Option.getD_some] at he
  rw [← he]
  exact clearW_ok hi (hq.2.1 _ (List.getElem_mem hi))

def fieldMat (n : ℕ) (qs : List QEnt) : Mat :=
  table n n fun i j => clearW qs (i*n+j)

theorem rep_field (n : ℕ) (qs : List QEnt) :
    PDDec.Rep (fieldMat n qs) (liftZ n n qs) := by
  intro i j
  rw [fieldMat, entry_table _ i.isLt j.isLt]; rfl

@[fun_prop] theorem poly_fieldMat {n : α → ℕ} {qs : α → List QEnt}
    (hn : Poly n) (hq : Poly qs) : Poly (fun q => fieldMat (n q) (qs q)) := by
  exact poly_table (f := fun q i j => clearW (qs q) (i*(n q)+j)) hn hn (by fun_prop)

def joinRows (L : Matrix (Fin m) (Fin n) ℤ) (K : Matrix (Fin k) (Fin n) ℤ) :
    Matrix (Fin (m+(k+k))) (Fin n) ℤ :=
  Matrix.of (Fin.append (fun i => L i) (Fin.append (fun i => K i) (fun i j => -K i j)))

def rowEntry (m k n : ℕ) (ps qs : List QEnt) (i j : ℕ) : PDDec.Word :=
  if decide (i < m) then clearW ps (i*n+j)
  else if decide (i < m+k) then clearW qs ((i-m)*n+j)
  else wneg (clearW qs ((i-(m+k))*n+j))

def rowMat (m k n : ℕ) (ps qs : List QEnt) : Mat :=
  table (m+(k+k)) n (rowEntry m k n ps qs)

theorem rep_join (m k n : ℕ) (ps qs : List QEnt) :
    PDDec.Rep (rowMat m k n ps qs) (joinRows (liftZ m n ps) (liftZ k n qs)) := by
  intro i j
  rw [rowMat, entry_table _ i.isLt j.isLt]
  refine Fin.addCases (fun r => ?_) (fun t => ?_) i
  · simp [rowEntry, joinRows, liftZ, r.isLt]
  · refine Fin.addCases (fun r => ?_) (fun r => ?_) t
    · simp [rowEntry, joinRows, liftZ, r.isLt]
    · simp only [rowEntry, joinRows, liftZ, Matrix.of_apply, Fin.append_right,
        Fin.val_natAdd, show ¬m+(k+r.val) < m by omega, show ¬m+(k+r.val) < m+k by omega,
        show m + (k+r.val) - (m+k) = r.val by omega, decide_false, Bool.false_eq_true,
        ↓reduceIte, val_neg]

@[fun_prop] theorem poly_rowEntry {m k n i j : α → ℕ} {ps qs : α → List QEnt}
    (hm : Poly m) (hk : Poly k) (hn : Poly n) (hp : Poly ps) (hq : Poly qs)
    (hi : Poly i) (hj : Poly j) :
    Poly (fun q => rowEntry (m q) (k q) (n q) (ps q) (qs q) (i q) (j q)) := by
  unfold rowEntry; fun_prop

@[fun_prop] theorem poly_rowMat {m k n : α → ℕ} {ps qs : α → List QEnt}
    (hm : Poly m) (hk : Poly k) (hn : Poly n) (hp : Poly ps) (hq : Poly qs) :
    Poly (fun q => rowMat (m q) (k q) (n q) (ps q) (qs q)) := by
  exact poly_table (f := fun q => rowEntry (m q) (k q) (n q) (ps q) (qs q))
    (m := fun q => m q + (k q + k q)) (by fun_prop) hn (by fun_prop)


/-! Equality rows become the two opposite inequalities. -/

def coeffA (U : Matrix (Fin m) (Fin (n+1)) ℤ) (i : Fin m) (j : Fin n) : ℤ :=
  U i j.castSucc

def constB (U : Matrix (Fin m) (Fin (n+1)) ℤ) (i : Fin m) : ℤ :=
  -U i (Fin.last n)

theorem aug_coeffA (U : Matrix (Fin m) (Fin (n+1)) ℤ) :
    aug (coeffA U) (constB U) = U := by
  ext i j
  refine Fin.lastCases ?_ (fun u => ?_) j
  · simp [aug, constB]
  · simp [aug, coeffA]

noncomputable def evalZ (u : Fin (n+1) → ℤ) (x : Fin n → ℝ) : ℝ :=
  (∑ j : Fin n, (u j.castSucc : ℝ) * x j) + u (Fin.last n)

noncomputable def evalQ (u : Fin (n+1) → ℚ) (x : Fin n → ℝ) : ℝ :=
  (∑ j : Fin n, (u j.castSucc : ℝ) * x j) + u (Fin.last n)

def region (L : Matrix (Fin m) (Fin (n+1)) ℚ) (K : Matrix (Fin k) (Fin (n+1)) ℚ) :
    Set (Fin n → ℝ) :=
  {x | (∀ i, evalQ (L i) x ≤ 0) ∧ (∀ i, evalQ (K i) x = 0)}

theorem rows_ok (L : Matrix (Fin m) (Fin (n+1)) ℤ)
    (K : Matrix (Fin k) (Fin (n+1)) ℤ) (x : Fin n → ℝ) :
    (∀ i, resid (coeffA (joinRows L K)) (constB (joinRows L K)) x i ≤ 0) ↔
      (∀ i, evalZ (L i) x ≤ 0) ∧ (∀ i, evalZ (K i) x = 0) := by
  have he (i : Fin (m+(k+k))) :
      resid (coeffA (joinRows L K)) (constB (joinRows L K)) x i = evalZ (joinRows L K i) x := by
    simp [resid, coeffA, constB, evalZ]
  have hL (i : Fin m) : evalZ (joinRows L K (Fin.castAdd (k+k) i)) x = evalZ (L i) x := by
    simp only [evalZ, joinRows, of_apply, Fin.append_left]
  have hK (i : Fin k) :
      evalZ (joinRows L K (Fin.natAdd m (Fin.castAdd k i))) x = evalZ (K i) x := by
    simp only [evalZ, joinRows, of_apply, Fin.append_left, Fin.append_right]
  have hN (i : Fin k) :
      evalZ (joinRows L K (Fin.natAdd m (Fin.natAdd k i))) x = -evalZ (K i) x := by
    simp only [joinRows, of_apply, Fin.append_right, evalZ, Int.cast_neg, neg_mul,
      sum_neg_distrib, neg_add]
  simp only [he]
  constructor
  · intro h
    refine ⟨fun i => (hL i) ▸ h _, fun i => ?_⟩
    have hu := h (Fin.natAdd m (Fin.castAdd k i))
    have hd := h (Fin.natAdd m (Fin.natAdd k i))
    rw [hK] at hu
    rw [hN] at hd
    exact le_antisymm hu (neg_nonpos.mp hd)
  · rintro ⟨hl,hk⟩ i
    refine Fin.addCases (fun j => ?_) (fun t => ?_) i
    · rw [hL]; exact hl j
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) t
      · rw [hK, hk]
      · rw [hN, hk, neg_zero]


theorem scale_eval {L : Matrix (Fin m) (Fin (n+1)) ℚ} {qs : List QEnt}
    (hl : QTable qs L) (x : Fin n → ℝ) (i : Fin m) :
    evalZ (liftZ m (n+1) qs i) x = (den qs : ℝ) * evalQ (L i) x := by
  simp only [evalZ, evalQ, liftZ_scale hl, mul_add, mul_sum, mul_assoc]

theorem rows_feasible {L : Matrix (Fin m) (Fin (n+1)) ℚ} {K : Matrix (Fin k) (Fin (n+1)) ℚ}
    {ps qs : List QEnt} (hl : QTable ps L) (hk : QTable qs K) (x : Fin n → ℝ) :
    let U := joinRows (liftZ m (n+1) ps) (liftZ k (n+1) qs)
    (∀ i, resid (coeffA U) (constB U) x i ≤ 0) ↔ x ∈ region L K := by
  have hp : (0 : ℝ) < den ps := by exact_mod_cast den_pos hl.2.1
  have hq : (0 : ℝ) < den qs := by exact_mod_cast den_pos hk.2.1
  dsimp only
  rw [rows_ok]
  have hle (v : ℝ) : (den ps : ℝ) * v ≤ 0 ↔ v ≤ 0 := by
    simpa using (mul_le_mul_iff_right₀ hp (b := v) (c := 0))
  simp only [region, Set.mem_ofPred_eq, scale_eval hl, scale_eval hk, hle,
    mul_eq_zero, hq.ne', false_or]


/-! The two algorithms on explicit binary input. -/

abbrev Input := ℕ × ℕ × ℕ × List QEnt × List QEnt × List QEnt × Tol

def fieldLen (n : ℕ) (js : List QEnt) : ℕ :=
  n + bitSize (fieldMat n js)

@[fun_prop] theorem poly_fieldLen {n : α → ℕ} {js : α → List QEnt}
    (hn : Poly n) (hj : Poly js) : Poly (fun q => fieldLen (n q) (js q)) :=
  Poly.add.comp (hn.pair (Poly.size.comp (poly_fieldMat hn hj)))

def viBuild (q : Input) : BitString :=
  let n := q.1
  let m := q.2.1
  let k := q.2.2.1
  let ps := q.2.2.2.1
  let qs := q.2.2.2.2.1
  let js := q.2.2.2.2.2.1
  let t := q.2.2.2.2.2.2
  let a := fieldLen n js
  emit n (m+(k+k)) a (t.2.length+a) (rowMat m k (n+1) ps qs) (fieldMat n js)

def viRead (u : Input × BitString) : List QEnt :=
  let q := u.1
  let n := q.1
  let m := q.2.1
  let k := q.2.2.1
  let ps := q.2.2.2.1
  let qs := q.2.2.2.2.1
  let js := q.2.2.2.2.2.1
  let t := q.2.2.2.2.2.2
  let a := fieldLen n js
  PDBin.recover n (m+(k+k)) (t.2.length+a) (rowMat m k (n+1) ps qs) u.2

theorem poly_viBuild : Poly viBuild := by
  unfold viBuild; fun_prop

theorem poly_viRead : Poly viRead := by
  unfold viRead; fun_prop

def Agree (q : Input) (L : Matrix (Fin m) (Fin (n+1)) ℚ) (K : Matrix (Fin k) (Fin (n+1)) ℚ)
    (M : Matrix (Fin n) (Fin n) ℚ) (ρ : ℝ) : Prop :=
  q.1 = n ∧ q.2.1 = m ∧ q.2.2.1 = k ∧ QTable q.2.2.2.1 L ∧ QTable q.2.2.2.2.1 K ∧
  QTable q.2.2.2.2.2.1 M ∧ TolOK q.2.2.2.2.2.2 ρ

theorem reduction {q : Input} {L : Matrix (Fin m) (Fin (n+1)) ℚ}
    {K : Matrix (Fin k) (Fin (n+1)) ℚ} {M : Matrix (Fin n) (Fin n) ℚ} {ρ : ℝ}
    (ha : Agree q L K M ρ) (hbox : region L K ⊆ cube (Fin n)) (hne : (region L K).Nonempty) :
    Solved (viBuild q) (fun w => viRead (q,w)) (region L K) M ρ := by
  rcases q with ⟨n',m',k',ps,qs,js,t⟩
  obtain ⟨hn,hm,hk,hp,hq,hj,ht⟩ := ha
  change n' = n at hn
  change m' = m at hm
  change k' = k at hk
  subst n' m' k'
  have hu : PDDec.Rep (rowMat m k (n+1) ps qs)
      (aug (coeffA (joinRows (liftZ m (n+1) ps) (liftZ k (n+1) qs)))
           (constB (joinRows (liftZ m (n+1) ps) (liftZ k (n+1) qs)))) := by
    rw [aug_coeffA]; exact rep_join _ _ _ _ _
  have hΔ : (1:ℝ) ≤ den js := by exact_mod_cast den_pos hj.2.1
  obtain ⟨hρ,hr⟩ := tol_small ht
  exact integer_reduction hu (rep_field n js) hΔ (liftZ_scale hj) (rows_feasible hp hq)
    hbox hne hρ hr


/-! Every rational problem in the statement has a valid representation.
The reduction is correct for all agreeing encodings, including unreduced fractions. -/

def binaryNat (x : ℕ) := bitsL (Nat.size x) x

theorem bv_binaryNat (x : ℕ) : bv (binaryNat x) = x := by
  rw [binaryNat, bv_bitsL, Nat.mod_eq_of_lt (Nat.lt_size_self x)]

def binaryRat (x : ℚ) : QEnt :=
  ((decide (x.num < 0), binaryNat x.num.natAbs), binaryNat x.den)

theorem binaryRat_ok (x : ℚ) : 0 < bv (binaryRat x).2 ∧ qval (binaryRat x) = x := by
  simp only [binaryRat, bv_binaryNat, qval, decide_eq_true_eq]
  refine ⟨x.den_pos, ?_⟩
  have hn : (if x.num < 0 then -(x.num.natAbs : ℚ) else x.num.natAbs) = (x.num : ℚ) := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    split
    · rw [abs_of_neg (by exact_mod_cast ‹x.num < 0›), neg_neg]
    · rw [abs_of_nonneg (by exact_mod_cast le_of_not_gt ‹¬ x.num < 0›)]
  rw [hn, Rat.num_div_den]

def tableQ (M : Matrix (Fin m) (Fin n) ℚ) : List QEnt :=
  List.ofFn fun i : Fin (m*n) =>
    binaryRat (M (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2)

theorem tableQ_ok (M : Matrix (Fin m) (Fin n) ℚ) : QTable (tableQ M) M := by
  refine ⟨by simp [tableQ], ?_, ?_⟩
  · intro q hq
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hq
    exact (binaryRat_ok _).1
  · intro i j
    have hij : i.val*n + j.val = (finProdFinEquiv (i,j)).val := by
      rw [finProdFinEquiv_apply_val, Nat.mul_comm, Nat.add_comm]
    rw [hij]
    simp only [tableQ, List.getElem?_ofFn, (finProdFinEquiv (i,j)).isLt, ↓reduceDIte,
      Option.getD_some, Fin.eta, Equiv.symm_apply_apply]
    exact (binaryRat_ok _).2

theorem represents (L : Matrix (Fin m) (Fin (n+1)) ℚ) (K : Matrix (Fin k) (Fin (n+1)) ℚ)
    (M : Matrix (Fin n) (Fin n) ℚ) {ρ : ℚ} (hρ : 0 < ρ) : ∃ q, Agree q L K M ρ := by
  refine ⟨(n,m,k,tableQ L,tableQ K,tableQ M,(binaryNat ρ.num.natAbs,binaryNat ρ.den)),
    rfl,rfl,rfl,tableQ_ok L,tableQ_ok K,tableQ_ok M,?_⟩
  have h := Rat.num_pos.mpr hρ
  have he : (ρ.num.natAbs : ℝ) = ρ.num := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, abs_of_pos h]
  simp only [TolOK, bv_binaryNat]
  refine ⟨by omega, ρ.den_pos, ?_⟩
  rw [he, ← Rat.cast_intCast, ← Rat.cast_natCast, ← Rat.cast_div, Rat.num_div_den]


/-- Proposition on PPAD membership from the preliminaries. The reduction also applies
without a bound on the matrix norm. It handles arbitrary systems of explicit rational
inequalities and equations under the nonempty and cube promises in the problem. -/
theorem prop_membership :
    Poly viBuild ∧ Poly viRead ∧
    ∀ {n m k : ℕ} (L : Matrix (Fin m) (Fin (n+1)) ℚ) (K : Matrix (Fin k) (Fin (n+1)) ℚ)
      (M : Matrix (Fin n) (Fin n) ℚ) (ρ : ℚ), 0 < ρ →
      (region L K).Nonempty → region L K ⊆ cube (Fin n) →
      (∃ q, Agree q L K M ρ) ∧
      ∀ q, Agree q L K M ρ → Solved (viBuild q) (fun w => viRead (q,w)) (region L K) M ρ := by
  refine ⟨poly_viBuild, poly_viRead, ?_⟩
  intro n m k L K M ρ hρ hne hbox
  exact ⟨represents L K M hρ, fun _ h => reduction h hbox hne⟩

end Lemmata.PolyhedralPPAD.PaperMembership
