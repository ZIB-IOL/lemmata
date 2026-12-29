module

public import Lemmata.PolyhedralPPAD.Applications.PerformativePrediction.CutRat

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The rational central cut in integer arithmetic

Manuscript: Appendix `app:algorithms`, "the rational implementation [GLS88] applies".

On dyadic data the rational step `qStep` (`CutRat.lean`) is a computation on integers. The
state is stored as numerators over `2^n`, the oracle answers as numerators over `2^m`, and
`γ = Γₙ/Γ_d`. `zStep` uses only integer `+`, `−`, `·`, floor division by a positive natural, and
`Nat.sqrt`:

* `H = Mᵀg`, `Q = Σ H_i²`, `F = Σ|M_ij|`, `T = T₀ + size F`;
* `S = max(⌊√(Q·4^T)⌋, 1)`, `B = ⌊√(⌊d²4^T/(d²−1)⌋)⌋`, `U = MH`;
* center `X_i + ⌊−U_i2^T/(S(d+1))⌋`;
* matrix `⌊Γₙ(B·M_ij(d+1)S² + (d2^T − B(d+1))U_iH_j4^T) / (Γ_d 2^T(d+1)S²)⌋`.

`zStep_eq`: decoding `zStep` gives `qStep` with `L = n + m`. `zRun_eq`: the integer run decodes
to `qRun`, so `qRun_bits` and `qRun_prec_le` apply to it. `zRun_isRoundRun`: the decoded
integer run is a rounded run. `nonexp_count_int`: `lem:nonexp` in integer arithmetic.

Not yet costed: `Poly` (bit-stack) programs for `zStep` on binary codes of integers.
-/

namespace Lemmata.PolyhedralPPAD.Performative

open Module
open scoped RealInnerProductSpace

variable {ι : Type*} [Fintype ι]

/-- The integer state: numerators of the center and of the matrix over `2^n`. -/
abbrev ZState (ι : Type*) := (ι → ℤ) × (ι → ι → ℤ)

/-- Decoding: divide by `2^n`. -/
def zDec (n : ℕ) (p : ZState ι) : QState ι :=
  (fun i => p.1 i / 2 ^ n, fun i j => p.2 i j / 2 ^ n)

/-- `H = Mᵀg` on numerators. -/
def zAdj (M : ι → ι → ℤ) (g : ι → ℤ) : ι → ℤ := fun i => ∑ j, M j i * g j

/-- `T = T₀ + size(Σ|M_ij|)`. -/
def zPrec (T₀ : ℕ) (M : ι → ι → ℤ) : ℕ := T₀ + Nat.size (∑ i, ∑ j, (M i j).natAbs)

/-- `S = max(⌊√(Q·4^T)⌋, 1)` with `Q = Σ H_i²`. -/
def zNorm (T : ℕ) (H : ι → ℤ) : ℕ := max (Nat.sqrt ((∑ i, H i ^ 2).toNat * 4 ^ T)) 1

/-- `B = ⌊√(⌊d²4^T/(d²−1)⌋)⌋`. -/
def zBeta (ι : Type*) [Fintype ι] (T : ℕ) : ℕ :=
  Nat.sqrt (Fintype.card ι ^ 2 * 4 ^ T / (Fintype.card ι ^ 2 - 1))

/-- **The integer central cut.** -/
def zStep (T₀ : ℕ) (Γn : ℤ) (Γd : ℕ) (p : ZState ι) (g : ι → ℤ) : ZState ι :=
  let d : ℕ := Fintype.card ι
  let H := zAdj p.2 g
  let T := zPrec T₀ p.2
  let S := zNorm T H
  let B := zBeta ι T
  let U : ι → ℤ := fun i => ∑ j, p.2 i j * H j
  (fun i => p.1 i + (-(U i * 2 ^ T)) / ((S * (d + 1) : ℕ) : ℤ),
    fun i j => (Γn * (B * p.2 i j * (d + 1) * S ^ 2
        + ((d : ℤ) * 2 ^ T - B * (d + 1)) * U i * H j * 4 ^ T))
      / ((Γd * 2 ^ T * (d + 1) * S ^ 2 : ℕ) : ℤ))

/-- **The integer run** from numerators `(X₀, R·I)` with an integer oracle `G`. -/
def zRun [DecidableEq ι] (T₀ : ℕ) (Γn : ℤ) (Γd : ℕ) (G : (ι → ℤ) → ι → ℤ) (X₀ : ι → ℤ)
    (Rn : ℤ) : ℕ → ZState ι
  | 0 => (X₀, fun i j => if i = j then Rn else 0)
  | k + 1 => zStep T₀ Γn Γd (zRun T₀ Γn Γd G X₀ Rn k) (G (zRun T₀ Γn Γd G X₀ Rn k).1)

section Eq

variable (n m : ℕ) (M : ι → ι → ℤ) (g : ι → ℤ)

lemma qAdj_dec (i : ι) :
    qAdj (fun i j => (M i j : ℚ) / 2 ^ n) (fun j => (g j : ℚ) / 2 ^ m) i
      = zAdj M g i / 2 ^ (n + m) := by
  simp only [qAdj, zAdj, Int.cast_sum, Int.cast_mul, Finset.sum_div, pow_add]
  refine Finset.sum_congr rfl fun j _ => ?_
  field_simp

lemma sumsq_dec :
    ∑ i, qAdj (fun i j => (M i j : ℚ) / 2 ^ n) (fun j => (g j : ℚ) / 2 ^ m) i ^ 2
      = ((∑ i, zAdj M g i ^ 2 : ℤ) : ℚ) / 4 ^ (n + m) := by
  simp only [qAdj_dec, Int.cast_sum, Int.cast_pow, Finset.sum_div, div_pow]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← pow_mul, mul_comm, pow_mul]; norm_num

lemma qPrec_dec (T₀ : ℕ) : qPrec T₀ n (fun i j => (M i j : ℚ) / 2 ^ n) = zPrec T₀ M := by
  unfold qPrec zPrec
  congr 2
  have : (2 : ℚ) ^ n * ∑ i, ∑ j, |(M i j : ℚ) / 2 ^ n|
      = ((∑ i, ∑ j, (M i j).natAbs : ℕ) : ℚ) := by
    rw [Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [abs_div, abs_of_pos (by positivity : (0 : ℚ) < 2 ^ n), mul_div_cancel₀ _ (by positivity),
      Nat.cast_natAbs, Int.cast_abs]
  rw [this, Nat.ceil_natCast]

lemma sumsq_nonneg (H : ι → ℤ) : 0 ≤ ∑ i, H i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma qNorm_dec (T₀ : ℕ) :
    qNorm T₀ n (n + m) (fun i j => (M i j : ℚ) / 2 ^ n) (fun j => (g j : ℚ) / 2 ^ m)
      = (Nat.sqrt ((∑ i, zAdj M g i ^ 2).toNat * 4 ^ zPrec T₀ M) : ℚ)
        / 2 ^ (zPrec T₀ M + (n + m)) := by
  unfold qNorm
  rw [qPrec_dec, sumsq_dec]
  set Q := ∑ i, zAdj M g i ^ 2
  have hQ : 0 ≤ Q := sumsq_nonneg _
  unfold qsqrt
  rcases eq_or_lt_of_le hQ with h | h
  · rw [← h]; simp
  · have hq : ¬ ((Q : ℚ) / 4 ^ (n + m) ≤ 0) := not_le.2 (by positivity)
    simp only [hq, ↓reduceIte]
    congr 3
    have e : (Q : ℚ) / 4 ^ (n + m) * 4 ^ (zPrec T₀ M + (n + m))
        = ((Q.toNat * 4 ^ zPrec T₀ M : ℕ) : ℚ) := by
      have hc : ((Q.toNat : ℕ) : ℚ) = (Q : ℚ) := by exact_mod_cast Int.toNat_of_nonneg hQ
      push_cast
      rw [hc]
      field_simp
      ring
    rw [e, Nat.floor_natCast]

lemma qBeta_dec (T : ℕ) : qBeta ι T = (zBeta ι T : ℚ) / 2 ^ T := by
  unfold qBeta zBeta qsqrt
  set d := Fintype.card ι
  rcases Nat.lt_or_ge d 2 with h | h
  · have hq : (d : ℚ) ^ 2 / ((d : ℚ) ^ 2 - 1) ≤ 0 := by
      interval_cases d <;> norm_num
    simp only [hq, ↓reduceIte]
    have : d ^ 2 - 1 = 0 := by interval_cases d <;> norm_num
    rw [this, Nat.div_zero, Nat.sqrt_zero]; simp
  · have h1 : (1 : ℚ) < (d : ℚ) ^ 2 := by
      have : (2 : ℚ) ≤ d := by exact_mod_cast h
      nlinarith
    have hq : ¬ ((d : ℚ) ^ 2 / ((d : ℚ) ^ 2 - 1) ≤ 0) :=
      not_le.2 (div_pos (by linarith) (by linarith))
    simp only [hq, ↓reduceIte, add_zero]
    congr 3
    have hd1 : 1 ≤ d ^ 2 := Nat.one_le_pow _ _ (by omega)
    have e : (d : ℚ) ^ 2 / ((d : ℚ) ^ 2 - 1) * 4 ^ T
        = ((d ^ 2 * 4 ^ T : ℕ) : ℚ) / ((d ^ 2 - 1 : ℕ) : ℚ) := by
      rw [Nat.cast_sub hd1]; push_cast; ring
    rw [e, Nat.floor_div_eq_div]

lemma zNorm_pos (T : ℕ) (H : ι → ℤ) : 0 < zNorm T H := lt_max_of_lt_right one_pos

lemma qDir_dec (T₀ : ℕ) (j : ι) :
    qDir T₀ n (n + m) (fun i j => (M i j : ℚ) / 2 ^ n) (fun j => (g j : ℚ) / 2 ^ m) j
      = (zAdj M g j : ℚ) * 2 ^ zPrec T₀ M / zNorm (zPrec T₀ M) (zAdj M g) := by
  unfold qDir
  rw [qNorm_dec, qAdj_dec]
  set Q := ∑ i, zAdj M g i ^ 2
  set T := zPrec T₀ M
  have hQ : 0 ≤ Q := sumsq_nonneg _
  rcases eq_or_lt_of_le hQ with h | h
  · have hH : zAdj M g j = 0 := by
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (zAdj M g i))).1 h.symm j
        (Finset.mem_univ _)
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
    simp [hH]
  · have hs : 1 ≤ Nat.sqrt (Q.toNat * 4 ^ T) := by
      rw [Nat.le_sqrt]
      have : 1 ≤ Q.toNat := by omega
      have : 1 ≤ 4 ^ T := Nat.one_le_pow _ _ (by norm_num)
      nlinarith
    have e : zNorm T (zAdj M g) = Nat.sqrt (Q.toNat * 4 ^ T) := max_eq_left hs
    rw [e]
    have : (0 : ℚ) < Nat.sqrt (Q.toNat * 4 ^ T) := by exact_mod_cast hs
    rw [pow_add]
    field_simp

lemma qAw_dec (T₀ : ℕ) (i : ι) :
    ∑ j, (M i j : ℚ) / 2 ^ n *
        qDir T₀ n (n + m) (fun i j => (M i j : ℚ) / 2 ^ n) (fun j => (g j : ℚ) / 2 ^ m) j
      = ((∑ j, M i j * zAdj M g j : ℤ) : ℚ) * 2 ^ zPrec T₀ M
        / (2 ^ n * zNorm (zPrec T₀ M) (zAdj M g)) := by
  simp only [qDir_dec, Int.cast_sum, Int.cast_mul, Finset.sum_mul, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  have := zNorm_pos (zPrec T₀ M) (zAdj M g)
  have : (0 : ℚ) < zNorm (zPrec T₀ M) (zAdj M g) := by exact_mod_cast this
  field_simp

/-- **Decoding the integer step gives the rational step** (`L = n + m`, `γ = Γₙ/Γ_d`). -/
theorem zStep_eq (T₀ : ℕ) (Γn : ℤ) {Γd : ℕ} (hΓ : 0 < Γd) (p : ZState ι) (g : ι → ℤ) :
    zDec n (zStep T₀ Γn Γd p g)
      = qStep n T₀ (n + m) ((Γn : ℚ) / Γd) (zDec n p) (fun j => (g j : ℚ) / 2 ^ m) := by
  set T := zPrec T₀ p.2
  set H := zAdj p.2 g
  set S := zNorm T H
  set B := zBeta ι T
  set d := Fintype.card ι
  have hS : (0 : ℚ) < S := by exact_mod_cast zNorm_pos T H
  have h2 : (0 : ℚ) < 2 ^ n := by positivity
  have hΓ' : (0 : ℚ) < Γd := by exact_mod_cast hΓ
  refine Prod.ext (funext fun i => ?_) (funext fun i => funext fun j => ?_)
  · simp only [zDec, zStep, qStep, qfl]
    rw [qAw_dec]
    congr 1
    have e : (2 : ℚ) ^ n * ((p.1 i : ℚ) / 2 ^ n - ((∑ j, p.2 i j * H j : ℤ) : ℚ) * 2 ^ T
        / (2 ^ n * S) / (d + 1))
        = ((p.1 i : ℤ) : ℚ) + ((-((∑ j, p.2 i j * H j) * 2 ^ T) : ℤ) : ℚ)
          / ((S * (d + 1) : ℕ) : ℚ) := by
      push_cast
      field_simp
      ring
    rw [e, Int.floor_intCast_add, Rat.floor_intCast_div_natCast]
  · simp only [zDec, zStep, qStep, qfl]
    rw [qAw_dec, qDir_dec, qPrec_dec, qBeta_dec]
    congr 1
    have e : (2 : ℚ) ^ n * ((Γn : ℚ) / Γd * ((B : ℚ) / 2 ^ T * ((p.2 i j : ℚ) / 2 ^ n)
        + ((d : ℚ) / (d + 1) - (B : ℚ) / 2 ^ T)
          * (((∑ k, p.2 i k * H k : ℤ) : ℚ) * 2 ^ T / (2 ^ n * S) * ((H j : ℚ) * 2 ^ T / S))))
        = ((Γn * (B * p.2 i j * (d + 1) * S ^ 2
          + ((d : ℤ) * 2 ^ T - B * (d + 1)) * (∑ k, p.2 i k * H k) * H j * 4 ^ T) : ℤ) : ℚ)
          / ((Γd * 2 ^ T * (d + 1) * S ^ 2 : ℕ) : ℚ) := by
      push_cast
      rw [show (4 : ℚ) ^ T = 2 ^ T * 2 ^ T by rw [← mul_pow]; norm_num]
      field_simp
    rw [e, Rat.floor_intCast_div_natCast]

/-! ### The integer run -/

/-- The rational oracle of an integer oracle `G` with answers over `2^m`, on points over
`2^n`. -/
def zOracle (n m : ℕ) (G : (ι → ℤ) → ι → ℤ) (x : ι → ℚ) : ι → ℚ :=
  fun j => (G (fun i => ⌊x i * 2 ^ n⌋) j : ℚ) / 2 ^ m

omit [Fintype ι] in
lemma zOracle_dec (n m : ℕ) (G : (ι → ℤ) → ι → ℤ) (X : ι → ℤ) :
    zOracle n m G (fun i => (X i : ℚ) / 2 ^ n) = fun j => (G X j : ℚ) / 2 ^ m := by
  unfold zOracle
  have : (fun i => ⌊(X i : ℚ) / 2 ^ n * 2 ^ n⌋) = X := by
    funext i; rw [div_mul_cancel₀ _ (by positivity), Int.floor_intCast]
  rw [this]

/-- **Decoding the integer run gives the rational run.** -/
theorem zRun_eq [DecidableEq ι] (n m T₀ : ℕ) (Γn : ℤ) {Γd : ℕ} (hΓ : 0 < Γd)
    (G : (ι → ℤ) → ι → ℤ) (X₀ : ι → ℤ) (Rn : ℤ) (k : ℕ) :
    zDec n (zRun T₀ Γn Γd G X₀ Rn k) = qRun n T₀ m ((Γn : ℚ) / Γd) (zOracle n m G)
      (fun i => (X₀ i : ℚ) / 2 ^ n) ((Rn : ℚ) / 2 ^ n) k := by
  induction k with
  | zero =>
    simp only [zRun, qRun, zDec]
    refine Prod.ext rfl (funext fun i => funext fun j => ?_)
    show ((if i = j then Rn else 0 : ℤ) : ℚ) / 2 ^ n = if i = j then (Rn : ℚ) / 2 ^ n else 0
    split_ifs <;> simp
  | succ k ih =>
    simp only [zRun, qRun]
    rw [zStep_eq n m T₀ Γn hΓ, ← ih]
    congr 1
    show (fun j => (G (zRun T₀ Γn Γd G X₀ Rn k).1 j : ℚ) / 2 ^ m)
      = zOracle n m G (zDec n (zRun T₀ Γn Γd G X₀ Rn k)).1
    exact (zOracle_dec n m G _).symm

end Eq

section Run

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- A rounded run depends on the oracle only at its centers. -/
lemma isRoundRun_congr {g g' : W → W} {c : W} {R r δ : ℝ} {p : ℕ → W × (W →L[ℝ] W)}
    (h : ∀ k, g (p k).1 = g' (p k).1) (hp : IsRoundRun g' c R r δ p) : IsRoundRun g c R r δ p :=
  ⟨hp.1, fun k => by rw [h k]; exact hp.2 k⟩

/-- **The integer run is a rounded run.** The oracle `g` on `W` must return the integer oracle's
answers at the dyadic points: `g(X/2^n) = G(X)/2^m`. With `γ = Γₙ/Γ_d = 1 + 4δ/r`, `T₀ ≥ 1` and
`28·2^{-T₀} + d²2^{-n} ≤ δ`, the decoded integer run is an `IsRoundRun` from `E(X₀/2^n,
(Rₙ/2^n)I)`. -/
theorem zRun_isRoundRun [DecidableEq ι] (b : OrthonormalBasis ι ℝ W) (hd : 0 < finrank ℝ W)
    (hcard : Fintype.card ι = finrank ℝ W) {n m T₀ : ℕ} (hT : 1 ≤ T₀) {Γn : ℤ} {Γd : ℕ}
    (hΓ : 0 < Γd) {r δ : ℝ} (hr : 0 < r) (hδ : 0 ≤ δ)
    (hγ : (((Γn : ℚ) / Γd : ℚ) : ℝ) = 1 + 4 * δ / r)
    (hacc : 28 / 2 ^ T₀ + (Fintype.card ι : ℝ) ^ 2 / 2 ^ n ≤ δ) {g : W → W}
    {G : (ι → ℤ) → ι → ℤ}
    (hg : ∀ X, g (toW b (fun i => (X i : ℚ) / 2 ^ n)) = toW b (fun j => (G X j : ℚ) / 2 ^ m))
    (X₀ : ι → ℤ) (Rn : ℤ) :
    IsRoundRun g (toW b (fun i => (X₀ i : ℚ) / 2 ^ n)) (((Rn : ℚ) / 2 ^ n : ℚ) : ℝ) r δ
      (fun k => toP b (zDec n (zRun T₀ Γn Γd G X₀ Rn k))) := by
  obtain ⟨g', hg'⟩ := exists_oracle_ext b (zOracle n m G)
  have hGm : ∀ x i, ∃ z : ℤ, zOracle n m G x i * 2 ^ m = z :=
    fun x i => ⟨_, div_mul_cancel₀ _ (by positivity)⟩
  have hRn : ∃ z : ℤ, (Rn : ℚ) / 2 ^ n * 2 ^ n = z := ⟨Rn, div_mul_cancel₀ _ (by positivity)⟩
  have hp := qRun_isRoundRun b hd hcard hT hr hδ hγ hacc hg' hGm
    (fun i => (X₀ i : ℚ) / 2 ^ n) hRn
  simp only [← zRun_eq n m T₀ Γn hΓ] at hp
  refine isRoundRun_congr (fun k => ?_) hp
  show g (toW b (zDec n (zRun T₀ Γn Γd G X₀ Rn k)).1)
    = g' (toW b (zDec n (zRun T₀ Γn Γd G X₀ Rn k)).1)
  rw [hg']
  exact (hg _).trans (congrArg (toW b) (zOracle_dec n m G _).symm)

/-- **`lem:nonexp` on the integer run.** Integer arithmetic only (`zStep`), an integer oracle
`G` reporting `ṽ(X/2^n)` as numerators over `2^m` within the accuracy of
`nonexp_count_inexact`. Within `2·ellCount d (D₂+ν) (ν/16)` steps a center `X_k/2^n` passes the
test `‖ṽ‖ ≤ 3ν/4`, and its projection has residual at most `ν`. -/
theorem nonexp_count_int [DecidableEq ι] (b : OrthonormalBasis ι ℝ W) (hd : 0 < finrank ℝ W)
    (hcard : Fintype.card ι = finrank ℝ W) {X : Set W} (hcpt : IsCompact X)
    (hX : Convex ℝ X) {P : W → W} (hP : ∀ a, P a ∈ X ∧ ∀ w ∈ X, ⟪a - P a, w - P a⟫ ≤ 0)
    {n m T₀ : ℕ} {X₀ : ι → ℤ} {D₂ : ℝ}
    (hD : ∀ x ∈ X, ‖x - toW b (fun i => (X₀ i : ℚ) / 2 ^ n)‖ ≤ D₂) {S : W → W}
    (hS : Set.MapsTo S X X) (hnx : ∀ x ∈ X, ∀ y ∈ X, ‖S x - S y‖ ≤ ‖x - y‖) {ν : ℝ}
    (hν : 0 < ν) {vt : W → W}
    (hacc : ∀ q, ‖vt q - (q - S (P q))‖
      ≤ ν ^ 2 / (128 * (ν + ‖q - toW b (fun i => (X₀ i : ℚ) / 2 ^ n)‖ + D₂)))
    {G : (ι → ℤ) → ι → ℤ}
    (hG : ∀ Y, vt (toW b (fun i => (Y i : ℚ) / 2 ^ n)) = toW b (fun j => (G Y j : ℚ) / 2 ^ m))
    {Rn : ℤ} (hR : (((Rn : ℚ) / 2 ^ n : ℚ) : ℝ) = D₂ + ν) {δ : ℝ} (hδ : 0 ≤ δ)
    (hδr : δ ≤ ν / 16 / (20 * finrank ℝ W * (finrank ℝ W + 1))) {Γn : ℤ} {Γd : ℕ}
    (hΓ : 0 < Γd) (hγ : (((Γn : ℚ) / Γd : ℚ) : ℝ) = 1 + 4 * δ / (ν / 16)) (hT : 1 ≤ T₀)
    (hprec : 28 / 2 ^ T₀ + (Fintype.card ι : ℝ) ^ 2 / 2 ^ n ≤ δ) :
    ∃ k < ellCount (finrank ℝ W) (D₂ + ν) (ν / 16) * 2,
      ‖vt (toW b (fun i => ((zRun T₀ Γn Γd G X₀ Rn k).1 i : ℚ) / 2 ^ n))‖ ≤ 3 * ν / 4 ∧
      ‖S (P (toW b (fun i => ((zRun T₀ Γn Γd G X₀ Rn k).1 i : ℚ) / 2 ^ n)))
        - P (toW b (fun i => ((zRun T₀ Γn Γd G X₀ Rn k).1 i : ℚ) / 2 ^ n))‖ ≤ ν := by
  have hp := zRun_isRoundRun b hd hcard hT hΓ (by positivity) hδ hγ hprec hG X₀ Rn
  rw [hR] at hp
  exact nonexp_count_round hd hcpt hX hP hD hS hnx hν hacc hδ hδr hp

end Run

end Lemmata.PolyhedralPPAD.Performative
