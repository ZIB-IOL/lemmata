module

public import Lemmata.SparseEquilibria.LiftRows

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Size and coefficients of the lifted row system (`thm:tables`, fixed `H`)

"For fixed `H` the size and the bit complexity are polynomial."

With `N = n + m + 1`, `T = |Table H| = 2^{2^H − 1}` and `NL` the total number of lines of `L`
(plus 2), let `G = (H + 1) 4^H (T + 1) NL N^{H+1}`; for fixed `H` (and `L = devLines H`) the
numbers `T` and `NL` are constants, so `G` is a polynomial in `n + m` of degree `H + 1`.

* **`card_LVar`**: at most `11 G` variables;
* **`liftRows_length`**: at most `23 G` rows;
* `row_length_le`: every row has at most `S = 2T + N + 4` terms;
  **`liftRows_size`**: at most `23 G S` terms in all;
* **`liftRows_coef`**: every right side lies in `fixedCoef L` and every coefficient in
  `fixedCoef L ∪ inputCoef R A`: `fixedCoef L` consists of `0, ±1, −1/2, −3, −4`, `dLow H`,
  `−lawLow H`, the lower constants `m_𝒜`, the (negated) line coefficients and the products
  `−q₁ |F_w|`, and depends on `L` (hence on `H`) alone; `inputCoef R A` consists of the row
  entries `±α_{ji}`, `−β_j`, the entries `−A_{ii'}/16` of the sign field and `1/n`;
* **`fixedCoef_finite`**, **`fixedCoef_rat`**: `fixedCoef L` is a finite set of rationals, so its
  bit size is a constant of `H`; `inputCoef_rat`: rational input entries give rational
  coefficients, each of bit size that of an input entry plus `O(1)`, or `O(log n)`.
-/

open Real Finset
open scoped Classical
noncomputable section
open Lemmata.PolyhedralPPAD
namespace Lemmata.SparseEquilibria.Exchange
open Lemmata.SparseEquilibria.Info Lemmata.SparseEquilibria.Sparse

variable {n H m : ℕ}

/-! ### Counting -/

set_option synthInstance.maxSize 2000 in
instance instFintypeLVar : Fintype (LVar n H m) := by unfold LVar; infer_instance

/-- The total number of lines, plus 2. -/
def ScoreLines.NL {ε m₀ M₀ : ℝ} (L : ScoreLines ε m₀ M₀) : ℕ :=
  L.plus.N + L.minus.N + L.quad.N + L.rest.N + 2

/-- `G = (H + 1) 4^H (T + 1) NL N^{H+1}`, `N = n + m + 1`. -/
def sizeG {ε m₀ M₀ : ℝ} (L : ScoreLines ε m₀ M₀) (n H m : ℕ) : ℕ :=
  (H + 1) * 4 ^ H * (Fintype.card (Table H) + 1) * L.NL * (n + m + 1) ^ (H + 1)

lemma card_addr_le : Fintype.card (Addr n H) ≤ (n + m + 1) ^ H := by
  simp only [Fintype.card_fun, Fintype.card_fin]
  exact Nat.pow_le_pow_left (by omega) H

lemma card_signs2 : Fintype.card (Signs H × Signs H) = 4 ^ H := by
  simp [Fintype.card_prod, ← mul_pow]

lemma card_LHist_le : Fintype.card (LHist n H) ≤ (H + 1) * 4 ^ H * (n + m + 1) ^ H := by
  rw [Fintype.card_sigma]
  have hterm : ∀ k : Fin H, Fintype.card ((Fin k → Fin n) × (Fin k → Bool) × (Fin k → Bool)) ≤
      4 ^ H * (n + m + 1) ^ H := fun k => by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
    have h1 : n ^ (k : ℕ) ≤ (n + m + 1) ^ H :=
      (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) k.isLt.le)
    have h2 : 2 ^ (k : ℕ) * 2 ^ (k : ℕ) ≤ 4 ^ H := by
      rw [← mul_pow]; exact Nat.pow_le_pow_right (by omega) k.isLt.le
    calc n ^ (k : ℕ) * (2 ^ (k : ℕ) * 2 ^ (k : ℕ)) ≤ (n + m + 1) ^ H * 4 ^ H :=
          Nat.mul_le_mul h1 h2
      _ = _ := by ring
  calc ∑ k : Fin H, _ ≤ ∑ _k : Fin H, 4 ^ H * (n + m + 1) ^ H := sum_le_sum fun k _ => hterm k
    _ = H * (4 ^ H * (n + m + 1) ^ H) := by simp
    _ ≤ (H + 1) * (4 ^ H * (n + m + 1) ^ H) := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring

section Count
variable {ε : ℝ} (L : ScoreLines ε (dLow H) (Fintype.card (Table H) + 1))

/-- The common form of the bounds. -/
lemma le_sizeG {a b c d e : ℕ} (ha : a ≤ H + 1) (hb : b ≤ 4 ^ H)
    (hc : c ≤ Fintype.card (Table H) + 1) (hd : d ≤ L.NL) (he : e ≤ (n + m + 1) ^ (H + 1)) :
    a * b * c * d * e ≤ sizeG L n H m :=
  Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc) hd) he

lemma NL_ge_two : 2 ≤ L.NL := by unfold ScoreLines.NL; omega

lemma pow_succ_N : (n + m + 1) ^ H * (n + m + 1) = (n + m + 1) ^ (H + 1) := (pow_succ _ _).symm

lemma N_pow_le : (n + m + 1) ^ H ≤ (n + m + 1) ^ (H + 1) := Nat.pow_le_pow_right (by omega) (by omega)

/-- Histories times a factor `≤ N` times a factor `≤ NL`. -/
lemma card_hist_mul_le {a b : ℕ} (ha : a ≤ n + m + 1) (hb : b ≤ L.NL) :
    Fintype.card (LHist n H) * (a * b) ≤ sizeG L n H m := by
  calc Fintype.card (LHist n H) * (a * b) ≤ ((H + 1) * 4 ^ H * (n + m + 1) ^ H) *
        ((n + m + 1) * L.NL) := Nat.mul_le_mul (card_LHist_le (m := m)) (Nat.mul_le_mul ha hb)
    _ = (H + 1) * 4 ^ H * 1 * L.NL * ((n + m + 1) ^ H * (n + m + 1)) := by ring
    _ ≤ _ := le_sizeG L le_rfl le_rfl (by omega) le_rfl (pow_succ_N (n := n) (m := m) (H := H)).le

/-- Cells times a factor `≤ NL`. -/
lemma card_cell_mul_le {b : ℕ} (hb : b ≤ L.NL) :
    Fintype.card (Cell n H) * b ≤ sizeG L n H m := by
  rw [Fintype.card_prod, Fintype.card_prod, card_signs2]
  calc Fintype.card (Addr n H) * (4 ^ H * Fintype.card (Table H)) * b ≤
        (n + m + 1) ^ H * (4 ^ H * (Fintype.card (Table H) + 1)) * L.NL :=
        Nat.mul_le_mul (Nat.mul_le_mul card_addr_le (Nat.mul_le_mul le_rfl (by omega))) hb
    _ = 1 * 4 ^ H * (Fintype.card (Table H) + 1) * L.NL * (n + m + 1) ^ H := by ring
    _ ≤ _ := le_sizeG L (by omega) le_rfl le_rfl le_rfl N_pow_le

lemma card_addr_mul_le {b : ℕ} (hb : b ≤ 4 ^ H * (Fintype.card (Table H) + 1) * L.NL) :
    Fintype.card (Addr n H) * b ≤ sizeG L n H m := by
  calc Fintype.card (Addr n H) * b ≤ (n + m + 1) ^ H * (4 ^ H * (Fintype.card (Table H) + 1) *
        L.NL) := Nat.mul_le_mul card_addr_le hb
    _ = 1 * 4 ^ H * (Fintype.card (Table H) + 1) * L.NL * (n + m + 1) ^ H := by ring
    _ ≤ _ := le_sizeG L (by omega) le_rfl le_rfl le_rfl N_pow_le

lemma T_le : Fintype.card (Table H) ≤ 4 ^ H * (Fintype.card (Table H) + 1) * L.NL := by
  have h1 := NL_ge_two L
  have h2 : 1 ≤ 4 ^ H := Nat.one_le_pow _ _ (by omega)
  calc Fintype.card (Table H) ≤ 1 * (Fintype.card (Table H) + 1) * 1 := by omega
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul h2 le_rfl) (by omega)

/-- **The number of variables.** -/
theorem card_LVar : Fintype.card (LVar n H m) ≤ 11 * sizeG L n H m := by
  have hNL := NL_ge_two L
  have h1 : Fintype.card (Addr n H × Table H) ≤ sizeG L n H m := by
    rw [Fintype.card_prod]; exact card_addr_mul_le L (T_le L)
  have h2 : Fintype.card (LHist n H) ≤ sizeG L n H m := by
    have := card_hist_mul_le (n := n) (m := m) L (a := 1) (b := 1) (by omega) (by omega)
    simpa using this
  have h3 : Fintype.card (LHist n H × Fin n) ≤ sizeG L n H m := by
    rw [Fintype.card_prod, Fintype.card_fin]
    simpa using card_hist_mul_le (n := n) (m := m) L (a := n) (b := 1) (by omega) (by omega)
  have h4 : Fintype.card (LHist n H × Fin m) ≤ sizeG L n H m := by
    rw [Fintype.card_prod, Fintype.card_fin]
    simpa using card_hist_mul_le (n := n) (m := m) L (a := m) (b := 1) (by omega) (by omega)
  have h5 : Fintype.card (Cell n H) ≤ sizeG L n H m := by
    simpa using card_cell_mul_le (n := n) (m := m) L (b := 1) (by omega)
  have h6 : Fintype.card (LHist n H × Fin n × Bool) ≤ sizeG L n H m := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    exact card_hist_mul_le L (by omega) hNL
  have e : Fintype.card (LVar n H m) = Fintype.card (Addr n H × Table H) +
      (Fintype.card (LHist n H) + (Fintype.card (LHist n H × Fin n) +
      (Fintype.card (LHist n H × Fin n) + (Fintype.card (LHist n H) +
      (Fintype.card (LHist n H) + (Fintype.card (LHist n H × Fin m) + (Fintype.card (Cell n H) +
      (Fintype.card (LHist n H × Fin n × Bool) + (Fintype.card (LHist n H × Fin n) +
      Fintype.card (Cell n H)))))))))) := by
    unfold instFintypeLVar
    simp only [LVar, Fintype.card_sum]
  rw [e]
  omega

lemma card_addr_four_H_le : Fintype.card (Addr n H) * (4 ^ H * H) ≤ sizeG L n H m := by
  have hNL := NL_ge_two L
  calc Fintype.card (Addr n H) * (4 ^ H * H) ≤ (n + m + 1) ^ H * (4 ^ H * H) :=
        Nat.mul_le_mul card_addr_le le_rfl
    _ = H * 4 ^ H * 1 * 1 * (n + m + 1) ^ H := by ring
    _ ≤ _ := le_sizeG L (by omega) le_rfl (by omega) (by omega) N_pow_le

lemma length_fam {V I : Type*} [Fintype I] (f : I → SRow V) : (fam f).length = Fintype.card I := by
  simp [fam]

lemma length_sumT {V I : Type*} [Fintype I] (f : I → V × ℝ) :
    (sumT f).length = Fintype.card I := by
  simp [sumT]

@[simp] lemma length_reachT (c : ℝ) (ι : Addr n H) (s o : Signs H) (k : ℕ) :
    (reachT (m := m) c ι s o k).length = Fintype.card (Table H) := by
  simp [reachT, length_sumT]

variable (R : Rows n m) (A : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))

/-- **The number of rows.** -/
theorem liftRows_length : (liftRows R A L).length ≤ 23 * sizeG L n H m := by
  have hNL := NL_ge_two L
  have hG := Nat.zero_le (sizeG L n H m)
  have c1 : Fintype.card (Addr n H × Table H) ≤ sizeG L n H m := by
    rw [Fintype.card_prod]; exact card_addr_mul_le L (T_le L)
  have c2 : Fintype.card (Addr n H) ≤ sizeG L n H m := by
    have h1 : 1 ≤ 4 ^ H * (Fintype.card (Table H) + 1) * L.NL :=
      Nat.one_le_iff_ne_zero.mpr (by positivity)
    simpa using card_addr_mul_le (n := n) (m := m) L h1
  have c3 : Fintype.card (Addr n H × Signs H × Signs H × Fin H) ≤ sizeG L n H m := by
    have e : Fintype.card (Addr n H × Signs H × Signs H × Fin H) =
        Fintype.card (Addr n H) * (4 ^ H * H) := by
      rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]
      simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      rw [show (4 : ℕ) ^ H = 2 ^ H * 2 ^ H by rw [← mul_pow]; norm_num]; ring
    rw [e]; exact card_addr_four_H_le L
  have c4 : Fintype.card (LHist n H) ≤ sizeG L n H m := by
    simpa using card_hist_mul_le (n := n) (m := m) L (a := 1) (b := 1) (by omega) (by omega)
  have c5 : Fintype.card (LHist n H × Fin n) ≤ sizeG L n H m := by
    rw [Fintype.card_prod, Fintype.card_fin]
    simpa using card_hist_mul_le (n := n) (m := m) L (a := n) (b := 1) (by omega) (by omega)
  have c6 : Fintype.card (LHist n H × Fin m) ≤ sizeG L n H m := by
    rw [Fintype.card_prod, Fintype.card_fin]
    simpa using card_hist_mul_le (n := n) (m := m) L (a := m) (b := 1) (by omega) (by omega)
  have c7 : Fintype.card (Cell n H) ≤ sizeG L n H m := by
    simpa using card_cell_mul_le (n := n) (m := m) L (b := 1) (by omega)
  have c8 : Fintype.card (Addr n H × (Signs H × Signs H)) ≤ sizeG L n H m := by
    rw [Fintype.card_prod, card_signs2]
    refine card_addr_mul_le L ?_
    calc 4 ^ H = 4 ^ H * 1 * 1 := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul le_rfl (by omega)) (by omega)
  have c9 : ∀ K : ℕ, K ≤ L.NL → Fintype.card (LHist n H × Fin n × Fin K) ≤ sizeG L n H m :=
    fun K hK => by
      rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      exact card_hist_mul_le L (by omega) hK
  have c10 : Fintype.card (LHist n H × Fin n × Bool) ≤ sizeG L n H m := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    exact card_hist_mul_le L (by omega) hNL
  have c11 : Fintype.card (Cell n H × Fin L.rest.N) ≤ sizeG L n H m := by
    rw [Fintype.card_prod, Fintype.card_fin]
    exact card_cell_mul_le L (by unfold ScoreLines.NL; omega)
  have p1 := c9 L.plus.N (by unfold ScoreLines.NL; omega)
  have p2 := c9 L.minus.N (by unfold ScoreLines.NL; omega)
  have p3 := c9 L.quad.N (by unfold ScoreLines.NL; omega)
  unfold liftRows
  simp only [List.length_append]
  simp only [length_fam]
  omega

/-- The bound `S = 2T + N + 4` on the terms of a row. -/
def rowCap (n H m : ℕ) : ℕ := 2 * Fintype.card (Table H) + (n + m + 1) + 4

/-- Every row has at most `S` terms. -/
theorem row_length_le : ∀ r ∈ liftRows R A L, r.terms.length ≤ rowCap n H m := by
  rw [forall_liftRows]
  unfold rowCap
  refine ⟨fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_,
    fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_,
    fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_,
    fun x => ?_, fun x => ?_, fun x => ?_⟩ <;>
  simp only [lawLowR, lawSumR, reachR, plusR, memR, tloR, thiR, hboxR, mu0R, muR, dualTR, dualHR,
    dLowR, dOffR, dSumR, gpPlusR, gpMinusR, gpLowR, gqLeR, gqGeR, rrLeR, rrGeR, rrOffR] <;>
  (try split_ifs) <;>
  simp [leRow, eqRow, trivRow, length_sumT] <;> omega

/-- **The number of terms.** -/
theorem liftRows_size :
    ((liftRows R A L).map fun r => r.terms.length).sum ≤ 23 * sizeG L n H m * rowCap n H m := by
  calc ((liftRows R A L).map fun r => r.terms.length).sum ≤
        (liftRows R A L).length * rowCap n H m := by
        have := List.sum_le_length_nsmul ((liftRows R A L).map fun r => r.terms.length)
          (rowCap n H m) (fun x hx => by
            obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
            exact row_length_le L R A r hr)
        simpa using this
    _ ≤ _ := Nat.mul_le_mul_right _ (liftRows_length L R A)

end Count

/-! ### Coefficients -/

section Coef
variable {ε : ℝ} (L : ScoreLines ε (dLow H) (Fintype.card (Table H) + 1))

/-- The fixed coefficients: they depend on the lines `L` (hence on `H`) alone. -/
def fixedCoef : Set ℝ :=
  {0, 1, -1, -(1 / 2), -3, -4, dLow H, -lawLow H, L.plus.lo, L.minus.lo, L.quad.lo, L.rest.lo} ∪
    (Set.range fun j => -((L.plus.A j).1 : ℝ)) ∪ (Set.range fun j => -((L.plus.A j).2 : ℝ)) ∪
    (Set.range fun j => -((L.minus.A j).1 : ℝ)) ∪ (Set.range fun j => -((L.minus.A j).2 : ℝ)) ∪
    (Set.range fun j => ((L.quad.A j).1 : ℝ)) ∪ (Set.range fun j => -((L.quad.A j).1 : ℝ)) ∪
    (Set.range fun j => -((L.quad.A j).2 : ℝ)) ∪
    (Set.range fun x : Fin L.rest.N × (Signs H × Signs H) =>
      -(((L.rest.A x.1).1 : ℝ) * cardF x.2)) ∪
    (Set.range fun j => -((L.rest.A j).2 : ℝ))

/-- The input coefficients: row entries, sign-field entries over 16, and `1/n`. -/
def inputCoef (R : Rows n m) (A : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) : Set ℝ :=
  (Set.range fun x : Fin m × Fin n => R.α x.1 x.2) ∪
    (Set.range fun x : Fin m × Fin n => -R.α x.1 x.2) ∪ (Set.range fun j => -R.β j) ∪
    (Set.range fun x : Fin n × Fin n => -(LinearMap.toMatrix' A x.1 x.2 / 16)) ∪ {1 / (n : ℝ)}

lemma forall_mem_sumT {V I : Type*} [Fintype I] (f : I → V × ℝ) (P : V × ℝ → Prop) :
    (∀ t ∈ sumT f, P t) ↔ ∀ i, P (f i) := by
  simp [sumT]

lemma reachT_coef {S : Set ℝ} {c : ℝ} (hc : c ∈ S) (h0 : (0 : ℝ) ∈ S) (ι : Addr n H)
    (s o : Signs H) (k : ℕ) : ∀ t ∈ reachT (m := m) c ι s o k, t.2 ∈ S := by
  rw [reachT, forall_mem_sumT]
  intro θ; dsimp only; split_ifs <;> assumption

lemma chi_mem {S : Set ℝ} (h0 : (0 : ℝ) ∈ S) (h1 : (1 : ℝ) ∈ S) (w : Signs H × Signs H)
    (φ : Table H) : chi w φ ∈ S := by
  unfold chi; split_ifs <;> assumption

section Mem
variable {L}
lemma fx_lit {c : ℝ} (h : c ∈ ({0, 1, -1, -(1 / 2), -3, -4, dLow H, -lawLow H, L.plus.lo,
    L.minus.lo, L.quad.lo, L.rest.lo} : Set ℝ)) : c ∈ fixedCoef L := by
  unfold fixedCoef; simp only [Set.mem_union]; tauto
lemma fx_p1 (j) : -((L.plus.A j).1 : ℝ) ∈ fixedCoef L := by
  unfold fixedCoef; simp only [Set.mem_union]; tauto
lemma fx_p2 (j) : -((L.plus.A j).2 : ℝ) ∈ fixedCoef L := by
  unfold fixedCoef; simp only [Set.mem_union]; tauto
lemma fx_m1 (j) : -((L.minus.A j).1 : ℝ) ∈ fixedCoef L := by
  unfold fixedCoef; simp only [Set.mem_union]; tauto
lemma fx_m2 (j) : -((L.minus.A j).2 : ℝ) ∈ fixedCoef L := by
  unfold fixedCoef; simp only [Set.mem_union]; tauto
lemma fx_q1 (j) : ((L.quad.A j).1 : ℝ) ∈ fixedCoef L := by
  unfold fixedCoef; simp only [Set.mem_union]; tauto
lemma fx_qn1 (j) : -((L.quad.A j).1 : ℝ) ∈ fixedCoef L := by
  unfold fixedCoef; simp only [Set.mem_union]; tauto
lemma fx_q2 (j) : -((L.quad.A j).2 : ℝ) ∈ fixedCoef L := by
  unfold fixedCoef; simp only [Set.mem_union]; tauto
lemma fx_r1 (j) (w : Signs H × Signs H) : -(((L.rest.A j).1 : ℝ) * cardF w) ∈ fixedCoef L := by
  unfold fixedCoef; simp only [Set.mem_union]
  exact Or.inl (Or.inr ⟨(j, w), rfl⟩)
lemma fx_r2 (j) : -((L.rest.A j).2 : ℝ) ∈ fixedCoef L := by
  unfold fixedCoef; simp only [Set.mem_union]; tauto
lemma fx_signLo (σ : Bool) : signLo L σ ∈ fixedCoef L := by
  apply fx_lit; unfold signLo; split_ifs <;> simp
end Mem

variable (R : Rows n m) (A : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))

lemma in_a (j : Fin m) (i : Fin n) : R.α j i ∈ inputCoef R A := by
  unfold inputCoef; simp only [Set.mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inl ⟨(j, i), rfl⟩)))
lemma in_na (j : Fin m) (i : Fin n) : -R.α j i ∈ inputCoef R A := by
  unfold inputCoef; simp only [Set.mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inr ⟨(j, i), rfl⟩)))
lemma in_nb (j : Fin m) : -R.β j ∈ inputCoef R A := by
  unfold inputCoef; simp only [Set.mem_union]
  exact Or.inl (Or.inl (Or.inr ⟨j, rfl⟩))
lemma in_A (i i' : Fin n) : -(LinearMap.toMatrix' A i i' / 16) ∈ inputCoef R A := by
  unfold inputCoef; simp only [Set.mem_union]
  exact Or.inl (Or.inr ⟨(i, i'), rfl⟩)
lemma in_n : 1 / (n : ℝ) ∈ inputCoef R A := by
  unfold inputCoef; simp only [Set.mem_union]
  exact Or.inr rfl

/-- All coefficients. -/
def coefSet : Set ℝ := fixedCoef L ∪ inputCoef R A

/-- A row with fixed right side and coefficients in `coefSet`. -/
def RowOK (r : SRow (LVar n H m)) : Prop := r.rhs ∈ fixedCoef L ∧ ∀ t ∈ r.terms, t.2 ∈ coefSet L R A

section OK
variable {L R A}
lemma cF {c : ℝ} (h : c ∈ fixedCoef L) : c ∈ coefSet L R A := Set.mem_union_left _ h
lemma cI {c : ℝ} (h : c ∈ inputCoef R A) : c ∈ coefSet L R A := Set.mem_union_right _ h
end OK

section Lit
variable {L}
lemma fl0 : (0 : ℝ) ∈ fixedCoef L := fx_lit (by simp)
lemma fl1 : (1 : ℝ) ∈ fixedCoef L := fx_lit (by simp)
lemma flm1 : (-1 : ℝ) ∈ fixedCoef L := fx_lit (by simp)
lemma flmhalf : (-(1 / 2) : ℝ) ∈ fixedCoef L := fx_lit (by simp)
lemma flm3 : (-3 : ℝ) ∈ fixedCoef L := fx_lit (by simp)
lemma flm4 : (-4 : ℝ) ∈ fixedCoef L := fx_lit (by simp)
lemma fldLow : dLow H ∈ fixedCoef L := fx_lit (by simp)
lemma fllawLow : -lawLow H ∈ fixedCoef L := fx_lit (by simp)
lemma flQuadLo : L.quad.lo ∈ fixedCoef L := fx_lit (by simp)
lemma flRestLo : L.rest.lo ∈ fixedCoef L := fx_lit (by simp)
end Lit

section TermLemmas
variable {V : Type*} {S : Set ℝ}
lemma tl_nil : ∀ t ∈ ([] : List (V × ℝ)), t.2 ∈ S := by simp
lemma tl_cons {v : V} {c : ℝ} {l : List (V × ℝ)} (hc : c ∈ S) (hl : ∀ t ∈ l, t.2 ∈ S) :
    ∀ t ∈ (v, c) :: l, t.2 ∈ S := by
  simp only [List.forall_mem_cons]; exact ⟨hc, hl⟩
lemma tl_append {l l' : List (V × ℝ)} (hl : ∀ t ∈ l, t.2 ∈ S) (hl' : ∀ t ∈ l', t.2 ∈ S) :
    ∀ t ∈ l ++ l', t.2 ∈ S := by
  simp only [List.forall_mem_append]; exact ⟨hl, hl'⟩
lemma tl_sumT {I : Type*} [Fintype I] {f : I → V × ℝ} (h : ∀ i, (f i).2 ∈ S) :
    ∀ t ∈ sumT f, t.2 ∈ S := (forall_mem_sumT f _).mpr h
lemma ite_mem_of {p : Prop} [Decidable p] {a b : ℝ} (ha : a ∈ S) (hb : b ∈ S) :
    (if p then a else b) ∈ S := by split_ifs <;> assumption
end TermLemmas

section OKRows
variable {L R A}
lemma ok_le {l : List (LVar n H m × ℝ)} {c : ℝ} (hc : c ∈ fixedCoef L)
    (hl : ∀ t ∈ l, t.2 ∈ coefSet L R A) : RowOK L R A (leRow l c) := ⟨hc, hl⟩
lemma ok_eq {l : List (LVar n H m × ℝ)} {c : ℝ} (hc : c ∈ fixedCoef L)
    (hl : ∀ t ∈ l, t.2 ∈ coefSet L R A) : RowOK L R A (eqRow l c) := ⟨hc, hl⟩
lemma ok_triv : RowOK L R A (trivRow : SRow (LVar n H m)) := ⟨fl0, tl_nil⟩
end OKRows

lemma ok_lawLowR (x) : RowOK L R A (lawLowR x) := ok_le fllawLow (tl_cons (cF flm1) tl_nil)
lemma ok_lawSumR (x) : RowOK L R A (lawSumR x) := ok_eq fl1 (tl_sumT fun _ => cF fl1)
lemma ok_reachR (x) : RowOK L R A (reachR x) :=
  ok_eq fl0 (tl_append (reachT_coef (cF fl1) (cF fl0) _ _ _ _) (tl_cons (cF flm1) tl_nil))
lemma ok_plusR (x) : RowOK L R A (plusR A x) :=
  ok_eq fl0 (tl_append (tl_append (tl_sumT fun _ => ite_mem_of (cF fl1) (cF fl0))
    (tl_cons (cF flmhalf) tl_nil)) (tl_sumT fun _ => cI (in_A R A _ _)))
lemma ok_memR (x) : RowOK L R A (memR R x) :=
  ok_le fl0 (tl_append (tl_sumT fun _ => cI (in_a R A _ _)) (tl_cons (cI (in_nb R A _)) tl_nil))
lemma ok_tloR (x) : RowOK L R A (tloR x) := ok_le fl0 (tl_cons (cF flm3) (tl_cons (cF flm1) tl_nil))
lemma ok_thiR (x) : RowOK L R A (thiR x) := ok_le fl0 (tl_cons (cF fl1) (tl_cons (cF flm3) tl_nil))
lemma ok_hboxR (x) : RowOK L R A (hboxR x) :=
  ok_le fl0 (tl_cons (cF fl1) (tl_cons (cF flm4) tl_nil))
lemma ok_mu0R (x) : RowOK L R A (mu0R x) := ok_le fl0 (tl_cons (cF flm1) tl_nil)
lemma ok_muR (x) : RowOK L R A (muR x) := ok_le fl0 (tl_cons (cF flm1) tl_nil)
lemma ok_dualTR (x) : RowOK L R A (dualTR R x) :=
  ok_eq fl0 (tl_cons (cI (in_n R A)) (tl_sumT fun _ => cI (in_na R A _ _)))
lemma ok_dualHR (x) : RowOK L R A (dualHR R x) :=
  ok_eq fl0 (tl_cons (cF fl1) (tl_cons (cF flm1) (tl_sumT fun _ => cI (in_nb R A _))))
lemma ok_dLowR (x) : RowOK L R A (dLowR x) := by
  unfold dLowR; split_ifs
  · exact ok_le fl0 (tl_append (reachT_coef (cF fldLow) (cF fl0) _ _ _ _) (tl_cons (cF flm1) tl_nil))
  · exact ok_triv
lemma ok_dOffR (x) : RowOK L R A (dOffR x) := by
  unfold dOffR; split_ifs
  · exact ok_eq fl0 (tl_cons (cF fl1) tl_nil)
  · exact ok_triv
lemma ok_dSumR (x) : RowOK L R A (dSumR x) :=
  ok_eq fl0 (tl_append (tl_sumT fun _ => chi_mem (cF fl0) (cF fl1) _ _)
    (reachT_coef (cF flm1) (cF fl0) _ _ _ _))
lemma ok_gpPlusR (x) : RowOK L R A (gpPlusR L x) :=
  ok_le fl0 (tl_cons (cF fl1) (tl_cons (cF (fx_p1 _)) (tl_cons (cF (fx_p1 _))
    (tl_cons (cF (fx_p2 _)) tl_nil))))
lemma ok_gpMinusR (x) : RowOK L R A (gpMinusR L x) :=
  ok_le fl0 (tl_cons (cF fl1) (tl_cons (cF (fx_m1 _)) (tl_cons (cF (fx_m1 _))
    (tl_cons (cF (fx_m2 _)) tl_nil))))
lemma ok_gpLowR (x) : RowOK L R A (gpLowR L x) :=
  ok_le fl0 (tl_cons (cF (fx_signLo _)) (tl_cons (cF flm1) tl_nil))
lemma ok_gqLeR (x) : RowOK L R A (gqLeR L x) :=
  ok_le fl0 (tl_cons (cF fl1) (tl_cons (cF (fx_qn1 _)) (tl_cons (cF (fx_q1 _))
    (tl_cons (cF (fx_q2 _)) tl_nil))))
lemma ok_gqGeR (x) : RowOK L R A (gqGeR L x) :=
  ok_le fl0 (tl_cons (cF flQuadLo) (tl_cons (cF flm1) tl_nil))
lemma ok_rrLeR (x) : RowOK L R A (rrLeR L x) := by
  unfold rrLeR; split_ifs
  · exact ok_le fl0 (tl_cons (cF fl1) (tl_cons (cF (fx_r1 _ _))
      (reachT_coef (cF (fx_r2 _)) (cF fl0) _ _ _ _)))
  · exact ok_triv
lemma ok_rrGeR (x) : RowOK L R A (rrGeR L x) := by
  unfold rrGeR; split_ifs
  · exact ok_le fl0 (tl_append (reachT_coef (cF flRestLo) (cF fl0) _ _ _ _)
      (tl_cons (cF flm1) tl_nil))
  · exact ok_triv
lemma ok_rrOffR (x) : RowOK L R A (rrOffR x) := by
  unfold rrOffR; split_ifs
  · exact ok_eq fl0 (tl_cons (cF fl1) tl_nil)
  · exact ok_triv

/-- **Every right side is fixed and every coefficient is fixed or an input coefficient.** -/
theorem liftRows_coef : ∀ r ∈ liftRows R A L, RowOK L R A r := by
  rw [forall_liftRows]
  exact ⟨ok_lawLowR L R A, ok_lawSumR L R A, ok_reachR L R A, ok_plusR L R A, ok_memR L R A,
    ok_tloR L R A, ok_thiR L R A, ok_hboxR L R A, ok_mu0R L R A, ok_muR L R A, ok_dualTR L R A,
    ok_dualHR L R A, ok_dLowR L R A, ok_dOffR L R A, ok_dSumR L R A, ok_gpPlusR L R A,
    ok_gpMinusR L R A, ok_gpLowR L R A, ok_gqLeR L R A, ok_gqGeR L R A, ok_rrLeR L R A,
    ok_rrGeR L R A, ok_rrOffR L R A⟩

/-! ### Bit size: the fixed coefficients are finitely many rationals -/

/-- **The fixed coefficients are finitely many.** -/
theorem fixedCoef_finite : (fixedCoef L).Finite := by
  unfold fixedCoef
  refine ((((((((((Set.toFinite _).union (Set.finite_range _)).union (Set.finite_range _)).union
    (Set.finite_range _)).union (Set.finite_range _)).union (Set.finite_range _)).union
    (Set.finite_range _)).union (Set.finite_range _)).union (Set.finite_range _)).union
    (Set.finite_range _))

lemma rat_lineEval (q : ℚ × ℚ) {u : ℝ} (hu : ∃ r : ℚ, (r : ℝ) = u) :
    ∃ r : ℚ, (r : ℝ) = lineEval q u := by
  obtain ⟨r, rfl⟩ := hu
  exact ⟨q.1 * r + q.2, by simp [lineEval]⟩

/-- The lower constant of a family on a rational interval is rational. -/
lemma Lines.lo_rat {f : ℝ → ℝ} {l r ε : ℝ} (F : Lines f l r ε) (hl : ∃ q : ℚ, (q : ℝ) = l)
    (hr : ∃ q : ℚ, (q : ℝ) = r) : ∃ q : ℚ, (q : ℝ) = F.lo := by
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_inf' (s := (univ : Finset (Fin F.N)))
    ⟨⟨0, F.pos⟩, mem_univ _⟩ fun j => Min.min (lineEval (F.A j) l) (lineEval (F.A j) r)
  obtain ⟨a, ha⟩ := rat_lineEval (F.A j) hl
  obtain ⟨b, hb⟩ := rat_lineEval (F.A j) hr
  refine ⟨Min.min a b - 1, ?_⟩
  unfold Lines.lo
  rw [hj, ← ha, ← hb]
  push_cast
  rfl

lemma rat_cardF (w : Signs H × Signs H) : ∃ q : ℚ, (q : ℝ) = cardF w :=
  ⟨∑ φ : Table H, if Agrees φ w.2 w.1 H then (1 : ℚ) else 0, by
    unfold cardF chi; push_cast
    exact Finset.sum_congr rfl fun φ _ => by split_ifs <;> simp⟩

lemma rat_pow_half (k : ℕ) : ∃ q : ℚ, (q : ℝ) = (2 : ℝ)⁻¹ ^ k := ⟨(2 : ℚ)⁻¹ ^ k, by push_cast; rfl⟩

/-- **The fixed coefficients are rational.** With `fixedCoef_finite` their bit size is bounded
by a constant of `L`, i.e. of `H` for `L = devLines H`. -/
theorem fixedCoef_rat : ∀ c ∈ fixedCoef L, ∃ q : ℚ, (q : ℝ) = c := by
  have h4 : ∃ q : ℚ, (q : ℝ) = (4 : ℝ) := ⟨4, by norm_num⟩
  have hm4 : ∃ q : ℚ, (q : ℝ) = (-4 : ℝ) := ⟨-4, by norm_num⟩
  have h12 : ∃ q : ℚ, (q : ℝ) = (12 : ℝ) := ⟨12, by norm_num⟩
  have hm12 : ∃ q : ℚ, (q : ℝ) = (-12 : ℝ) := ⟨-12, by norm_num⟩
  have hd : ∃ q : ℚ, (q : ℝ) = dLow H := rat_pow_half _
  have hT : ∃ q : ℚ, (q : ℝ) = (Fintype.card (Table H) : ℝ) + 1 :=
    ⟨Fintype.card (Table H) + 1, by push_cast; rfl⟩
  intro c hc
  simp only [fixedCoef, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
    Set.mem_range] at hc
  rcases hc with (((((((((hc | ⟨j, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩) |
    ⟨j, rfl⟩) | ⟨j, rfl⟩) | ⟨⟨j, w⟩, rfl⟩) | ⟨j, rfl⟩)
  · rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
    · exact ⟨-1, by simp⟩
    · exact ⟨-(1 / 2), by push_cast; rfl⟩
    · exact ⟨-3, by push_cast; rfl⟩
    · exact ⟨-4, by push_cast; rfl⟩
    · exact hd
    · obtain ⟨q, hq⟩ := rat_pow_half (2 * (2 ^ H - 1) + 1)
      exact ⟨-q, by push_cast; rw [hq]; rfl⟩
    · exact L.plus.lo_rat hm4 h4
    · exact L.minus.lo_rat hm4 h4
    · exact L.quad.lo_rat hm12 h12
    · exact L.rest.lo_rat hd hT
  all_goals first
    | exact ⟨-(L.plus.A j).1, by push_cast; rfl⟩
    | exact ⟨-(L.plus.A j).2, by push_cast; rfl⟩
    | exact ⟨-(L.minus.A j).1, by push_cast; rfl⟩
    | exact ⟨-(L.minus.A j).2, by push_cast; rfl⟩
    | exact ⟨(L.quad.A j).1, rfl⟩
    | exact ⟨-(L.quad.A j).1, by push_cast; rfl⟩
    | exact ⟨-(L.quad.A j).2, by push_cast; rfl⟩
    | exact ⟨-(L.rest.A j).2, by push_cast; rfl⟩
    | (obtain ⟨q, hq⟩ := rat_cardF w
       exact ⟨-((L.rest.A j).1 * q), by push_cast; rw [hq]⟩)

variable (R : Rows n m) (A : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))

/-- **Rational inputs give rational input coefficients**: entries of the rows (negated), of the
sign field (negated, over 16), and `1/n`. -/
theorem inputCoef_rat (hα : ∀ j i, ∃ q : ℚ, (q : ℝ) = R.α j i) (hβ : ∀ j, ∃ q : ℚ, (q : ℝ) = R.β j)
    (hM : ∀ i i', ∃ q : ℚ, (q : ℝ) = LinearMap.toMatrix' A i i') :
    ∀ c ∈ inputCoef R A, ∃ q : ℚ, (q : ℝ) = c := by
  intro c hc
  simp only [inputCoef, Set.mem_union, Set.mem_singleton_iff, Set.mem_range] at hc
  rcases hc with (((⟨⟨j, i⟩, rfl⟩ | ⟨⟨j, i⟩, rfl⟩) | ⟨j, rfl⟩) | ⟨⟨i, i'⟩, rfl⟩) | rfl
  · exact hα j i
  · obtain ⟨q, hq⟩ := hα j i; exact ⟨-q, by push_cast; rw [hq]⟩
  · obtain ⟨q, hq⟩ := hβ j; exact ⟨-q, by push_cast; rw [hq]⟩
  · obtain ⟨q, hq⟩ := hM i i'; exact ⟨-(q / 16), by push_cast; rw [hq]⟩
  · exact ⟨1 / n, by push_cast; rfl⟩

end Coef

end Lemmata.SparseEquilibria.Exchange
