module

public import Lemmata.PolyhedralPPAD.Assembly.Core
public import Lemmata.PolyhedralPPAD.Logical.Uniform

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Directions, the integer matrix and the gain identity

Manuscript: Section 8, "Rows of arity three and replicated ports": "Include a pinned variable
`p₀ = 1` and write every direction as `D_i = ∑_j c_ij p_j` … every `k_ij = 2K w_i |c_ij|` is an
integer", and `eq:gainlift`.

For a clip program `P` at array length `m = 𝔈.m`, `D r` is the direction of the primary
variable `r` as an affine form (`eq:clipdir`):

* state `x_i`, `y_i`: the outputs `0`, `1` of `P` at `i`; state `t`: the average of output `2`;
* free slot `(j, i)`: `L_j(i) − U_j(i)`;
* primary output `c̄_i` of the first (second) lookup: `x_i / 2` (`y_i / 2`), i.e. `2p − 1`;
* all other variables: `0`.

The weight `wt` is `m` at the scalar `t` and `1` elsewhere. `Rq r x` writes `2 wt_r D_r` on
the variables, with `2 wt_r` times the constant on the pin `gp`. `Kc` is `(|O| + |V| + 1)` times the least
common multiple of the denominators of `Rq`, and `kQ = Kc · Rq` is integral (`kX_cast`).

`gain_eq` (`eq:gainlift`): whenever `p gp = 1`, the bilinear gain `Λ_k(p, q)` equals
`2 Kc · lgain`, where `lgain a a' = ∑_r wt_r (a'_r − a_r) D_r(a)` is `m` times the logical
gain `eq:logical`. The three comparisons of `lem:logical` (`lgain_lk0`, `lgain_lk1`,
`lgain_free`, `lgain_state`) give

* lookup replaced by the lift of `v`: `lgain = (m/4) ⟨x, c_v − c̄⟩_m`;
* free block `j` replaced by `(clip L_j + 1)/2`: `lgain = (m/2) ⟨clip L_j − U_j, L_j − U_j⟩_m`;
* state replaced by `X'/4 + 1/2`: `lgain = (m/4) ⟪X' − X, D_state⟫`.

`n1_D_sum`: the coefficient mass `∑_r 2 wt_r ‖D_r‖₁` is at most `m · P.bnd` (`eq:C2`).
-/

open Finset Function

namespace Lemmata.PolyhedralPPAD.Asm

open Lookup Coding LG Logical Compiler
open _root_.Lemmata.PolyhedralPPAD.Field
open Lemmata.PolyhedralPPAD (ndot dot)

/-! ### The `ℓ₁` mass of a form -/

namespace LF

variable {X : Type} [Fintype X]

/-- The `ℓ₁` mass of the coefficients and the constant. -/
noncomputable def n1 (f : LF X) : ℝ := ∑ x, |(f.1 x : ℝ)| + |(f.2 : ℝ)|

lemma n1_nonneg (f : LF X) : 0 ≤ f.n1 :=
  add_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (abs_nonneg _)

lemma n1_add (f g : LF X) : (f + g).n1 ≤ f.n1 + g.n1 := by
  unfold n1
  simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Rat.cast_add]
  have h1 : ∑ x, |(f.1 x : ℝ) + g.1 x| ≤ ∑ x, |(f.1 x : ℝ)| + ∑ x, |(g.1 x : ℝ)| := by
    rw [← sum_add_distrib]; exact sum_le_sum fun x _ => abs_add_le _ _
  have h2 := abs_add_le (f.2 : ℝ) g.2
  linarith

lemma n1_smul (q : ℚ) (f : LF X) : (q • f).n1 = |(q : ℝ)| * f.n1 := by
  unfold n1
  simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, Rat.cast_mul, abs_mul,
    mul_add, mul_sum]

lemma n1_zero : (0 : LF X).n1 = 0 := by simp [n1]

lemma n1_sum {ι : Type} (s : Finset ι) (f : ι → LF X) :
    (∑ i ∈ s, f i).n1 ≤ ∑ i ∈ s, (f i).n1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [n1_zero]
  | insert j s hj ih =>
    rw [sum_insert hj, sum_insert hj]
    exact (n1_add _ _).trans (add_le_add le_rfl ih)

lemma n1_neg (f : LF X) : (-f).n1 = f.n1 := by
  unfold n1; simp

lemma n1_sub (f g : LF X) : (f - g).n1 ≤ f.n1 + g.n1 := by
  rw [sub_eq_add_neg]; exact (n1_add _ _).trans (by rw [n1_neg])

lemma n1_cst (k : ℚ) : (cst k : LF X).n1 = |(k : ℝ)| := by simp [n1, cst]

lemma n1_atom [DecidableEq X] (x : X) (c k : ℚ) : (atom x c k).n1 = |(c : ℝ)| + |(k : ℝ)| := by
  unfold n1 atom
  rw [sum_eq_single x (fun y _ hy => by simp [hy]) (by simp)]
  simp

end LF

/-- The mass of an affine map applied to forms of mass at most `6`. -/
lemma lin_n1 {X : Type} [Fintype X] {m N nSc : ℕ} (A : Aff m N nSc) (S : Fin N → Fin m → LF X)
    (T : Fin nSc → LF X) (hS : ∀ s i, (S s i).n1 ≤ 6) (hT : ∀ k, (T k).n1 ≤ 6) (i : Fin m) :
    (A.lin S T i).n1 ≤ 6 * (A.lipC + ∑ k, |(A.sc k : ℝ)|) + |(A.cst i : ℝ)| := by
  have hav : ∀ s, ((((m : ℚ))⁻¹ • ∑ i', S s i') : LF X).n1 ≤ 6 := by
    intro s
    rw [LF.n1_smul]
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm; simp
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have := LF.n1_sum univ (fun i' => S s i')
    have h2 : ∑ i' : Fin m, (S s i').n1 ≤ ∑ _i' : Fin m, (6 : ℝ) := sum_le_sum fun i' _ => hS s i'
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
    push_cast
    rw [abs_of_pos (inv_pos.2 hm'), inv_mul_le_iff₀ hm']
    linarith
  have e1 : (∑ s, A.pt s • S s i).n1 ≤ ∑ s, |(A.pt s : ℝ)| * 6 :=
    (LF.n1_sum _ _).trans (sum_le_sum fun s _ => by
      rw [LF.n1_smul]; exact mul_le_mul_of_nonneg_left (hS s i) (abs_nonneg _))
  have e2 : (∑ s, A.av s • (((m : ℚ))⁻¹ • ∑ i', S s i')).n1 ≤ ∑ s, |(A.av s : ℝ)| * 6 :=
    (LF.n1_sum _ _).trans (sum_le_sum fun s _ => by
      rw [LF.n1_smul]; exact mul_le_mul_of_nonneg_left (hav s) (abs_nonneg _))
  have e3 : (∑ k, A.sc k • T k).n1 ≤ ∑ k, |(A.sc k : ℝ)| * 6 :=
    (LF.n1_sum _ _).trans (sum_le_sum fun k _ => by
      rw [LF.n1_smul]; exact mul_le_mul_of_nonneg_left (hT k) (abs_nonneg _))
  have e4 := LF.n1_cst (X := X) (A.cst i)
  have hL : A.lipC = ∑ s, |(A.pt s : ℝ)| + ∑ s, |(A.av s : ℝ)| := by
    unfold Aff.lipC; exact sum_add_distrib
  have s1 : ∑ s, |(A.pt s : ℝ)| * 6 = 6 * ∑ s, |(A.pt s : ℝ)| := by rw [← sum_mul]; ring
  have s2 : ∑ s, |(A.av s : ℝ)| * 6 = 6 * ∑ s, |(A.av s : ℝ)| := by rw [← sum_mul]; ring
  have s3 : ∑ k, |(A.sc k : ℝ)| * 6 = 6 * ∑ k, |(A.sc k : ℝ)| := by rw [← sum_mul]; ring
  set f1 := ∑ s, A.pt s • S s i
  set f2 := ∑ s, A.av s • (((m : ℚ))⁻¹ • ∑ i', S s i')
  set f3 := ∑ k, A.sc k • T k
  have hsplit : A.lin S T i = f1 + f2 + f3 + LF.cst (A.cst i) := rfl
  rw [hsplit]
  have t1 := LF.n1_add (f1 + f2 + f3) (LF.cst (A.cst i))
  have t2 := LF.n1_add (f1 + f2) f3
  have t3 := LF.n1_add f1 f2
  rw [hL]
  linarith

/-- Summed over the array, the mass is at most `m` times the size weight. -/
lemma lin_n1_sum {X : Type} [Fintype X] {m N nSc : ℕ} (hm : 0 < m) (A : Aff m N nSc)
    (S : Fin N → Fin m → LF X) (T : Fin nSc → LF X) (hS : ∀ s i, (S s i).n1 ≤ 6)
    (hT : ∀ k, (T k).n1 ≤ 6) : ∑ i, (A.lin S T i).n1 ≤ m * A.nrm := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  refine (sum_le_sum fun i _ => lin_n1 A S T hS hT i).trans (le_of_eq ?_)
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold Aff.nrm
  field_simp

/-! ### Directions -/

variable {Γ : LocalGraph} (𝔈 : Enc Γ) (P : Prog 𝔈.m NIN NSC 3) {vs : Γ.Label}
  (H : Γ.Recip vs)

/-- All slots of the field program as forms. -/
noncomputable def Sl : Fin (NIN + P.nF) → Fin 𝔈.m → LF (XV 𝔈 P.nF) :=
  slotsF P (Su P.nF (cvs H) (cws H)) (SU 𝔈)

variable {𝔈} in
/-- The direction of a lookup variable: `2p − 1` of the state entry at a primary output. -/
noncomputable def lkD {nF : ℕ} (b : Bool) (y : 𝔈.LkV) : LF (XV 𝔈 nF) :=
  ∑ i, if y = Enc.vO (Sum.inl (0, i)) true then LF.atom (if b then yv i else xv i) 2 (-1) else 0

/-- The directions. -/
noncomputable def D : XV 𝔈 P.nF → LF (XV 𝔈 P.nF)
  | Sum.inl (Sum.inl i) => outLin P (Sl 𝔈 P H) (Ts 𝔈 P.nF) 0 i
  | Sum.inl (Sum.inr (Sum.inl i)) => outLin P (Sl 𝔈 P H) (Ts 𝔈 P.nF) 1 i
  | Sum.inl (Sum.inr (Sum.inr _)) =>
      ((𝔈.m : ℚ))⁻¹ • ∑ i, outLin P (Sl 𝔈 P H) (Ts 𝔈 P.nF) 2 i
  | Sum.inr (Sum.inl (j, i)) => Llin P (Sl 𝔈 P H) (Ts 𝔈 P.nF) j i - SU 𝔈 j i
  | Sum.inr (Sum.inr (Sum.inl y)) => lkD false y
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl y))) => lkD true y
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr _))) => 0

variable {𝔈} in
/-- The weights: `m` at the scalar `t`, `1` elsewhere. -/
noncomputable def wt {nF : ℕ} : XV 𝔈 nF → ℚ
  | Sum.inl (Sum.inr (Sum.inr _)) => 𝔈.m
  | _ => 1

variable {𝔈} in
lemma wt_ge {nF : ℕ} (r : XV 𝔈 nF) : (1 : ℝ) ≤ wt r := by
  rcases r with (i | i | _) | _
  · simp [wt]
  · simp [wt]
  · simp only [wt]; exact_mod_cast 𝔈.m_pos
  · simp [wt]

/-- `m` times the logical gain `eq:logical` of replacing `a` by `a'`. -/
noncomputable def lgain (a a' : XV 𝔈 P.nF → ℝ) : ℝ :=
  ∑ r, (wt r : ℝ) * (a' r - a r) * (D 𝔈 P H r).val a

/-! ### The integer matrix -/

/-- `2 wt_r D_r` on the variables, the constant on the pin. -/
noncomputable def Rq (r x : XV 𝔈 P.nF) : ℚ :=
  2 * wt r * ((D 𝔈 P H r).1 x + if x = gp then (D 𝔈 P H r).2 else 0)

/-- The row system of the equations. -/
noncomputable abbrev Sys : RowSys := (eqsT 𝔈 P.nF).toSys.sys

/-- The least common multiple of the denominators. -/
noncomputable def Lc : ℕ := univ.lcm fun rx : XV 𝔈 P.nF × XV 𝔈 P.nF => (Rq 𝔈 P H rx.1 rx.2).den

/-- The replication factor `K`. -/
noncomputable def Kc : ℕ :=
  (Fintype.card (Sys 𝔈 P).O + Fintype.card (Sys 𝔈 P).V + 1) * Lc 𝔈 P H

/-- The integer entries `K · Rq`. -/
noncomputable def kX (r x : XV 𝔈 P.nF) : ℤ :=
  ((Kc 𝔈 P H / (Rq 𝔈 P H r x).den : ℕ) : ℤ) * (Rq 𝔈 P H r x).num

/-- The matrix on all variables, zero on auxiliary ones. -/
noncomputable def kQ : (Sys 𝔈 P).V → (Sys 𝔈 P).V → ℤ
  | Sum.inl r, Sum.inl x => kX 𝔈 P H r x
  | _, _ => 0

lemma Lc_pos : 0 < Lc 𝔈 P H := by
  unfold Lc
  refine Nat.pos_of_ne_zero fun h => ?_
  rw [Finset.lcm_eq_zero_iff] at h
  obtain ⟨rx, -, h⟩ := h
  exact (Rq 𝔈 P H rx.1 rx.2).den_nz h

lemma den_dvd (r x : XV 𝔈 P.nF) : (Rq 𝔈 P H r x).den ∣ Kc 𝔈 P H :=
  (Finset.dvd_lcm (s := univ) (f := fun rx : XV 𝔈 P.nF × XV 𝔈 P.nF => (Rq 𝔈 P H rx.1 rx.2).den)
    (mem_univ (r, x))).trans (dvd_mul_left _ _)

lemma kX_cast_q (r x : XV 𝔈 P.nF) : ((kX 𝔈 P H r x : ℤ) : ℚ) = (Kc 𝔈 P H : ℚ) * Rq 𝔈 P H r x := by
  obtain ⟨t, ht⟩ := den_dvd 𝔈 P H r x
  have hd := (Rq 𝔈 P H r x).den_pos
  unfold kX
  rw [ht, Nat.mul_div_cancel_left t hd]
  push_cast
  rw [mul_comm ((Rq 𝔈 P H r x).den : ℚ) t, mul_assoc, Rat.den_mul_eq_num]

lemma kX_cast (r x : XV 𝔈 P.nF) : ((kX 𝔈 P H r x : ℤ) : ℝ) = (Kc 𝔈 P H : ℝ) * Rq 𝔈 P H r x := by
  have := congrArg (fun q : ℚ => (q : ℝ)) (kX_cast_q 𝔈 P H r x)
  push_cast at this; exact this

lemma Rq_sum (r : XV 𝔈 P.nF) (a : XV 𝔈 P.nF → ℝ) (ha : a gp = 1) :
    ∑ x, (Rq 𝔈 P H r x : ℝ) * a x = 2 * wt r * (D 𝔈 P H r).val a := by
  have e : ∀ x, (Rq 𝔈 P H r x : ℝ) = 2 * wt r * ((D 𝔈 P H r).1 x : ℝ) +
      if x = gp then 2 * wt r * ((D 𝔈 P H r).2 : ℝ) else 0 := by
    intro x; unfold Rq; split_ifs <;> push_cast <;> ring
  simp only [e, add_mul, sum_add_distrib, ite_mul, zero_mul, sum_ite_eq', mem_univ, if_true, ha,
    mul_one]
  unfold LF.val
  rw [mul_add, mul_sum]
  congr 1
  exact sum_congr rfl fun x _ => by ring

/-- **The gain identity** (`eq:gainlift`). -/
theorem gain_eq (p q : (Sys 𝔈 P).V → ℝ) (hp : p (Sum.inl gp) = 1) :
    bilinGain (kQ 𝔈 P H) p q = 2 * Kc 𝔈 P H * lgain 𝔈 P H (p ∘ Sum.inl) (q ∘ Sum.inl) := by
  unfold bilinGain
  rw [Fintype.sum_sum_type]
  simp only [kQ, Int.cast_zero, zero_mul, sum_const_zero, add_zero]
  unfold lgain
  rw [mul_sum]
  refine sum_congr rfl fun r _ => ?_
  rw [Fintype.sum_sum_type]
  simp only [Int.cast_zero, zero_mul, sum_const_zero, add_zero, kX_cast]
  have h := Rq_sum 𝔈 P H r (p ∘ Sum.inl) hp
  simp only [Function.comp] at h ⊢
  have : ∑ x, (Kc 𝔈 P H : ℝ) * (Rq 𝔈 P H r x : ℝ) * (q (Sum.inl r) - p (Sum.inl r)) *
      p (Sum.inl x) = (Kc 𝔈 P H : ℝ) * (q (Sum.inl r) - p (Sum.inl r)) *
        ∑ x, (Rq 𝔈 P H r x : ℝ) * p (Sum.inl x) := by
    rw [mul_sum]; exact sum_congr rfl fun x _ => by ring
  rw [this, h]; ring

/-! ### Assignments assembled from blocks -/

variable {𝔈} in
/-- An assignment assembled from its blocks: state, free slots, the two lookups, the pin. -/
def blk {nF : ℕ} (s : Fin 𝔈.m ⊕ Fin 𝔈.m ⊕ Unit → ℝ) (u : Fin nF × Fin 𝔈.m → ℝ)
    (l0 l1 : 𝔈.LkV → ℝ) (g : ℝ) : XV 𝔈 nF → ℝ :=
  Sum.elim s (Sum.elim u (Sum.elim l0 (Sum.elim l1 fun _ => g)))

variable {𝔈}

/-- The blocks of an assignment. -/
def sP {nF : ℕ} (a : XV 𝔈 nF → ℝ) : Fin 𝔈.m ⊕ Fin 𝔈.m ⊕ Unit → ℝ := fun z => a (Sum.inl z)
def uP {nF : ℕ} (a : XV 𝔈 nF → ℝ) : Fin nF × Fin 𝔈.m → ℝ := fun z => a (Sum.inr (Sum.inl z))
noncomputable def lP {nF : ℕ} (b : Bool) (a : XV 𝔈 nF → ℝ) : 𝔈.LkV → ℝ := a ∘ lk 𝔈 nF b

lemma lk_false {nF : ℕ} (y : 𝔈.LkV) : lk 𝔈 nF false y = Sum.inr (Sum.inr (Sum.inl y)) := by
  simp only [lk, Bool.false_eq_true, if_false]; rfl
lemma lk_true {nF : ℕ} (y : 𝔈.LkV) : lk 𝔈 nF true y = Sum.inr (Sum.inr (Sum.inr (Sum.inl y))) := by
  simp only [lk, if_true]; rfl

lemma blk_eta {nF : ℕ} (a : XV 𝔈 nF → ℝ) :
    blk (sP a) (uP a) (lP false a) (lP true a) (a gp) = a := by
  funext r
  rcases r with z | z | y | y | ⟨⟩
  · rfl
  · rfl
  · simp [blk, lP, lk_false]
  · simp [blk, lP, lk_true]
  · rfl

lemma lP_blk {nF : ℕ} (s : Fin 𝔈.m ⊕ Fin 𝔈.m ⊕ Unit → ℝ) (u : Fin nF × Fin 𝔈.m → ℝ)
    (l0 l1 : 𝔈.LkV → ℝ) (g : ℝ) :
    lP false (blk s u l0 l1 g) = l0 ∧ lP true (blk s u l0 l1 g) = l1 := by
  constructor <;> funext y <;> simp [lP, blk, lk_false, lk_true]

lemma blk_gp {nF : ℕ} (s : Fin 𝔈.m ⊕ Fin 𝔈.m ⊕ Unit → ℝ) (u : Fin nF × Fin 𝔈.m → ℝ)
    (l0 l1 : 𝔈.LkV → ℝ) (g : ℝ) : blk s u l0 l1 g gp = g := rfl

lemma lkD_val {nF : ℕ} (b : Bool) (y : 𝔈.LkV) (a : XV 𝔈 nF → ℝ) :
    (lkD b y).val a = ∑ i, if y = Enc.vO (Sum.inl (0, i)) true then
      2 * a (if b then yv i else xv i) - 1 else 0 := by
  unfold lkD
  rw [LF.val_sum]
  refine sum_congr rfl fun i _ => ?_
  by_cases hy : y = Enc.vO (Sum.inl (0, i)) true
  · rw [if_pos hy, if_pos hy, LF.val_atom]; push_cast; ring
  · rw [if_neg hy, if_neg hy]; exact LF.val_zero a

lemma lk_sum {nF : ℕ} (b : Bool) (f : 𝔈.LkV → ℝ) (a : XV 𝔈 nF → ℝ) :
    ∑ y, f y * (lkD b y).val a =
      ∑ i, f (Enc.vO (Sum.inl (0, i)) true) * (2 * a (if b then yv i else xv i) - 1) := by
  simp only [lkD_val, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp [mul_ite]

variable (𝔈)

/-- The gain splits over the blocks (the pin has direction zero). -/
lemma lgain_blk (a : XV 𝔈 P.nF → ℝ) (s : Fin 𝔈.m ⊕ Fin 𝔈.m ⊕ Unit → ℝ)
    (u : Fin P.nF × Fin 𝔈.m → ℝ) (l0 l1 : 𝔈.LkV → ℝ) (g : ℝ) :
    lgain 𝔈 P H a (blk s u l0 l1 g) =
      (∑ z, (wt (Sum.inl z : XV 𝔈 P.nF) : ℝ) * (s z - a (Sum.inl z)) *
          (D 𝔈 P H (Sum.inl z)).val a) +
        (∑ z, (u z - a (Sum.inr (Sum.inl z))) * (D 𝔈 P H (Sum.inr (Sum.inl z))).val a) +
        (∑ y, (l0 y - a (lk 𝔈 P.nF false y)) * (lkD false y).val a) +
        (∑ y, (l1 y - a (lk 𝔈 P.nF true y)) * (lkD true y).val a) := by
  unfold lgain
  simp only [Fintype.sum_sum_type, blk, Sum.elim_inl, Sum.elim_inr, D, wt, Rat.cast_one,
    one_mul, LF.val_zero, mul_zero, sum_const_zero, add_zero, lk_false, lk_true,
    Fintype.univ_unit, sum_singleton]
  ring

/-! ### The three comparisons -/

section Comparisons

variable {a : XV 𝔈 P.nF → ℝ} (h1 : 𝔈.eqs.Holds (a ∘ lk 𝔈 P.nF false))
  (h2 : 𝔈.eqs.Holds (a ∘ lk 𝔈 P.nF true))

lemma ndot_eq (f g : Fin 𝔈.m → ℝ) : ∑ i, f i * g i = 𝔈.m * ndot f g := by
  have hm : (𝔈.m : ℝ) ≠ 0 := by exact_mod_cast 𝔈.m_pos.ne'
  unfold ndot dot; rw [Fintype.card_fin]; field_simp

include h1 in
/-- **Lookup comparison** (first lookup replaced by the lift of `v`). -/
theorem lgain_lk0 (v : Γ.Label) :
    lgain 𝔈 P H a (blk (sP a) (uP a) (fun y => EqSys.ind (𝔈.liftB v y)) (lP true a) (a gp)) =
      𝔈.m / 4 * ndot (Xst a).x (𝔈.sgn (Enc.bitsOf v) - (Ob a false).cb) := by
  rw [lgain_blk]
  simp only [sP, uP, lP, Function.comp, sub_self, mul_zero, zero_mul, sum_const_zero, zero_add,
    add_zero]
  rw [lk_sum]
  simp only [Bool.false_eq_true, if_false]
  have e : ∀ i, (EqSys.ind (𝔈.liftB v (Enc.vO (Sum.inl (0, i)) true)) -
      a (lk 𝔈 P.nF false (Enc.vO (Sum.inl (0, i)) true))) * (2 * a (xv i) - 1) =
      1 / 4 * ((Xst a).x i * (𝔈.sgn (Enc.bitsOf v) - (Ob a false).cb) i) := by
    intro i
    have hc := Enc.lift_cb (𝔈 := 𝔈) v i
    have ho := Enc.out_cb h1 i
    simp only [Function.comp] at ho
    simp only [Xst, mk_x, Pi.sub_apply, Ob, Pb]
    rw [ho, ← hc]; ring
  rw [sum_congr rfl fun i _ => e i, ← mul_sum, ndot_eq]; ring

include h2 in
/-- **Lookup comparison** (second lookup replaced by the lift of `v`). -/
theorem lgain_lk1 (v : Γ.Label) :
    lgain 𝔈 P H a (blk (sP a) (uP a) (lP false a) (fun y => EqSys.ind (𝔈.liftB v y)) (a gp)) =
      𝔈.m / 4 * ndot (Xst a).y (𝔈.sgn (Enc.bitsOf v) - (Ob a true).cb) := by
  rw [lgain_blk]
  simp only [sP, uP, lP, Function.comp, sub_self, mul_zero, zero_mul, sum_const_zero, zero_add,
    add_zero]
  rw [lk_sum]
  simp only [if_true]
  have e : ∀ i, (EqSys.ind (𝔈.liftB v (Enc.vO (Sum.inl (0, i)) true)) -
      a (lk 𝔈 P.nF true (Enc.vO (Sum.inl (0, i)) true))) * (2 * a (yv i) - 1) =
      1 / 4 * ((Xst a).y i * (𝔈.sgn (Enc.bitsOf v) - (Ob a true).cb) i) := by
    intro i
    have hc := Enc.lift_cb (𝔈 := 𝔈) v i
    have ho := Enc.out_cb h2 i
    simp only [Function.comp] at ho
    simp only [Xst, mk_y, Pi.sub_apply, Ob, Pb]
    rw [ho, ← hc]; ring
  rw [sum_congr rfl fun i _ => e i, ← mul_sum, ndot_eq]; ring

/-- The input of free slot `j` at the logical point of `a`. -/
noncomputable def Lj (a : XV 𝔈 P.nF → ℝ) (j : Fin P.nF) : Fin 𝔈.m → ℝ :=
  P.L (inU (𝔈.toCode H) (Ob a false) (Ob a true) (Xst a)) (inS (Ob a false) (Ob a true) (Xst a))
    (Uv a) j

include h1 h2 in
lemma Llin_eval (j : Fin P.nF) (i : Fin 𝔈.m) :
    (Llin P (Sl 𝔈 P H) (Ts 𝔈 P.nF) j i).val a = Lj 𝔈 P H a j i := by
  unfold Sl Lj
  rw [Llin_val, inU_val H h1 h2, inS_val h1 h2, SU_val]

include h1 h2 in
lemma outLin_eval (k : Fin 3) (i : Fin 𝔈.m) :
    (outLin P (Sl 𝔈 P H) (Ts 𝔈 P.nF) k i).val a =
      P.output (inU (𝔈.toCode H) (Ob a false) (Ob a true) (Xst a))
        (inS (Ob a false) (Ob a true) (Xst a)) (Uv a) k i := by
  unfold Sl
  rw [outLin_val, inU_val H h1 h2, inS_val h1 h2, SU_val]

include h1 h2 in
/-- **Free-block comparison** (free block `j` replaced by `(clip L_j + 1)/2`). -/
theorem lgain_free (j : Fin P.nF) :
    lgain 𝔈 P H a (blk (sP a)
        (fun z => if z.1 = j then (clip (Lj 𝔈 P H a j z.2) + 1) / 2 else a (uv z.1 z.2))
        (lP false a) (lP true a) (a gp)) =
      𝔈.m / 2 * ndot ((fun i => clip (Lj 𝔈 P H a j i)) - Uv a j) (Lj 𝔈 P H a j - Uv a j) := by
  rw [lgain_blk]
  simp only [sP, lP, Function.comp, sub_self, mul_zero, zero_mul, sum_const_zero, zero_add,
    add_zero]
  rw [Fintype.sum_prod_type, sum_eq_single j]
  · have e : ∀ i, ((if j = j then (clip (Lj 𝔈 P H a j i) + 1) / 2 else a (uv j i)) -
        a (Sum.inr (Sum.inl (j, i)))) * (D 𝔈 P H (Sum.inr (Sum.inl (j, i)))).val a =
        1 / 2 * (((fun i => clip (Lj 𝔈 P H a j i)) - Uv a j) i * (Lj 𝔈 P H a j - Uv a j) i) := by
      intro i
      simp only [if_true, D, LF.val_sub, Llin_eval 𝔈 P H h1 h2, Pi.sub_apply]
      have hU : (SU 𝔈 j i : LF (XV 𝔈 P.nF)).val a = Uv a j i := congrFun (congrFun (SU_val a) j) i
      rw [hU]
      simp only [Uv, uv]; ring
    rw [sum_congr rfl fun i _ => e i, ← mul_sum, ndot_eq]; ring
  · intro j' _ hj'
    refine sum_eq_zero fun i _ => ?_
    simp [hj', uv]
  · simp

include h1 h2 in
/-- **State comparison** (state replaced by `X'/4 + 1/2`). -/
theorem lgain_state (X' : St 𝔈.m) :
    lgain 𝔈 P H a (blk (Sum.elim (fun i => X'.x i / 4 + 1 / 2)
        (Sum.elim (fun i => X'.y i / 4 + 1 / 2) fun _ => X'.t / 4 + 1 / 2))
        (uP a) (lP false a) (lP true a) (a gp)) =
      𝔈.m / 4 * inner ℝ (X' - Xst a)
        (stateDir P (inU (𝔈.toCode H) (Ob a false) (Ob a true) (Xst a))
          (inS (Ob a false) (Ob a true) (Xst a)) (Uv a)) := by
  rw [lgain_blk]
  simp only [uP, lP, Function.comp, sub_self, mul_zero, zero_mul, sum_const_zero, add_zero]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, D, wt, Rat.cast_one, one_mul, Fintype.univ_unit,
    sum_singleton, outLin_eval 𝔈 P H h1 h2, LF.val_smul, LF.val_sum]
  rw [inner_def]
  simp only [sub_x, sub_y, sub_t, stateDir, mk_x, mk_y, mk_t]
  generalize P.output (inU (𝔈.toCode H) (Ob a false) (Ob a true) (Xst a))
    (inS (Ob a false) (Ob a true) (Xst a)) (Uv a) = O
  simp only [Xst, mk_x, mk_y, mk_t]
  have hm : (𝔈.m : ℝ) ≠ 0 := by exact_mod_cast 𝔈.m_pos.ne'
  have ex : ∀ i, (X'.x i / 4 + 1 / 2 - a (Sum.inl (Sum.inl i))) * O 0 i =
      1 / 4 * ((X'.x - fun i => 4 * a (xv i) - 2) i * O 0 i) := by
    intro i; simp only [Pi.sub_apply, xv]; ring
  have ey : ∀ i, (X'.y i / 4 + 1 / 2 - a (Sum.inl (Sum.inr (Sum.inl i)))) * O 1 i =
      1 / 4 * ((X'.y - fun i => 4 * a (yv i) - 2) i * O 1 i) := by
    intro i; simp only [Pi.sub_apply, yv]; ring
  rw [sum_congr rfl fun i _ => ex i, sum_congr rfl fun i _ => ey i, ← mul_sum, ← mul_sum,
    ndot_eq, ndot_eq]
  unfold Logical.avg
  simp only [tv]
  push_cast
  field_simp
  ring

end Comparisons

end Lemmata.PolyhedralPPAD.Asm
