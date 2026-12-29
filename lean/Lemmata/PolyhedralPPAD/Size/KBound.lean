module

public import Lemmata.PolyhedralPPAD.Size.ProgDen
public import Lemmata.PolyhedralPPAD.Assembly.Main

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The replication factor `K` is polynomial

Manuscript: Section 8, "every `k_ij = 2Kw_i|c_ij|`
is an integer" with `K` polynomial.

If every coefficient of the clip program `P` lies in `(1/d)ℤ` (`Prog.DenDvd P d`), then every
entry `Rq r x = 2 w_r c_rx` lies in `(1/(d·m))ℤ` (`Rq_QD`). The slot and scalar forms have
integer coefficients (`Sl_QD`, `Ts_QD`); `Aff.lin` adds the factor `d` from the program and
`m` from averages (`lin_QD`); the scalar direction `t` has an extra `1/m`, which the weight
`w_t = m` cancels.

Hence `Lc ∣ d·m` (`Lc_dvd`) and `Kc ≤ (|O| + |V| + 1)·d·m` (`Kc_le`). For the field program,
`d = dA = progDen logN (fieldOut σ τ h)` is one absolute natural number (`progA_den`), so
`K(E) ≤ (|O| + |V| + 1)·dA·m(E)` (`KE_le`).
-/

open Finset

namespace Lemmata.PolyhedralPPAD.Asm

open Lookup Coding LG Logical Compiler
open _root_.Lemmata.PolyhedralPPAD.Field

/-- All coefficients and the constant of a form are in `(1/d)ℤ`. -/
def LF.QDf {X : Type} (d : ℕ) (f : LF X) : Prop := (∀ x, QD d (f.1 x)) ∧ QD d f.2

namespace LF

variable {X : Type} [Fintype X]

lemma QDf.dvd {d d' : ℕ} {f : LF X} (h : f.QDf d) (hd : d ∣ d') : f.QDf d' :=
  ⟨fun x => (h.1 x).dvd hd, h.2.dvd hd⟩

lemma QDf.add {d : ℕ} {f g : LF X} (hf : f.QDf d) (hg : g.QDf d) : (f + g).QDf d :=
  ⟨fun x => (hf.1 x).add (hg.1 x), hf.2.add hg.2⟩

lemma QDf.sub {d : ℕ} {f g : LF X} (hf : f.QDf d) (hg : g.QDf d) : (f - g).QDf d :=
  ⟨fun x => (hf.1 x).sub (hg.1 x), hf.2.sub hg.2⟩

lemma QDf.smul {d d' : ℕ} {q : ℚ} {f : LF X} (hq : QD d' q) (hf : f.QDf d) :
    (q • f).QDf (d' * d) :=
  ⟨fun x => hq.mul (hf.1 x), hq.mul hf.2⟩

lemma QDf.inv {d k : ℕ} {f : LF X} (hf : f.QDf d) (hk : 0 < k) :
    (((k : ℚ))⁻¹ • f).QDf (d * k) :=
  ⟨fun x => (hf.1 x).natInv hk, hf.2.natInv hk⟩

lemma QDf_zero (d : ℕ) : (0 : LF X).QDf d := ⟨fun _ => QD.zero d, QD.zero d⟩

lemma QDf_sum {ι : Type*} (s : Finset ι) {d : ℕ} {f : ι → LF X} (h : ∀ i ∈ s, (f i).QDf d) :
    (∑ i ∈ s, f i).QDf d := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using QDf_zero d
  | insert j s hj ih =>
    rw [sum_insert hj]
    exact (h j (mem_insert_self _ _)).add (ih fun i hi => h i (mem_insert_of_mem hi))

lemma QDf_cst (d : ℕ) {k : ℚ} (hk : QD d k) : (cst k : LF X).QDf d :=
  ⟨fun _ => QD.zero d, hk⟩

lemma QDf_atom [DecidableEq X] {d : ℕ} (x : X) {c k : ℚ} (hc : QD d c) (hk : QD d k) :
    (atom x c k : LF X).QDf d := by
  refine ⟨fun y => ?_, hk⟩
  simp only [atom]
  split_ifs
  · exact hc
  · exact QD.zero d

end LF

/-- `Aff.lin` of integer slots and scalars has coefficients in `(1/(d·m))ℤ`. -/
lemma lin_QD {X : Type} [Fintype X] {m N nSc d : ℕ} (hm : 0 < m) (A : Aff m N nSc)
    (hA : A.DenDvd d) (S : Fin N → Fin m → LF X) (T : Fin nSc → LF X)
    (hS : ∀ s i, (S s i).QDf 1) (hT : ∀ k, (T k).QDf 1) (i : Fin m) :
    (A.lin S T i).QDf (d * m) := by
  unfold Aff.lin
  have h1 : (∑ s, A.pt s • S s i).QDf (d * m) :=
    LF.QDf_sum _ fun s _ => ((hS s i).smul (hA.1 s).1).dvd (by simp)
  have h2 : (∑ s, A.av s • (((m : ℚ))⁻¹ • ∑ i', S s i')).QDf (d * m) :=
    LF.QDf_sum _ fun s _ => by
      have := ((LF.QDf_sum univ fun i' _ => hS s i').inv hm).smul (hA.1 s).2
      simpa using this
  have h3 : (∑ k, A.sc k • T k).QDf (d * m) :=
    LF.QDf_sum _ fun k _ => ((hT k).smul (hA.2.1 k)).dvd (by simp)
  have h4 : (LF.cst (A.cst i) : LF X).QDf (d * m) :=
    LF.QDf_cst _ ((hA.2.2 i).dvd (dvd_mul_right _ _))
  exact ((h1.add h2).add h3).add h4

variable {Γ : LocalGraph} (𝔈 : Enc Γ) (P : Prog 𝔈.m NIN NSC 3) {vs : Γ.Label}
  (H : Γ.Recip vs)

lemma sq_int (c : ℝ) : ∃ z : ℤ, sq c = z := by
  unfold sq; split_ifs
  · exact ⟨1, by simp⟩
  · exact ⟨-1, by simp⟩

lemma QD_lit (d : ℕ) (z : ℤ) {q : ℚ} (h : (z : ℚ) = q) : QD d q := h ▸ QD.int d z

lemma Su_QD (s : Fin NIN) (i : Fin 𝔈.m) : (Su P.nF (cvs H) (cws H) s i).QDf 1 := by
  obtain ⟨z1, hz1⟩ := sq_int (cvs H i)
  obtain ⟨z2, hz2⟩ := sq_int (cws H i)
  have h4 := QD_lit 1 4 (q := 4) (by norm_num)
  have h2 := QD_lit 1 2 (q := 2) (by norm_num)
  have hm2 := QD_lit 1 (-2) (q := -2) (by norm_num)
  have hm1 := QD_lit 1 (-1) (q := -1) (by norm_num)
  fin_cases s <;> simp only [Su, oF, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val, Fin.zero_eta,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  all_goals first
    | exact LF.QDf_atom _ h4 hm2
    | exact LF.QDf_atom _ h2 hm1
    | (change (LF.cst (sq (cvs H i)) : LF (XV 𝔈 P.nF)).QDf 1
       rw [hz1]; exact LF.QDf_cst 1 (QD.int 1 z1))
    | (change (LF.cst (sq (cws H i)) : LF (XV 𝔈 P.nF)).QDf 1
       rw [hz2]; exact LF.QDf_cst 1 (QD.int 1 z2))

lemma Ts_QD (k : Fin NSC) : (Ts 𝔈 P.nF k).QDf 1 := by
  have h4 := QD_lit 1 4 (q := 4) (by norm_num)
  have hm2 := QD_lit 1 (-2) (q := -2) (by norm_num)
  have h1 := QD_lit 1 1 (q := 1) (by norm_num)
  have h0 := QD_lit 1 0 (q := 0) (by norm_num)
  fin_cases k <;> simp only [Ts, fF, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val, Fin.zero_eta,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  all_goals first
    | exact LF.QDf_atom _ h4 hm2
    | exact LF.QDf_atom _ h1 h0

lemma SU_QD (j : Fin P.nF) (i : Fin 𝔈.m) : (SU 𝔈 j i : LF (XV 𝔈 P.nF)).QDf 1 :=
  LF.QDf_atom _ (QD_lit 1 2 (by norm_num)) (QD_lit 1 (-1) (by norm_num))

lemma Sl_QD (s : Fin (NIN + P.nF)) (i : Fin 𝔈.m) : (Sl 𝔈 P H s i).QDf 1 := by
  unfold Sl slotsF
  refine Fin.addCases (fun s => ?_) (fun s => ?_) s
  · rw [Fin.append_left]; exact Su_QD 𝔈 P H s i
  · rw [Fin.append_right]; exact SU_QD 𝔈 P s i

lemma lkD_QD {nF : ℕ} (b : Bool) (y : 𝔈.LkV) (d : ℕ) : (lkD b y : LF (XV 𝔈 nF)).QDf d := by
  unfold lkD
  refine LF.QDf_sum _ fun i _ => ?_
  by_cases h : y = Enc.vO (Sum.inl (0, i)) true
  · rw [if_pos h]; exact LF.QDf_atom _ (QD_lit d 2 (by norm_num)) (QD_lit d (-1) (by norm_num))
  · rw [if_neg h]; exact LF.QDf_zero d

variable {d : ℕ} (hP : P.DenDvd d)
include hP

/-- The directions, except the scalar one, have coefficients in `(1/(d·m))ℤ`; the scalar
direction in `(1/(d·m·m))ℤ`. -/
lemma D_QD (r : XV 𝔈 P.nF) :
    (D 𝔈 P H r).QDf (d * 𝔈.m * if r = tv then 𝔈.m else 1) := by
  have hm := 𝔈.m_pos
  have hout : ∀ k i, (outLin P (Sl 𝔈 P H) (Ts 𝔈 P.nF) k i).QDf (d * 𝔈.m) := fun k i =>
    lin_QD hm _ (hP.2 k) _ _ (Sl_QD 𝔈 P H) (Ts_QD 𝔈 P) i
  rcases r with ((i | i | u) | (⟨j, i⟩ | y | y | u))
  · simpa [tv, D] using hout 0 i
  · simpa [tv, D] using hout 1 i
  · simp only [tv, ite_true, D]
    exact (LF.QDf_sum univ fun i _ => hout 2 i).inv hm
  · have hL : (Llin P (Sl 𝔈 P H) (Ts 𝔈 P.nF) j i).QDf (d * 𝔈.m) :=
      lin_QD hm _ (hP.1 j) _ _ (fun s i => Sl_QD 𝔈 P H _ i) (Ts_QD 𝔈 P) i
    simpa [tv, D] using hL.sub ((SU_QD 𝔈 P j i).dvd (one_dvd _))
  · simpa [tv, D] using lkD_QD 𝔈 false y (d * 𝔈.m)
  · simpa [tv, D] using lkD_QD 𝔈 true y (d * 𝔈.m)
  · simpa [tv, D] using LF.QDf_zero (X := XV 𝔈 P.nF) (d * 𝔈.m)

/-- **Every entry `Rq r x` lies in `(1/(d·m))ℤ`.** -/
theorem Rq_QD (r x : XV 𝔈 P.nF) : QD (d * 𝔈.m) (Rq 𝔈 P H r x) := by
  have hD := D_QD 𝔈 P H hP r
  have hin : QD (d * 𝔈.m * if r = tv then 𝔈.m else 1)
      ((D 𝔈 P H r).1 x + if x = gp then (D 𝔈 P H r).2 else 0) := by
    refine (hD.1 x).add ?_
    by_cases hx : x = gp
    · rw [if_pos hx]; exact hD.2
    · rw [if_neg hx]; exact QD.zero _
  unfold Rq
  have h2 : ((2 : ℚ) * wt r) * ((D 𝔈 P H r).1 x + if x = gp then (D 𝔈 P H r).2 else 0) =
      (2 : ℤ) * ((if r = tv then (𝔈.m : ℚ) else 1) *
        ((D 𝔈 P H r).1 x + if x = gp then (D 𝔈 P H r).2 else 0)) := by
    rcases r with ((i | i | u) | (⟨j, i⟩ | y | y | u)) <;> simp [wt, tv] <;> ring
  rw [h2]
  refine QD.mul_int ?_ 2
  by_cases hr : r = tv
  · simp only [hr, if_true] at hin ⊢
    exact hin.natMul
  · simp only [hr, if_false, mul_one] at hin ⊢
    simpa using hin

/-- **`Lc` divides `d · m`.** -/
theorem Lc_dvd : Lc 𝔈 P H ∣ d * 𝔈.m := by
  rcases Nat.eq_zero_or_pos d with h0 | h0
  · simp [h0]
  have hd : 0 < d * 𝔈.m := Nat.mul_pos h0 𝔈.m_pos
  unfold Lc
  exact Finset.lcm_dvd fun rx _ => (Rq_QD 𝔈 P H hP rx.1 rx.2).den_dvd hd

/-- **`K ≤ (|O| + |V| + 1) · d · m`.** -/
theorem Kc_le (hd : 0 < d) : Kc 𝔈 P H ≤
    (Fintype.card (Sys 𝔈 P).O + Fintype.card (Sys 𝔈 P).V + 1) * (d * 𝔈.m) := by
  unfold Kc
  exact Nat.mul_le_mul_left _ (Nat.le_of_dvd (Nat.mul_pos hd 𝔈.m_pos) (Lc_dvd 𝔈 P H hP))

omit hP

/-- **The absolute common denominator of the field program.** -/
noncomputable def dA : ℕ := progDen (nIn := NIN) logN (fieldOut (sgOf 6) (tauOf 6) (hOf 6))

lemma dA_pos : 0 < dA := progDen_pos _ _

theorem progA_den {m : ℕ} (hm : 0 < m) : (progA m).DenDvd dA :=
  prog3_den (m := m) logN (fieldOut (sgOf 6) (tauOf 6) (hOf 6)) hm

end Lemmata.PolyhedralPPAD.Asm

namespace Lemmata.PolyhedralPPAD.Asm

open Lookup Compiler LG

variable (E : EndOfLine)

/-- **The replication factor of `E` is at most `(|O| + |V| + 1) · dA · m`**, with `dA` an
absolute natural number. -/
theorem KE_le : Kc (encE E) (progA (encE E).m) (recip E) ≤
    (Fintype.card (Sys (encE E) (progA (encE E).m)).O +
      Fintype.card (Sys (encE E) (progA (encE E).m)).V + 1) * (dA * (encE E).m) :=
  Kc_le _ _ _ (progA_den (encE E).m_pos) dA_pos

end Lemmata.PolyhedralPPAD.Asm
