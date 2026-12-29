module

public import Lemmata.PolyhedralPPAD.Logical.Compile

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Programs with several outputs, and the error of a near-exact assignment

Manuscript: Section 8, proof of `lem:logical` (the induction over the clips).

`compile3 N e` compiles three calculations one after another into a single instruction list
with three output forms, and `prog3 N e` is the corresponding clip program.
`compile3_correct`: at the exact slot values the outputs are the resolution-`N`
semantics. `compile3_shape`: the shapes, hence the depth and all Lipschitz constants, do not
depend on `m`.

`prog3_err` is the quantitative core of `lem:logical`. If free values `U ∈ [-1,1]` have
comparison gains `⟨clip L_j − U_j, L_j − U_j⟩ ≤ ε` (unnormalized), then every output is
within `K · √ε` of the resolution-`N` semantics in `ℓ₂`, where
`K = lipC(out_k) · (1 + C)^{n_F}` depends only on the shape (`prog3_K_uniform`).
-/

open Finset

namespace Lemmata.PolyhedralPPAD.Logical

variable {m nIn nSc : ℕ}

/-- Compile three calculations into one instruction list. -/
noncomputable def compile3 (N : ℕ) (e : Fin 3 → Calc nIn nSc) :
    List (Form m nSc) × (Fin 3 → Form m nSc) :=
  let r0 := compile (m := m) N (e 0) (nIn + ([] : List (Form m nSc)).length)
  let r1 := compile (m := m) N (e 1) (nIn + r0.1.length)
  let r2 := compile (m := m) N (e 2) (nIn + (r0.1 ++ r1.1).length)
  (r0.1 ++ (r1.1 ++ r2.1), ![r0.2, r1.2, r2.2])

/-- The clip program of three calculations. -/
noncomputable def prog3 (N : ℕ) (e : Fin 3 → Calc nIn nSc) : Prog m nIn nSc 3 :=
  toProg (nIn := nIn) (compile3 (m := m) N e).1 (compile3 (m := m) N e).2

theorem compile3_correct (N : ℕ) (e : Fin 3 → Calc nIn nSc) (u : Fin nIn → Fin m → ℝ)
    (σ : Fin nSc → ℝ) (k : Fin 3) :
    ((compile3 (m := m) N e).2 k).evalN (nIn + (compile3 (m := m) N e).1.length)
      (vals (compile3 (m := m) N e).1 u σ) σ = (e k).asem N u σ := by
  set r0 := compile (m := m) N (e 0) (nIn + ([] : List (Form m nSc)).length) with hr0
  set r1 := compile (m := m) N (e 1) (nIn + r0.1.length) with hr1
  set r2 := compile (m := m) N (e 2) (nIn + (r0.1 ++ r1.1).length) with hr2
  have hc : compile3 (m := m) N e = (r0.1 ++ (r1.1 ++ r2.1), ![r0.2, r1.2, r2.2]) := rfl
  rw [hc]
  fin_cases k
  · obtain ⟨hs, he⟩ := compile_correct N u σ (e 0) []
    rw [← hr0] at hs he
    have := evalN_prefix u σ [] r0.1 (r1.1 ++ r2.1) hs (by simp) (n' := nIn + (r0.1 ++ (r1.1 ++ r2.1)).length)
      (by simp)
    simp only [List.nil_append] at this
    simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
    rw [this]; simpa using he
  · obtain ⟨hs, he⟩ := compile_correct N u σ (e 1) r0.1
    rw [← hr1] at hs he
    have := evalN_prefix u σ r0.1 r1.1 r2.1 hs (by simp)
      (n' := nIn + (r0.1 ++ (r1.1 ++ r2.1)).length) (by simp; omega)
    simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [this]; exact he
  · obtain ⟨hs, he⟩ := compile_correct N u σ (e 2) (r0.1 ++ r1.1)
    rw [← hr2] at hs he
    have := evalN_prefix u σ (r0.1 ++ r1.1) r2.1 [] hs (by simp)
      (n' := nIn + (r0.1 ++ (r1.1 ++ r2.1)).length) (by simp; omega)
    simp only [List.append_nil, List.append_assoc] at this
    simp only [List.append_assoc] at he
    simp only [Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
    rw [this]; exact he

theorem compile3_shape (N : ℕ) (e : Fin 3 → Calc nIn nSc) {m m' : ℕ} :
    (compile3 (m := m) N e).1.map Form.shape = (compile3 (m := m') N e).1.map Form.shape ∧
      ∀ k, ((compile3 (m := m) N e).2 k).shape = ((compile3 (m := m') N e).2 k).shape := by
  obtain ⟨a0, b0⟩ := compile_shape (nIn := nIn) N (e 0) (nIn + 0) (m := m) (m' := m')
  have l0 : (compile (m := m) N (e 0) (nIn + 0)).1.length =
      (compile (m := m') N (e 0) (nIn + 0)).1.length := compile_length N _ _
  obtain ⟨a1, b1⟩ := compile_shape (nIn := nIn) N (e 1)
    (nIn + (compile (m := m) N (e 0) (nIn + 0)).1.length) (m := m) (m' := m')
  have l1 : (compile (m := m) N (e 1) (nIn + (compile (m := m) N (e 0) (nIn + 0)).1.length)).1.length =
      (compile (m := m') N (e 1) (nIn + (compile (m := m) N (e 0) (nIn + 0)).1.length)).1.length :=
    compile_length N _ _
  obtain ⟨a2, b2⟩ := compile_shape (nIn := nIn) N (e 2)
    (nIn + ((compile (m := m) N (e 0) (nIn + 0)).1.length +
      (compile (m := m) N (e 1) (nIn + (compile (m := m) N (e 0) (nIn + 0)).1.length)).1.length))
    (m := m) (m' := m')
  simp only [compile3, List.length_nil, List.length_append, List.map_append]
  rw [← l0, ← l1]
  simp only [add_zero] at a0 b0 a1 b1 a2 b2 l0 ⊢
  refine ⟨by rw [a0, a1, a2], fun k => ?_⟩
  fin_cases k
  · exact b0
  · exact b1
  · exact b2

/-- The stability constant of the outputs. -/
noncomputable def Prog.K {nOut : ℕ} (P : Prog m nIn nSc nOut) (k : Fin nOut) : ℝ :=
  (P.out k).lipC * (1 + P.C) ^ P.nF

lemma Prog.K_nonneg {nOut : ℕ} (P : Prog m nIn nSc nOut) (k : Fin nOut) : 0 ≤ P.K k :=
  mul_nonneg (Aff.lipC_nonneg _) (pow_nonneg (by linarith [P.C_nonneg]) _)

/-- **Error of a near-exact assignment** (`lem:logical`, quantitative). -/
theorem Prog.err {nOut : ℕ} (P : Prog m nIn nSc nOut) (u : Fin nIn → Fin m → ℝ)
    (σ : Fin nSc → ℝ) (U : Fin P.nF → Fin m → ℝ) (hU : ∀ j i, -1 ≤ U j i ∧ U j i ≤ 1) {ε : ℝ}
    (hε : 0 ≤ ε)
    (hg : ∀ j, dot ((fun i => clip (P.L u σ U j i)) - U j) (P.L u σ U j - U j) ≤ ε)
    (k : Fin nOut) :
    l2 (P.output u σ U k - P.output u σ (P.exact u σ) k) ≤ P.K k * Real.sqrt ε := by
  have hC := P.C_nonneg
  have hd : ∀ j, l2 (U j - fun i => clip (P.L u σ U j i)) ≤ Real.sqrt ε := fun j =>
    Real.le_sqrt_of_sq_le (dist_of_gain (hU j) (hg j))
  have hst : ∀ j, l2 (U j - P.exact u σ j) ≤ Real.sqrt ε * (1 + P.C) ^ P.nF := fun j =>
    (P.stability u σ U (P.exact u σ) (P.exact_isExact u σ) (Real.sqrt_nonneg _) hd j).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) j.isLt.le)
        (Real.sqrt_nonneg _))
  have hslot : ∀ s, l2 (P.slots u U s - P.slots u (P.exact u σ) s) ≤
      Real.sqrt ε * (1 + P.C) ^ P.nF := by
    intro s
    rw [Prog.slots_apply, Prog.slots_apply]
    split_ifs
    · simp only [sub_self]
      have : l2 (0 : Fin m → ℝ) = 0 := by simp [l2, dot]
      rw [this]; exact mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg (by linarith) _)
    · exact hst _
  unfold Prog.output
  refine ((P.out k).lip _ _ σ).trans ?_
  calc ∑ s, (|((P.out k).pt s : ℝ)| + |((P.out k).av s : ℝ)|) *
        l2 (P.slots u U s - P.slots u (P.exact u σ) s)
      ≤ ∑ s, (|((P.out k).pt s : ℝ)| + |((P.out k).av s : ℝ)|) *
        (Real.sqrt ε * (1 + P.C) ^ P.nF) :=
        sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hslot s)
          (add_nonneg (abs_nonneg _) (abs_nonneg _))
    _ = P.K k * Real.sqrt ε := by rw [← sum_mul]; unfold Prog.K Aff.lipC; ring

/-- At the exact values the outputs of `prog3` are the resolution-`N` semantics. -/
theorem prog3_exact_out (N : ℕ) (e : Fin 3 → Calc nIn nSc) (u : Fin nIn → Fin m → ℝ)
    (σ : Fin nSc → ℝ) (k : Fin 3) :
    (prog3 (m := m) N e).output u σ ((prog3 (m := m) N e).exact u σ) k = (e k).asem N u σ := by
  unfold prog3
  rw [toProg_output]
  exact compile3_correct N e u σ k

lemma lipC_toAff_eq {m m' : ℕ} {F : Form m nSc} {F' : Form m' nSc} {n n' : ℕ} (hn : n = n')
    (h1 : F.pt = F'.pt) (h2 : F.av = F'.av) : (F.toAff n).lipC = (F'.toAff n').lipC := by
  subst hn; unfold Aff.lipC Form.toAff; simp only [h1, h2]

/-- The stability constants of `prog3` do not depend on `m`. -/
theorem prog3_K_uniform (N : ℕ) (e : Fin 3 → Calc nIn nSc) {m m' : ℕ} (k : Fin 3) :
    (prog3 (m := m) N e).K k = (prog3 (m := m') N e).K k := by
  obtain ⟨hs, ho⟩ := compile3_shape (nIn := nIn) N e (m := m) (m' := m')
  have hl : (compile3 (m := m) N e).1.length = (compile3 (m := m') N e).1.length := by
    simpa using congrArg List.length hs
  have hC := toProg_C_uniform (nIn := nIn) _ _ (compile3 (m := m) N e).2
    (compile3 (m := m') N e).2 hs
  have hL : ((prog3 (m := m) N e).out k).lipC = ((prog3 (m := m') N e).out k).lipC := by
    have h1 := congrArg (fun x => x.1) (ho k)
    have h2 := congrArg (fun x => x.2.1) (ho k)
    simp only [Form.shape] at h1 h2
    exact lipC_toAff_eq (congrArg (nIn + ·) hl) h1 h2
  have hN : (prog3 (m := m) N e).nF = (prog3 (m := m') N e).nF := hl
  have hC' : (prog3 (m := m) N e).C = (prog3 (m := m') N e).C := hC
  unfold Prog.K
  rw [hL, hN, hC']

end Lemmata.PolyhedralPPAD.Logical
