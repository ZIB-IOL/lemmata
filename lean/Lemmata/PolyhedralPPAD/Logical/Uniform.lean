module

public import Lemmata.PolyhedralPPAD.Logical.Multi

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Uniformity of the constant arrays

Manuscript: Section 8, `eq:C2` ("there is a constant `C₂` with `∑ 2wᵢ|cᵢⱼ| ≤ C₂ m`").

`compile_shape` shows that the slot, average and scalar coefficients of compiled forms do not
depend on `m`. This file does the same for the constant arrays. Every compiled constant
array is a constant function (`compile_CC`), and its average `cAvg` is the same at every
`m > 0` (`compile_cAvg`). For `prog3` this gives `prog3_bnd_uniform`: the size weight `bnd`
of the program, which bounds the coefficient mass of the directions in the assembly, takes
the same value at every array length `m > 0`.
-/

open Finset

namespace Lemmata.PolyhedralPPAD.Logical

variable {m nSc : ℕ}

namespace Form

/-- The average of the constant array. -/
noncomputable def cAvg (F : Form m nSc) : ℚ := (∑ i, F.cst i) / m

/-- The constant array is a constant function. -/
def CC (F : Form m nSc) : Prop := ∀ i j, F.cst i = F.cst j

lemma cAvg_cst (hm : 0 < m) (c : ℚ) : (const (fun _ => c) : Form m nSc).cAvg = c := by
  have : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  simp [cAvg, const, sum_const, card_univ]; field_simp

lemma cAvg_var (s : ℕ) : (var s : Form m nSc).cAvg = 0 := by simp [cAvg, var]
lemma cAvg_scal (k : Fin nSc) : (scal k : Form m nSc).cAvg = 0 := by simp [cAvg, scal]

lemma cAvg_add (F G : Form m nSc) : (add F G).cAvg = F.cAvg + G.cAvg := by
  simp only [cAvg, add, Pi.add_apply, sum_add_distrib, add_div]

lemma cAvg_smul (q : ℚ) (F : Form m nSc) : (smul q F).cAvg = q * F.cAvg := by
  simp only [cAvg, smul, Pi.smul_apply, smul_eq_mul, ← mul_sum, mul_div_assoc]

lemma cAvg_avgF (hm : 0 < m) (F : Form m nSc) : (avgF F).cAvg = F.cAvg := by
  have : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  simp [cAvg, avgF, sum_const, card_univ]; field_simp

lemma CC_const (c : ℚ) : (const (fun _ => c) : Form m nSc).CC := fun _ _ => rfl
lemma CC_var (s : ℕ) : (var s : Form m nSc).CC := fun _ _ => rfl
lemma CC_scal (k : Fin nSc) : (scal k : Form m nSc).CC := fun _ _ => rfl
lemma CC_add {F G : Form m nSc} (hF : F.CC) (hG : G.CC) : (add F G).CC := fun i j => by
  simp only [add, Pi.add_apply, hF i j, hG i j]
lemma CC_smul (q : ℚ) {F : Form m nSc} (hF : F.CC) : (smul q F).CC := fun i j => by
  simp only [smul, Pi.smul_apply, hF i j]
lemma CC_avgF (F : Form m nSc) : (avgF F).CC := fun _ _ => rfl

/-- For a constant array the average of the absolute values is the absolute average. -/
lemma abs_avg_of_CC (hm : 0 < m) {F : Form m nSc} (hF : F.CC) :
    (∑ i, |(F.cst i : ℝ)|) / m = |((F.cAvg : ℚ) : ℝ)| := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  set i0 : Fin m := ⟨0, hm⟩
  have h1 : ∀ i, F.cst i = F.cst i0 := fun i => hF i i0
  have hc : F.cAvg = F.cst i0 := by
    have : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
    unfold cAvg; simp only [h1, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  rw [hc]; simp only [h1, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

end Form

variable {nIn : ℕ}

lemma sumTerms_cAvg (q : ℕ → ℚ) (n' : ℕ) :
    ∀ N, (sumTerms (m := m) (nSc := nSc) q n' N).cAvg = 0
  | 0 => by simp [sumTerms, Form.cAvg, Form.const]
  | N + 1 => by
      rw [sumTerms, Form.cAvg_add, Form.cAvg_smul, Form.cAvg_var, sumTerms_cAvg q n' N]; ring

lemma sumTerms_CC (q : ℕ → ℚ) (n' : ℕ) : ∀ N, (sumTerms (m := m) (nSc := nSc) q n' N).CC
  | 0 => Form.CC_const _
  | N + 1 => Form.CC_add (sumTerms_CC q n' N) (Form.CC_smul _ (Form.CC_var _))

/-- Every compiled form has a constant constant array. -/
theorem compile_CC (N : ℕ) :
    ∀ (e : Calc nIn nSc) (n : ℕ),
      (∀ F ∈ (compile (m := m) N e n).1, F.CC) ∧ (compile (m := m) N e n).2.CC
  | .inp k, n => ⟨by simp [compile], Form.CC_var _⟩
  | .sc k, n => ⟨by simp [compile], Form.CC_scal _⟩
  | .cst c, n => ⟨by simp [compile], Form.CC_const _⟩
  | .add e₁ e₂, n => by
      obtain ⟨a₁, b₁⟩ := compile_CC N e₁ n
      obtain ⟨a₂, b₂⟩ := compile_CC N e₂ (n + (compile (m := m) N e₁ n).1.length)
      refine ⟨fun F hF => ?_, Form.CC_add b₁ b₂⟩
      simp only [compile, List.mem_append] at hF
      rcases hF with h | h
      · exact a₁ F h
      · exact a₂ F h
  | .smul q e, n => by
      obtain ⟨a, b⟩ := compile_CC N e n
      exact ⟨a, Form.CC_smul q b⟩
  | .clip e, n => by
      obtain ⟨a, b⟩ := compile_CC N e n
      refine ⟨fun F hF => ?_, Form.CC_var _⟩
      simp only [compile, List.mem_append, List.mem_singleton] at hF
      rcases hF with h | h
      · exact a F h
      · rw [h]; exact b
  | .avg e, n => by
      obtain ⟨a, -⟩ := compile_CC N e n
      exact ⟨a, Form.CC_avgF _⟩
  | .un f a b e, n => by
      obtain ⟨a', b'⟩ := compile_CC N e n
      refine ⟨fun F hF => ?_, ?_⟩
      · simp only [compile, List.mem_append, List.mem_map, List.mem_range] at hF
        rcases hF with h | ⟨j, -, rfl⟩
        · exact a' F h
        · exact Form.CC_add (Form.CC_smul _ b') (Form.CC_const _)
      · exact Form.CC_add (Form.CC_const _) (sumTerms_CC _ _ _)

/-- The averages of the compiled constant arrays do not depend on `m > 0`. -/
theorem compile_cAvg (N : ℕ) {m m' : ℕ} (hm : 0 < m) (hm' : 0 < m') :
    ∀ (e : Calc nIn nSc) (n : ℕ),
      (compile (m := m) N e n).1.map Form.cAvg = (compile (m := m') N e n).1.map Form.cAvg ∧
      (compile (m := m) N e n).2.cAvg = (compile (m := m') N e n).2.cAvg
  | .inp k, n => ⟨rfl, by simp [compile, Form.cAvg_var]⟩
  | .sc k, n => ⟨rfl, by simp [compile, Form.cAvg_scal]⟩
  | .cst c, n => ⟨rfl, by simp only [compile]; rw [Form.cAvg_cst hm, Form.cAvg_cst hm']⟩
  | .add e₁ e₂, n => by
      obtain ⟨a₁, b₁⟩ := compile_cAvg N hm hm' e₁ n
      have hl : (compile (m := m) N e₁ n).1.length = (compile (m := m') N e₁ n).1.length :=
        compile_length N _ _
      obtain ⟨a₂, b₂⟩ := compile_cAvg N hm hm' e₂ (n + (compile (m := m) N e₁ n).1.length)
      simp only [compile, List.map_append]
      rw [← hl, a₁, a₂, Form.cAvg_add, Form.cAvg_add, b₁, b₂]
      exact ⟨rfl, rfl⟩
  | .smul q e, n => by
      obtain ⟨a, b⟩ := compile_cAvg N hm hm' e n
      simp only [compile]
      rw [Form.cAvg_smul, Form.cAvg_smul, b]
      exact ⟨a, rfl⟩
  | .clip e, n => by
      obtain ⟨a, b⟩ := compile_cAvg N hm hm' e n
      have hl : (compile (m := m) N e n).1.length = (compile (m := m') N e n).1.length :=
        compile_length N _ _
      simp only [compile, List.map_append, List.map_cons, List.map_nil]
      rw [a, b, hl, Form.cAvg_var, Form.cAvg_var]
      exact ⟨rfl, rfl⟩
  | .avg e, n => by
      obtain ⟨a, b⟩ := compile_cAvg N hm hm' e n
      simp only [compile]
      rw [Form.cAvg_avgF hm, Form.cAvg_avgF hm', b]
      exact ⟨a, rfl⟩
  | .un f a b e, n => by
      obtain ⟨a', b'⟩ := compile_cAvg N hm hm' e n
      have hl : (compile (m := m) N e n).1.length = (compile (m := m') N e n).1.length :=
        compile_length N _ _
      simp only [compile, List.map_append, List.map_map]
      rw [a', hl]
      refine ⟨?_, ?_⟩
      · congr 1
        apply List.map_congr_left
        intro j _
        simp only [Function.comp, rampForm]
        rw [Form.cAvg_add, Form.cAvg_add, Form.cAvg_smul, Form.cAvg_smul, b',
          Form.cAvg_cst hm, Form.cAvg_cst hm']
      · simp only [unOut]
        rw [Form.cAvg_add, Form.cAvg_add, Form.cAvg_cst hm, Form.cAvg_cst hm', sumTerms_cAvg,
          sumTerms_cAvg]

theorem compile3_CC (N : ℕ) (e : Fin 3 → Calc nIn nSc) :
    (∀ F ∈ (compile3 (m := m) N e).1, F.CC) ∧ ∀ k, ((compile3 (m := m) N e).2 k).CC := by
  obtain ⟨a0, b0⟩ := compile_CC (m := m) (nIn := nIn) N (e 0) (nIn + 0)
  obtain ⟨a1, b1⟩ := compile_CC (m := m) (nIn := nIn) N (e 1)
    (nIn + (compile (m := m) N (e 0) (nIn + 0)).1.length)
  obtain ⟨a2, b2⟩ := compile_CC (m := m) (nIn := nIn) N (e 2)
    (nIn + ((compile (m := m) N (e 0) (nIn + 0)).1.length +
      (compile (m := m) N (e 1) (nIn + (compile (m := m) N (e 0) (nIn + 0)).1.length)).1.length))
  simp only [compile3, List.length_nil, List.length_append, add_zero] at a0 b0 a1 b1 a2 b2 ⊢
  refine ⟨fun F hF => ?_, fun k => ?_⟩
  · simp only [List.mem_append] at hF
    rcases hF with h | h | h
    · exact a0 F h
    · exact a1 F h
    · exact a2 F h
  · fin_cases k
    · exact b0
    · exact b1
    · exact b2

theorem compile3_cAvg (N : ℕ) (e : Fin 3 → Calc nIn nSc) {m m' : ℕ} (hm : 0 < m)
    (hm' : 0 < m') :
    (compile3 (m := m) N e).1.map Form.cAvg = (compile3 (m := m') N e).1.map Form.cAvg ∧
      ∀ k, ((compile3 (m := m) N e).2 k).cAvg = ((compile3 (m := m') N e).2 k).cAvg := by
  obtain ⟨a0, b0⟩ := compile_cAvg (nIn := nIn) N hm hm' (e 0) (nIn + 0)
  have l0 : (compile (m := m) N (e 0) (nIn + 0)).1.length =
      (compile (m := m') N (e 0) (nIn + 0)).1.length := compile_length N _ _
  obtain ⟨a1, b1⟩ := compile_cAvg (nIn := nIn) N hm hm' (e 1)
    (nIn + (compile (m := m) N (e 0) (nIn + 0)).1.length)
  have l1 : (compile (m := m) N (e 1) (nIn + (compile (m := m) N (e 0) (nIn + 0)).1.length)).1.length =
      (compile (m := m') N (e 1) (nIn + (compile (m := m) N (e 0) (nIn + 0)).1.length)).1.length :=
    compile_length N _ _
  obtain ⟨a2, b2⟩ := compile_cAvg (nIn := nIn) N hm hm' (e 2)
    (nIn + ((compile (m := m) N (e 0) (nIn + 0)).1.length +
      (compile (m := m) N (e 1) (nIn + (compile (m := m) N (e 0) (nIn + 0)).1.length)).1.length))
  simp only [compile3, List.length_nil, List.length_append, List.map_append]
  rw [← l0, ← l1]
  simp only [add_zero] at a0 b0 a1 b1 a2 b2 l0 ⊢
  refine ⟨by rw [a0, a1, a2], fun k => ?_⟩
  fin_cases k
  · exact b0
  · exact b1
  · exact b2

/-! ### The size weight of a program -/

/-- Size weight of an affine map: `6 · (Lipschitz weight + scalar weight) + mean |constant|`. -/
noncomputable def Aff.nrm {N : ℕ} (A : Aff m N nSc) : ℝ :=
  6 * (A.lipC + ∑ k, |(A.sc k : ℝ)|) + (∑ i, |(A.cst i : ℝ)|) / m

/-- The size weight of a program with three outputs. -/
noncomputable def Prog.bnd {nOut : ℕ} (P : Prog m nIn nSc nOut) : ℝ :=
  2 * ∑ k, (P.out k).nrm + 2 * ∑ j, ((P.inp j).nrm + 3) + 12

/-- The size weight of a form on `n` slots, as a function of its shape and average. -/
noncomputable def fnrm (A : Shape nSc) (c : ℚ) (n : ℕ) : ℝ :=
  6 * (shapeLip A n + ∑ k, |(A.2.2 k : ℝ)|) + |(c : ℝ)|

lemma nrm_toAff (hm : 0 < m) {F : Form m nSc} (hF : F.CC) (n : ℕ) :
    (F.toAff n).nrm = fnrm F.shape F.cAvg n := by
  unfold Aff.nrm fnrm
  simp only [Form.toAff]
  rw [Form.abs_avg_of_CC hm hF]
  congr 2
  unfold Aff.lipC shapeLip Form.shape
  rw [← Fin.sum_univ_eq_sum_range (fun s => |((F.pt s : ℚ) : ℝ)| + |((F.av s : ℚ) : ℝ)|)]

lemma sum_get_map {α α' β : Type} (f : α → β) (f' : α' → β) (g : β → ℕ → ℝ) (l : List α)
    (l' : List α') (h : l.map f = l'.map f') :
    ∑ j : Fin l.length, g (f (l.get j)) j.val = ∑ j : Fin l'.length, g (f' (l'.get j)) j.val := by
  have hl : l.length = l'.length := by simpa using congrArg List.length h
  have key : ∀ j : Fin l.length, f (l.get j) = f' (l'.get (Fin.cast hl j)) := by
    intro j
    have hj' : j.val < l'.length := by rw [← hl]; exact j.isLt
    have := congrArg (fun x => x[j.val]?) h
    simp only [List.getElem?_map, List.getElem?_eq_getElem j.isLt,
      List.getElem?_eq_getElem hj', Option.map_some, Option.some.injEq] at this
    exact this
  rw [← Equiv.sum_comp (finCongr hl).symm]
  refine sum_congr rfl fun j _ => ?_
  rw [key]; rfl

/-- **The size weight of `prog3` does not depend on `m > 0`.** -/
theorem prog3_bnd_uniform (N : ℕ) (e : Fin 3 → Calc nIn nSc) {m m' : ℕ} (hm : 0 < m)
    (hm' : 0 < m') : (prog3 (m := m) N e).bnd = (prog3 (m := m') N e).bnd := by
  obtain ⟨hs, ho⟩ := compile3_shape (nIn := nIn) N e (m := m) (m' := m')
  obtain ⟨hc, hco⟩ := compile3_cAvg (nIn := nIn) N e hm hm'
  obtain ⟨cc, cco⟩ := compile3_CC (m := m) (nIn := nIn) N e
  obtain ⟨cc', cco'⟩ := compile3_CC (m := m') (nIn := nIn) N e
  have hl : (compile3 (m := m) N e).1.length = (compile3 (m := m') N e).1.length := by
    simpa using congrArg List.length hs
  have hsc : (compile3 (m := m) N e).1.map (fun F => (F.shape, F.cAvg)) =
      (compile3 (m := m') N e).1.map (fun F => (F.shape, F.cAvg)) := by
    have e1 := hs; have e2 := hc
    apply List.ext_getElem (by simp [hl])
    intro j h1 h2
    simp only [List.getElem_map]
    have h1' : j < (compile3 (m := m) N e).1.length := by simpa using h1
    have h2' : j < (compile3 (m := m') N e).1.length := by simpa using h2
    have a := congrArg (fun x => x[j]?) e1
    have b := congrArg (fun x => x[j]?) e2
    simp only [List.getElem?_map, List.getElem?_eq_getElem h1', List.getElem?_eq_getElem h2',
      Option.map_some, Option.some.injEq] at a b
    rw [a, b]
  have H1 : ∑ k, ((prog3 (m := m) N e).out k).nrm = ∑ k, ((prog3 (m := m') N e).out k).nrm := by
    refine sum_congr rfl fun k _ => ?_
    show (((compile3 (m := m) N e).2 k).toAff _).nrm = (((compile3 (m := m') N e).2 k).toAff _).nrm
    have hnF : (prog3 (m := m) N e).nF = (prog3 (m := m') N e).nF := hl
    rw [nrm_toAff hm (cco k), nrm_toAff hm' (cco' k), ho k, hco k]
    exact congrArg _ (congrArg (nIn + ·) hnF)
  have H2 : ∑ j, (((prog3 (m := m) N e).inp j).nrm + 3) =
      ∑ j, (((prog3 (m := m') N e).inp j).nrm + 3) := by
    show ∑ j : Fin (compile3 (m := m) N e).1.length,
        ((((compile3 (m := m) N e).1.get j).toAff (nIn + j)).nrm + 3) =
      ∑ j : Fin (compile3 (m := m') N e).1.length,
        ((((compile3 (m := m') N e).1.get j).toAff (nIn + j)).nrm + 3)
    have key := sum_get_map (fun F : Form m nSc => (F.shape, F.cAvg))
      (fun F : Form m' nSc => (F.shape, F.cAvg))
      (fun (p : Shape nSc × ℚ) (j : ℕ) => fnrm p.1 p.2 (nIn + j) + 3) _ _ hsc
    dsimp only at key
    have e1 : ∀ j : Fin (compile3 (m := m) N e).1.length,
        (((compile3 (m := m) N e).1.get j).toAff (nIn + j)).nrm + 3 =
          fnrm ((compile3 (m := m) N e).1.get j).shape ((compile3 (m := m) N e).1.get j).cAvg
            (nIn + j) + 3 := by
      intro j; rw [nrm_toAff hm (cc _ (List.get_mem _ _))]
    have e2 : ∀ j : Fin (compile3 (m := m') N e).1.length,
        (((compile3 (m := m') N e).1.get j).toAff (nIn + j)).nrm + 3 =
          fnrm ((compile3 (m := m') N e).1.get j).shape ((compile3 (m := m') N e).1.get j).cAvg
            (nIn + j) + 3 := by
      intro j; rw [nrm_toAff hm' (cc' _ (List.get_mem _ _))]
    rw [sum_congr rfl fun j _ => e1 j, sum_congr rfl fun j _ => e2 j]
    exact key
  unfold Prog.bnd
  rw [H1, H2]

end Lemmata.PolyhedralPPAD.Logical
