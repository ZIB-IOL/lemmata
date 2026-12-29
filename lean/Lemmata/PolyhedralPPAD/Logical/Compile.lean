module

public import Lemmata.PolyhedralPPAD.Logical.Calc
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Compiling calculations to clip programs

Manuscript: Section 8, "The logical comparison problem" (clips become free variables).

Slots are numbered by `ℕ`: the `nIn` array inputs first, then one slot per clip. An affine
form `Form` has rational coefficients on the entries and on the averages of slots, on scalar
inputs, and a rational constant array. `compile N e n` emits the clips needed for `e` at
resolution `N` as new slots `n, n+1, …` and returns an affine form for the value of `e`.
Each ramp of an `un` node is one clip, `ramp_k = (clip(2(s − s_{k−1})/h − 1) + 1)/2`.

`vals` is the exact evaluation of a list of clip instructions. `compile_correct` states
that, evaluated at the exact values, the form returned by `compile` is the resolution-`N`
semantics `asem N e`. `toProg` converts an instruction list to a `Prog`, and
`toProg_exact` identifies `Prog.exact` with `vals`.
-/

open Finset

namespace Lemmata.PolyhedralPPAD.Logical

variable {m nSc : ℕ}

/-- Affine forms on ℕ-indexed slots. -/
structure Form (m nSc : ℕ) where
  pt : ℕ → ℚ
  av : ℕ → ℚ
  sc : Fin nSc → ℚ
  cst : Fin m → ℚ

namespace Form

/-- Evaluation on the first `n` slots. -/
noncomputable def eval (F : Form m nSc) (n : ℕ) (w : Fin n → Fin m → ℝ) (σ : Fin nSc → ℝ) :
    Fin m → ℝ :=
  fun i => ∑ s : Fin n, ((F.pt s : ℝ) * w s i + (F.av s : ℝ) * avg (w s)) +
    ∑ k, (F.sc k : ℝ) * σ k + (F.cst i : ℝ)

/-- `F` only reads slots `< n`. -/
def Supp (F : Form m nSc) (n : ℕ) : Prop := ∀ s, n ≤ s → F.pt s = 0 ∧ F.av s = 0

def var (s : ℕ) : Form m nSc := ⟨fun t => if t = s then 1 else 0, fun _ => 0, fun _ => 0, fun _ => 0⟩
def scal (k : Fin nSc) : Form m nSc := ⟨fun _ => 0, fun _ => 0, fun k' => if k' = k then 1 else 0,
  fun _ => 0⟩
def const (c : Fin m → ℚ) : Form m nSc := ⟨fun _ => 0, fun _ => 0, fun _ => 0, c⟩
def add (F G : Form m nSc) : Form m nSc := ⟨F.pt + G.pt, F.av + G.av, F.sc + G.sc, F.cst + G.cst⟩
def smul (q : ℚ) (F : Form m nSc) : Form m nSc := ⟨q • F.pt, q • F.av, q • F.sc, q • F.cst⟩
def avgF (F : Form m nSc) : Form m nSc :=
  ⟨fun _ => 0, F.pt + F.av, F.sc, fun _ => (∑ i, F.cst i) / m⟩

/-- Evaluation of slots given as a function on `ℕ`. -/
noncomputable def evalN (F : Form m nSc) (n : ℕ) (w : ℕ → Fin m → ℝ) (σ : Fin nSc → ℝ) :
    Fin m → ℝ := F.eval n (fun s => w s.val) σ

lemma evalN_mono {F : Form m nSc} {n n' : ℕ} (hF : F.Supp n) (h : n ≤ n') (w : ℕ → Fin m → ℝ)
    (σ : Fin nSc → ℝ) : F.evalN n' w σ = F.evalN n w σ := by
  funext i
  unfold evalN eval
  congr 2
  rw [Fin.sum_univ_eq_sum_range (fun s => (F.pt s : ℝ) * w s i + (F.av s : ℝ) * avg (w s)),
    Fin.sum_univ_eq_sum_range (fun s => (F.pt s : ℝ) * w s i + (F.av s : ℝ) * avg (w s))]
  rw [← sum_range_add_sum_Ico _ h]
  rw [sum_eq_zero (s := Ico n n') fun s hs => by
    obtain ⟨h1, h2⟩ := hF s (mem_Ico.1 hs).1
    simp [h1, h2], add_zero]

lemma evalN_congr (F : Form m nSc) (n : ℕ) {w w' : ℕ → Fin m → ℝ} (h : ∀ s < n, w s = w' s)
    (σ : Fin nSc → ℝ) : F.evalN n w σ = F.evalN n w' σ := by
  funext i
  unfold evalN eval
  congr 2
  exact sum_congr rfl fun s _ => by dsimp only; rw [h s.val s.isLt]

lemma evalN_var (s n : ℕ) (hs : s < n) (w : ℕ → Fin m → ℝ) (σ : Fin nSc → ℝ) :
    (var s : Form m nSc).evalN n w σ = w s := by
  funext i
  unfold evalN eval var
  simp only [Rat.cast_zero, zero_mul, add_zero, sum_const_zero]
  rw [sum_eq_single (⟨s, hs⟩ : Fin n)]
  · simp
  · intro b _ hb
    rw [if_neg (fun h => hb (Fin.ext h))]; simp
  · simp

lemma evalN_scal (k : Fin nSc) (n : ℕ) (w : ℕ → Fin m → ℝ) (σ : Fin nSc → ℝ) :
    (scal k : Form m nSc).evalN n w σ = fun _ => σ k := by
  funext i
  unfold evalN eval scal
  simp only [Rat.cast_zero, zero_mul, add_zero, sum_const_zero, zero_add]
  rw [sum_eq_single k]
  · simp
  · intro b _ hb; rw [if_neg hb]; simp
  · simp

lemma evalN_const (c : Fin m → ℚ) (n : ℕ) (w : ℕ → Fin m → ℝ) (σ : Fin nSc → ℝ) :
    (const c : Form m nSc).evalN n w σ = fun i => (c i : ℝ) := by
  funext i
  simp [evalN, eval, const]

lemma evalN_add (F G : Form m nSc) (n : ℕ) (w : ℕ → Fin m → ℝ) (σ : Fin nSc → ℝ) :
    (add F G).evalN n w σ = fun i => F.evalN n w σ i + G.evalN n w σ i := by
  funext i
  simp only [evalN, eval, add, Pi.add_apply, Rat.cast_add]
  rw [← add_assoc]
  simp only [add_mul, sum_add_distrib]
  ring

lemma evalN_smul (q : ℚ) (F : Form m nSc) (n : ℕ) (w : ℕ → Fin m → ℝ) (σ : Fin nSc → ℝ) :
    (smul q F).evalN n w σ = fun i => (q : ℝ) * F.evalN n w σ i := by
  funext i
  simp only [evalN, eval, smul, Pi.smul_apply, smul_eq_mul, Rat.cast_mul, mul_add, mul_sum]
  congr 1
  · congr 1
    · refine sum_congr rfl fun s _ => by ring
    · refine sum_congr rfl fun s _ => by ring

lemma evalN_avgF (F : Form m nSc) (n : ℕ) (w : ℕ → Fin m → ℝ) (σ : Fin nSc → ℝ) :
    (avgF F).evalN n w σ = fun _ => avg (F.evalN n w σ) := by
  funext i
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm; exact Fin.elim0 i
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  set Y := ∑ k, (F.sc k : ℝ) * σ k
  have hR : avg (F.evalN n w σ) = ∑ s : Fin n, (((F.pt s : ℝ) + F.av s) * avg (w s)) + Y +
      (∑ i, (F.cst i : ℝ)) / m := by
    unfold evalN eval avg
    rw [sum_add_distrib, sum_add_distrib, sum_comm]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [add_div, add_div, sum_div]
    congr 1
    · congr 1
      · refine sum_congr rfl fun s _ => ?_
        rw [sum_add_distrib, ← mul_sum]
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp
      · field_simp; rfl
  rw [hR]
  simp only [evalN, eval, avgF, Pi.add_apply, Rat.cast_add, Rat.cast_zero, zero_mul, zero_add,
    Rat.cast_div, Rat.cast_sum, Rat.cast_natCast]
  unfold avg
  rfl

lemma supp_var {s n : ℕ} (h : s < n) : (var s : Form m nSc).Supp n := fun t ht => by
  simp only [var, and_true]; rw [if_neg (by omega)]

lemma supp_mono {F : Form m nSc} {n n' : ℕ} (hF : F.Supp n) (h : n ≤ n') : F.Supp n' :=
  fun s hs => hF s (h.trans hs)

lemma supp_add {F G : Form m nSc} {n : ℕ} (hF : F.Supp n) (hG : G.Supp n) : (add F G).Supp n :=
  fun s hs => by simp [add, (hF s hs).1, (hF s hs).2, (hG s hs).1, (hG s hs).2]

lemma supp_smul {F : Form m nSc} {n : ℕ} (q : ℚ) (hF : F.Supp n) : (smul q F).Supp n :=
  fun s hs => by simp [smul, (hF s hs).1, (hF s hs).2]

lemma supp_avgF {F : Form m nSc} {n : ℕ} (hF : F.Supp n) : (avgF F).Supp n :=
  fun s hs => by simp [avgF, (hF s hs).1, (hF s hs).2]

lemma supp_const (c : Fin m → ℚ) (n : ℕ) : (const c : Form m nSc).Supp n := fun _ _ => by
  simp [const]

lemma supp_scal (k : Fin nSc) (n : ℕ) : (scal k : Form m nSc).Supp n := fun _ _ => by
  simp [scal]

end Form

/-! ### Exact evaluation of an instruction list -/

section Vals

variable {nIn : ℕ} (ins : List (Form m nSc)) (u : Fin nIn → Fin m → ℝ) (σ : Fin nSc → ℝ)

/-- Exact slot values: inputs, then `clip` of each instruction on the earlier slots. -/
noncomputable def vals : ℕ → Fin m → ℝ
  | t =>
    if h : t < nIn then u ⟨t, h⟩
    else if h' : t - nIn < ins.length then
      fun i => clip ((ins.get ⟨t - nIn, h'⟩).eval t (fun s : Fin t => vals s.val) σ i)
    else 0
termination_by t => t
decreasing_by exact s.isLt

lemma vals_inp {t : ℕ} (h : t < nIn) : vals ins u σ t = u ⟨t, h⟩ := by
  rw [vals.eq_def, dif_pos h]

lemma vals_ins {j : ℕ} (h : j < ins.length) :
    vals ins u σ (nIn + j) =
      fun i => clip ((ins.get ⟨j, h⟩).evalN (nIn + j) (vals ins u σ) σ i) := by
  rw [vals.eq_def, dif_neg (by omega), dif_pos (by omega)]
  have : nIn + j - nIn = j := by omega
  simp only [this]
  rfl

/-- Appending instructions does not change earlier slots. -/
lemma vals_append (ins' : List (Form m nSc)) {t : ℕ} (ht : t < nIn + ins.length) :
    vals (ins ++ ins') u σ t = vals ins u σ t := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
  by_cases h : t < nIn
  · rw [vals_inp _ _ _ h, vals_inp _ _ _ h]
  · obtain ⟨j, rfl⟩ : ∃ j, t = nIn + j := ⟨t - nIn, by omega⟩
    have hj : j < ins.length := by omega
    rw [vals_ins _ _ _ (by simp; omega), vals_ins _ _ _ hj]
    rw [show (ins ++ ins').get ⟨j, by simp; omega⟩ = ins.get ⟨j, hj⟩ from
      List.getElem_append_left hj]
    rw [Form.evalN_congr _ _ (fun s hs => ih s hs (by omega)) σ]

end Vals

/-! ### The compiler -/

/-- Ramp forms for an `un` node: `2(F − s_{k−1})/h − 1`. -/
def rampForm (F : Form m nSc) (a h : ℚ) (k : ℕ) : Form m nSc :=
  Form.add (Form.smul (2 / h) F) (Form.const fun _ => -(2 * (a + (k - 1) * h) / h) - 1)

/-- `∑_{j<N} (q_{j+1} − q_j)/2 · slot (n' + j)`. -/
def sumTerms (q : ℕ → ℚ) (n' : ℕ) : ℕ → Form m nSc
  | 0 => Form.const fun _ => 0
  | j + 1 => Form.add (sumTerms q n' j) (Form.smul ((q (j + 1) - q j) / 2) (Form.var (n' + j)))

/-- Output form of an `un` node whose ramps occupy slots `n', …, n' + N − 1`. -/
def unOut (q : ℕ → ℚ) (n' N : ℕ) : Form m nSc :=
  Form.add (Form.const fun _ => q 0 + ∑ j ∈ range N, (q (j + 1) - q j) / 2) (sumTerms q n' N)

variable {nIn : ℕ}

/-- `compile N e n`: instructions for the new slots `n, n+1, …` and the output form. -/
noncomputable def compile (N : ℕ) : Calc nIn nSc → ℕ → List (Form m nSc) × Form m nSc
  | .inp k, _ => ([], Form.var k.val)
  | .sc k, _ => ([], Form.scal k)
  | .cst c, _ => ([], Form.const fun _ => c)
  | .add e₁ e₂, n =>
      let r₁ := compile N e₁ n
      let r₂ := compile N e₂ (n + r₁.1.length)
      (r₁.1 ++ r₂.1, Form.add r₁.2 r₂.2)
  | .smul q e, n => let r := compile N e n; (r.1, Form.smul q r.2)
  | .clip e, n => let r := compile N e n; (r.1 ++ [r.2], Form.var (n + r.1.length))
  | .avg e, n => let r := compile N e n; (r.1, Form.avgF r.2)
  | .un f a b e, n =>
      let r := compile N e n
      let h : ℚ := (b - a) / N
      (r.1 ++ (List.range N).map (fun j => rampForm r.2 a h (j + 1)),
        unOut (fun k => Calc.node f a b N k) (n + r.1.length) N)


lemma evalN_sumTerms (q : ℕ → ℚ) (n' : ℕ) (n : ℕ) (w : ℕ → Fin m → ℝ) (σ : Fin nSc → ℝ) :
    ∀ N, n' + N ≤ n → (sumTerms q n' N : Form m nSc).evalN n w σ =
      fun i => ∑ j ∈ range N, (((q (j + 1) - q j) / 2 : ℚ) : ℝ) * w (n' + j) i
  | 0, _ => by funext i; simp [sumTerms, Form.evalN_const]
  | N + 1, h => by
      funext i
      rw [sumTerms, Form.evalN_add, evalN_sumTerms q n' n w σ N (by omega), Form.evalN_smul,
        Form.evalN_var _ _ (by omega), sum_range_succ]

lemma supp_sumTerms (q : ℕ → ℚ) (n' : ℕ) : ∀ N, (sumTerms q n' N : Form m nSc).Supp (n' + N)
  | 0 => Form.supp_const _ _
  | N + 1 => Form.supp_add (Form.supp_mono (supp_sumTerms q n' N) (by omega))
      (Form.supp_smul _ (Form.supp_var (by omega)))

lemma evalN_prefix (u : Fin nIn → Fin m → ℝ) (σ : Fin nSc → ℝ) {F : Form m nSc} {n n' : ℕ}
    (P l X : List (Form m nSc)) (hF : F.Supp n) (hn : n ≤ nIn + P.length + l.length)
    (h' : n ≤ n') :
    F.evalN n' (vals (P ++ (l ++ X)) u σ) σ = F.evalN n (vals (P ++ l) u σ) σ := by
  rw [Form.evalN_mono hF h']
  apply Form.evalN_congr
  intro t ht
  rw [← List.append_assoc]
  exact vals_append (P ++ l) u σ X (by simp; omega)

/-- **Correctness of the compiler.** -/
theorem compile_correct (N : ℕ) (u : Fin nIn → Fin m → ℝ) (σ : Fin nSc → ℝ) :
    ∀ (e : Calc nIn nSc) (P : List (Form m nSc)),
      (compile (m := m) N e (nIn + P.length)).2.Supp (nIn + P.length + (compile (m := m) N e (nIn + P.length)).1.length) ∧
      (compile (m := m) N e (nIn + P.length)).2.evalN
        (nIn + P.length + (compile (m := m) N e (nIn + P.length)).1.length)
        (vals (P ++ (compile (m := m) N e (nIn + P.length)).1) u σ) σ = e.asem N u σ
  | .inp k, P => by
      refine ⟨Form.supp_var (by show k.val < nIn + P.length + 0; omega), ?_⟩
      show (Form.var k.val : Form m nSc).evalN (nIn + P.length + 0) (vals (P ++ []) u σ) σ = _
      rw [Form.evalN_var _ _ (by omega), vals_inp _ _ _ k.isLt]
      rfl
  | .sc k, P => ⟨Form.supp_scal _ _, by
      show (Form.scal k : Form m nSc).evalN _ _ σ = _; rw [Form.evalN_scal]; rfl⟩
  | .cst c, P => ⟨Form.supp_const _ _, by
      show (Form.const (fun _ => c) : Form m nSc).evalN _ _ σ = _; rw [Form.evalN_const]; rfl⟩
  | .add e₁ e₂, P => by
      obtain ⟨s₁, h₁⟩ := compile_correct N u σ e₁ P
      set l₁ := (compile (m := m) N e₁ (nIn + P.length)).1
      set F₁ := (compile (m := m) N e₁ (nIn + P.length)).2
      have hn : nIn + P.length + l₁.length = nIn + (P ++ l₁).length := by simp; omega
      obtain ⟨s₂, h₂⟩ := compile_correct N u σ e₂ (P ++ l₁)
      rw [← hn] at s₂ h₂
      set l₂ := (compile (m := m) N e₂ (nIn + P.length + l₁.length)).1
      set F₂ := (compile (m := m) N e₂ (nIn + P.length + l₁.length)).2
      have hc : compile (m := m) N (.add e₁ e₂) (nIn + P.length) = (l₁ ++ l₂, Form.add F₁ F₂) := rfl
      rw [hc]
      simp only [List.length_append]
      refine ⟨Form.supp_add (Form.supp_mono s₁ (by omega)) (by rw [← add_assoc]; exact s₂), ?_⟩
      rw [Form.evalN_add]
      funext i
      simp only [Calc.asem]
      congr 1
      · rw [evalN_prefix u σ P l₁ l₂ (n' := nIn + P.length + (l₁.length + l₂.length)) s₁ le_rfl
          (by omega)]
        exact congrFun h₁ i
      · simp only [← add_assoc, ← List.append_assoc, h₂]
  | .smul q e, P => by
      obtain ⟨s₁, h₁⟩ := compile_correct N u σ e P
      have hc : compile (m := m) N (.smul q e) (nIn + P.length) =
          ((compile (m := m) N e (nIn + P.length)).1, Form.smul q (compile (m := m) N e (nIn + P.length)).2) := rfl
      rw [hc]
      refine ⟨Form.supp_smul _ s₁, ?_⟩
      rw [Form.evalN_smul, h₁]; rfl
  | .avg e, P => by
      obtain ⟨s₁, h₁⟩ := compile_correct N u σ e P
      have hc : compile (m := m) N (.avg e) (nIn + P.length) =
          ((compile (m := m) N e (nIn + P.length)).1, Form.avgF (compile (m := m) N e (nIn + P.length)).2) := rfl
      rw [hc]
      refine ⟨Form.supp_avgF s₁, ?_⟩
      rw [Form.evalN_avgF, h₁]; rfl
  | .clip e, P => by
      obtain ⟨s₁, h₁⟩ := compile_correct N u σ e P
      set l := (compile (m := m) N e (nIn + P.length)).1
      set F := (compile (m := m) N e (nIn + P.length)).2
      have hc : compile (m := m) N (.clip e) (nIn + P.length) = (l ++ [F], Form.var (nIn + P.length + l.length)) :=
        rfl
      rw [hc]
      refine ⟨Form.supp_var (by simp <;> omega), ?_⟩
      rw [Form.evalN_var _ _ (by simp <;> omega)]
      have hidx : nIn + P.length + l.length = nIn + (P.length + l.length) := by omega
      rw [hidx, vals_ins _ _ _ (by simp)]
      funext i
      simp only [Calc.asem]
      congr 1
      have hget : (P ++ (l ++ [F])).get ⟨P.length + l.length, by simp⟩ = F := by
        simp [List.getElem_append_right]
      rw [hget, ← hidx, evalN_prefix u σ P l [F] s₁ le_rfl le_rfl, h₁]
  | .un f a b e, P => by
      obtain ⟨s₁, h₁⟩ := compile_correct N u σ e P
      set l := (compile (m := m) N e (nIn + P.length)).1
      set F := (compile (m := m) N e (nIn + P.length)).2
      set n' := nIn + P.length + l.length
      set h : ℚ := (b - a) / N
      set R : List (Form m nSc) := (List.range N).map (fun j => rampForm F a h (j + 1))
      have hc : compile (m := m) N (.un f a b e) (nIn + P.length) =
          (l ++ R, unOut (fun k => Calc.node f a b N k) n' N) := rfl
      rw [hc]
      simp only [List.length_append]
      have hR : R.length = N := by simp [R]
      refine ⟨?_, ?_⟩
      · unfold unOut
        refine Form.supp_add (Form.supp_const _ _) ?_
        rw [hR, ← add_assoc]; exact supp_sumTerms _ _ N
      -- the ramp slots
      have hslot : ∀ j < N, vals (P ++ (l ++ R)) u σ (n' + j) =
          fun i => 2 * ramp a (((b : ℝ) - a) / N) (j + 1) (e.asem N u σ i) - 1 := by
        intro j hj
        have hidx : n' + j = nIn + (P.length + l.length + j) := by simp only [n']; omega
        rw [hidx, vals_ins _ _ _ (by simp [hR]; omega)]
        funext i
        have hget : (P ++ (l ++ R)).get ⟨P.length + l.length + j, by simp [hR]; omega⟩ =
            rampForm F a h (j + 1) := by
          simp only [List.get_eq_getElem]
          rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
          simp [R, show P.length + l.length + j - P.length - l.length = j by omega]
        rw [hget, ← hidx]
        unfold rampForm
        rw [Form.evalN_add, Form.evalN_smul, Form.evalN_const]
        dsimp only
        rw [evalN_prefix u σ P l R s₁ le_rfl (by omega), h₁]
        unfold ramp
        rw [clip01_eq]
        have key : (((2 / h : ℚ) : ℝ) * e.asem N u σ i +
            ((-(2 * (a + (((j + 1 : ℕ) : ℚ) - 1) * h) / h) - 1 : ℚ) : ℝ)) =
            2 * ((e.asem N u σ i - (a + (((j + 1 : ℕ) : ℝ) - 1) * (((b : ℝ) - a) / N))) /
              (((b : ℝ) - a) / N)) - 1 := by
          simp only [h]; push_cast; ring
        rw [key]; ring
      unfold unOut
      rw [Form.evalN_add, Form.evalN_const, evalN_sumTerms _ _ _ _ _ N (by rw [hR]; omega)]
      funext i
      beta_reduce
      have hs : ∀ j ∈ range N, (((Calc.node f a b N (j + 1) - Calc.node f a b N j) / 2 : ℚ) : ℝ) *
          vals (P ++ (l ++ R)) u σ (n' + j) i =
          ((Calc.node f a b N (j + 1) : ℝ) - Calc.node f a b N j) *
            ramp a (((b : ℝ) - a) / N) (j + 1) (e.asem N u σ i) -
          (((Calc.node f a b N (j + 1) - Calc.node f a b N j) / 2 : ℚ) : ℝ) := by
        intro j hj; rw [hslot j (mem_range.1 hj)]; push_cast; ring
      rw [sum_congr rfl hs, sum_sub_distrib]
      simp only [Calc.asem, interp]
      push_cast
      ring

/-! ### Uniformity in the array length

The compiler is one function at every `m`. The *shape* of a form consists of its slot,
average and scalar coefficients, and drops the constant array. `compile_shape` proves that
the compiled instruction shapes, and therefore the program depth and all Lipschitz
coefficients, do not depend on `m`. -/

/-- The dimension-free part of a form. -/
abbrev Shape (nSc : ℕ) := (ℕ → ℚ) × (ℕ → ℚ) × (Fin nSc → ℚ)

def Form.shape (F : Form m nSc) : Shape nSc := (F.pt, F.av, F.sc)

theorem compile_shape (N : ℕ) {m m' : ℕ} :
    ∀ (e : Calc nIn nSc) (n : ℕ),
      (compile (m := m) N e n).1.map Form.shape = (compile (m := m') N e n).1.map Form.shape ∧
      (compile (m := m) N e n).2.shape = (compile (m := m') N e n).2.shape
  | .inp k, n => ⟨rfl, rfl⟩
  | .sc k, n => ⟨rfl, rfl⟩
  | .cst c, n => ⟨rfl, rfl⟩
  | .add e₁ e₂, n => by
      obtain ⟨a₁, b₁⟩ := compile_shape N e₁ n
      have hl : (compile (m := m) N e₁ n).1.length = (compile (m := m') N e₁ n).1.length := by
        simpa using congrArg List.length a₁
      obtain ⟨a₂, b₂⟩ := compile_shape (m := m) (m' := m') N e₂
        (n + (compile (m := m) N e₁ n).1.length)
      simp only [compile, List.map_append]
      rw [← hl, a₁, a₂]
      refine ⟨rfl, ?_⟩
      simp only [Form.shape, Form.add, Prod.mk.injEq] at b₁ b₂ ⊢
      exact ⟨by rw [b₁.1, b₂.1], by rw [b₁.2.1, b₂.2.1], by rw [b₁.2.2, b₂.2.2]⟩
  | .smul q e, n => by
      obtain ⟨a, b⟩ := compile_shape (m := m) (m' := m') N e n
      simp only [compile]
      refine ⟨a, ?_⟩
      simp only [Form.shape, Form.smul, Prod.mk.injEq] at b ⊢
      exact ⟨by rw [b.1], by rw [b.2.1], by rw [b.2.2]⟩
  | .clip e, n => by
      obtain ⟨a, b⟩ := compile_shape (m := m) (m' := m') N e n
      have hl : (compile (m := m) N e n).1.length = (compile (m := m') N e n).1.length := by
        simpa using congrArg List.length a
      simp only [compile, List.map_append, List.map_cons, List.map_nil]
      rw [a, b, hl]
      exact ⟨rfl, rfl⟩
  | .avg e, n => by
      obtain ⟨a, b⟩ := compile_shape (m := m) (m' := m') N e n
      simp only [compile]
      refine ⟨a, ?_⟩
      simp only [Form.shape, Form.avgF, Prod.mk.injEq] at b ⊢
      exact ⟨trivial, by rw [b.1, b.2.1], b.2.2⟩
  | .un f a b e, n => by
      obtain ⟨a', b'⟩ := compile_shape (m := m) (m' := m') N e n
      have hl : (compile (m := m) N e n).1.length = (compile (m := m') N e n).1.length := by
        simpa using congrArg List.length a'
      simp only [compile, List.map_append, List.map_map]
      rw [a', hl]
      refine ⟨?_, ?_⟩
      · congr 1
        apply List.map_congr_left
        intro j _
        simp only [Function.comp, Form.shape, rampForm, Form.add, Form.smul, Form.const,
          Prod.mk.injEq] at b' ⊢
        exact ⟨by rw [b'.1], by rw [b'.2.1], by rw [b'.2.2]⟩
      · simp only [Form.shape, unOut, Form.add, Form.const]
        have key : ∀ (q : ℕ → ℚ) (n' : ℕ) (k : ℕ),
            (sumTerms (m := m) (nSc := nSc) q n' k).shape = (sumTerms (m := m') q n' k).shape := by
          intro q n' k
          induction k with
          | zero => rfl
          | succ k ih =>
            simp only [sumTerms, Form.shape, Form.add, Form.smul, Form.var, Prod.mk.injEq] at ih ⊢
            exact ⟨by rw [ih.1], by rw [ih.2.1], by rw [ih.2.2]⟩
        have := key (fun k => Calc.node f a b N k) (n + (compile (m := m') N e n).1.length) N
        simp only [Form.shape, Prod.mk.injEq] at this
        rw [this.1, this.2.1, this.2.2]

/-- The program depth is uniform. -/
theorem compile_length (N : ℕ) (e : Calc nIn nSc) (n : ℕ) {m m' : ℕ} :
    (compile (m := m) N e n).1.length = (compile (m := m') N e n).1.length := by
  simpa using congrArg List.length (compile_shape (nIn := nIn) N e n (m := m) (m' := m')).1

end Lemmata.PolyhedralPPAD.Logical

namespace Lemmata.PolyhedralPPAD.Logical

variable {m nSc nIn : ℕ}

/-! ### From instruction lists to `Prog` -/

/-- The `Aff` of a form on the first `n` slots. -/
def Form.toAff (F : Form m nSc) (n : ℕ) : Aff m n nSc :=
  ⟨fun s => F.pt s.val, fun s => F.av s.val, F.sc, F.cst⟩

lemma Form.toAff_eval (F : Form m nSc) (n : ℕ) (w : Fin n → Fin m → ℝ) (σ : Fin nSc → ℝ) :
    (F.toAff n).eval w σ = F.eval n w σ := by
  funext i
  simp only [Aff.eval, Form.eval, Form.toAff, sum_add_distrib]

lemma Prog.slots_apply {nOut : ℕ} (P : Prog m nIn nSc nOut) (u : Fin nIn → Fin m → ℝ)
    (U : Fin P.nF → Fin m → ℝ) (s : Fin (nIn + P.nF)) :
    P.slots u U s = if hs : s.val < nIn then u ⟨s.val, hs⟩ else
      U ⟨s.val - nIn, by have := s.isLt; omega⟩ := by
  unfold Prog.slots
  split_ifs with hs
  · have : s = Fin.castAdd P.nF ⟨s.val, hs⟩ := Fin.ext rfl
    conv_lhs => rw [this]
    rw [Fin.append_left]
  · have : s = Fin.natAdd nIn ⟨s.val - nIn, by have := s.isLt; omega⟩ :=
      Fin.ext (by simp; omega)
    conv_lhs => rw [this]
    rw [Fin.append_right]

/-- The program of an instruction list with output forms. -/
def toProg (ins : List (Form m nSc)) {k : ℕ} (outs : Fin k → Form m nSc) : Prog m nIn nSc k where
  nF := ins.length
  inp j := (ins.get j).toAff (nIn + j)
  out o := (outs o).toAff (nIn + ins.length)

lemma l2_eq_zero {x : Fin m → ℝ} (h : l2 x ≤ 0) : x = 0 := by
  have h0 : l2 x = 0 := le_antisymm h (l2_nonneg x)
  have : dot x x = 0 := by rw [← l2_sq, h0]; ring
  unfold dot at this
  funext i
  have hi := (sum_eq_zero_iff_of_nonneg (fun i _ => mul_self_nonneg (x i))).1 this i (mem_univ _)
  simpa using hi

/-- Exact evaluations are unique. -/
lemma Prog.exact_unique {nOut : ℕ} (P : Prog m nIn nSc nOut) (u : Fin nIn → Fin m → ℝ)
    (σ : Fin nSc → ℝ) {U V : Fin P.nF → Fin m → ℝ} (hU : P.IsExact u σ U)
    (hV : P.IsExact u σ V) : U = V := by
  funext j
  have h := P.stability u σ U V hV le_rfl (fun j => by
    have : (U j - fun i => clip (P.L u σ U j i)) = 0 := by
      funext i; simp [← hU j i]
    rw [this]; simp [l2, dot]) j
  rw [zero_mul] at h
  exact sub_eq_zero.1 (l2_eq_zero h)

lemma toProg_isExact (ins : List (Form m nSc)) {k : ℕ} (outs : Fin k → Form m nSc)
    (u : Fin nIn → Fin m → ℝ) (σ : Fin nSc → ℝ) :
    (toProg (nIn := nIn) ins outs).IsExact u σ (fun j => vals ins u σ (nIn + j.val)) := by
  intro j i
  have hj : j.val < ins.length := j.isLt
  rw [show (fun j : Fin (toProg (nIn := nIn) ins outs).nF => vals ins u σ (nIn + j.val)) j =
    vals ins u σ (nIn + j.val) from rfl, vals_ins _ _ _ hj]
  unfold Prog.L
  show clip ((ins.get ⟨j, hj⟩).evalN (nIn + j) (vals ins u σ) σ i) = clip (_ : ℝ)
  congr 1
  refine Eq.symm ((congrFun (Form.toAff_eval (ins.get j) (nIn + j) _ σ) i).trans ?_)
  unfold Form.evalN
  congr 2
  funext s
  rw [Prog.pre_slots]
  split_ifs with hs
  · rw [vals_inp _ _ _ hs]
  · dsimp only; congr 1; omega

theorem toProg_exact (ins : List (Form m nSc)) {k : ℕ} (outs : Fin k → Form m nSc)
    (u : Fin nIn → Fin m → ℝ) (σ : Fin nSc → ℝ) :
    (toProg (nIn := nIn) ins outs).exact u σ = fun j => vals ins u σ (nIn + j.val) :=
  Prog.exact_unique _ u σ (Prog.exact_isExact _ u σ) (toProg_isExact ins outs u σ)

theorem toProg_output (ins : List (Form m nSc)) {k : ℕ} (outs : Fin k → Form m nSc)
    (u : Fin nIn → Fin m → ℝ) (σ : Fin nSc → ℝ) (o : Fin k) :
    (toProg (nIn := nIn) ins outs).output u σ ((toProg (nIn := nIn) ins outs).exact u σ) o =
      (outs o).evalN (nIn + ins.length) (vals ins u σ) σ := by
  rw [toProg_exact]
  unfold Prog.output
  refine (Form.toAff_eval (outs o) (nIn + ins.length) _ σ).trans ?_
  unfold Form.evalN
  congr 1
  funext s
  rw [Prog.slots_apply]
  split_ifs with hs
  · rw [vals_inp _ _ _ hs]
  · dsimp only; congr 1; omega

/-- Lipschitz weight of a shape on the first `n` slots. -/
noncomputable def shapeLip (A : Shape nSc) (n : ℕ) : ℝ :=
  ∑ s ∈ range n, (|(A.1 s : ℝ)| + |(A.2.1 s : ℝ)|)

/-- **The stability constant is a function of the shapes.** -/
theorem toProg_C (ins : List (Form m nSc)) {k : ℕ} (outs : Fin k → Form m nSc) :
    (toProg (nIn := nIn) ins outs).C =
      ∑ j ∈ range (ins.map Form.shape).length,
        shapeLip ((ins.map Form.shape).getD j (fun _ => 0, fun _ => 0, fun _ => 0)) (nIn + j) := by
  unfold Prog.C
  rw [List.length_map, ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun j _ => ?_
  unfold Aff.lipC shapeLip
  rw [← Fin.sum_univ_eq_sum_range (fun s => |((((ins.map Form.shape).getD j.val
    (fun _ => 0, fun _ => 0, fun _ => 0)).1 s : ℚ) : ℝ)| + _)]
  refine sum_congr rfl fun s _ => ?_
  have hj : j.val < (ins.map Form.shape).length := by
    rw [List.length_map]; exact j.isLt
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some,
    List.getElem_map]
  rfl

/-- Uniform stability constant: two instruction lists with equal shapes give programs with
equal constants, whatever the array lengths. -/
theorem toProg_C_uniform {m m' k k' : ℕ} (ins : List (Form m nSc)) (ins' : List (Form m' nSc))
    (outs : Fin k → Form m nSc) (outs' : Fin k' → Form m' nSc)
    (h : ins.map Form.shape = ins'.map Form.shape) :
    (toProg (nIn := nIn) ins outs).C = (toProg (nIn := nIn) ins' outs').C := by
  rw [toProg_C, toProg_C, h]

end Lemmata.PolyhedralPPAD.Logical
