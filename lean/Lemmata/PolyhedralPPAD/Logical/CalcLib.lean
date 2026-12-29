module

public import Lemmata.PolyhedralPPAD.Logical.Calc

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# A combinator library for calculations

Manuscript: Section 6 ("a calculation is a fixed finite sequence of layers") and the first
paragraph of Section 8 (products through squares, unary continuous functions).

All combinators are closed terms of `Calc nIn nSc`; none depends on the array length `m`.
Unary functions are applied on the fixed interval `[−BIG, BIG]` (`U`), products are
`ab = ((a+b)² − (a−b)²)/4` with the squares as unary nodes (`mul`). `Ev e f` says that `e`
evaluates to the array `f` at the inputs `(u, σ)`. Each combinator has an evaluation lemma,
exact as soon as its arguments stay in `[−BIG, BIG]`, and a well-formedness lemma.
-/

open Finset

namespace Lemmata.PolyhedralPPAD.Logical.Calc

/-- The common clamp radius of all unary nodes. -/
def BIG : ℚ := 10 ^ 60

lemma BIG_pos : (0 : ℝ) < (BIG : ℝ) := by unfold BIG; norm_num

variable {nIn nSc : ℕ}

def sub (a b : Calc nIn nSc) : Calc nIn nSc := add a (smul (-1) b)

/-- A unary continuous function, applied on `[−BIG, BIG]`. -/
def U (f : ℝ → ℝ) (e : Calc nIn nSc) : Calc nIn nSc := un f (-BIG) BIG e

/-- The product through squares. -/
def mul (a b : Calc nIn nSc) : Calc nIn nSc :=
  smul (1 / 4) (sub (U (fun z => z ^ 2) (add a b)) (U (fun z => z ^ 2) (sub a b)))

/-- `clip₀₁` as one clip. -/
def clip01C (e : Calc nIn nSc) : Calc nIn nSc :=
  smul (1 / 2) (add (clip (add (smul 2 e) (cst (-1)))) (cst 1))

/-! ### Well-formedness -/

lemma WF_sub {a b : Calc nIn nSc} (ha : a.WF) (hb : b.WF) : (sub a b).WF := ⟨ha, hb⟩

lemma WF_U {f : ℝ → ℝ} (hf : Continuous f) {e : Calc nIn nSc} (he : e.WF) : (U f e).WF :=
  ⟨by unfold BIG; norm_num, hf.continuousOn, he⟩

lemma WF_mul {a b : Calc nIn nSc} (ha : a.WF) (hb : b.WF) : (mul a b).WF :=
  WF_sub (WF_U (continuous_pow 2) ⟨ha, hb⟩) (WF_U (continuous_pow 2) (WF_sub ha hb))

lemma WF_clip01C {e : Calc nIn nSc} (he : e.WF) : (clip01C e).WF := ⟨⟨he, trivial⟩, trivial⟩

/-! ### Evaluation -/

section Ev

variable {m : ℕ} (u : Fin nIn → Fin m → ℝ) (σ : Fin nSc → ℝ)

/-- `e` evaluates to `f`. -/
def Ev (e : Calc nIn nSc) (f : Fin m → ℝ) : Prop := e.sem u σ = f

variable {u σ}

lemma ev_inp (k : Fin nIn) : Ev u σ (inp k) (u k) := rfl
lemma ev_sc (k : Fin nSc) : Ev u σ (sc k) (fun _ => σ k) := rfl
lemma ev_cst (c : ℚ) : Ev u σ (cst c) (fun _ => (c : ℝ)) := rfl

lemma ev_add {a b : Calc nIn nSc} {f g : Fin m → ℝ} (ha : Ev u σ a f) (hb : Ev u σ b g) :
    Ev u σ (add a b) (fun i => f i + g i) := by
  unfold Ev at *; simp only [sem, ha, hb]

lemma ev_smul (q : ℚ) {a : Calc nIn nSc} {f : Fin m → ℝ} (ha : Ev u σ a f) :
    Ev u σ (smul q a) (fun i => (q : ℝ) * f i) := by
  unfold Ev at *; simp only [sem, ha]

lemma ev_sub {a b : Calc nIn nSc} {f g : Fin m → ℝ} (ha : Ev u σ a f) (hb : Ev u σ b g) :
    Ev u σ (sub a b) (fun i => f i - g i) := by
  unfold Ev at *; unfold sub; simp only [sem, ha, hb]; funext i; push_cast; ring

lemma ev_clip {a : Calc nIn nSc} {f : Fin m → ℝ} (ha : Ev u σ a f) :
    Ev u σ (clip a) (fun i => Logical.clip (f i)) := by
  unfold Ev at *; simp only [sem, ha]

lemma ev_avg {a : Calc nIn nSc} {f : Fin m → ℝ} (ha : Ev u σ a f) :
    Ev u σ (avg a) (fun _ => Logical.avg f) := by
  unfold Ev at *; simp only [sem, ha]

lemma ev_U {g : ℝ → ℝ} {a : Calc nIn nSc} {f : Fin m → ℝ} (ha : Ev u σ a f)
    (hb : ∀ i, |f i| ≤ BIG) : Ev u σ (U g a) (fun i => g (f i)) := by
  unfold Ev at *; unfold U; simp only [sem, ha]
  funext i
  have := abs_le.1 (hb i)
  unfold clampI
  push_cast at this ⊢
  rw [min_eq_right this.2, max_eq_right this.1]

lemma ev_mul {a b : Calc nIn nSc} {f g : Fin m → ℝ} (ha : Ev u σ a f) (hb : Ev u σ b g)
    (hfg : ∀ i, |f i| + |g i| ≤ BIG) : Ev u σ (mul a b) (fun i => f i * g i) := by
  have h1 := ev_U (g := fun z => z ^ 2) (ev_add ha hb) fun i =>
    (abs_add_le _ _).trans (hfg i)
  have h2 := ev_U (g := fun z => z ^ 2) (ev_sub ha hb) fun i =>
    (abs_sub _ _).trans (hfg i)
  have := ev_smul (1 / 4) (ev_sub h1 h2)
  unfold mul; unfold Ev at this ⊢; rw [this]
  funext i; push_cast; ring

lemma ev_clip01 {a : Calc nIn nSc} {f : Fin m → ℝ} (ha : Ev u σ a f) :
    Ev u σ (clip01C a) (fun i => clip01 (f i)) := by
  have := ev_smul (1 / 2) (ev_add (ev_clip (ev_add (ev_smul 2 ha) (ev_cst (-1)))) (ev_cst 1))
  unfold clip01C; unfold Ev at this ⊢; rw [this]
  funext i; rw [clip01_eq]; push_cast; ring_nf

lemma Ev.congr {e : Calc nIn nSc} {f g : Fin m → ℝ} (h : Ev u σ e f) (hfg : f = g) :
    Ev u σ e g := hfg ▸ h

end Ev

end Lemmata.PolyhedralPPAD.Logical.Calc
