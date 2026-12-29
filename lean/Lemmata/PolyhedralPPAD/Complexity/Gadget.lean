module

public import Lemmata.PolyhedralPPAD.Complexity.ParseGates

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Gadgets: explicit circuit generators with functional specifications

A gadget `Gad ι κ f` generates, for any offset `o` (the number of wires already present) and
input wires `ins : ι → ℕ`, a list of gate codes (`ParseGates.gcode` format) and output wires
`out o ins : κ → ℕ`, of a fixed number `size` of gates, such that running the codes after any
wire list `w` of length `o` makes the outputs carry `f` of the input values (`spec`). Gates read
only earlier wires (`wf`); wire `0` is always present and is used for constants.

The generators are plain functions of `o` and `ins`: the construction is explicit (uniformity),
and the gate count `size` is a number computed alongside it (circuit size).

* `run`, `val`, `WF`; `run_append`, `length_run`, `val_run_lt`.
* Combinators: `seq` (composition), `par` (side by side), `wire` (rewiring, no gates), `map`,
  `cast`, `vec` (a family over `Fin n`), primitive gates `andG`, `orG`, `notG`, `constG`,
  derived `xorG`, `allG`, `anyG`, `muxG`.
* `toCircuit`: an `m`-to-`m` gadget as a `BooleanCircuit m` with `gateCount = size`;
  **`toCircuit_eval`**: it evaluates as `f`.
-/

namespace Lemmata.PolyhedralPPAD
namespace Circ

open ParseGates

abbrev Code := ℕ × ℕ × ℕ

/-- Run gate codes after the wires `w`. -/
def run (w : List Bool) (gs : List Code) : List Bool := gs.foldl wStep w

/-- The value of wire `k`. -/
def val (w : List Bool) (k : ℕ) : Bool := w.getD k false

lemma run_append (w : List Bool) (a b : List Code) : run w (a ++ b) = run (run w a) b := by
  simp [run, List.foldl_append]

lemma length_run (w : List Bool) (gs : List Code) : (run w gs).length = w.length + gs.length :=
  length_foldl_wStep gs w

lemma val_run_lt (w : List Bool) (gs : List Code) {k : ℕ} (hk : k < w.length) :
    val (run w gs) k = val w k := getD_foldl_wStep gs w k hk

lemma run_cons (w : List Bool) (c : Code) (gs : List Code) :
    run w (c :: gs) = run (w ++ [gEval (val w) c]) gs := rfl

lemma run_nil (w : List Bool) : run w [] = w := rfl

lemma val_append_len (w : List Bool) (b : Bool) : val (w ++ [b]) w.length = b := by
  simp [val, List.getD_eq_getElem?_getD]

lemma val_append_lt (w : List Bool) (b : Bool) {k : ℕ} (hk : k < w.length) :
    val (w ++ [b]) k = val w k := by
  simp [val, List.getD_eq_getElem?_getD, List.getElem?_append_left hk]

/-- Gate `t` of `gs` reads only wires below `o + t`. -/
def WF : ℕ → List Code → Prop
  | _, [] => True
  | o, c :: gs => gBelow o c ∧ WF (o + 1) gs

lemma WF_append {o : ℕ} {a b : List Code} : WF o (a ++ b) ↔ WF o a ∧ WF (o + a.length) b := by
  induction a generalizing o with
  | nil => simp [WF]
  | cons c a ih =>
    simp only [List.cons_append, WF, ih, List.length_cons, and_assoc]
    rw [show o + 1 + a.length = o + (a.length + 1) by omega]

lemma WF_get {o : ℕ} {gs : List Code} (h : WF o gs) (t : ℕ) (ht : t < gs.length) :
    gBelow (o + t) gs[t] := by
  induction gs generalizing o t with
  | nil => simp at ht
  | cons c gs ih =>
    cases t with
    | zero => simpa using h.1
    | succ t =>
      have := ih h.2 t (by simpa using ht)
      simpa [show o + (t + 1) = o + 1 + t by omega] using this

/-! ### Gadgets -/

/-- A gadget computing `f : (ι → Bool) → κ → Bool`. -/
structure Gad (ι κ : Type) (f : (ι → Bool) → κ → Bool) where
  size : ℕ
  code : ℕ → (ι → ℕ) → List Code
  out : ℕ → (ι → ℕ) → κ → ℕ
  len : ∀ o ins, (code o ins).length = size
  wf : ∀ o ins, 0 < o → (∀ i, ins i < o) → WF o (code o ins)
  out_lt : ∀ o ins, 0 < o → (∀ i, ins i < o) → ∀ j, out o ins j < o + size
  spec : ∀ (w : List Bool) ins, 0 < w.length → (∀ i, ins i < w.length) → ∀ j,
    val (run w (code w.length ins)) (out w.length ins j) = f (fun i => val w (ins i)) j

namespace Gad

variable {ι κ μ : Type} {f : (ι → Bool) → κ → Bool}

/-- Change the specification along an equality. -/
def cast (G : Gad ι κ f) {g : (ι → Bool) → κ → Bool} (h : f = g) : Gad ι κ g where
  size := G.size
  code := G.code
  out := G.out
  len := G.len
  wf := G.wf
  out_lt := G.out_lt
  spec := h ▸ G.spec

@[simp] lemma size_cast (G : Gad ι κ f) {g} (h : f = g) : (G.cast h).size = G.size := rfl

/-- Composition. -/
def seq (G₁ : Gad ι κ f) {g : (κ → Bool) → μ → Bool} (G₂ : Gad κ μ g) :
    Gad ι μ (fun x => g (f x)) where
  size := G₁.size + G₂.size
  code o ins := G₁.code o ins ++ G₂.code (o + G₁.size) (G₁.out o ins)
  out o ins := G₂.out (o + G₁.size) (G₁.out o ins)
  len o ins := by simp [G₁.len, G₂.len]
  wf o ins ho hi := by
    rw [WF_append, G₁.len]
    exact ⟨G₁.wf o ins ho hi, G₂.wf _ _ (by omega) (G₁.out_lt o ins ho hi)⟩
  out_lt o ins ho hi j := by
    have := G₂.out_lt (o + G₁.size) (G₁.out o ins) (by omega) (G₁.out_lt o ins ho hi) j
    omega
  spec w ins hw hi j := by
    have hl : (run w (G₁.code w.length ins)).length = w.length + G₁.size := by
      rw [length_run, G₁.len]
    have hi' : ∀ k, G₁.out w.length ins k < (run w (G₁.code w.length ins)).length := fun k => by
      rw [hl]; exact G₁.out_lt _ _ hw hi k
    rw [run_append, ← hl, G₂.spec _ _ (by omega) hi']
    congr 1
    funext k
    exact G₁.spec w ins hw hi k

@[simp] lemma size_seq (G₁ : Gad ι κ f) {g : (κ → Bool) → μ → Bool} (G₂ : Gad κ μ g) :
    (G₁.seq G₂).size = G₁.size + G₂.size := rfl

/-- Side by side, on the same inputs. -/
def par (G₁ : Gad ι κ f) {g : (ι → Bool) → μ → Bool} (G₂ : Gad ι μ g) :
    Gad ι (κ ⊕ μ) (fun x => Sum.elim (f x) (g x)) where
  size := G₁.size + G₂.size
  code o ins := G₁.code o ins ++ G₂.code (o + G₁.size) ins
  out o ins := Sum.elim (G₁.out o ins) (G₂.out (o + G₁.size) ins)
  len o ins := by simp [G₁.len, G₂.len]
  wf o ins ho hi := by
    rw [WF_append, G₁.len]
    exact ⟨G₁.wf o ins ho hi, G₂.wf _ _ (by omega) fun i => by have := hi i; omega⟩
  out_lt o ins ho hi j := by
    cases j with
    | inl j => have := G₁.out_lt o ins ho hi j; simp only [Sum.elim_inl]; omega
    | inr j =>
      have := G₂.out_lt (o + G₁.size) ins (by omega) (fun i => by have := hi i; omega) j
      simp only [Sum.elim_inr]; omega
  spec w ins hw hi j := by
    have hl : (run w (G₁.code w.length ins)).length = w.length + G₁.size := by
      rw [length_run, G₁.len]
    have hi' : ∀ k, ins k < (run w (G₁.code w.length ins)).length := fun k => by
      rw [hl]; have := hi k; omega
    rw [run_append]
    cases j with
    | inl j =>
      simp only [Sum.elim_inl]
      rw [val_run_lt _ _ (by rw [hl]; exact G₁.out_lt _ _ hw hi j), G₁.spec w ins hw hi j]
    | inr j =>
      simp only [Sum.elim_inr]
      rw [← hl, G₂.spec _ _ (by omega) hi' j]
      congr 1
      funext k
      exact val_run_lt _ _ (hi k)

@[simp] lemma size_par (G₁ : Gad ι κ f) {g : (ι → Bool) → μ → Bool} (G₂ : Gad ι μ g) :
    (G₁.par G₂).size = G₁.size + G₂.size := rfl

end Gad

variable {ι κ μ : Type}

/-- Rewiring: no gates. -/
def wire (r : κ → ι) : Gad ι κ (fun x j => x (r j)) where
  size := 0
  code _ _ := []
  out _ ins j := ins (r j)
  len _ _ := rfl
  wf _ _ _ _ := trivial
  out_lt _ _ _ hi j := by have := hi (r j); omega
  spec _ _ _ _ _ := rfl

@[simp] lemma size_wire (r : κ → ι) : (wire r).size = 0 := rfl

namespace Gad

variable {f : (ι → Bool) → κ → Bool}

/-- Relabel (select) outputs. -/
def map (G : Gad ι κ f) (r : μ → κ) : Gad ι μ (fun x j => f x (r j)) := G.seq (wire r)

@[simp] lemma size_map (G : Gad ι κ f) (r : μ → κ) : (G.map r).size = G.size := by
  simp [map]

/-- Precompose with a rewiring of the inputs. -/
def pre {g' : (κ → Bool) → μ → Bool} (G : Gad κ μ g') (r : κ → ι) : Gad ι μ (fun x => g' (fun i => x (r i))) :=
  (wire r).seq G

@[simp] lemma size_pre {g' : (κ → Bool) → μ → Bool} (G : Gad κ μ g') (r : κ → ι) :
    (G.pre r).size = G.size := by simp [pre]

end Gad

/-! ### Primitive gates -/

/-- The semantics of a single gate code `(t, a, b)`. -/
def g1 (t : ℕ) (u v : Bool) : Bool := if t = 0 then u && v else if t = 1 then u || v else !u

/-- A single gate with code `(t, ins a, ins b)`. -/
def gate1 (t : ℕ) (a b : ι) : Gad ι Unit (fun x _ => g1 t (x a) (x b)) where
  size := 1
  code _ ins := [(t, ins a, ins b)]
  out o _ _ := o
  len _ _ := rfl
  wf o ins _ hi := by simp only [WF, gBelow]; exact ⟨⟨hi a, hi b⟩, trivial⟩
  out_lt _ _ _ _ _ := by omega
  spec w ins _ hi _ := by
    rw [run_cons, run_nil, val_append_len]
    rfl

/-- `x a ∧ x b`. -/
def andG (a b : ι) : Gad ι Unit (fun x _ => x a && x b) :=
  (gate1 0 a b).cast (by funext x _; simp [g1])

/-- `x a ∨ x b`. -/
def orG (a b : ι) : Gad ι Unit (fun x _ => x a || x b) :=
  (gate1 1 a b).cast (by funext x _; simp [g1])

/-- `¬ x a`. -/
def notG (a : ι) : Gad ι Unit (fun x _ => !x a) :=
  (gate1 2 a a).cast (by funext x _; simp [g1])

@[simp] lemma size_andG (a b : ι) : (andG a b).size = 1 := rfl
@[simp] lemma size_orG (a b : ι) : (orG a b).size = 1 := rfl
@[simp] lemma size_notG (a : ι) : (notG a).size = 1 := rfl

/-- The constant `false`: `w₀ ∧ ¬ w₀` on the always-present wire `0`. -/
def falseG : Gad ι Unit (fun _ _ => false) where
  size := 2
  code o _ := [(2, 0, 0), (0, 0, o)]
  out o _ _ := o + 1
  len _ _ := rfl
  wf o _ ho _ := ⟨⟨ho, ho⟩, ⟨Nat.succ_pos o, Nat.lt_succ_self o⟩, trivial⟩
  out_lt _ _ _ _ _ := by omega
  spec w _ hw _ _ := by
    rw [run_cons, run_cons, run_nil]
    have h1 : w.length + 1 = (w ++ [gEval (val w) (2, 0, 0)]).length := by simp
    rw [h1, val_append_len]
    simp only [gEval, val_append_lt _ _ hw, val_append_len]
    simp

/-- A constant. -/
def constG (b : Bool) : Gad ι Unit (fun _ _ => b) :=
  if hb : b then (falseG.seq (notG ())).cast (by funext _ _; simp [hb]) else
    falseG.cast (by funext _ _; simp [hb])

lemma size_constG_le (b : Bool) : (constG (ι := ι) b).size ≤ 3 := by
  unfold constG; split <;> simp [falseG]

/-! ### Families -/

/-- The empty gadget. -/
def nilG (f : (ι → Bool) → κ → Bool) (hκ : IsEmpty κ) : Gad ι κ f where
  size := 0
  code _ _ := []
  out _ _ j := hκ.elim j
  len _ _ := rfl
  wf _ _ _ _ := trivial
  out_lt _ _ _ _ j := hκ.elim j
  spec _ _ _ _ j := hκ.elim j

/-- A family of gadgets over `Fin n`, side by side. -/
def vec : (n : ℕ) → {f : Fin n → (ι → Bool) → κ → Bool} → ((i : Fin n) → Gad ι κ (f i)) →
    Gad ι (Fin n × κ) (fun x p => f p.1 x p.2)
  | 0, _, _ => nilG _ ⟨fun p => p.1.elim0⟩
  | n + 1, f, G =>
    (((G 0).par (vec n (fun i => G i.succ))).map
      (fun p : Fin (n + 1) × κ => Fin.cases (Sum.inl p.2) (fun i => Sum.inr (i, p.2)) p.1)).cast
      (by
        funext x p
        obtain ⟨i, j⟩ := p
        cases i using Fin.cases <;> rfl)

lemma size_vec : (n : ℕ) → {f : Fin n → (ι → Bool) → κ → Bool} → (G : (i : Fin n) → Gad ι κ (f i)) →
    (vec n G).size = ∑ i, (G i).size
  | 0, _, _ => rfl
  | n + 1, f, G => by
    rw [Fin.sum_univ_succ, ← size_vec n (fun i => G i.succ)]
    simp [vec]

/-! ### Derived gates -/

/-- `x a ⊕ x b`: `(a ∨ b) ∧ ¬(a ∧ b)`. -/
def xorG (a b : ι) : Gad ι Unit (fun x _ => xor (x a) (x b)) :=
  (((orG a b).par (andG a b)).seq
    (((wire (fun _ : Unit => Sum.inl ())).par (notG (Sum.inr ()))).seq
      (andG (Sum.inl ()) (Sum.inr ())))).cast
    (by funext x _; cases x a <;> cases x b <;> rfl)

@[simp] lemma size_xorG (a b : ι) : (xorG a b).size = 4 := rfl

/-- `if x s then x a else x b`: `(s ∧ a) ∨ (¬s ∧ b)`. -/
def muxG (s a b : ι) : Gad ι Unit (fun x _ => if x s then x a else x b) :=
  (((andG s a).par (((notG s).par (wire (fun _ : Unit => b))).seq
    (andG (Sum.inl ()) (Sum.inr ())))).seq (orG (Sum.inl ()) (Sum.inr ()))).cast (by
      funext x _
      cases x s <;> cases x a <;> simp)

@[simp] lemma size_muxG (s a b : ι) : (muxG s a b).size = 4 := rfl

@[simp] lemma size_falseG : (falseG (ι := ι)).size = 2 := rfl

/-- Conjunction of all inputs. -/
def allG : (k : ℕ) → Gad (Fin k) Unit (fun x _ => decide (∀ i, x i = true))
  | 0 => (constG true).cast (by funext x _; simp)
  | k + 1 => (((wire (fun _ : Unit => (0 : Fin (k + 1)))).par ((allG k).pre Fin.succ)).seq
      (andG (Sum.inl ()) (Sum.inr ()))).cast (by
        funext x _
        simp [Fin.forall_fin_succ])

/-- Disjunction of all inputs. -/
def anyG : (k : ℕ) → Gad (Fin k) Unit (fun x _ => decide (∃ i, x i = true))
  | 0 => (constG false).cast (by funext x _; simp)
  | k + 1 => (((wire (fun _ : Unit => (0 : Fin (k + 1)))).par ((anyG k).pre Fin.succ)).seq
      (orG (Sum.inl ()) (Sum.inr ()))).cast (by
        funext x _
        simp [Fin.exists_fin_succ])

lemma size_allG : (k : ℕ) → (allG k).size ≤ k + 3
  | 0 => size_constG_le _
  | k + 1 => by
    have := size_allG k
    simp only [allG, Gad.size_cast, Gad.size_seq, Gad.size_par, size_wire, Gad.size_pre, size_andG]
    omega

lemma size_anyG : (k : ℕ) → (anyG k).size ≤ k + 3
  | 0 => size_constG_le _
  | k + 1 => by
    have := size_anyG k
    simp only [anyG, Gad.size_cast, Gad.size_seq, Gad.size_par, size_wire, Gad.size_pre, size_orG]
    omega

/-! ### Circuits -/

/-- A gate code as a gate of `BooleanCircuit` (wire indices clamped below `k`). -/
def mkGate (k : ℕ) (hk : 0 < k) (c : Code) : BooleanGate (Fin k) :=
  if c.1 = 0 then .and ⟨min c.2.1 (k - 1), by omega⟩ ⟨min c.2.2 (k - 1), by omega⟩
  else if c.1 = 1 then .or ⟨min c.2.1 (k - 1), by omega⟩ ⟨min c.2.2 (k - 1), by omega⟩
  else .not ⟨min c.2.1 (k - 1), by omega⟩

lemma gEval_mkGate {k : ℕ} (hk : 0 < k) {c : Code} (h : gBelow k c) (v : ℕ → Bool) :
    gEval v (gcode (mkGate k hk c)) = gEval v c := by
  obtain ⟨t, a, b⟩ := c
  simp only [gBelow] at h
  have ha : min a (k - 1) = a := min_eq_left (by omega)
  have hb : min b (k - 1) = b := min_eq_left (by omega)
  unfold mkGate
  by_cases h0 : t = 0
  · simp [h0, gcode, gEval, ha, hb]
  · by_cases h1 : t = 1
    · simp [h1, gcode, gEval, ha, hb]
    · simp [h0, h1, gcode, gEval, ha]

lemma run_congr : {w : List Bool} → {gs gs' : List Code} → gs.length = gs'.length →
    (∀ t (h₁ : t < gs.length) (h₂ : t < gs'.length) (v : ℕ → Bool),
      gEval v gs[t] = gEval v gs'[t]) → run w gs = run w gs'
  | _, [], [], _, _ => rfl
  | _, [], _ :: _, hl, _ => by simp at hl
  | _, _ :: _, [], hl, _ => by simp at hl
  | w, c :: gs, c' :: gs', hl, h => by
    have h0 := h 0 (by simp) (by simp) (val w)
    simp only [List.getElem_cons_zero] at h0
    rw [run_cons, run_cons, h0]
    exact run_congr (by simpa using hl) fun t h₁ h₂ v => h (t + 1) (by simpa using h₁)
      (by simpa using h₂) v

/-- **An `m`-to-`m` gadget as a Boolean circuit**, with `gateCount = size`. -/
def toCircuit {m : ℕ} (hm : 0 < m) {f : (Fin m → Bool) → Fin m → Bool}
    (G : Gad (Fin m) (Fin m) f) : BooleanCircuit m where
  gateCount := G.size
  gate i := mkGate (m + i.val) (by omega) ((G.code m Fin.val).getD i.val (0, 0, 0))
  output j := ⟨G.out m Fin.val j, G.out_lt m Fin.val hm (fun i => i.isLt) j⟩

@[simp] lemma gateCount_toCircuit {m : ℕ} (hm : 0 < m) {f : (Fin m → Bool) → Fin m → Bool}
    (G : Gad (Fin m) (Fin m) f) : (toCircuit hm G).gateCount = G.size := rfl

/-- **The circuit of a gadget evaluates as its specification.** -/
theorem toCircuit_eval {m : ℕ} (hm : 0 < m) {f : (Fin m → Bool) → Fin m → Bool}
    (G : Gad (Fin m) (Fin m) f) : (toCircuit hm G).eval = f := by
  funext x j
  have hw : (List.ofFn x).length = m := by simp
  have hgs : wiresD (gcodes (toCircuit hm G)) (List.ofFn x) =
      run (List.ofFn x) (G.code m Fin.val) := by
    show run _ _ = run _ _
    have hwf := G.wf m Fin.val hm (fun i => i.isLt)
    refine run_congr (by rw [length_gcodes, G.len]; rfl) fun t h₁ h₂ v => ?_
    have ht : t < G.size := by rw [← G.len m Fin.val]; exact h₂
    rw [gcodes_get _ t ht]
    simp only [toCircuit]
    rw [List.getD_eq_getElem _ _ h₂]
    exact gEval_mkGate _ (WF_get hwf t h₂) v
  simp only [BooleanCircuit.eval]
  rw [← wiresD_eq _ x _ ((toCircuit hm G).output j).isLt, hgs]
  have := G.spec (List.ofFn x) Fin.val (by omega) (fun i => by omega) j
  rw [hw] at this
  simp only [toCircuit]
  rw [show (run (List.ofFn x) (G.code m Fin.val)).getD (G.out m Fin.val j) false =
    val (run (List.ofFn x) (G.code m Fin.val)) (G.out m Fin.val j) from rfl, this]
  congr 1
  funext i
  simp [val, List.getD_eq_getElem?_getD]

end Circ
end Lemmata.PolyhedralPPAD
