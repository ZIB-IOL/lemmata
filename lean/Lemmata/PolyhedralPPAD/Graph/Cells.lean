module

public import Lemmata.PolyhedralPPAD.Complexity.EndOfLine
public import Lemmata.PolyhedralPPAD.Graph.Local

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Cells of a circuit transcript

Manuscript: proof of `lem:graph` ("write the circuits with fan-in two, with separate input
cells and with separate output copies of their terminal gates").

A circuit `C` with `n` inputs has `cc C = n + g + n` cells: the `n + g` wires (inputs, then
gates) followed by `n` output copies. `cv C src rd k` is the value cell `k` *should* have:
* an input cell copies `src`;
* a gate cell applies its gate to earlier cells;
* an output copy copies its terminal wire.

`cv_congr`: it reads only cells with smaller index. `cvLoc` exhibits the at most two bits
read, as three addresses and a Boolean function (`cvLoc_eval`). `tv C x` is the full
transcript on input `x`. It is the unique fixed point (`tv_fix`, `cv_wire`), and its output
copies are `C.eval x` (`tv_out`).
-/

namespace Lemmata.PolyhedralPPAD.LG

variable {n : ℕ}

/-- Number of cells. -/
def cc (C : BooleanCircuit n) : ℕ := n + C.gateCount + n

section
variable (C : BooleanCircuit n)

/-- Input cell `j`. -/
def inC (j : Fin n) : Fin (cc C) := ⟨j.val, by unfold cc; omega⟩
/-- Output copy `j`. -/
def ocC (j : Fin n) : Fin (cc C) := ⟨n + C.gateCount + j.val, by unfold cc; omega⟩
/-- The cell of a wire. -/
def wC (w : Fin (n + C.gateCount)) : Fin (cc C) := ⟨w.val, by unfold cc; omega⟩

/-- The value a cell should have. -/
def cv (src : Fin n → Bool) (rd : Fin (cc C) → Bool) (k : Fin (cc C)) : Bool :=
  if h1 : k.val < n then src ⟨k.val, h1⟩
  else if h2 : k.val < n + C.gateCount then
    (C.gate ⟨k.val - n, by omega⟩).eval (fun w => rd ⟨w.val, by
      have := w.isLt; unfold cc; omega⟩)
  else rd (wC C (C.output ⟨k.val - n - C.gateCount, by have := k.isLt; unfold cc at this; omega⟩))

lemma gate_eval_congr {V : Type} (g : BooleanGate V) {v v' : V → Bool} (h : ∀ w, v w = v' w) :
    g.eval v = g.eval v' := by
  cases g <;> simp [BooleanGate.eval, h]

/-- `cv` reads only cells with smaller index. -/
lemma cv_congr {src : Fin n → Bool} {rd rd' : Fin (cc C) → Bool} (k : Fin (cc C))
    (h : ∀ c : Fin (cc C), c.val < k.val → rd c = rd' c) : cv C src rd k = cv C src rd' k := by
  unfold cv
  split_ifs with h1 h2
  · rfl
  · exact gate_eval_congr _ fun w => h _ (by
      have := w.isLt; simp only [Fin.val_mk] at this ⊢; omega)
  · exact h _ (lt_of_lt_of_le (C.output _).isLt (by omega))

/-- Outside the input cells the source is irrelevant. -/
lemma cv_src {src src' : Fin n → Bool} (rd : Fin (cc C) → Bool) (k : Fin (cc C))
    (hk : n ≤ k.val) : cv C src rd k = cv C src' rd k := by
  unfold cv; simp only [dif_neg (show ¬ k.val < n by omega)]

lemma cv_in (src : Fin n → Bool) (rd : Fin (cc C) → Bool) (j : Fin n) :
    cv C src rd (inC C j) = src j := by
  unfold cv inC; rw [dif_pos j.isLt]

lemma cv_oc (src : Fin n → Bool) (rd : Fin (cc C) → Bool) (j : Fin n) :
    cv C src rd (ocC C j) = rd (wC C (C.output j)) := by
  unfold cv ocC
  simp only [Fin.val_mk, dif_neg (show ¬ (n + C.gateCount + j.val < n) by omega),
    dif_neg (show ¬ (n + C.gateCount + j.val < n + C.gateCount) by omega)]
  congr 3
  ext; simp only [Fin.val_mk]; omega

/-- The full transcript on input `x`. -/
def tv (x : Fin n → Bool) (k : Fin (cc C)) : Bool :=
  if h : k.val < n + C.gateCount then C.wireValue x k.val
  else C.eval x ⟨k.val - n - C.gateCount, by have := k.isLt; unfold cc at this; omega⟩

lemma tv_wire (x : Fin n → Bool) (w : Fin (n + C.gateCount)) :
    tv C x (wC C w) = C.wireValue x w.val := by
  unfold tv wC; rw [dif_pos w.isLt]

lemma tv_out (x : Fin n → Bool) (j : Fin n) : tv C x (ocC C j) = C.eval x j := by
  unfold tv ocC
  simp only [Fin.val_mk, dif_neg (show ¬ (n + C.gateCount + j.val < n + C.gateCount) by omega)]
  congr 1; ext; simp only [Fin.val_mk]; omega

/-- The transcript is a fixed point. -/
lemma tv_fix (x : Fin n → Bool) (k : Fin (cc C)) : tv C x k = cv C x (tv C x) k := by
  unfold cv
  split_ifs with h1 h2
  · unfold tv; rw [dif_pos (by omega), BooleanCircuit.wireValue, dif_pos h1]
  · conv_lhs => unfold tv
    rw [dif_pos h2, BooleanCircuit.wireValue, dif_neg h1, dif_pos (by omega)]
    exact gate_eval_congr _ fun w => (tv_wire C x ⟨w.val, by have := w.isLt; omega⟩).symm
  · rw [tv_wire]
    conv_lhs => unfold tv
    rw [dif_neg h2]
    rfl

/-- A correctly filled prefix is the transcript. -/
lemma cv_wire {src : Fin n → Bool} {rd : Fin (cc C) → Bool} {k0 : ℕ}
    (h : ∀ c : Fin (cc C), c.val < k0 → rd c = cv C src rd c) :
    ∀ c : Fin (cc C), c.val < k0 → rd c = tv C src c := by
  suffices H : ∀ t, ∀ c : Fin (cc C), c.val = t → c.val < k0 → rd c = tv C src c from
    fun c => H c.val c rfl
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
  intro c hct hc
  rw [h c hc, tv_fix]
  exact cv_congr C c fun c' hc' => ih c'.val (by omega) c' rfl (by omega)

end

/-! ### Locality: the bits read by a cell -/

section Loc
variable {Pos : Type}

/-- Addresses and function of a gate. -/
def gateLoc {V : Type} (g : BooleanGate V) (emb : V → Pos) :
    (Fin 3 → Pos) × ((Fin 3 → Bool) → Bool) :=
  match g with
  | .and a b => (![emb a, emb b, emb a], fun t => t 0 && t 1)
  | .or a b => (![emb a, emb b, emb a], fun t => t 0 || t 1)
  | .not a => (fun _ => emb a, fun t => !t 0)

lemma gateLoc_eval {V : Type} (g : BooleanGate V) (emb : V → Pos) (d : Pos → Bool) :
    (gateLoc g emb).2 (d ∘ (gateLoc g emb).1) = g.eval (d ∘ emb) := by
  cases g <;> rfl

variable (C : BooleanCircuit n)

/-- Addresses and function computing `cv` at cell `k`. -/
def cvLoc (srcPos : Fin n → Pos) (e : Fin (cc C) → Pos) (k : Fin (cc C)) :
    (Fin 3 → Pos) × ((Fin 3 → Bool) → Bool) :=
  if h1 : k.val < n then (fun _ => srcPos ⟨k.val, h1⟩, fun t => t 0)
  else if h2 : k.val < n + C.gateCount then
    gateLoc (C.gate ⟨k.val - n, by omega⟩) (fun w => e ⟨w.val, by
      have := w.isLt; unfold cc; omega⟩)
  else (fun _ => e (wC C (C.output ⟨k.val - n - C.gateCount, by
      have := k.isLt; unfold cc at this; omega⟩)), fun t => t 0)

lemma cvLoc_eval (srcPos : Fin n → Pos) (e : Fin (cc C) → Pos) (k : Fin (cc C))
    (d : Pos → Bool) :
    (cvLoc C srcPos e k).2 (d ∘ (cvLoc C srcPos e k).1) = cv C (d ∘ srcPos) (d ∘ e) k := by
  unfold cvLoc cv
  split_ifs
  · rfl
  · exact gateLoc_eval _ _ d
  · rfl

end Loc

end Lemmata.PolyhedralPPAD.LG
