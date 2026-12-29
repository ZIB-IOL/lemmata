module

public import Lemmata.PolyhedralPPAD.Complexity.WeakUnroll

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# One synchronous layer for a finite-control bit-stack machine

At each height store the zero-height flag, the control label and a pair
of indicators (false, true) per stack. Two zero indicators denote a missing
symbol. A round reads only the heads and three adjacent heights.
-/

noncomputable section

namespace Lemmata.PolyhedralPPAD.WeakCompiler

open Superstring.BitCode Superstring.BitCode.Poly Circ

variable {K L : Type} [DecidableEq K] [DecidableEq L]

abbrev Cell (K L : Type) := Unit ⊕ Option L ⊕ K × Bool
abbrev Config (K L : Type) := Option L × Store K
abbrev Window (K L : Type) := Fin 4 × Cell K L

def oneHot (l : Option L) (j : Option L) := decide (l = j)

def frame (z : Bool) (l : Option L) (s : K → Option Bool) : Cell K L → Bool :=
  Sum.elim (fun _ => z) (Sum.elim (oneHot l) (fun p => decide (s p.1 = some p.2)))

def cellAt (c : Config K L) (t : ℕ) :=
  frame (decide (t = 0)) c.1 (fun k => (c.2 k)[t]?)

def pos (t : ℕ) (j : Fin 4) : ℕ := ![0, t-1, t, t+1] j

def view (c : Config K L) (t : ℕ) (p : Window K L) :=
  cellAt c (pos t p.1) p.2

def symAt (x : Window K L → Bool) (j : Fin 4) (k : K) : Option Bool :=
  if x (j, .inr (.inr (k, true))) then some true
  else if x (j, .inr (.inr (k, false))) then some false else none

def symCtrl (x : Window K L → Bool) : Option L :=
  Function.invFun oneHot (fun j => x (0, .inr (.inl j)))

def roundF (code : L → Instr K (Option L)) (x : Window K L → Bool) : Cell K L → Bool :=
  let z := x (2, .inl ())
  let emit := frame z (K := K) (L := L)
  match symCtrl x with
  | none => emit none (symAt x 2)
  | some l =>
    match code l with
    | .push k v a => emit a (Function.update (symAt x 2) k
        (if z then some v else symAt x 1 k))
    | .pop k a => emit a (Function.update (symAt x 2) k (symAt x 3 k))
    | .branch k e a b => emit (match symAt x 0 k with
        | none => e | some false => a | some true => b) (symAt x 2)
    | .jump a => emit a (symAt x 2)

def next (code : L → Instr K (Option L)) (c : Config K L) : Config K L :=
  match c.1 with
  | none => c
  | some l => (code l).run c.2

omit [DecidableEq K] in
private lemma symAt_view (c : Config K L) (t : ℕ) (j : Fin 4) :
    symAt (view c t) j = fun k => (c.2 k)[pos t j]? := by
  funext k
  unfold symAt
  change (if decide ((c.2 k)[pos t j]? = some true) then some true
    else if decide ((c.2 k)[pos t j]? = some false) then some false else none) = _
  cases (c.2 k)[pos t j]? with
  | none => rfl
  | some v => cases v <;> rfl

omit [DecidableEq K] in
private lemma symCtrl_view (c : Config K L) (t : ℕ) :
    symCtrl (view c t) = c.1 := by
  have h : Function.Injective (oneHot (L := L)) := by
    intro a b he
    simpa [oneHot] using congrFun he b
  exact Function.leftInverse_invFun h c.1

theorem roundF_view (code : L → Instr K (Option L)) (c : Config K L) (t : ℕ) :
    roundF code (view c t) = cellAt (next code c) t := by
  have hz : view c t (2, .inl ()) = decide (t = 0) := rfl
  unfold roundF
  simp only [symCtrl_view, symAt_view, hz]
  obtain ⟨l,s⟩ := c
  cases l with
  | none => rfl
  | some l =>
    simp only [next]
    cases code l with
    | jump => rfl
    | branch k e a b =>
      simp [cellAt, Instr.run, pos, List.head?_eq_getElem?]
      cases (s k)[0]? with
      | none => rfl
      | some v => cases v <;> rfl
    | pop k a =>
      simp only [Instr.run, cellAt]
      congr 1
      funext i
      by_cases hi : i = k
      · simp [hi, pos, List.getElem?_tail]
      · simp [hi, pos]
    | push k v a =>
      simp only [Instr.run, cellAt]
      congr 1
      funext i
      by_cases hi : i = k
      · cases t <;> simp [hi, pos]
      · simp [hi, pos]


variable {α β : Type} [Coded α] [Coded β]

theorem fixedList {n : ℕ} (f : Fin n → α → β) (hf : ∀ i, Poly (f i)) :
    Poly (fun a => List.ofFn fun i => f i a) := by
  induction n with
  | zero => simp only [List.ofFn_zero]; exact const _
  | succ n ih =>
    simp only [List.ofFn_succ]
    exact cons.comp ((hf 0).pair (ih (fun i => f i.succ) (fun i => hf _)))

def parallel (w : ℕ) (g : ℕ → RC) := parL ((List.range w).map g)

theorem poly_parallel {g : α × ℕ → RC} (hg : Poly g) {w : α → ℕ} (hw : Poly w) :
    Poly (fun a => parallel (w a) (fun t => g (a,t))) :=
  poly_parLFn (mapFn hg (Poly.range.comp hw))

theorem parallel_eq (w : ℕ) (g : ℕ → RC) :
    parallel w g = parL (List.ofFn (fun t : Fin w => g t.val)) := by
  rw [parallel, List.ofFn_eq_map, ← List.map_coe_finRange_eq_range, List.map_map]
  rfl

variable [Fintype K] [Fintype L]

abbrev Addr (K L : Type) (w : ℕ) := Fin w × Cell K L

def addr {w : ℕ} (a : Addr K L w) := a.1.val * Fintype.card (Cell K L) + index a.2

def gather {w : ℕ} (t : Fin w) (p : Window K L) : Addr K L w :=
  (⟨min (pos t.val p.1) (w-1), by have := t.isLt; omega⟩, p.2)

variable (K L) in
def wires (w t : ℕ) := List.ofFn fun i =>
  let p := (Fintype.equivFin (Window K L)).symm i
  min (pos t p.1) (w-1) * Fintype.card (Cell K L) + index p.2

omit [DecidableEq K] [DecidableEq L] in
lemma wires_at {w : ℕ} (t : Fin w) (p : Window K L) :
    (wires K L w t.val)[index p]? = some (addr (gather t p)) := by
  simp [wires, index, addr, gather]
  simpa using (Fintype.equivFin (Window K L) p).isLt

omit [DecidableEq K] [DecidableEq L] in
theorem poly_wires (K L : Type) [Fintype K] [Fintype L] :
    Poly (fun wt : ℕ × ℕ => wires K L wt.1 wt.2) := by
  unfold wires
  apply fixedList (fun i wt => _)
  intro i
  generalize (Fintype.equivFin (Window K L)).symm i = p
  obtain ⟨j,a⟩ := p
  fin_cases j <;> simp [pos] <;> fun_prop

variable (K L) in
def layer (R : RC) (w : ℕ) :=
  parallel w (fun t => seqR (wireR (wires K L w t)) R)

omit [DecidableEq K] [DecidableEq L] in
theorem poly_layer (K L : Type) [Fintype K] [Fintype L] (R : RC) : Poly (layer K L R) :=
  poly_parallel (g := fun wt => seqR (wireR (wires K L wt.1 wt.2)) R)
    (poly_seqRFn (poly_wireRFn (poly_wires K L)) (const _)) Poly.id

def stepF (code : L → Instr K (Option L)) {w : ℕ}
    (x : Addr K L w → Bool) (a : Addr K L w) :=
  roundF code (fun p => x (gather a.1 p)) a.2

theorem layer_code (code : L → Instr K (Option L)) :
    ∃ lay : ℕ → RC, Poly lay ∧ ∀ w, HasCode addr addr (lay w) (stepF code (w := w)) := by
  obtain ⟨R,hR,hl⟩ := table index (roundF code)
  refine ⟨_, poly_layer K L R, fun w => ?_⟩
  rw [layer, parallel_eq]
  have h (t : Fin w) : HasCode addr index (wireR (wires K L w t.val))
      (fun x p => x (gather t p)) := ⟨_, Rep.wire (wires_at t)⟩
  exact HasCode.vec (fun t => (h t).seq hR) (fun _ => by rw [length_seqR_2]; exact hl)

def Agrees {w : ℕ} (x : Addr K L w → Bool) (c : Config K L) (r : ℕ) :=
  ∀ t : Fin w, t.val < r → ∀ a, x (t,a) = cellAt c t.val a

omit [Fintype K] [Fintype L] in
theorem step_agrees (code : L → Instr K (Option L)) {w r : ℕ}
    {x : Addr K L w → Bool} {c : Config K L} (h : Agrees x c (r+1)) (hw : r+1 ≤ w) :
    Agrees (stepF code x) (next code c) r := by
  intro t ht a
  have he : (fun p => x (gather t p)) = view c t.val := by
    funext p
    have hp : pos t.val p.1 ≤ r := by
      obtain ⟨j,u⟩ := p
      fin_cases j <;> simp [pos] <;> omega
    unfold gather
    rw [h _ (by simp; omega)]
    exact congrArg (fun i => cellAt c i p.2) (Nat.min_eq_left (by omega))
  rw [stepF, he, roundF_view]

end Lemmata.PolyhedralPPAD.WeakCompiler
