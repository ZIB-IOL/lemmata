module

public import Lemmata.PolyhedralPPAD.Complexity.WeakLayer

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Uniform bounded execution

Input bits can be gates or constants. The output is the first requested
number of payload bits of a coded Boolean list, zero extended. The time
argument is a unary upper bound. Halt is absorbing.
-/

noncomputable section

namespace Lemmata.PolyhedralPPAD.WeakCompiler

open Superstring.BitCode Superstring.BitCode.Poly Circ

variable {ι K L : Type}

structure Input (ei : ι → ℕ) (rs : List RC) (d : (ι → Bool) → List Bool) : Prop where
  len : ∀ x, (d x).length = rs.length
  get : ∀ t, HasCode ei (fun _ : Unit => 0) (rs.getD t (constR false))
    (fun x _ => (d x).getD t false)

variable [DecidableEq K] [DecidableEq L]

def initial (l : L) (i : K) (z u : Bool) (x : Unit → Bool) :=
  frame z (some l) (fun k => if k = i ∧ u = true then some (x ()) else none)

lemma initial_spec (l : L) (i : K) (d : List Bool) (t : ℕ) :
    initial l i (decide (t = 0)) (decide (t < d.length)) (fun _ => d.getD t false) =
    cellAt (some l, single i d) t := by
  unfold initial cellAt
  congr 1
  funext k
  by_cases hk : k = i
  · by_cases ht : t < d.length
    · simp [List.getD_eq_getElem?_getD, single, hk, ht]
    · simp [single, hk, ht]
  · simp [single, hk]

def initR (R : Bool → Bool → RC) (rs : List RC) (w : ℕ) :=
  parallel w (fun t => seqR (rs.getD t (constR false))
    (R (decide (t = 0)) (decide (t < rs.length))))

lemma poly_boolFn {α : Type} [Coded α] (f : Bool → α) : Poly f := by
  convert Poly.ite Poly.id (const (f true)) (const (f false)) using 1
  funext b
  cases b <;> rfl

theorem poly_initR (R : Bool → Bool → RC) :
    Poly (fun q : List RC × ℕ => initR R q.1 q.2) := by
  have hr : Poly (fun p : Bool × Bool => R p.1 p.2) := by
    convert Poly.ite fst ((poly_boolFn (R true)).comp snd)
      ((poly_boolFn (R false)).comp snd) using 1
    funext p
    cases p with | mk b u => cases b <;> rfl
  exact poly_parallel (g := fun q : (List RC × ℕ) × ℕ => seqR (q.1.1.getD q.2 (constR false))
    (R (decide (q.2 = 0)) (decide (q.2 < q.1.1.length))))
    (poly_seqRFn ((poly_getD _).comp ((fst.comp fst).pair snd)) (hr.comp ((eqFn snd (const 0)).pair (ltFn snd (Poly.length.comp (fst.comp fst)))))) snd

variable [Fintype K] [Fintype L]

theorem init_code (l : L) (i : K) :
    ∃ prep : List RC × ℕ → RC, Poly prep ∧
      ∀ {ι : Type} {ei : ι → ℕ} {rs d}, Input ei rs d → ∀ w,
        HasCode ei addr (prep (rs,w)) (fun x (p : Addr K L w) =>
          cellAt (some l, single i (d x)) p.1.val p.2) := by
  choose R hR hlen using fun z u => table (fun _ => 0) (initial l i z u)
  refine ⟨_, poly_initR R, ?_⟩
  intro ι ei rs d hd w
  rw [initR, parallel_eq]
  have h (t : Fin w) := (hd.get t.val).seq
    (hR (decide (t.val = 0)) (decide (t.val < rs.length)))
  have he (t : Fin w) : (fun x => initial l i (decide (t.val = 0))
      (decide (t.val < rs.length)) (fun _ => (d x).getD t.val false)) =
      (fun x => cellAt (some l, single i (d x)) t.val) := by
    funext x
    rw [← hd.len x, initial_spec]
  simp only [he] at h
  exact HasCode.vec h (fun t => by rw [length_seqR_2]; apply hlen)

omit [Fintype K] [Fintype L] [DecidableEq L] in
lemma halt {code : L → Instr K (Option L)} {c : Config K L} {s : Store K} {n : ℕ}
    (h : Steps code c n (none, s)) {b : ℕ} (hb : n ≤ b) :
    (next code)^[b] c = (none,s) := by
  have hh {d : Config K L} (h' : Steps code c n d) : (next code)^[n] c = d := by
    clear h hb
    induction h' with
    | refl => rfl
    | step l t _ ih => rw [Function.iterate_succ_apply]; exact ih
  rw [← Nat.sub_add_cancel hb, Function.iterate_add_apply, hh h]
  exact Function.iterate_fixed (show next code (none,s) = (none,s) from rfl) _

omit [Fintype K] [Fintype L] in
lemma run_agrees (code : L → Instr K (Option L)) {w r b : ℕ}
    {x : Addr K L w → Bool} {c : Config K L} (h : Agrees x c (r+b)) (hw : r+b ≤ w) :
    Agrees ((stepF code)^[b] x) ((next code)^[b] c) r := by
  induction b generalizing c x with
  | zero => exact h
  | succ b ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    exact ih (step_agrees code h hw) (by omega)

def readOut (o : K) {w m : ℕ} (h : 2*m ≤ w) (x : Addr K L w → Bool) (j : Fin m) :=
  x (⟨2*j.val+1, by have := j.isLt; omega⟩, .inr (.inr (o, true)))

def outR (L : Type) [Fintype L] (o : K) (m : ℕ) :=
  wireR ((List.range m).map fun j => (2*j+1) * Fintype.card (Cell K L) +
    index (Sum.inr (.inr (o,true)) : Cell K L))

omit [DecidableEq K] [DecidableEq L] in
lemma poly_outR (o : K) : Poly (outR L o) := by
  exact poly_wireRFn ((Superstring.BitCode.Poly.map (f := fun j : ℕ => (2*j+1) * Fintype.card (Cell K L) +
    index (Sum.inr (.inr (o,true)) : Cell K L)) (by fun_prop)).comp Poly.range)

omit [DecidableEq K] [DecidableEq L] in
lemma out_code (o : K) {m w : ℕ} (h : 2*m ≤ w) :
    HasCode addr Fin.val (outR L o m) (readOut (L := L) o h) := by
  let f : Fin m → Addr K L w := fun j =>
    (⟨2*j.val+1, by have := j.isLt; omega⟩, .inr (.inr (o,true)))
  refine ⟨wire f, Rep.wire ?_⟩
  intro j
  simp [addr, f]

lemma payload (bs : List Bool) (j : ℕ) :
    decide ((bits bs)[2*j+1]? = some true) = bs.getD j false := by
  induction bs generalizing j with
  | nil => simp [List.getD_eq_getElem?_getD]
  | cons b bs ih =>
    cases j with
    | zero => cases b <;> rfl
    | succ j =>
      rw [Nat.mul_succ]
      exact ih j

omit [DecidableEq K] [DecidableEq L] in
lemma unroll_code {w : ℕ} {A B : RC} {f : (Addr K L w → Bool) → Addr K L w → Bool}
    {m : ℕ} {g : (Addr K L w → Bool) → Fin m → Bool}
    (ha : HasCode addr addr A f) (hb : HasCode addr Fin.val B g) (b : ℕ) :
    HasCode addr Fin.val (unroll A B b) (fun x => g (f^[b] x)) := by
  induction b with
  | zero => exact hb
  | succ b ih => simp only [unroll, Function.iterate_succ_apply]; exact ha.seq ih


/-- Compile a fixed bit-stack program. Its execution bound and the number
of output bits can both vary with the instance. -/
theorem machine (p : Block K) (i o : K) :
    ∃ gen : List RC × ℕ × ℕ → RC, Poly gen ∧
      ∀ {ι : Type} {ei : ι → ℕ} {rs d}, Input ei rs d →
        ∀ (b m : ℕ) (f : (ι → Bool) → List Bool),
        (∀ x, ∃ n ≤ b, p.Exec (single i (d x)) (single o (bits (f x))) n) →
        HasCode ei Fin.val (gen (rs,b,m))
          (fun x (j : Fin m) => (f x).getD j.val false) := by
  obtain ⟨prep,hp,hs⟩ := init_code p.start i
  obtain ⟨lay,hl,hr⟩ := layer_code p.code
  let width : List RC × ℕ × ℕ → ℕ := fun q => 2*q.2.2 + q.2.1
  have hw : Poly width := by unfold width; fun_prop
  refine ⟨_, poly_seqRFn (hp.comp (fst.pair hw)) (poly_unroll.comp
    (((hl.comp hw).pair ((poly_outR (L := p.Label) o).comp (snd.comp snd))).pair
      (fst.comp snd))), ?_⟩
  intro ι ei rs d hd b m f hf
  let w := 2*m+b
  have h := (hs hd w).seq (unroll_code (hr w)
    (out_code o (m := m) (show 2*m ≤ w by omega)) b)
  obtain ⟨G,hG⟩ := h
  refine ⟨_, hG.cast ?_⟩
  funext x j
  obtain ⟨n,hn,he⟩ := hf x
  let c : Config K p.Label := (some p.start, single i (d x))
  let v : Addr K p.Label w → Bool := fun a => cellAt c a.1.val a.2
  have h0 : Agrees v c (2*m+b) := fun _ _ _ => rfl
  have hx := run_agrees p.code h0 (le_refl w)
  rw [halt (Block.exec_steps he) hn] at hx
  have hj : 2*j.val+1 < 2*m := by have := j.isLt; omega
  change readOut o _ ((stepF p.code)^[b] v) j = _
  rw [readOut, hx _ hj]
  change decide ((single o (bits (f x)) o)[2*j.val+1]? = some true) = _
  simpa only [single, ite_true] using payload (f x) j.val

end Lemmata.PolyhedralPPAD.WeakCompiler
