module

public import Lemmata.PolyhedralPPAD.Applications.WeakNash.Lists
public import Lemmata.PolyhedralPPAD.Complexity.PaperMembership

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! Degree-three incidence lists with binary rational payoff tables. Reverse slots give the two addresses of each padded edge. -/

open Finset
open scoped Classical
noncomputable section
namespace Lemmata.PolyhedralPPAD.WeakNash
open Compiler

open Exact Superstring.BitCode Superstring.BitCode.Poly Complexity

open WeakNash.Lists PaperMembership

abbrev Table := (QEnt × QEnt) × QEnt × QEnt
abbrev Record := ℕ × ℕ × Table
abbrev Code := ℕ × List Record

def select (a b : Bool) (t : Table) :=
  let p := if a then t.2 else t.1
  if b then p.2 else p.1

def recAt (c : Code) (i j : ℕ) := c.2[j + 3*i]?.getD (default : Record)

structure Agrees {m : ℕ} (G : Game m) (c : Code) : Prop where
  size : c.1 = m
  len : c.2.length = m*3
  rev : ∀ i j, let r := recAt c i.val j.val
               (r.1,r.2.1) = ((G.rev (i,j)).1.val,(G.rev (i,j)).2.val)
  pay : ∀ i j a b, let u := select a b (recAt c i.val j.val).2.2
                   0 < bv u.2 ∧ qval u = G.pay (i,j) a b

def record {m : ℕ} (G : Game m) (s : Seat m) : Record :=
  let p := fun a b => binaryRat (G.pay s a b)
  ((G.rev s).1.val,(G.rev s).2.val,(p false false,p false true),(p true false,p true true))

def code {m : ℕ} (G : Game m) : Code :=
  (m,List.ofFn fun j : Fin (m*3) => record G (finProdFinEquiv.symm j))

theorem agrees_code {m : ℕ} (G : Game m) : Agrees G (code G) := by
  have he (i : Fin m) (j : Fin 3) : recAt (code G) i.val j.val = record G (i,j) := by
    change (List.ofFn fun l : Fin (m*3) => record G (finProdFinEquiv.symm l))[
      (finProdFinEquiv (i,j)).val]?.getD _ = _
    rw [List.getElem?_eq_getElem (by simp; omega),List.getElem_ofFn]
    exact congrArg (record G) (finProdFinEquiv.symm_apply_apply (i,j))
  refine ⟨rfl,List.length_ofFn,fun i j => ?_,fun i j a b => ?_⟩
  · rw [he]; rfl
  · rw [he]
    cases a <;> cases b <;> exact binaryRat_ok _

structure Input where
  m : ℕ
  G : Game m
  c : Code
  ok : Agrees G c

abbrev Pos := Σ d : Input, Fin d.m
abbrev here := loc Input.c Input.m

theorem players : POn Input.c Input.m :=
  (POn.input Input.c).fst.congr fun d => d.ok.size

theorem atSeat (j : Fin 3) : POn here (fun s => recAt s.1.c s.2.val j.val) :=
  (POn.input here).fst.snd.atD (plus (POn.const j.val)
    (times (POn.const 3) (POn.input here).snd)) default

theorem reverseSeat (j : Fin 3) : POn here (fun s =>
    ((s.1.G.rev (s.2,j)).1.val,(s.1.G.rev (s.2,j)).2.val)) :=
  ((atSeat j).fst.pair (atSeat j).snd.fst).congr fun s => s.1.ok.rev s.2 j

theorem payAt (j : Fin 3) (a b : Bool) :
    RealOn here (fun s => (s.1.G.pay (s.2,j) a b : ℝ)) := by
  have hp : Poly (select a b) := by
    cases a <;> cases b
    · exact Poly.fst.comp Poly.fst
    · exact Poly.snd.comp Poly.fst
    · exact Poly.fst.comp Poly.snd
    · exact Poly.snd.comp Poly.snd
  exact (((atSeat j).snd.snd.comp hp).rat (fun s => (s.1.ok.pay s.2 j a b).1)).congr
    fun s => congrArg Rat.cast (s.1.ok.pay s.2 j a b).2

section Threshold
open PDDec
variable {I A : Type} [Coded A] {e : I → A} {x : I → ℝ}

lemma testPos (hx : RealOn e x) : POn e (fun i => decide (0 < x i)) := by
  obtain ⟨f,hf,ef⟩ := hx
  refine ⟨_,PDDec.poly_pos (Poly.fst.comp hf),fun i => ?_⟩
  apply Bool.eq_iff_iff.mpr
  rw [wpos_iff,decide_eq_true_eq,← (ef i).2]
  have h : (0 : ℝ) < val (f (e i)).2 := by exact_mod_cast (ef i).1
  rw [lt_div_iff₀ h,zero_mul,Function.comp_apply]
  norm_cast

lemma testTick (q j : ℕ) (hx : RealOn e x) (h : ∀ i, 0 ≤ x i) :
    POn e (fun i => decide (j < ticks q (x i))) := by
  have hp := testPos (((RealOn.nat (POn.const j)).add (RealOn.one.div (RealOn.nat
    (POn.const 2)))).sub ((RealOn.nat (POn.const q)).mul hx))
  refine (hp.comp Poly.not).congr fun i => ?_
  apply Bool.eq_iff_iff.mpr
  simp [tick_iff q j (h i),sub_pos]

theorem roundGrid (q : ℕ) (hx : RealOn e x) (h : ∀ i, 0 ≤ x i ∧ x i ≤ 1) :
    POn e (fun i => ticks q (x i)) := by
  suffices ∀ k : ℕ, POn e (fun i => min k (ticks q (x i))) from
    (this q).congr fun i => min_eq_right (tick_le (h i))
  intro k
  induction k with
  | zero => simpa using (POn.const (e := e) (0 : ℕ))
  | succ k ih =>
    refine (Lists.cond (testTick q k hx (fun i => (h i).1)) (POn.const (k+1)) ih).congr fun i => ?_
    simp only [decide_eq_true_eq]
    split <;> omega
end Threshold

end Lemmata.PolyhedralPPAD.WeakNash
