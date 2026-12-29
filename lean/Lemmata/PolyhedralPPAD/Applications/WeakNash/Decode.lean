module

public import Lemmata.PolyhedralPPAD.Applications.WeakNash.Sources
public import Lemmata.PolyhedralPPAD.Complexity.Exact.OnCode
public import Lemmata.PolyhedralPPAD.Complexity.FiniteTM

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! Reading a representative at fixed stride, testing rational thresholds and writing one bounded numerator per player. -/

open Finset
open scoped Classical
noncomputable section
namespace Lemmata.PolyhedralPPAD.WeakNash
open Compiler

open Exact Superstring.BitCode Superstring.BitCode.Poly Complexity

open WeakNash.Lists

def numerators {m : ℕ} (q : ℕ) (x : Fin m → ℝ) :=
  List.ofFn fun i => ticks q (x i)

structure Point (n : ℕ → ℕ) where
  d : Input
  xs : List QEnt
  v : Fin (n d.m) → ℝ
  ok : RationalVector xs v
  box : v ∈ cube _

abbrev Point.code {n : ℕ → ℕ} (p : Point n) := (p.d.c,p.xs)

/-- One polynomial decoder for all sizes and all valid representations of
the rational VI solution. Only its box constraint is used here. -/
theorem reader (n : ℕ → ℕ) (atI : ∀ m, Fin m → Fin (n m)) (a k q : ℕ)
    (h : ∀ m i, (atI m i).val = a + k*i.val) :
    ∃ read : Code × List QEnt → List ℕ, FiniteTM read ∧
      ∀ (d : Input) (xs : List QEnt) (v : Fin (n d.m) → ℝ), RationalVector xs v →
      v ∈ cube _ → read (d.c,xs) = numerators q (fun i => v (atI d.m i)) := by
  let size := fun p : Point n => p.d.m
  let enc := loc (@Point.code n) size
  have hm : POn (@Point.code n) size := players.pull Point.d (POn.input _).fst
  have hk : POn enc (fun s => (atI s.1.d.m s.2).val) :=
    (plus (POn.const a) (times (POn.const k) (POn.input enc).snd)).congr (fun _ => (h _ _).symm)
  have hv := RealOn.vector (e := enc) (n := fun s => n s.1.d.m) (ys := fun s => s.1.xs) (u := fun s => s.1.v) (k := fun s => atI s.1.d.m s.2)
    (POn.input enc).fst.snd (fun s => s.1.ok) hk
  obtain ⟨f,hf,ef⟩ := each hm (f := fun p i => ticks q (p.v (atI p.d.m i)))
    (roundGrid q hv (fun s => s.1.box _))
  exact ⟨f,hf.finiteTM,fun d xs v ho hb => ef ⟨d,xs,v,ho,hb⟩⟩

/-- Fixed denominator q is part of the task. The output list has one
numerator per player. -/
def Solves {m : ℕ} (G : Game m) (ε δ : ℚ) (q : ℕ) (ys : List ℕ) : Prop :=
  ys.length = m ∧ bitSize ys ≤ (q+2)*m+1 ∧
  ∃ x : Fin m → ℚ, (∀ i, ys.getD i.val 0 ≤ q ∧ x i = (ys.getD i.val 0 : ℚ)/q) ∧
    Weak G ε δ (fun i => (x i : ℝ))

lemma size_le {q : ℕ} (ys : List ℕ) (hy : ∀ a ∈ ys, a ≤ q) :
    bitSize ys ≤ (q+2)*ys.length+1 := by
  induction ys with
  | nil => simp
  | cons a ys ih =>
    have := ih (fun b hb => hy b (List.mem_cons_of_mem _ hb))
    have := hy a (by simp)
    rw [bitSize_cons,bitSize_nat,List.length_cons,Nat.mul_succ]
    omega

theorem decoded {m q : ℕ} {G : Game m} {ε δ : ℚ} {x : Fin m → ℝ}
    (hx : x ∈ cube _) (hw : Weak G ε δ (grid q x)) : Solves G ε δ q (numerators q x) := by
  refine ⟨List.length_ofFn,?_,fun i => (ticks q (x i) : ℚ)/q,?_,?_⟩
  · have hs : ∀ a ∈ numerators q x, a ≤ q := by
      intro a ha
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
      exact tick_le (hx i)
    simpa [numerators] using size_le _ hs
  · intro i
    rw [numerators,get_ofFn]
    exact ⟨tick_le (hx i),rfl⟩
  · simp only [Rat.cast_div,Rat.cast_natCast]
    exact hw

end Lemmata.PolyhedralPPAD.WeakNash
