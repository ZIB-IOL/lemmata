module

public import Lemmata.PolyhedralPPAD.Complexity.Exact.Fractions
public import Lemmata.SparseEquilibria.TensorCode
public import Lemmata.SparseEquilibria.FinSerialize

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Empirical interactions and rescaling on binary words

For each address and table, multiply its counts in the two relevant visible
blocks. The sum has denominator the square of the fixed string length.
Combine it with the forcing entry and the interaction scale before rescaling.
-/

open Finset
open scoped Classical
noncomputable section
open Lemmata.PolyhedralPPAD
namespace Lemmata.SparseEquilibria.Exchange
open Lemmata.SparseEquilibria.Info Lemmata.SparseEquilibria.Sparse Lemmata.PolyhedralPPAD.MinMax
open Asm Size
open Superstring.BitCode Superstring.BitCode.Poly Ranked Enum NumE
open Complexity PaperMembership
open PDDec AllowE

section Counts
variable {α : Type} [Coded α]

def occurrences : ℕ → List ℕ → List ℕ → Word
  | 0, _, _ => zw
  | k+1, s, a => wadd (if decide (pfst s = a) then natW 1 else zw)
      (occurrences k (restRanks s) a)

theorem poly_occurrences (k : ℕ) {s a : α → List ℕ} (hs : Poly s) (ha : Poly a) :
    Poly (fun q => occurrences k (s q) (a q)) := by
  induction k generalizing s with
  | zero => exact const zw
  | succ k ih =>
    exact PDDec.poly_add
      (Poly.ite (Poly.eq.comp ((pfstFn hs).pair ha)) (const (natW 1)) (const zw))
      (ih (poly_restRanks.comp hs))

lemma occurrences_eq {Λ : Type} {c : Λ → List ℕ} (hc : Function.Injective c)
    {k : ℕ} (s : Str Λ k) (a : Λ) :
    (val (occurrences k (wordRank c s) (c a)) : ℝ) =
      ∑ i, if s i = a then (1 : ℝ) else 0 := by
  induction k with
  | zero => simp [occurrences]
  | succ k ih =>
    rw [occurrences, wordRank_step, pfst_prepend, restRanks_prepend, val_add, Int.cast_add,
      ih, Fin.sum_univ_succ]
    by_cases h : s 0 = a <;> simp [h, hc.eq_iff, Fin.tail, -sum_boole] <;>
      exact sum_congr rfl fun i _ => by by_cases hi : s i.succ = a <;> simp [hi]

lemma occurrences_emp {Λ : Type} {c : Λ → List ℕ} (hc : Function.Injective c)
    {k : ℕ} (s : Str Λ k) (a : Λ) :
    (val (occurrences k (wordRank c s) (c a)) : ℝ) / k = emp s a := by
  rw [occurrences_eq hc, sum_boole, emp]

def visCode (player block : Bool) (x : List ℕ) := 0 :: pc (rk player) (pc (rk block) x)

theorem poly_visCode (p b : Bool) : Poly (visCode p b) :=
  cons.comp ((const 0).pair
    (poly_pc.comp ((const (rk p)).pair (poly_pc.comp ((const (rk b)).pair Poly.id)))))

variable (H lam : ℕ)

def enumPair := Enum.prod (enumAddr H) (enumFixed (Table H))

def pairCount (col : Bool) (z : PayInput) : Word :=
  wsum (((enumPair H).f z.1).map fun x =>
    wmul (occurrences lam z.2.1 (visCode false (!col) x))
      (occurrences lam z.2.2 (visCode true col x)))

theorem poly_pairCount (col : Bool) : Poly (pairCount H lam col) := by
  unfold pairCount
  exact PDDec.poly_wsum.comp (mapFn
    (PDDec.poly_mul (poly_occurrences lam (fst.comp (snd.comp fst))
      ((poly_visCode false (!col)).comp snd))
      (poly_occurrences lam (snd.comp (snd.comp fst)) ((poly_visCode true col).comp snd)))
    ((enumPair H).poly.comp fst))

lemma val_enum_sum {X : Type} [Fintype X] [Ranked X] {l : List (List ℕ)}
    (h : Number.Spec (rk (X := X)) [] l) (f : List ℕ → Word) :
    (val (wsum (l.map f)) : ℝ) = ∑ x : X, (val (f (rk x)) : ℝ) := by
  have he : l.toFinset = univ.image (rk (X := X)) := by
    ext a
    simp [h.mem_all]
  rw [val_sum, List.map_map, ← List.sum_toFinset _ h.nodup_all, he, sum_image
    (Set.injOn_of_injective Ranked.inj), Int.cast_sum]
  rfl

variable {H lam} (E : FullInput)

def interaction (col : Bool) (s t : FStr (fullA E) H lam) : ℝ :=
  if col then pairD2 (emp s) (emp t) else pairD1 (emp s) (emp t)

def pairOrder (H : ℕ) (E : FullInput) : Equiv.Perm (Addr (fullA E).n H × Table H) :=
  Equiv.prodCongr (ordAddr H (fullπ E)) (Equiv.refl _)

lemma visCode_eq (p b : Bool) (x : Addr (fullA E).n H × Table H) :
    visCode p b (rk (pairOrder H E x)) = letterCode H E (.inl (p, b, x)) := rfl

theorem pairCount_eq (col : Bool) (s t : FStr (fullA E) H lam) :
    (val (pairCount H lam col (E.encode, actionCode H lam E s, actionCode H lam E t)) : ℝ) /
      ((lam : ℝ) * lam) = interaction E col s t := by
  have hs : Number.Spec (rk (X := Addr (fullA E).n H × Table H)) [] ((enumPair H).f E.encode) :=
    ⟨Ranked.inj, (enumPair H).nodup E, (enumPair H).mem E, List.nodup_nil,
      fun _ h => absurd h List.not_mem_nil⟩
  have he (v : FStr (fullA E) H lam) (a : FinAlph (fullA E) H) :
      (val (occurrences lam (actionCode H lam E v) (letterCode H E a)) : ℝ) / lam = emp v a :=
    occurrences_emp (letterSpec H E).inj v a
  unfold pairCount
  rw [val_enum_sum hs, ← Equiv.sum_comp (pairOrder H E), sum_div]
  simp only [visCode_eq, val_mul, Int.cast_mul, ← div_mul_div_comm, he, Fintype.sum_prod_type]
  cases col <;> rfl

end Counts

end Lemmata.SparseEquilibria.Exchange
