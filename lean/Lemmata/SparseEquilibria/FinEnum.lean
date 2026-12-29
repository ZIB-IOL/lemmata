module

public import Lemmata.SparseEquilibria.FinNumber
public import Lemmata.SparseEquilibria.FullInput

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Uniform enumerations for the finite game

Dimensions come from the class (2) code in either input mode.
Tables, sign patterns and scoring lines depend only on the fixed horizon.
Rank codes for addresses and strings are lists of length-prefixed blocks.
-/

open Finset
open scoped Classical
noncomputable section
open Lemmata.PolyhedralPPAD
namespace Lemmata.SparseEquilibria.Exchange
open Lemmata.SparseEquilibria.Info Lemmata.SparseEquilibria.Sparse Lemmata.PolyhedralPPAD.MinMax
open Asm Size
open Superstring.BitCode Superstring.BitCode.Poly Ranked Enum NumE

variable {ι : Type} {enc : ι → List Bool} {X : ι → Type} [∀ i, Ranked (X i)]

/-- Prepend an individual rank to a list of encoded ranks. -/
def prependRank (a b : List ℕ) := a.length :: (a ++ b)

lemma poly_prependRank : Poly (fun p : List ℕ × List ℕ => prependRank p.1 p.2) :=
  cons.comp ((Poly.length.comp fst).pair Poly.append)

lemma rk_cons {β : Type} [Ranked β] {k : ℕ} (a : β) (f : Fin k → β) :
    rk (Fin.cons a f : Fin (k+1) → β) = prependRank (rk a) (rk f) := by
  change listEnc (List.ofFn fun i => rk ((Fin.cons a f : Fin (k+1) → β) i)) = _
  rw [List.ofFn_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  rfl

/-- All functions out of a fixed `Fin k`, including the empty word. -/
def enumWords (u : UEnum enc X) : (k : ℕ) → UEnum enc (fun i => Fin k → X i)
  | 0 => Enum.ofList (fun _ => [[]]) (const _) fun i a => by
      simp only [List.mem_singleton]
      constructor
      · rintro rfl; exact ⟨Fin.elim0, rfl⟩
      · rintro ⟨f, rfl⟩; rfl
  | k+1 =>
    let v := enumWords u k
    Enum.ofList (fun l => ((u.f l).map fun a => (v.f l).map (prependRank a)).flatten)
      (by
        have h : Poly (fun p : List Bool × List ℕ => (v.f p.1).map (prependRank p.2)) :=
          mapFn (poly_prependRank.comp ((snd.comp fst).pair snd)) (v.poly.comp fst)
        exact Poly.flatten.comp (mapFn h u.poly))
      (fun i c => by
        constructor
        · intro h
          obtain ⟨_, h1, h2⟩ := List.mem_flatten.mp h
          obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h1
          obtain ⟨b, hb, rfl⟩ := List.mem_map.mp h2
          obtain ⟨x, rfl⟩ := (u.mem i _).mp ha
          obtain ⟨y, rfl⟩ := (v.mem i _).mp hb
          exact ⟨Fin.cons x y, rk_cons x y⟩
        · rintro ⟨f, rfl⟩
          refine List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨rk (f 0),
            (u.mem i _).mpr ⟨_, rfl⟩, rfl⟩, List.mem_map.mpr ⟨rk (Fin.tail f),
            (v.mem i _).mpr ⟨_, rfl⟩, ?_⟩⟩
          rw [← rk_cons, Fin.cons_self_tail])

/-- Concatenation of a fixed finite collection of polynomial listings. -/
lemma poly_joinFixed {α β : Type} [Coded β] (ks : List α) (g : α → List Bool → List β)
    (hg : ∀ k, Poly (g k)) : Poly (fun l => ks.flatMap (fun k => g k l)) := by
  induction ks with
  | nil => exact const []
  | cons k ks ih => exact Poly.append.comp ((hg k).pair ih)

/-- Sigma types over a fixed finite base with separately enumerable fibres. -/
def enumFixedSigma {α : Type} [Ranked α] [Fintype α] {Y : ι → α → Type}
    [∀ i k, Ranked (Y i k)] (v : ∀ k, UEnum enc (fun i => Y i k)) :
    UEnum enc (fun i => Σ k, Y i k) :=
  Enum.ofList (fun l => (univ : Finset α).toList.flatMap fun k => ((v k).f l).map (pc (rk k)))
    (poly_joinFixed _ (fun k l => ((v k).f l).map (pc (rk k)))
      fun k => mapFn (poly_pc.comp ((const (rk k)).pair snd)) (v k).poly)
    (fun i c => by
      simp only [List.mem_flatMap, mem_toList, mem_univ, true_and, List.mem_map]
      constructor
      · rintro ⟨k, a, ha, rfl⟩
        obtain ⟨x, rfl⟩ := ((v k).mem i a).mp ha
        exact ⟨⟨k, x⟩, rfl⟩
      · rintro ⟨⟨k, x⟩, rfl⟩
        exact ⟨k, rk x, ((v k).mem i _).mpr ⟨x, rfl⟩, rfl⟩)

/-- Fixed finite tables have a single input-independent numbering. -/
scoped instance tableRank (H : ℕ) : Ranked (Table H) := Ranked.ofEquiv (Fintype.equivFin _)

def enumFixed (α : Type) [Fintype α] [Ranked α] : UEnum FullInput.encode (fun _ => α) :=
  constE _ (Fintype.equivFin α).symm

def gameDim (l : List Bool) := (inputCode l).1
def gameRows (l : List Bool) := (inputRows (PDBin.expand (inputCode l))).length

theorem poly_gameDim : Poly gameDim := fst.comp poly_inputCode
theorem poly_gameRows : Poly gameRows := Poly.length.comp poly_binaryRows

lemma gameDim_eq (E : FullInput) : gameDim E.encode = (fullA E).n := E.dim

lemma gameRows_eq (E : FullInput) : gameRows E.encode = (fullRows (fullA E)).length := by
  have h := E.agree.rows.length_eq
  rw [List.length_map] at h
  exact h

def enumCoord : UEnum FullInput.encode (fun E => Fin (fullA E).n) :=
  Enum.fin _ gameDim poly_gameDim gameDim_eq

def enumConstraint : UEnum FullInput.encode (fun E => Fin (fullRows (fullA E)).length) :=
  Enum.fin _ gameRows poly_gameRows gameRows_eq

variable (H : ℕ)

def enumAddr : UEnum FullInput.encode (fun E => Addr (fullA E).n H) :=
  enumWords enumCoord H

def enumHistory : UEnum FullInput.encode (fun E => History (fullA E) H) :=
  Enum.prod (enumAddr H) (enumFixed (Fin H × Signs H × Signs H))

def enumVis : UEnum FullInput.encode (fun E => FinVis (fullA E) H) :=
  Enum.prod (enumFixed Bool) (Enum.prod (enumFixed Bool)
    (Enum.prod (enumAddr H) (enumFixed (Table H))))

def enumLHist : UEnum FullInput.encode (fun E => LHist (fullA E).n H) :=
  enumFixedSigma (Y := fun E k => Addr (fullA E).n k.val × Signs k.val × Signs k.val)
    (fun k : Fin H => Enum.prod (enumAddr k.val) (enumFixed (Signs k.val × Signs k.val)))

def enumCell : UEnum FullInput.encode (fun E => Cell (fullA E).n H) :=
  Enum.prod (enumAddr H) (enumFixed ((Signs H × Signs H) × Table H))

set_option synthInstance.maxSize 2000

/-- Uniform variable lists for each of the two lifted systems. -/
def enumLiftVar : UEnum FullInput.encode (fun E => FVar (fullA E) H) :=
  let h := enumLHist H
  let x := Enum.prod h enumCoord
  let d := enumCell H
  Enum.sum (Enum.prod (enumAddr H) (enumFixed (Table H)))
    (Enum.sum h (Enum.sum x (Enum.sum x (Enum.sum h (Enum.sum h
      (Enum.sum (Enum.prod h enumConstraint) (Enum.sum d
        (Enum.sum (Enum.prod h (Enum.prod enumCoord (enumFixed Bool))) (Enum.sum x d)))))))))

def enumHomVar : UEnum FullInput.encode (fun E => Option (FVar (fullA E) H ⊕ FVar (fullA E) H)) :=
  Enum.option (Enum.sum (enumLiftVar H) (enumLiftVar H))

end Lemmata.SparseEquilibria.Exchange
