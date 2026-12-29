module

public import Lemmata.SparseEquilibria.MeanCode

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Uniform finite decoder

Evaluate both branch sums for every history, then invert the matching and
return the coordinates in the order used by the sign decoder. Division is
total even for histories of zero mass.
-/

open Finset
open scoped Classical
noncomputable section
open Lemmata.PolyhedralPPAD Lemmata.PolyhedralPPAD.Exact
namespace Lemmata.SparseEquilibria.Exchange
open Lemmata.SparseEquilibria.Info Lemmata.SparseEquilibria.Sparse Lemmata.PolyhedralPPAD.MinMax
open Asm Size
open Superstring.BitCode Superstring.BitCode.Poly Ranked Enum NumE
open Complexity PaperMembership
open OutF
open PDDec AllowE

set_option synthInstance.maxSize 4000

variable {H lam : ℕ} {I A : Type} [Coded A] {e : I → A} {E : I → FullInput}
  {ys : I → List QEnt} {q : ∀ i, SparseVI.Actions (finN (fullA (E i)) H lam)}
  {data : List Bool → LetterData} {u : ∀ i, Addr (fullA (E i)).n H}
  {j : ∀ i, Fin (fullA (E i)).n} {h : ∀ i, History (fullA (E i)) H}

theorem POn.updateAddr (hu : POn e (fun i => rk (ordAddr H (fullπ (E i)) (u i))))
    (hj : POn e (fun i => (fullπ (E i) (j i)).val)) (k : Fin H) :
    POn e (fun i => rk (ordAddr H (fullπ (E i)) (Function.update (u i) k (j i)))) := by
  apply POn.tuple (u := fun i => ordAddr H (fullπ (E i)) (Function.update (u i) k (j i)))
  intro m
  change POn e (fun i => rk (fullπ (E i) (Function.update (u i) k (j i) m)))
  by_cases hm : m = k
  · simp only [hm, Function.update_self]
    exact POn.single hj
  · simp only [Function.update_of_ne hm]
    exact POn.coord (u := fun i => ordAddr H (fullπ (E i)) (u i)) hu m

theorem RealOn.filteredSum {X : Type} [Fintype X] {z : I → X → ℝ}
    (hz : ∀ a, RealOn e (fun i => z i a)) (P : X → Prop) [DecidablePred P] :
    RealOn e (fun i => ∑ a, if P a then z i a else 0) := by
  apply RealOn.sum
  intro a
  by_cases h : P a
  · simpa only [ite_eq_left h] using hz a
  · simp only [ite_eq_right h]; exact .zero

theorem RealOn.branch (hd : Poly data)
    (hd' : ∀ E : FullInput, DataSpec H lam E (data E.encode))
    (he : POn e (fun i => (E i).encode)) (hy : POn e ys)
    (hv : ∀ i, SparseVI.VectorOK (ys i) (q i))
    (hu : POn e (fun i => rk (ordAddr H (fullπ (E i)) (u i))))
    (hj : POn e (fun i => (fullπ (E i) (j i)).val)) (k : Fin H) (s o : Signs H) :
    RealOn e (fun i => readField (directMean (q i ∘ actionIndex H lam (E i))) (u i) k s o (j i)) := by
  have ht := RealOn.repaired (u := fun i => Function.update (u i) k (j i))
    hd hd' he hy hv (POn.updateAddr hu hj k)
  have hn := RealOn.filteredSum (z := fun i => directMean (q i ∘ actionIndex H lam (E i))
      (Function.update (u i) k (j i))) ht
    (fun θ => Agrees θ s o k.val ∧ θ k (pre o k) = true)
  have hm := RealOn.filteredSum (z := fun i => directMean (q i ∘ actionIndex H lam (E i))
      (Function.update (u i) k (j i))) ht (fun θ => Agrees θ s o k.val)
  have h16 : RealOn e (fun _ => 16) := (RealOn.const 16).congr (by norm_num)
  have hh : RealOn e (fun _ => 1 / 2) := (RealOn.const (1/2)).congr (by norm_num)
  exact h16.mul ((hn.div hm).sub hh)

def historyRead (E : FullInput) (q : SparseVI.Actions (finN (fullA E) H lam))
    (h : History (fullA E) H) :=
  readField (directMean (q ∘ actionIndex H lam E)) h.1 h.2.1 h.2.2.2 h.2.2.1

theorem RealOn.history (hd : Poly data)
    (hd' : ∀ E : FullInput, DataSpec H lam E (data E.encode))
    (he : POn e (fun i => (E i).encode)) (hy : POn e ys)
    (hv : ∀ i, SparseVI.VectorOK (ys i) (q i))
    (hh : POn e (fun i => historyCode H (E i) (h i)))
    (hj : POn e (fun i => (fullπ (E i) (j i)).val)) :
    RealOn e (fun i => historyRead (E i) (q i) (h i) (j i)) := by
  have hu : POn e (fun i => rk (ordAddr H (fullπ (E i)) (h i).1)) :=
    hh.left.congr fun i => pfst_pc _ (rk (h i).2)
  have hk : POn e (fun i => rk (h i).2) :=
    hh.right.congr fun i => psnd_pc (rk (ordAddr H (fullπ (E i)) (h i).1)) _
  exact RealOn.casesOf (a := fun i => (h i).2)
    (z := fun i b => historyRead (E i) (q i) ((h i).1, b) (j i)) hk fun b =>
      RealOn.branch (u := fun i => (h i).1) hd hd' he hy hv hu hj b.1 b.2.2 b.2.1

theorem RealOn.candidate (hd : Poly data)
    (hd' : ∀ E : FullInput, DataSpec H lam E (data E.encode))
    (he : POn e (fun i => (E i).encode)) (hy : POn e ys)
    (hv : ∀ i, SparseVI.VectorOK (ys i) (q i))
    (hh : POn e (fun i => historyCode H (E i) (h i)))
    (hj : POn e (fun i => (fullπ (E i) (j i)).val)) :
    RealOn e (fun i => numberedCandidate (actionIndex H lam (E i)) (q i) (h i) (j i)) := by
  let c := fun i => coordCode (E i)
  have hk : POn (inputWith e c) (fun p => (fullπ (E p.1) p.2).val) :=
    POn.num ((POn.arg e c).congr fun p => coordCode_val (E p.1) p.2)
  have hx := RealOn.history (I := Σ i, Fin (fullA (E i)).n) (e := inputWith e c)
    (H := H) (lam := lam) (E := fun p => E p.1) (q := fun p => q p.1)
    (j := fun p => p.2) (h := fun p => h p.1)
    hd hd' (POn.base c he) (POn.base c hy) (fun p => hv p.1) (POn.base c hh) hk
  unfold numberedCandidate jinv
  simp only [Pi.sub_apply]
  exact (RealOn.history hd hd' he hy hv hh hj).sub (RealOn.matching he hj
    (x := fun i => historyRead (E i) (q i) (h i)) hx)

/-- Semantic inputs to the point program. Only the code, the rational vector
and the ranked history are passed to the machine. -/
abbrev PointQuery (H lam : ℕ) :=
  Σ F : FullInput, (Σ xs : List QEnt,
    {v : SparseVI.Actions (finN (fullA F) H lam) // SparseVI.VectorOK xs v}) ×
      History (fullA F) H

def PointQuery.code (p : PointQuery H lam) : HistoryInput :=
  ((p.1.encode, p.2.1.1), historyCode H p.1 p.2.2)

def pointList (u : HistoryInput × ℕ → FractionCode) (z : HistoryInput) : List QEnt :=
  (List.range (gameDim z.1.1)).map fun i => packFrac (u (z, i))

attribute [local irreducible] gameDim

theorem poly_pointList {u : HistoryInput × ℕ → FractionCode} (hu : Poly u) :
    Poly (pointList u) := by
  unfold pointList
  have hn : Poly (fun p : HistoryInput => gameDim p.1.1) :=
    poly_gameDim.comp (fst.comp fst)
  exact mapFn (poly_packFrac hu) (Poly.range.comp hn)

lemma pointList_eq (u : HistoryInput × ℕ → FractionCode) (F : FullInput)
    (xs : List QEnt) (r : List ℕ) (x : Fin (fullA F).n → ℝ)
    (hu : ∀ i, Represents (u (((F.encode, xs), r), (fullπ F i).val)) (x i)) :
    ptOf (pointList u ((F.encode, xs), r)) (fullA F).n ∘ fullπ F = x := by
  funext i
  simp only [Function.comp_apply, ptOf, pointList, Complexity.entry, gameDim_eq,
    List.getElem?_map, List.getElem?_range, (fullπ F i).isLt, Option.map_some, Option.getD_some]
  exact (hu i).signed.2

theorem pointProgram (hd : Poly data)
    (hd' : ∀ F : FullInput, DataSpec H lam F (data F.encode)) :
    ∃ point : HistoryInput → List QEnt, Poly point ∧
      ∀ (F : FullInput) (xs : List QEnt) (v : SparseVI.Actions (finN (fullA F) H lam)),
      SparseVI.VectorOK xs v → PointSpec (H := H) (lam := lam) F point xs v := by
  let c := fun p : PointQuery H lam => fun i : Fin (fullA p.1).n => (fullπ p.1 i).val
  have hp := POn.input (@PointQuery.code H lam)
  have hc := RealOn.candidate (I := Σ p : PointQuery H lam, Fin (fullA p.1).n)
    (e := inputWith PointQuery.code c) (E := fun p => p.1.1) (H := H) (lam := lam)
    (q := fun p => p.1.2.1.2.val) (j := fun p => p.2) (h := fun p => p.1.2.2)
    hd hd' (POn.base c hp.fst.fst) (POn.base c hp.fst.snd) (fun p => p.1.2.1.2.property)
    (POn.base c hp.snd) (POn.arg PointQuery.code c)
  obtain ⟨u, hu, eu⟩ := hc
  refine ⟨pointList u, poly_pointList hu, fun F xs v hv a => ?_⟩
  apply pointList_eq
  exact fun i => eu ⟨⟨F, ⟨xs, v, hv⟩, a⟩, i⟩

end Lemmata.SparseEquilibria.Exchange
