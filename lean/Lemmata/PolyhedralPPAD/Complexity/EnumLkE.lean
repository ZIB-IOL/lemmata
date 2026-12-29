module

public import Lemmata.PolyhedralPPAD.Complexity.AllowE

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Uniform enumerations of the equation indices `LkE`

The equation indices of a lookup block (`Lookup.Enc.LkE`) are a sum of
eight summands. Two are subtypes defined by the graph data:
* the excluded site entries `{x // ¬ allowT x}` (`AllowE.enumNotAllow`);
* the rejected predicate patterns `{x // ok x = false}` (`enumNotOk`, here), decided from the
  truth tables of `GraphData.predsE` (`qPred_rk`).
The other summands are products of enumerations already available. `enumLkE` assembles them.
-/

namespace Lemmata.PolyhedralPPAD.EnumLkE

open Lookup Coding LG Asm Ranked EnumLk Complexity ParseEOL Params GraphData AllowE Enum
open Superstring.BitCode Superstring.BitCode.Poly

variable (E : EndOfLine)

/-! ### Rejected predicate patterns -/

/-- The index of a pattern in a truth table. -/
def patIdx (f : Fin 3 → Bool) : ℕ :=
  (if f 0 then 1 else 0) + 2 * (if f 1 then 1 else 0) + 4 * (if f 2 then 1 else 0)

lemma pat_patIdx (f : Fin 3 → Bool) : pat (patIdx f) = f := by
  rw [fin3_cases f]
  generalize f 0 = a; generalize f 1 = b; generalize f 2 = c
  funext k
  fin_cases k <;> cases a <;> cases b <;> cases c <;> rfl

lemma patIdx_lt (f : Fin 3 → Bool) : patIdx f < 8 := by
  unfold patIdx; split_ifs <;> omega

/-- **The test on the code of `⟨β, π, pat⟩`**: the predicate `π` of stage `β.1` rejects `pat`. -/
def qPred (p : List Bool × List ℕ) : Bool :=
  !((((predsE p.1 (stepOf (pfst p.2)))[(pfst (psnd p.2)).headD 0]?.getD ((0, 0, 0), [])).2)[
    entry (psnd (psnd p.2)) 1 + 2 * entry (psnd (psnd p.2)) 3 +
      4 * entry (psnd (psnd p.2)) 5]?.getD true)

theorem qPred_rk (x : Σ β : Branch (graph E), Fin ((graph E).preds β.1).length × (Fin 3 → Bool)) :
    qPred (E.encode, rk x) = true ↔ (((graph E).preds x.1.1).get x.2.1).ok x.2.2 = false := by
  obtain ⟨β, π, f⟩ := x
  have hx : rk (⟨β, π, f⟩ : Σ β : Branch (graph E),
      Fin ((graph E).preds β.1).length × (Fin 3 → Bool)) =
      Enum.pc (rk β) (Enum.pc [π.val] (rk f)) := rfl
  have hidx : entry (rk f) 1 + 2 * entry (rk f) 3 + 4 * entry (rk f) 5 = patIdx f := by
    rw [rk_pat]; rfl
  have hp := predsE_eq E β.1
  have hπ : π.val < (predsE E.encode β.1.val).length := by
    rw [← hp]; exact lt_of_lt_of_eq π.isLt (List.length_map _).symm
  have hget : (predsE E.encode β.1.val)[π.val]? =
      some (pcode (pnE E) (((graph E).preds β.1).get π)) := by
    rw [← hp]; erw [List.getElem?_map, List.getElem?_eq_getElem π.isLt]; rfl
  unfold qPred
  simp only [hx, pfst_pc, psnd_pc, stepOf_rk, List.headD_cons]
  rw [hidx, hget, Option.getD_some]
  simp only [pcode, tbl]
  rw [List.getElem?_map, List.getElem?_range (patIdx_lt f), Option.map_some, Option.getD_some,
    pat_patIdx]
  simp

/-- **The rejected predicate patterns, uniformly.** -/
noncomputable def enumNotOk : UEnum EndOfLine.encode (fun E =>
    {x : Σ β : Branch (graph E), Fin ((graph E).preds β.1).length × (Fin 3 → Bool) //
      (((graph E).preds x.1.1).get x.2.1).ok x.2.2 = false}) :=
  Enum.filter (Enum.sigma enumBranch enumPredF)
    (fun E x => (((graph E).preds x.1.1).get x.2.1).ok x.2.2 = false) qPred (by
      unfold qPred
      have hs : Poly (fun p : List Bool × List ℕ => stepOf (pfst p.2)) := by
        unfold stepOf; fun_prop
      have hP : Poly (fun p : List Bool × List ℕ => predsE p.1 (stepOf (pfst p.2))) :=
        Poly.comp (g := fun q : List Bool × ℕ => predsE q.1 q.2) poly_predsE (fst.pair hs)
      have hT : Poly (fun p : List Bool × List ℕ =>
          ((predsE p.1 (stepOf (pfst p.2)))[(pfst (psnd p.2)).headD 0]?.getD
            ((0, 0, 0), [])).2) := by
        fun_prop
      unfold AllowE.entry
      fun_prop)
    (fun E x => by rw [Bool.eq_iff_iff, decide_eq_true_iff]; exact qPred_rk E x)


/-! ### The predicate fibre with a constant factor -/

/-- The listing of `Fin (preds β.1).length × X` from `(E.encode, rk β)`, with `X` listed by `g`. -/
def predListG (g : List Bool → List (List ℕ)) (p : List Bool × List ℕ) : List (List ℕ) :=
  ((List.range (predLen (ccOf p.1) (stepOf p.2))).map fun k =>
    (g p.1).map fun b => pc [k] b).flatten

/-- **The predicate fibre `Fin (preds β.1).length × X`**, uniformly, for a constant `X`. -/
noncomputable def predFG {X : Type} [Ranked X] (eX : UEnum EndOfLine.encode (fun _ => X)) :
    UEnumF EndOfLine.encode (fun E => Branch (graph E))
      (fun E β => Fin ((graph E).preds β.1).length × X) :=
  ofListF (predListG eX.f) (by
    have hb : Poly (fun c : (List Bool × List ℕ) × ℕ => eX.f c.1.1) := eX.poly.comp (fst.comp fst)
    have hk : Poly (fun c : (List Bool × List ℕ) × ℕ => (eX.f c.1.1).map fun b => pc [c.2] b) :=
      mapFn (f := fun d : ((List Bool × List ℕ) × ℕ) × List ℕ => pc [d.1.2] d.2)
        (poly_pc.comp ((cons.comp ((snd.comp fst).pair (const []))).pair snd)) hb
    have hst : Poly stepOf := (getD 0).comp (Superstring.BitCode.Poly.id.pair (const 1))
    have hl : Poly (fun p : List Bool × List ℕ => predLen (ccOf p.1) (stepOf p.2)) :=
      Poly.comp (g := fun p : (ℕ × ℕ × ℕ) × ℕ => predLen p.1 p.2) poly_predLen
        ((poly_ccOf.comp fst).pair (hst.comp snd))
    exact Poly.comp (g := List.flatten) Poly.flatten
      (mapFn hk (Poly.comp (g := List.range) Poly.range hl)))
    (fun E β c => by
      unfold predListG
      rw [stepOf_rk, ccOf_encode, ← preds_len]
      constructor
      · intro h
        obtain ⟨L, hL, hc⟩ := List.mem_flatten.1 h
        obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hL
        obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hc
        obtain ⟨g, rfl⟩ := (eX.mem E b).1 hb
        exact ⟨(⟨k, List.mem_range.1 hk⟩, g), rfl⟩
      · rintro ⟨⟨k, g⟩, rfl⟩
        refine List.mem_flatten.2 ⟨_, List.mem_map.2 ⟨k.val, List.mem_range.2 k.isLt, rfl⟩, ?_⟩
        exact List.mem_map.2 ⟨rk g, (eX.mem E _).2 ⟨g, rfl⟩, rfl⟩)

/-- `Fin 3 × Bool`, a constant type. -/
def enum3B : UEnum EndOfLine.encode (fun _ => Fin 3 × Bool) :=
  Enum.prod (Enum.fin (fun _ => 3) (fun _ => 3) (const 3) (fun _ => rfl)) enumBool

/-! ### `LkE` -/

/-- **The equation indices `LkE` of the lookup block of `encE E`, uniformly.** -/
noncomputable def enumLkE : UEnum EndOfLine.encode (fun E => (encE E).LkE) :=
  sum unit <| sum (prod enumBranch enumSites) <|
    sum (prod enumBranch (prod enumLine (prod enumF enumF))) <|
      sum enumNotAllow <| sum (Enum.sigma enumBranch (predFG enum3B)) <|
        sum enumNotOk <| sum unit (prod enumOutK enumBool)

end Lemmata.PolyhedralPPAD.EnumLkE
