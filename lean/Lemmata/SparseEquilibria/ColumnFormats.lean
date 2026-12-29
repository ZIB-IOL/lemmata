module

public import Lemmata.SparseEquilibria.SparseWitness
public import Lemmata.PolyhedralPPAD.Complexity.FiniteTM

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! One exponent, one game and one numerical column decoder in thm:cce.
Mixtures need only the weights and column components. The decoded vertex is
independent of how the rational marginal was represented. -/

open Finset
noncomputable section
open Lemmata.PolyhedralPPAD Lemmata.PolyhedralPPAD.Exact
namespace Lemmata.SparseEquilibria.Exchange
open Asm SparseVI Superstring.BitCode Superstring.BitCode.Poly Complexity

variable {n t : ℕ} {π : Law n}

/-- Compute a weighted column coordinate without expanding the joint table. -/
def colTerm (j : ℕ) (w : QEnt × PairCode) :=
  timesQ w.1 (Complexity.entry w.2.2 j)

def mixColumns (p : ℕ × Weighted) : List QEnt :=
  (List.range p.1).map fun j => packFrac (addList (p.2.map (colTerm j)))

theorem poly_mixColumns : Poly mixColumns := by
  have hm : Poly (fun p : ((ℕ × Weighted) × ℕ) × (QEnt × PairCode) =>
      colTerm p.1.2 p.2) := by unfold colTerm; fun_prop
  exact mapFn (poly_packFrac (poly_addList.comp (mapFn hm (snd.comp fst))))
    (Poly.range.comp fst)

lemma colTerm_ok {ws : Weighted} (h : WeightedOK ws π t) (j : Fin n) :
    Represents (addList (ws.map (colTerm j))) (colMarg π j) := by
  have hp : ∀ q ∈ ws.map (colTerm j), 0 < bv q.2 := by
    intro q hq
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hq
    obtain ⟨ha, _, _, hc, _⟩ := h.2.1 w hw
    exact timesQ_pos ha (ent_pos hc j)
  have he : colMarg π j =
      (ws.map fun w => (qval w.1 : ℝ) * ptOf w.2.2 n j).sum := by
    simp only [colMarg, ← h.2.2.2, pairLaw, product_apply]
    rw [← List.ofFn_get ws]
    simp only [List.map_ofFn,List.sum_ofFn,Function.comp_apply]
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    have hk := (h.2.1 (ws.get k) (List.get_mem ws k)).2.2.2.2.1.2
    rw [← mul_sum, ← sum_mul, hk, one_mul]
  rw [he]
  simpa only [List.map_map,Function.comp_def,colTerm,timesQ_val,Rat.cast_mul,ptOf]
    using addList_ok _ hp

theorem mixColumns_ok {ws : Weighted} (h : WeightedOK ws π t) :
    VectorOK (mixColumns (n,ws)) (colMarg π) := by
  refine ⟨by simp [mixColumns],?_,?_⟩
  · intro q hq
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
    exact (colTerm_ok h ⟨j,List.mem_range.mp hj⟩).signed.1
  funext j
  simp only [ptOf,Complexity.entry,mixColumns,List.getElem?_map,List.getElem?_range,
    j.isLt,Option.map_some,Option.getD_some]
  exact (colTerm_ok h j).signed.2

variable {α : Type} [Coded α]

/-- Every format passes a single vector to the same decoder. -/
def viaColumn (build : List Bool → Game) (decode : List Bool × List QEnt → List Bool)
    (extract : ℕ × α → List QEnt) (p : List Bool × α) : List Bool :=
  decode (p.1,extract ((build p.1).1,p.2))

theorem poly_viaColumn {build : List Bool → Game} {decode : List Bool × List QEnt → List Bool}
    {extract : ℕ × α → List QEnt} (hb : Poly build) (hd : Poly decode) (he : Poly extract) :
    Poly (viaColumn build decode extract) :=
  hd.comp (fst.pair (he.comp ((fst.comp (hb.comp fst)).pair snd)))

def tableColumns (p : ℕ × List QEnt) := columnList p.1 p.2
def uniformColumns (t : ℕ) (p : ℕ × Uniform) := mixColumns (p.1,uniformMix t p.2)

def ColumnFormats (c t : ℕ) : Prop :=
  ∃ (build : List Bool → Game) (decode : List Bool × List QEnt → List Bool),
    FiniteTM build ∧ FiniteTM decode ∧ FiniteTM (viaColumn build decode tableColumns) ∧
    FiniteTM (viaColumn build decode mixColumns) ∧ FiniteTM (viaColumn build decode (uniformColumns t)) ∧
    ∀ E : EndOfLine, let g := build E.encode
    ∃ (n : ℕ) (A B : Pay n) (answer : Actions n → List Bool), GameOK g A B ∧
      (∀ q ys, VectorOK ys q → decode (E.encode,ys) = answer q) ∧
      ∀ π : Law n, (CE A B π (target c g) ∨ CCE A B π (target c g)) →
      (π.rank ≤ t → ∀ ys, VectorOK ys (colMarg π) → solvesCode E (decode (E.encode,ys))) ∧
      (∀ xs, TableOK xs π → (π.rank ≤ t ∨ NonnegRankLE π t) →
        viaColumn build decode tableColumns (E.encode,xs) = answer (colMarg π) ∧
        solvesCode E (answer (colMarg π))) ∧
      (∀ ws, WeightedOK ws π t →
        viaColumn build decode mixColumns (E.encode,ws) = answer (colMarg π) ∧
        solvesCode E (answer (colMarg π))) ∧
      (∀ us, UniformOK us π t →
        viaColumn build decode (uniformColumns t) (E.encode,us) = answer (colMarg π) ∧
        solvesCode E (answer (colMarg π)))

theorem column_formats (ht : 0 < t) : ∃ c : ℕ, 0 < c ∧ ColumnFormats c t := by
  obtain ⟨H,lam,c,_,_,hc,hg,hs⟩ := gameFrom_sound ht
  obtain ⟨d,pd,ed⟩ := uniformData H lam
  obtain ⟨p,pp,ep⟩ := pointProgram pd ed
  let build := fun l => gameFrom H lam (l,d l)
  have hb : Poly build := hg.comp (Poly.id.pair pd)
  have hd := poly_runSearch H pp
  have hx : Poly tableColumns := poly_columnList fst snd
  have hu : Poly (uniformColumns t) := poly_mixColumns.comp (fst.pair ((poly_uniformMix t).comp snd))
  refine ⟨c,hc,build,runSearch H p,hb.finiteTM,hd.finiteTM,(poly_viaColumn hb hd hx).finiteTM,
    (poly_viaColumn hb hd poly_mixColumns).finiteTM,(poly_viaColumn hb hd hu).finiteTM,fun E => ?_⟩
  obtain ⟨hok,hw⟩ := hs E _ (ed E)
  let ans := fun q => List.ofFn (orderedResult (actionIndex H lam E) (historyList H E) q)
  have eqn : ∀ q ys, VectorOK ys q → runSearch H p (E.encode,ys) = ans q :=
    fun q ys hy => runSearch_eq E (ep E ys q hy)
  refine ⟨_,_,_,ans,hok,eqn,fun π he => ?_⟩
  have hce := he.elim ce_cce id
  have sol := fun hr ys hy => hw π hce hr p ys (ep E ys _ hy)
  have ok (hr : π.rank ≤ t) (ys) (hy : VectorOK ys (colMarg π)) :
      runSearch H p (E.encode,ys) = ans (colMarg π) ∧ solvesCode E (ans (colMarg π)) :=
    ⟨eqn _ _ hy,eqn _ _ hy ▸ sol hr ys hy⟩
  refine ⟨sol,fun xs h hr => ?_,fun ws h => ?_,fun us h => ?_⟩
  · unfold viaColumn tableColumns
    dsimp only
    rw [show (build E.encode).1 = _ from hok.1]
    exact ok (hr.elim id rank_of_nonneg) _ (columnList_ok h hce.1)
  · unfold viaColumn
    dsimp only
    rw [show (build E.encode).1 = _ from hok.1]
    exact ok (rank_of_nonneg (weighted_rank h)) _ (mixColumns_ok h)
  · unfold viaColumn uniformColumns
    dsimp only
    rw [show (build E.encode).1 = _ from hok.1]
    have h' := uniformMix_ok ht h
    exact ok (rank_of_nonneg (weighted_rank h')) _ (mixColumns_ok h')

end Lemmata.SparseEquilibria.Exchange
