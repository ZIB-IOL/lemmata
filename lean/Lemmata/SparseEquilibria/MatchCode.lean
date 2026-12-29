module

public import Lemmata.SparseEquilibria.PayCode

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Computing the matching and the strict column law

Look up the source in the transported order. A sum of indicators implements
the partial matching with zero at unmatched coordinates.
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

attribute [local irreducible] inputCode

variable {I A : Type} [Coded A] {e : I → A} {E : I → FullInput}
  {j : ∀ i, Fin (fullA (E i)).n} {H : ℕ}

theorem POn.single {n : I → ℕ} (h : POn e n) : POn e (fun i => [n i]) :=
  (h.pair (POn.const [])).comp Poly.cons

theorem POn.num {n : I → ℕ} (h : POn e (fun i => [n i])) : POn e n :=
  (h.atD (POn.const 0) 0).congr (by simp)

theorem POn.coord {X : I → Type} [∀ i, Ranked (X i)] {u : ∀ i, Fin H → X i}
    (hu : POn e (fun i => rk (u i))) (k : Fin H) :
    POn e (fun i => rk (u i k)) := by
  induction H with
  | zero => exact Fin.elim0 k
  | succ H ih =>
    have he (i) : rk (u i) = prependRank (rk (u i 0)) (rk (Fin.tail (u i))) := by
      rw [← rk_cons, Fin.cons_self_tail]
    cases k using Fin.cases with
    | zero => exact hu.left.congr fun i => by rw [he, pfst_prepend]
    | succ k =>
      exact ih (u := fun i => Fin.tail (u i))
        ((hu.comp poly_restRanks).congr fun i => by rw [he, restRanks_prepend]) k

theorem POn.tuple {X : I → Type} [∀ i, Ranked (X i)] {u : ∀ i, Fin H → X i}
    (hu : ∀ k, POn e (fun i => rk (u i k))) : POn e (fun i => rk (u i)) := by
  induction H with
  | zero => exact (POn.const []).congr fun i => rfl
  | succ H ih =>
    have ht := ih (u := fun i => Fin.tail (u i)) fun k => hu k.succ
    exact (((hu 0).pair ht).comp poly_prependRank).congr fun i => by
      change prependRank (rk (u i 0)) (rk (Fin.tail (u i))) = _
      rw [← rk_cons, Fin.cons_self_tail]

theorem POn.source (he : POn e (fun i => (E i).encode))
    (hj : POn e (fun i => (fullπ (E i) (j i)).val)) :
    POn e (fun i => sourceNo (fullπ (E i)) ((fullA (E i)).M.src (j i))) :=
  ((he.comp poly_inputCode).snd.snd.snd.fst.atD hj 0).congr fun i => by
    rw [← ordered_src, List.getD_eq_getElem?_getD]; rfl

theorem POn.qvCast {u : I → ℕ × ℕ} (h : POn e u) :
    RealOn e (fun i => (qv (u i) : ℝ)) :=
  ((RealOn.nat h.fst).div (RealOn.nat h.snd)).congr (by simp [qv])

theorem POn.binCast {u : I → Tol} (h : POn e u) :
    RealOn e (fun i => (qv (PDBin.unpack (u i)) : ℝ)) :=
  ((((h.fst.pair (POn.const [])).word).div ((h.snd.pair (POn.const [])).word))).congr
    (by simp [qv,PDBin.unpack,PDDec.val])

theorem RealOn.x0 (he : POn e (fun i => (E i).encode))
    (hj : POn e (fun i => (fullπ (E i) (j i)).val)) :
    RealOn e (fun i => ((fullA (E i)).x0 (j i) : ℝ)) :=
  (POn.binCast ((he.comp poly_inputCode).snd.snd.snd.snd.atD hj ([],[true]))).congr fun i => by
    rw [← ordered_x0]
    simp only [PDBin.expand,List.getD_eq_getElem?_getD,List.getElem?_map]
    cases (inputCode (E i).encode).2.2.2.2[(fullπ (E i) (j i)).val]? <;> rfl

def coordCode (E : FullInput) (j : Fin (fullA E).n) := rk (fullπ E j)

lemma matching_sum (E : FullInput) (x : Fin (fullA E).n → ℝ) (j : Fin (fullA E).n) :
    (∑ k, if sourceNo (fullπ E) ((fullA E).M.src j) = (fullπ E k).val + 1 then x k else 0) =
      (fullA E).M.apply x j := by
  unfold Matching.apply
  cases (fullA E).M.src j <;> simp [sourceNo, Fin.val_inj]

theorem RealOn.matching (he : POn e (fun i => (E i).encode))
    (hj : POn e (fun i => (fullπ (E i) (j i)).val))
    {x : ∀ i, Fin (fullA (E i)).n → ℝ}
    (hx : RealOn (inputWith e (fun i => coordCode (E i))) (fun p => x p.1 p.2)) :
    RealOn e (fun i => (fullA (E i)).M.apply (x i) (j i)) := by
  let c := fun i => coordCode (E i)
  have hu := POn.input (inputWith e c)
  have hs := (POn.source he hj).pull Sigma.fst hu.fst
  have hn : POn (inputWith e c) (fun p => (fullπ (E p.1) p.2).val + 1) :=
    (POn.num hu.snd).comp (show Poly (fun n : ℕ => n + 1) by fun_prop)
  refine RealOn.congr (RealOn.enumSum (c := c) (z := fun i k =>
      if sourceNo (fullπ (E i)) ((fullA (E i)).M.src (j i)) = (fullπ (E i) k).val + 1
        then x i k else 0) (he.comp enumCoord.poly)
    (fun i => order_spec (fullπ (E i)) (enumCoord.nodup _) (enumCoord.mem _))
    (RealOn.pick (hs.test hn) hx RealOn.zero)) ?_
  exact fun i => matching_sum _ _ _

lemma coordCode_val (E : FullInput) (j : Fin (fullA E).n) :
    coordCode E j = [(fullπ E j).val] := rfl

theorem POn.base {X : I → Type} {B C : Type} [Coded B] [Coded C]
    (c : ∀ i, X i → B) {f : I → C} (h : POn e f) :
    POn (inputWith e c) (fun p => f p.1) :=
  h.pull (fun p : Σ i, X i => p.1) (POn.input (inputWith e c)).fst

theorem POn.arg {X : I → Type} {B : Type} [Coded B] (e : I → A) (c : ∀ i, X i → B) :
    POn (inputWith e c) (fun p => c p.1 p.2) := (POn.input (inputWith e c)).snd

theorem RealOn.pointFamily (he : POn e (fun i => (E i).encode)) :
    RealOn (inputWith e (fun i => coordCode (E i)))
      (fun p => ((fullA (E p.1)).x0 p.2 : ℝ)) := by
  exact RealOn.x0 (I := Σ i, Fin (fullA (E i)).n)
    (e := inputWith e (fun i => coordCode (E i))) (E := fun p => E p.1) (j := fun p => p.2)
    (POn.base (fun i => coordCode (E i)) he)
    (POn.num (n := fun p => (fullπ (E p.1) p.2).val)
      ((POn.arg e (fun i => coordCode (E i))).congr fun p => coordCode_val (E p.1) p.2))

theorem RealOn.matchedPoint (he : POn e (fun i => (E i).encode))
    (hj : POn e (fun i => (fullπ (E i) (j i)).val)) :
    RealOn e (fun i => jmap (fullA (E i)).M (fun j => ((fullA (E i)).x0 j : ℝ)) (j i)) := by
  simp only [jmap_apply, Pi.add_apply]
  apply RealOn.add (RealOn.x0 he hj)
  apply RealOn.matching he hj (x := fun i j => ((fullA (E i)).x0 j : ℝ))
  exact RealOn.pointFamily he

theorem RealOn.probability {x : I → ℝ} (h : RealOn e x) : RealOn e (fun i => prob (x i)) :=
  ((RealOn.const (1/2)).add (h.div (RealOn.const 16))).congr (by norm_num [prob])

theorem RealOn.signedProb {x : I → ℝ} (h : RealOn e x) (b : Bool) :
    RealOn e (fun i => signProb (x i) b) := by
  cases b
  · exact RealOn.one.sub h
  · exact h

theorem RealOn.strictLaw (he : POn e (fun i => (E i).encode))
    {u : ∀ i, Addr (fullA (E i)).n H} (hu : POn e (fun i => rk (ordAddr H (fullπ (E i)) (u i))))
    (φ : Table H) : RealOn e (fun i => strictColLaw (fullA (E i)) H (u i) φ) := by
  unfold strictColLaw realLaw fac
  apply RealOn.prod
  intro k
  have hj : POn e (fun i => (fullπ (E i) (u i k)).val) :=
    POn.num (POn.coord (u := fun i => ordAddr H (fullπ (E i)) (u i)) hu k)
  exact RealOn.prod fun a => RealOn.signedProb (RealOn.probability (RealOn.matchedPoint he hj)) (φ k a)

end Lemmata.SparseEquilibria.Exchange
