module

public import Lemmata.SparseEquilibria.FinSlots

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Signed constraints in the class (2) output order

List the two box constraints per encoded coordinate and the two signed rows per
encoded set. Pulling coefficients back by the coordinate order yields the original
list up to permutation, including multiplicities. This supplies a common order
for the primal inequalities and their dual multipliers.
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
open OutF

variable (E : FullInput)

attribute [local irreducible] inputCode

theorem inputRows_agree :
    ((inputRows (PDBin.expand (inputCode E.encode))).map (pullRow (fullπ E) (fullA E).ζ)).Perm (fullRows (fullA E)) :=
  E.agree.rows

lemma perm_get_order {X Y : Type} (x : List X) (y : List Y) (f : Y → X)
    (h : (y.map f).Perm x) :
    ∃ e : Fin x.length ≃ Fin y.length, ∀ i, f (y.get (e i)) = x.get i := by
  apply match_occurrences x.get (f ∘ y.get)
  intro g
  have hh {Z : Type} (l : List Z) (a : Z → ℕ) : ∑ i, a (l.get i) = (l.map a).sum := by
    conv_rhs => rw [← List.ofFn_get l, List.map_ofFn, List.sum_ofFn]
    rfl
  rw [hh]
  have he := (h.map g).sum_eq
  rw [List.map_map] at he
  exact he.symm.trans (hh y (g ∘ f)).symm

def constraintOrder : Fin (fullRows (fullA E)).length ≃ Fin (inputRows (PDBin.expand (inputCode E.encode))).length :=
  (perm_get_order _ _ _ (inputRows_agree E)).choose

def orderedRow (j : Fin (fullRows (fullA E)).length) :=
  (inputRows (PDBin.expand (inputCode E.encode))).get (constraintOrder E j)

theorem orderedRow_eq (j : Fin (fullRows (fullA E)).length) :
    pullRow (fullπ E) (fullA E).ζ (orderedRow E j) = (fullRows (fullA E)).get j :=
  (perm_get_order _ _ _ (inputRows_agree E)).choose_spec j

def rowOrder : Equiv.Perm (Fin (fullRows (fullA E)).length) :=
  (constraintOrder E).trans (finCongr (by have h := (inputRows_agree E).length_eq; rwa [List.length_map] at h))

theorem inputRows_at (j : Fin (fullRows (fullA E)).length) :
    (inputRows (PDBin.expand (inputCode E.encode)))[(rowOrder E j).val]? = some (orderedRow E j) :=
  List.getElem?_eq_getElem (constraintOrder E j).isLt

lemma orderedRow_alpha (j : Fin (fullRows (fullA E)).length) (i : Fin (fullA E).n) :
    rowAlpha (orderedRow E j) (fullπ E i).val = (fullR (fullA E)).α j i :=
  by change (pullRow (fullπ E) (fullA E).ζ (orderedRow E j)).α i = _; rw [orderedRow_eq]; rfl

lemma orderedRow_beta (j : Fin (fullRows (fullA E)).length) :
    rowBeta (fullA E).ζ (orderedRow E j) = (fullR (fullA E)).β j :=
  by change (pullRow (fullπ E) (fullA E).ζ (orderedRow E j)).β = _; rw [orderedRow_eq]; rfl

lemma ordered_src (i : Fin (fullA E).n) :
    (PDBin.expand (inputCode E.encode)).2.2.2.1.getD (fullπ E i).val 0 =
      sourceNo (fullπ E) ((fullA E).M.src i) := E.agree.src i

lemma ordered_x0 (i : Fin (fullA E).n) :
    qv ((PDBin.expand (inputCode E.encode)).2.2.2.2.getD (fullπ E i).val (0,1)) = (fullA E).x0 i :=
  E.agree.x0 i

end Lemmata.SparseEquilibria.Exchange
