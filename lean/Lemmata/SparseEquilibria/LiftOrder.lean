module

public import Lemmata.SparseEquilibria.InputOrder

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Transport the two input numberings through the lift

The programs enumerate the same finite code sets. The equivalences specify
which mathematical address, multiplier and slack occurrence each code denotes.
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

set_option synthInstance.maxSize 4000

section Orders

variable {n m : ℕ} (H : ℕ) (u : Equiv.Perm (Fin n)) (v : Equiv.Perm (Fin m))

def ordAddr : Equiv.Perm (Addr n H) := Equiv.arrowCongr (Equiv.refl _) u
def ordHist : Equiv.Perm (LHist n H) :=
  Equiv.sigmaCongrRight fun k => Equiv.prodCongr (ordAddr k.val u) (Equiv.refl _)
def ordCell : Equiv.Perm (Cell n H) := Equiv.prodCongr (ordAddr H u) (Equiv.refl _)

def ordVar : Equiv.Perm (LVar n H m) :=
  let h := ordHist H u
  let x := Equiv.prodCongr h u
  let a := Equiv.prodCongr (ordAddr H u) (Equiv.refl (Table H))
  let s := Equiv.prodCongr h (Equiv.prodCongr u (Equiv.refl Bool))
  let d := ordCell H u
  Equiv.sumCongr a (Equiv.sumCongr h (Equiv.sumCongr x (Equiv.sumCongr x
    (Equiv.sumCongr h (Equiv.sumCongr h (Equiv.sumCongr (Equiv.prodCongr h v)
      (Equiv.sumCongr d (Equiv.sumCongr s (Equiv.sumCongr x d)))))))))

def ordBasic : Equiv.Perm (BasicSlot n H m) :=
  let h := ordHist H u
  let x := Equiv.prodCongr h u
  let y := Equiv.prodCongr h v
  Equiv.sumCongr (Equiv.prodCongr (ordAddr H u) (Equiv.refl _))
    (Equiv.sumCongr y (Equiv.sumCongr x (Equiv.sumCongr x (Equiv.sumCongr h (Equiv.sumCongr h y)))))

def ordScore : Equiv.Perm (ScoreSlot n H) :=
  let h := ordHist H u
  let f := fun T : Type => Equiv.prodCongr h (Equiv.prodCongr u (Equiv.refl T))
  Equiv.sumCongr (f _) (Equiv.sumCongr (f _) (Equiv.sumCongr (f _)
    (Equiv.sumCongr (f _) (Equiv.prodCongr h u))))

def ordSlot : Equiv.Perm (LiftSlot n H m) :=
  let d := Equiv.prodCongr (ordAddr H u) (Equiv.refl (Active H))
  Equiv.sumCongr (ordBasic H u v) (Equiv.sumCongr d (Equiv.sumCongr (ordScore H u)
    (Equiv.sumCongr (Equiv.prodCongr d (Equiv.refl _)) d)))

end Orders

variable (H : ℕ) (E : FullInput)

def historyOrder : Equiv.Perm (History (fullA E) H) :=
  Equiv.prodCongr (ordAddr H (fullπ E)) (Equiv.refl _)

def historyCode (h : History (fullA E) H) := rk (historyOrder H E h)

def variableOrder : Equiv.Perm (FVar (fullA E) H) := ordVar H (fullπ E) (rowOrder E)

def slackOrder : Equiv.Perm (SlackSlot (fullA E) H) :=
  let s := ordSlot H (fullπ E) (rowOrder E)
  Equiv.sumCongr s s

def visOrder : Equiv.Perm (FinVis (fullA E) H) :=
  Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl _)
    (Equiv.prodCongr (ordAddr H (fullπ E)) (Equiv.refl _)))

lemma order_spec {X : Type} [Ranked X] {l : List (List ℕ)} (u : Equiv.Perm X)
    (hd : l.Nodup) (hm : ∀ a, a ∈ l ↔ ∃ x : X, rk x = a) :
    Number.Spec (fun x => rk (u x)) [] l := by
  refine ⟨Ranked.inj.comp u.injective, hd, fun a => (hm a).trans ?_, List.nodup_nil,
    fun _ h => absurd h List.not_mem_nil⟩
  exact ⟨fun ⟨x,h⟩ => ⟨u.symm x, by simpa using h⟩, fun ⟨x,h⟩ => ⟨u x,h⟩⟩

end Lemmata.SparseEquilibria.Exchange
