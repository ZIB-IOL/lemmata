module

public import Lemmata.SparseEquilibria.WeightCode

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Enumerating all homogenized equations

Include every occurrence and retain zero rows on active cells. Duplicates
and zero rows leave the kernel unchanged. Slack letters use a separate
occurrence-preserving enumeration.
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
open PDDec AllowE

set_option synthInstance.maxSize 4000

abbrev BranchSlot (n H : ℕ) := Addr n H × Signs H × Signs H × Fin H

abbrev EqSlot (n H : ℕ) :=
  Addr n H ⊕ BranchSlot n H ⊕ BranchSlot n H ⊕ (LHist n H × Fin n) ⊕ LHist n H ⊕
    Cell n H ⊕ (Addr n H × Signs H × Signs H) ⊕ Cell n H

section Equations
variable {n m H : ℕ} (R : Rows n m) (M : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))

def eqSlotRow : EqSlot n H → SRow (LVar n H m) :=
  Sum.elim lawSumR (Sum.elim reachR (Sum.elim (plusR M) (Sum.elim (dualTR R)
    (Sum.elim (dualHR R) (Sum.elim dOffR (Sum.elim dSumR rrOffR))))))

def eqOnly {V : Type} (r : SRow V) := if r.eq then r else trivRow

lemma eqOnly_le {V : Type} (l : List (V × ℝ)) (c : ℝ) : eqOnly (leRow l c) = trivRow := rfl
lemma eqOnly_eq {V : Type} (l : List (V × ℝ)) (c : ℝ) : eqOnly (eqRow l c) = eqRow l c := rfl
lemma eqOnly_off {V : Type} (q : Prop) [Decidable q] (l : List (V × ℝ)) (c : ℝ) :
    eqOnly (if q then eqRow l c else trivRow) = if q then eqRow l c else trivRow := by
  split <;> rfl
lemma eqOnly_on {V : Type} (q : Prop) [Decidable q] (l : List (V × ℝ)) (c : ℝ) :
    eqOnly (if q then leRow l c else trivRow) = trivRow := by split <;> rfl

lemma eqOnly_check {V : Type} (P : SRow V → Prop) (h : P trivRow) (r : SRow V) :
    (r.eq = true → P r) ↔ P (eqOnly r) := by
  cases he : r.eq <;> simp [eqOnly, he, h]

lemma all_trivial {X : Type} : (∀ _ : X, True) ↔ True := by simp

set_option maxHeartbeats 600000 in
lemma eqSlot_all (P : SRow (LVar n H m) → Prop) (h : P trivRow) :
    (∀ r ∈ liftRows R M (devLines H), r.eq = true → P r) ↔
      ∀ a : EqSlot n H, P (eqSlotRow R M a) := by
  rw [forall_liftRows (P := fun r => r.eq = true → P r)]
  simp only [eqOnly_check P h]
  simp only [eqSlotRow, Sum.forall,
    Sum.elim_inl, Sum.elim_inr, lawLowR, lawSumR, reachR, plusR, memR, tloR, thiR,
    hboxR, mu0R, muR, dualTR, dualHR, dLowR, dOffR, dSumR, gpPlusR, gpMinusR,
    gpLowR, gqLeR, gqGeR, rrLeR, rrGeR, rrOffR, eqOnly_off, eqOnly_on,
    eqOnly_eq, eqOnly_le, h, all_trivial, true_and]

end Equations

variable (H : ℕ)

abbrev BothEq (F : FullInstance) (H : ℕ) := Bool × EqSlot F.n H

def equationRow (F : FullInstance) (a : BothEq F H) : SRow (FVar F H ⊕ FVar F H) :=
  (eqSlotRow (fullR F) (sideMap a.1 F) a.2).mapV (finSide a.1)

lemma prod_equations {V : Type} (rs ts : List (SRow V)) (P : SRow (V ⊕ V) → Prop) :
    (∀ r ∈ prodRows rs ts, r.eq = true → P r) ↔
    (∀ r ∈ rs, r.eq = true → P (r.mapV Sum.inl)) ∧
    (∀ r ∈ ts, r.eq = true → P (r.mapV Sum.inr)) := by
  constructor
  · intro h
    constructor
    · intro r hr he
      exact h _ (mem_prodRows.mpr ⟨Or.inl ⟨r, hr, rfl⟩,
        fun hh => by have h' := congrArg SRow.eq hh; simp [SRow.mapV, he, trivRow] at h'⟩) he
    · intro r hr he
      exact h _ (mem_prodRows.mpr ⟨Or.inr ⟨r, hr, rfl⟩,
        fun hh => by have h' := congrArg SRow.eq hh; simp [SRow.mapV, he, trivRow] at h'⟩) he
  · intro h r hr he
    rcases (mem_prodRows.mp hr).1 with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
    · exact h.1 a ha he
    · exact h.2 a ha he

lemma homV_triv {V : Type} : homV (trivRow : SRow V) = 0 := by
  funext v
  cases v <;> simp [homV, trivRow, coefV]

theorem equation_kernel (F : FullInstance) (x : HomCoord F H → ℝ) :
    (∀ a, homV (equationRow H F a) ⬝ᵥ x = 0) ↔ x ∈ dotKer (homRows (finRows F H)) := by
  have he : x ∈ dotKer (homRows (finRows F H)) ↔
      ∀ r ∈ finRows F H, r.eq = true → homV r ⬝ᵥ x = 0 := by
    constructor
    · exact fun h r hr he => h _ (mem_homRows.mpr ⟨r, hr, he, rfl⟩)
    · intro h f hf
      obtain ⟨r, hr, he, rfl⟩ := mem_homRows.mp hf
      exact h r hr he
  rw [he, finRows, prod_equations _ _ (fun r => homV r ⬝ᵥ x = 0),
    eqSlot_all _ _ (fun r => homV (r.mapV Sum.inl) ⬝ᵥ x = 0)
      (by change homV trivRow ⬝ᵥ x = 0; rw [homV_triv, zero_dotProduct]),
    eqSlot_all _ _ (fun r => homV (r.mapV Sum.inr) ⬝ᵥ x = 0)
      (by change homV trivRow ⬝ᵥ x = 0; rw [homV_triv, zero_dotProduct])]
  simp only [BothEq, Prod.forall, Bool.forall_bool, equationRow]
  rfl

def enumEqSlot : UEnum FullInput.encode (fun E => EqSlot (fullA E).n H) :=
  let a := enumAddr H
  let t := Enum.prod a (enumFixed (Signs H × Signs H × Fin H))
  let h := enumLHist H
  let d := enumCell H
  Enum.sum a (Enum.sum t (Enum.sum t (Enum.sum (Enum.prod h enumCoord)
    (Enum.sum h (Enum.sum d (Enum.sum (Enum.prod a (enumFixed (Signs H × Signs H))) d))))))

def enumBothEq : UEnum FullInput.encode (fun E => BothEq (fullA E) H) :=
  Enum.prod (enumFixed Bool) (enumEqSlot H)

def ordEqSlot {n : ℕ} (u : Equiv.Perm (Fin n)) : Equiv.Perm (EqSlot n H) :=
  let a := ordAddr H u
  let t := Equiv.prodCongr a (Equiv.refl (Signs H × Signs H × Fin H))
  let h := ordHist H u
  let d := ordCell H u
  Equiv.sumCongr a (Equiv.sumCongr t (Equiv.sumCongr t (Equiv.sumCongr
    (Equiv.prodCongr h u) (Equiv.sumCongr h (Equiv.sumCongr d
      (Equiv.sumCongr (Equiv.prodCongr a (Equiv.refl _)) d))))))

variable (E : FullInput)

def equationOrder : Equiv.Perm (BothEq (fullA E) H) :=
  Equiv.prodCongr (Equiv.refl _) (ordEqSlot H (fullπ E))

def equationCode (x : BothEq (fullA E) H) := rk (equationOrder H E x)

lemma equationSpec : Number.Spec (equationCode H E) [] ((enumBothEq H).f E.encode) :=
  order_spec (equationOrder H E) ((enumBothEq H).nodup E) ((enumBothEq H).mem E)

end Lemmata.SparseEquilibria.Exchange
